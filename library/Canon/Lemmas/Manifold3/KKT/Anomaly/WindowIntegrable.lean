/-
Absolute integrability of the density on screens.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.Coefficient
import Canon.Lemmas.Jacobi.PointClusters.Cover
import Canon.Lemmas.Jacobi.PointClusters.Integrable
import Canon.Lemmas.Manifold3.KKT.Stokes.TreeCoords
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Integrability of the density on screens

The screens of the window are covered by finitely many trees of colliding points, the anchor
being the origin.  In the parameters of a tree the density times the Jacobian extends
continuously: the difference of the ends of an edge is a scale times a function without zero, and
the solid angle form does not see the scale.

## Main results

* `Manifold3.KKT.integrableOn_screenValue`, `Manifold3.KKT.integrableOn_curvatureCoefficient`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module
open Jacobi.PointClusters (Tree)
open Jacobi.Convergence (tripleDet)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold3.KKT

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Type*} [AddCommGroup P] [Module ℝ P]
  {p : V × Fin 3 → V × Fin 3} {T : Finset (V × Fin 3)}

/-- The screen of positions, as a linear map. -/
def screenMap (a : V) : ({v // v ≠ a} → R3) →L[ℝ] V → R3 :=
  ContinuousLinearMap.pi fun v => if h : v = a then 0 else ContinuousLinearMap.proj ⟨v, h⟩

omit [Fintype V] in
@[simp]
theorem screenMap_apply (a : V) (x : {v // v ≠ a} → R3) : screenMap a x = screenOf a x := by
  funext v
  by_cases h : v = a <;> simp [screenMap, screenOf, h]

/-- The coordinates of positions and three anchor directions, indexed by the slots. -/
def anchorBasis (a : V) : Basis (V × Fin 3) ℝ ((Fin 3 → ℝ) × ({v // v ≠ a} → R3)) :=
  ((Pi.basisFun ℝ (Fin 3)).prod ((Pi.basis fun _ : {v // v ≠ a} =>
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex
    (Equiv.sigmaEquivProd {v // v ≠ a} (Fin 3)))).reindex
    { toFun := Sum.elim (fun i => (a, i)) fun c => (c.1.1, c.2)
      invFun := fun c => if h : c.1 = a then Sum.inl c.2 else Sum.inr (⟨c.1, h⟩, c.2)
      left_inv := by rintro (i | ⟨⟨v, hv⟩, i⟩) <;> simp [*]
      right_inv := fun c => by
        by_cases h : c.1 = a
        · simp only [h, dite_true, Sum.elim_inl]
          exact Prod.ext h.symm rfl
        · simp [h] }

omit [Fintype V] in
theorem screenMap_single (a : V) {v : V} (h : v ≠ a) (y : R3) :
    screenMap a (Pi.single ⟨v, h⟩ y) = Pi.single v y := by
  funext w
  by_cases hw : w = a
  · subst hw
    simp [screenOf, Pi.single_eq_of_ne (Ne.symm h)]
  · by_cases hv : w = v
    · subst hv
      simp [screenOf, hw]
    · simp [screenOf, hw, hv]

theorem anchorBasis_apply (a : V) (c : V × Fin 3) :
    anchorBasis a c = if h : c.1 = a then ((Pi.single c.2 1, 0) :
        (Fin 3 → ℝ) × ({v // v ≠ a} → R3))
      else (0, Pi.single ⟨c.1, h⟩ (EuclideanSpace.single c.2 1)) := by
  by_cases h : c.1 = a
  · simp [anchorBasis, h]
  · simp [anchorBasis, h]

variable (a : V)

/-- The frame moved by an endomorphism of the positions. -/
def movedFrame (A : ({v // v ≠ a} → R3) →L[ℝ] {v // v ≠ a} → R3) (ρ : (V → R3) →ₗ[ℝ] ℝ)
    (Y : Fin 4 → P) (c : V × Fin 3) : P × (V → R3) :=
  if h : c.1 = a then (Y c.2.succ, 0) else
    (ρ (screenMap a (A (Pi.single ⟨c.1, h⟩ (EuclideanSpace.single c.2 1)))) • Y 0,
      screenMap a (A (Pi.single ⟨c.1, h⟩ (EuclideanSpace.single c.2 1))))

variable {a} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

include hp hT

/-- The value on the moved frame is the determinant times the value. -/
theorem edgeForm_movedFrame (β : V × Fin 3 → P × (V → R3) →ₗ[ℝ] P × (V → R3) →ₗ[ℝ] ℝ)
    (A : ({v // v ≠ a} → R3) →L[ℝ] {v // v ≠ a} → R3) (ρ : (V → R3) →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    edgeForm hp hT β (movedFrame a A ρ Y) = A.det * screenValue a hp hT β ρ Y := by
  set S : ({v // v ≠ a} → R3) →ₗ[ℝ] V → R3 := (screenMap a).toLinearMap with hS
  set G : (Fin 3 → ℝ) × ({v // v ≠ a} → R3) →ₗ[ℝ] P × (V → R3) :=
    ((Fintype.linearCombination ℝ fun i : Fin 3 => Y i.succ).coprod
      ((LinearMap.toSpanSingleton ℝ P (Y 0)).comp (ρ.comp S))).prod
      (S.comp (LinearMap.snd ℝ _ _)) with hG
  set L : (Fin 3 → ℝ) × ({v // v ≠ a} → R3) →ₗ[ℝ] (Fin 3 → ℝ) × ({v // v ≠ a} → R3) :=
    LinearMap.id.prodMap A.toLinearMap with hL
  have e : ∀ c, movedFrame a A ρ Y c = G (L (anchorBasis a c)) := fun c => by
    rw [anchorBasis_apply]
    by_cases h : c.1 = a
    · simp [movedFrame, hG, hL, h, Fintype.linearCombination_apply_single]
    · simp [movedFrame, hG, hL, hS, h]
  have e' : ∀ c, frameVector a ρ Y c = G (anchorBasis a c) := fun c => by
    rw [anchorBasis_apply]
    by_cases h : c.1 = a
    · simp [frameVector, hG, h, Fintype.linearCombination_apply_single]
    · simp [frameVector, hG, hS, h, screenVector, screenMap_single a h, -screenMap_apply]
  have hdet : LinearMap.det L = A.det := by
    rw [hL, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  calc edgeForm hp hT β (movedFrame a A ρ Y)
      = ((edgeForm hp hT β).compLinearMap G) (L ∘ anchorBasis a) := by
        rw [funext e]; rfl
    _ = L.det * ((edgeForm hp hT β).compLinearMap G) (anchorBasis a) := by
        conv_lhs => rw [((edgeForm hp hT β).compLinearMap G).eq_smul_basis_det (anchorBasis a)]
        rw [AlternatingMap.smul_apply, Basis.det_comp, Basis.det_self, mul_one, smul_eq_mul,
          mul_comm]
    _ = A.det * screenValue a hp hT β ρ Y := by
        rw [hdet, screenValue, funext e']
        rfl

omit hp hT

/-- The solid angle form is continuous away from the origin. -/
theorem continuousWithinAt_solidAngle {X : Type*} [TopologicalSpace X] {s : Set X} {x : X}
    {y A B : X → R3} (hy : ContinuousWithinAt y s x) (hA : ContinuousWithinAt A s x)
    (hB : ContinuousWithinAt B s x) (h0 : y x ≠ 0) :
    ContinuousWithinAt (fun z => Manifold.solidAngleForm (y z) ![A z, B z]) s x := by
  simp only [Jacobi.Convergence.solidAngleForm_eq, tripleDet]
  have hc : ∀ {f : X → R3} (_ : ContinuousWithinAt f s x) (i : Fin 3),
      ContinuousWithinAt (fun z => f z i) s x := fun hf i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp_continuousWithinAt hf
  refine ContinuousWithinAt.div ?_ (continuousWithinAt_const.mul (hy.norm.pow 3))
    (by positivity)
  exact (((hc hy 0).mul (((hc hA 1).mul (hc hB 2)).sub ((hc hA 2).mul (hc hB 1)))).sub
    ((hc hA 0).mul (((hc hy 1).mul (hc hB 2)).sub ((hc hy 2).mul (hc hB 1))))).add
    ((hc hB 0).mul (((hc hy 1).mul (hc hA 2)).sub ((hc hy 2).mul (hc hA 1))))

/-- The positions with the parameters `q` of a tree, six times enlarged. -/
def treePositions {m : ℕ} (a : V) (e : Fin m ≃ {v // v ≠ a}) (S : Tree m)
    (q : {v // v ≠ a} → R3) (v : {v // v ≠ a}) : R3 :=
  (6 : ℝ) • S.point (fun l => q (e l)) (some (e.symm v))

omit [Fintype V] [DecidableEq V] in
theorem contDiff_treePositions {m : ℕ} {a : V} [Fintype {v // v ≠ a}] (e : Fin m ≃ {v // v ≠ a})
    {S : Tree m} (hS : S.Valid) : ContDiff ℝ ∞ (treePositions a e S) :=
  contDiff_pi.2 fun _ => ((S.contDiff_point hS _).comp
    (contDiff_pi.2 fun l => contDiff_apply ℝ R3 (e l))).const_smul _

/-- The tree vertex of a vertex, the anchor being the origin. -/
def treeVertex {m : ℕ} (a : V) (e : Fin m ≃ {v // v ≠ a}) (v : V) : Option (Fin m) :=
  if h : v = a then none else some (e.symm ⟨v, h⟩)

omit [Fintype V] in
theorem treeVertex_injective {m : ℕ} {a : V} (e : Fin m ≃ {v // v ≠ a}) :
    Function.Injective (treeVertex a e) := fun v w h => by
  by_cases hv : v = a <;> by_cases hw : w = a <;> simp_all [treeVertex]

omit [Fintype V] in
theorem screenOf_treePositions {m : ℕ} {a : V} (e : Fin m ≃ {v // v ≠ a}) (S : Tree m)
    (q : {v // v ≠ a} → R3) (v : V) :
    screenOf a (treePositions a e S q) v =
      (6 : ℝ) • S.point (fun l => q (e l)) (treeVertex a e v) := by
  by_cases h : v = a <;> simp [screenOf, treeVertex, treePositions, h, Tree.point_none]

/-- The squared lengths of a screen of the window add up to more than one and less than nine. -/
theorem sum_sq_of_mem_screenWindow {x : {v // v ≠ a} → R3} (hx : x ∈ screenWindow a) :
    1 < ∑ v, ‖screenOf a x v‖ ^ 2 ∧ ∑ v, ‖screenOf a x v‖ ^ 2 < 9 := by
  obtain ⟨h0, h1⟩ := hx.2
  simp only [screenGauge] at h0 h1
  have hpos : 0 ≤ ∑ v, ‖screenOf a x v‖ ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hgt : 1 < ∑ v, ‖screenOf a x v‖ ^ 2 := by
    by_contra! hle
    linarith [Real.log_nonpos hpos hle]
  refine ⟨hgt, ?_⟩
  have hlt : Real.log (∑ v, ‖screenOf a x v‖ ^ 2) < Real.log 9 := by
    refine lt_of_lt_of_le (by linarith : _ < (2 : ℝ)) ?_
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_three.le
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  exact (Real.log_lt_log_iff (by linarith) (by norm_num)).1 hlt

variable {m : ℕ} (e : Fin m ≃ {v // v ≠ a})

/-- The admissible parameters of a tree whose screens lie in the window. -/
def windowParameters (S : Tree m) : Set ({v // v ≠ a} → R3) :=
  {q | S.Admissible fun l => q (e l)} ∩ treePositions a e S ⁻¹' screenWindow a

/-- The window is covered by the trees with all points in one cluster. -/
theorem screenWindow_subset :
    screenWindow a ⊆ ⋃ S ∈ {S : Tree m | S.Valid ∧ ∀ b, S.root b = none},
      treePositions a e S '' windowParameters e S := by
  classical
  intro x hx
  have hnorm : ∀ v, ‖screenOf a x v‖ ≤ 3 := fun v => by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    have := Finset.single_le_sum (fun w _ => sq_nonneg ‖screenOf a x w‖) (Finset.mem_univ v)
    linarith [(sum_sq_of_mem_screenWindow hx).2]
  let w : Fin m → R3 := fun l => (6 : ℝ)⁻¹ • x (e l)
  let vert : Option (Fin m) → V := fun b => b.elim a fun l => (e l).1
  have hw : ∀ b, b.elim 0 w = (6 : ℝ)⁻¹ • screenOf a x (vert b) := by
    rintro (_ | l)
    · simp [vert]
    · simp [vert, w, screenOf, (e l).2]
  have hvert : Function.Injective vert := by
    rintro (_ | l) (_ | l') h
    · rfl
    · exact absurd h.symm (e l').2
    · exact absurd h (e l).2
    · exact congrArg some (e.injective (Subtype.ext h))
  obtain ⟨S, hS, hiff, q, hq, hqx⟩ := Jacobi.PointClusters.exists_tree w (fun _ => ())
    fun b c hbc _ => by
      rw [hw, hw, ← smul_sub, norm_smul]
      refine ⟨fun h => hbc (hvert (hx.1
        (smul_right_injective R3 (by norm_num : (6 : ℝ)⁻¹ ≠ 0) h))), ?_⟩
      have h1 := norm_sub_le (screenOf a x (vert b)) (screenOf a x (vert c))
      have h2 := hnorm (vert b)
      have h3 := hnorm (vert c)
      norm_num
      linarith
  have hΦ : treePositions a e S (fun v => q (e.symm v)) = x := funext fun v => by
    simp [treePositions, hqx, w, smul_smul]
  refine Set.mem_biUnion (x := S) ⟨hS, fun b => ?_⟩ ⟨fun v => q (e.symm v), ⟨?_, ?_⟩, hΦ⟩
  · exact ((hiff b none).2 rfl).trans S.root_none
  · simpa using hq
  · show treePositions a e S (fun v => q (e.symm v)) ∈ screenWindow a
    rw [hΦ]
    exact hx

variable {e} {S : Tree m}

omit [DecidableEq V] in
/-- The admissible parameters are measurable. -/
theorem measurableSet_admissible_screen (hS : S.Valid) :
    MeasurableSet {q : {v // v ≠ a} → R3 | S.Admissible fun l => q (e l)} :=
  (measurableSet_admissible hS).preimage
    (by fun_prop : Continuous fun (q : {v // v ≠ a} → R3) (l : Fin m) => q (e l)).measurable

/-- The parameters in the window are relatively compact. -/
theorem isCompact_closure_windowParameters (hroot : ∀ b, S.root b = none) :
    IsCompact (closure (windowParameters e S)) := by
  refine (isCompact_univ_pi fun _ : {v // v ≠ a} =>
    isCompact_closedBall (0 : R3) 4).closure_of_subset fun q hq v _ => ?_
  rw [mem_closedBall_zero_iff]
  obtain ⟨l, rfl⟩ := e.surjective v
  have hparent : S.parent l ≠ none := fun hl => by
    have := hroot (some l)
    simp [S.root_free hl] at this
  have hb : ∀ i, |q (e l) i| ≤ 2 := fun i => by
    by_cases hi : i = S.face l
    · rw [hi, abs_of_pos (hq.1.1 l hparent)]
      exact (hq.1.2.1 l hparent).1
    · rw [← S.dir_apply_of_ne (fun l => q (e l)) l hi]
      exact ((hq.1.2.1 l hparent).2 i).trans one_le_two
  refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [sq_abs (q (e l) 0), sq_abs (q (e l) 1), sq_abs (q (e l) 2), hb 0, hb 1, hb 2,
    abs_nonneg (q (e l) 0), abs_nonneg (q (e l) 1), abs_nonneg (q (e l) 2)]

/-- The positions determine the admissible parameters. -/
theorem injOn_treePositions (hS : S.Valid) :
    Set.InjOn (treePositions a e S) (windowParameters e S) := by
  intro q _ q' hq' heq
  have h := S.eq_of_point_eq hS (p := fun l => q (e l)) (q := fun l => q' (e l)) hq'.1.1
    fun b => by
      rcases b with _ | l
      · simp [S.point_none]
      · have := congrFun heq (e l)
        simpa [treePositions] using this
  funext v
  simpa using congrFun h (e.symm v)

/-- The difference of the ends of an edge in the parameters. -/
theorem exists_edge_factor (hS : S.Valid) (hroot : ∀ b, S.root b = none) {h : V × Fin 3}
    (hh : (p h).1 ≠ h.1) :
    ∃ (c : ({v // v ≠ a} → R3) → ℝ) (G : ({v // v ≠ a} → R3) → R3),
      ContDiff ℝ ∞ G ∧
      (∀ q, edgeDifference p h (screenOf a (treePositions a e S q)) = c q • G q) ∧
      (∀ q ξ, ∃ t : ℝ, edgeDifference p h
        (screenMap a (fderiv ℝ (treePositions a e S) q ξ)) =
          c q • fderiv ℝ G q ξ + t • G q) ∧
      (∀ q ∈ windowParameters e S, 0 < c q) ∧
      ∀ q ∈ closure (windowParameters e S), G q ≠ 0 := by
  obtain ⟨k, g, -, -, hg, hid, hbd⟩ := S.exists_factor hS (treeVertex a e h.1)
    (treeVertex a e (p h).1) ((hroot _).trans (hroot _).symm)
    fun he => hh (treeVertex_injective e he).symm
  have hpr : ContDiff ℝ ∞ fun (q : {v // v ≠ a} → R3) (l : Fin m) => q (e l) :=
    contDiff_pi.2 fun l => contDiff_apply ℝ R3 (e l)
  let G : ({v // v ≠ a} → R3) → R3 := fun q => g fun l => q (e l)
  let c : ({v // v ≠ a} → R3) → ℝ := fun q => 6 * S.scale (fun l => q (e l)) k
  have hG : ContDiff ℝ ∞ G := hg.comp hpr
  have hc : ContDiff ℝ ∞ c := contDiff_const.mul ((S.contDiff_scale _).comp hpr)
  have hdiff : ∀ q, edgeDifference p h (screenOf a (treePositions a e S q)) = c q • G q :=
    fun q => by
      simp only [edgeDifference, LinearMap.sub_apply, LinearMap.proj_apply,
        screenOf_treePositions, ← smul_sub, hid, c, G, smul_smul]
  refine ⟨c, G, hG, hdiff, fun q ξ => ⟨fderiv ℝ c q ξ, ?_⟩,
    fun q hq => mul_pos (by norm_num) (S.scale_pos hq.1.1 _), fun q hq h0 => ?_⟩
  · set L : ({v // v ≠ a} → R3) →L[ℝ] R3 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => R3) (p h).1 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => R3) h.1).comp (screenMap a)
    have hL : HasFDerivAt (fun q => L (treePositions a e S q))
        (L.comp (fderiv ℝ (treePositions a e S) q)) q :=
      L.hasFDerivAt.comp q
        (((contDiff_treePositions e hS).differentiable (by simp)) q).hasFDerivAt
    have hR := (hc.differentiable (by simp) q).hasFDerivAt.smul
      (hG.differentiable (by simp) q).hasFDerivAt
    have he : (fun q => L (treePositions a e S q)) = fun q => c q • G q :=
      funext fun q => by simpa [L, edgeDifference] using hdiff q
    rw [he] at hL
    have := DFunLike.congr_fun (hL.unique hR) ξ
    simpa [L, edgeDifference] using this
  · have hcl : closure (windowParameters e S) ⊆ {q | (1 / 3 : ℝ) ^ max
        (S.lvl (treeVertex a e h.1)) (S.lvl (treeVertex a e (p h).1)) ≤ ‖G q‖} :=
      closure_minimal (fun q hq => hbd _ hq.1)
        (isClosed_le continuous_const hG.continuous.norm)
    have := hcl hq
    simp only [Set.mem_ofPred_eq, h0, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))

variable (a) in
/-- The positions move along the axis of a slot other than those of the anchor. -/
def slotMove (d : V × Fin 3) : {v // v ≠ a} → R3 :=
  if h : d.1 = a then 0 else Pi.single ⟨d.1, h⟩ (EuclideanSpace.single d.2 1)

/-- The component of the moved frame along the fourth base direction. -/
def moveWeight (e : Fin m ≃ {v // v ≠ a}) (S : Tree m) (q : {v // v ≠ a} → R3) (d : V × Fin 3) :
    ℝ :=
  if d.1 = a then 1 else
    (∑ v, ‖screenOf a (treePositions a e S q) v‖ ^ 2)⁻¹ *
      ∑ v, ⟪screenOf a (treePositions a e S q) v,
        screenMap a (fderiv ℝ (treePositions a e S) q (slotMove a d)) v⟫

/-- The weights are continuous where the screen is not small. -/
theorem continuousOn_moveWeight (hS : S.Valid) (d : V × Fin 3) :
    ContinuousOn (fun q => moveWeight e S q d) (closure (windowParameters e S)) := by
  have hΦ := contDiff_treePositions e hS
  have hscr : Continuous fun q => screenOf a (treePositions a e S q) :=
    ((screenMap a).continuous.comp hΦ.continuous).congr fun q => screenMap_apply a _
  have hcl : closure (windowParameters e S) ⊆
      {q | (1 : ℝ) ≤ ∑ v, ‖screenOf a (treePositions a e S q) v‖ ^ 2} :=
    closure_minimal (fun q hq => (sum_sq_of_mem_screenWindow hq.2).1.le)
      (isClosed_le continuous_const (by fun_prop))
  unfold moveWeight
  split_ifs
  · exact continuousOn_const
  refine ((Continuous.continuousOn (by fun_prop)).inv₀ fun q hq => ?_).mul
    (continuous_finsetSum _ fun v _ => Continuous.inner (𝕜 := ℝ)
      ((continuous_apply v).comp hscr) (((continuous_apply v).comp (screenMap a).continuous).comp
        ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const))).continuousOn
  have : (1 : ℝ) ≤ ∑ v, ‖screenOf a (treePositions a e S q) v‖ ^ 2 := hcl hq
  linarith

include hp hT

/-- **The density is absolutely integrable over the window** for a graph without loop. -/
theorem integrableOn_screenValue (hloop : ∀ h ∈ T, (p h).1 ≠ h.1) (k : ℝ)
    (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    IntegrableOn (fun x => screenValue a hp hT (flatEdgeForm k p (screenOf a x) F)
      (gaugeSlope (screenOf a x)) Y) (screenWindow a) := by
  classical
  let e := (Fintype.equivFin {v // v ≠ a}).symm
  refine IntegrableOn.mono_set ?_ (screenWindow_subset e)
  rw [integrableOn_finite_biUnion (Set.toFinite _)]
  rintro S ⟨hS, hroot⟩
  set Φ := treePositions a e S
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_treePositions e hS
  have hpar : MeasurableSet (windowParameters e S) :=
    (measurableSet_admissible_screen hS).inter
      (hΦ.continuous.measurable (measurableSet_screenWindow a))
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f' := fderiv ℝ Φ) volume hpar
    (fun q _ => ((hΦ.differentiable (by simp)) q).hasFDerivAt.hasFDerivWithinAt)
    (injOn_treePositions hS)]
  refine Jacobi.PointClusters.integrableOn_abs_smul
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Φ)) ?_
  choose c G hG hdiff hmov hcpos hG0 using fun h : T =>
    exists_edge_factor (e := e) (p := p) hS hroot (hloop h.1 h.2)
  let base : V × Fin 3 → P := fun d => Y (if d.1 = a then d.2.succ else 0)
  let val : ({v // v ≠ a} → R3) → T → V × Fin 3 → V × Fin 3 → ℝ := fun q h d d' =>
    Manifold.solidAngleForm (G h q)
      ![fderiv ℝ (G h) q (slotMove a d), fderiv ℝ (G h) q (slotMove a d')] +
      k * ∑ i, G h q i / ‖G h q‖ *
        (moveWeight e S q d * moveWeight e S q d' * F i (base d) (base d'))
  let ext : ({v // v ≠ a} → R3) → ℝ := fun q => ∑ σ : Equiv.Perm (V × Fin 3),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h : T, val q h (σ h.1) (σ (p h.1))
  have hval : ∀ q ∈ windowParameters e S, (fderiv ℝ Φ q).det *
      screenValue a hp hT (flatEdgeForm k p (screenOf a (Φ q)) F)
        (gaugeSlope (screenOf a (Φ q))) Y = ext q := by
    intro q hq
    have hvec : ∀ d, movedFrame a (fderiv ℝ Φ q) (gaugeSlope (screenOf a (Φ q))) Y d =
        (moveWeight e S q d • base d, screenMap a (fderiv ℝ Φ q (slotMove a d))) := fun d => by
      by_cases h : d.1 = a
      · have h0 : slotMove a d = 0 := dif_pos h
        rw [movedFrame, dif_pos h, h0, map_zero, map_zero]
        simp [moveWeight, base, h]
      · simp [movedFrame, moveWeight, slotMove, base, Φ, h, gaugeSlope_apply, -screenMap_apply]
    rw [← edgeForm_movedFrame hp hT, edgeForm_apply]
    refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
    rw [← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun h _ => ?_
    obtain ⟨t, ht⟩ := hmov h q (slotMove a (σ h.1))
    obtain ⟨t', ht'⟩ := hmov h q (slotMove a (σ (p h.1)))
    rw [hvec, hvec, flatEdgeForm_apply, hdiff, ht, ht',
      Jacobi.Convergence.solidAngleForm_rescale (hcpos h q hq)]
    refine congrArg (fun z => _ + k * z) (Finset.sum_congr rfl fun i _ => ?_)
    rw [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg (hcpos h q hq).le, smul_eq_mul,
      mul_div_mul_left _ _ (hcpos h q hq).ne']
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine IntegrableOn.congr_fun ?_ (fun q hq => (hval q hq).symm) hpar
  refine (ContinuousOn.integrableOn_compact (isCompact_closure_windowParameters hroot)
    ?_).mono_set subset_closure
  have hD : ∀ h ξ, Continuous fun q => fderiv ℝ (G h) q ξ := fun h ξ =>
    ((hG h).continuous_fderiv (by simp)).clm_apply continuous_const
  refine continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun h _ => ContinuousOn.add ?_ (continuousOn_const.mul
      (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_
        (((continuousOn_moveWeight hS _).mul (continuousOn_moveWeight hS _)).mul
          continuousOn_const))))
  · exact fun q hq => continuousWithinAt_solidAngle (hG h).continuous.continuousWithinAt
      (hD h _).continuousWithinAt (hD h _).continuousWithinAt (hG0 h q hq)
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (hG h).continuous).continuousOn).div (hG h).continuous.norm.continuousOn
      fun q hq => norm_ne_zero_iff.2 (hG0 h q hq)

/-- The coefficients are absolutely integrable over the window. -/
theorem integrableOn_curvatureCoefficient (hloop : ∀ h ∈ T, (p h).1 ≠ h.1) (k : ℝ) (i j : Fin 3) :
    IntegrableOn (fun x => curvatureCoefficient a hp hT k (screenOf a x) i j) (screenWindow a) :=
  integrableOn_screenValue hp hT hloop k (curvaturePair i j) standardDirections

end Manifold3.KKT

end
