/-
A closed 3-manifold glued from tetrahedra has no edge glued to itself reversed.
-/
import Canon.Lemmas.NormalSurface.Gluing.EdgeCover
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.TopManifold.UpperHalfSpace
import Canon.TopManifold.Closed
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# No reversed edge in a manifold

Near the midpoint of an edge that is glued to itself reversed, the vectors
`TetrahedralGluing.edgeVector` are defined up to sign and are not zero off the midpoint, and along
a half circle over the midpoint in one tetrahedron, which is a loop in the glued space, a
continuous choice of sign ends at the opposite of where it began.  In a 3-manifold a punctured
ball around the midpoint is simply connected, so a continuous choice of sign exists on it: there is
no such edge (`TetrahedralGluing.hasNoReversedEdge_of_isClosedManifold`), also in a manifold with
singular vertices (`TetrahedralGluing.hasNoReversedEdge_of_forall_exists_chart`).
-/

open Set Metric Filter Topology NormalSurface

namespace TetrahedralGluing

/-- The punctured ball in three dimensions is simply connected. -/
theorem simplyConnectedSpace_puncturedBall (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    SimplyConnectedSpace {y // y ∈ ball c r \ {c}} := by
  have hS := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hP : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    SimplyConnectedSpace.prod
  set φ := OpenPartialHomeomorph.univBall c r
  have hs : φ.source = univ := OpenPartialHomeomorph.univBall_source c r
  have ht : φ.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have h0 : φ 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have hne : ∀ y ∈ ball c r \ {c}, φ.symm y ≠ 0 := fun y ⟨hy, hyc⟩ e => hyc <| by
    rw [mem_singleton_iff, ← φ.right_inv (ht.symm ▸ hy : y ∈ φ.target), e, h0]
  let e : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ≃ₜ {y // y ∈ ball c r \ {c}} :=
    { toFun := fun v => ⟨φ v, ht ▸ φ.map_source (hs ▸ mem_univ _), fun e => v.2 (φ.injOn
        (hs ▸ mem_univ _) (hs ▸ mem_univ _) (e.trans h0.symm))⟩
      invFun := fun y => ⟨φ.symm y.1, hne y.1 y.2⟩
      left_inv := fun v => Subtype.ext (φ.left_inv (hs ▸ mem_univ _))
      right_inv := fun y => Subtype.ext (φ.right_inv (ht.symm ▸ y.2.1))
      continuous_toFun := ((continuousOn_univ.1 (hs ▸ φ.continuousOn)).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := (φ.continuousOn_symm.comp_continuous continuous_subtype_val
        fun y : {y // y ∈ ball c r \ {c}} => ht.symm ▸ y.2.1).subtype_mk _ }
  let e' := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).trans
    ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph.symm)
  exact (e.symm.trans e').toHomotopyEquiv.simplyConnectedSpace

/-- A chart ball around a point that has a chart in `ℝ³`, inside an open set. -/
theorem exists_chartBall {X : Type*} [TopologicalSpace X] {m : X}
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) (hΦ : m ∈ Φ.source) {W : Set X}
    (hW : IsOpen W) (hm : m ∈ W) :
    ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (e : ball c r → X) (f : X → EuclideanSpace ℝ (Fin 3))
      (N : Set X), 0 < r ∧ Continuous e ∧ (∀ y, e y ∈ W) ∧ (∀ y, e y = m ↔ (y : _) = c) ∧
        N ∈ 𝓝 m ∧ ContinuousOn f N ∧ ∀ z ∈ N, ∃ h : f z ∈ ball c r, e ⟨f z, h⟩ = z := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 <| IsOpen.mem_nhds
    (Φ.isOpen_image_source_inter hW) (mem_image_of_mem Φ ⟨hΦ, hm⟩)
  have htarget : ∀ y : ball (Φ m) r, y.1 ∈ Φ.target := fun y => by
    obtain ⟨z, hz, e⟩ := hball y.2
    exact e ▸ Φ.map_source hz.1
  refine ⟨Φ m, r, fun y => Φ.symm y.1, Φ, Φ.source ∩ Φ ⁻¹' ball (Φ m) r, hr,
    Φ.continuousOn_symm.comp_continuous continuous_subtype_val htarget, fun y => ?_,
    fun y => ⟨fun e => ?_, fun e => ?_⟩, ?_, Φ.continuousOn.mono inter_subset_left,
    fun z hz => ⟨hz.2, Φ.left_inv hz.1⟩⟩
  · obtain ⟨z, hz, e⟩ := hball y.2
    exact mem_of_eq_of_mem ((congrArg Φ.symm e).symm.trans (Φ.left_inv hz.1)) hz.2
  · exact (Φ.right_inv (htarget y)).symm.trans (congrArg Φ e)
  · exact (congrArg Φ.symm e).trans (Φ.left_inv hΦ)
  · exact (Φ.continuousOn.isOpen_inter_preimage Φ.open_source isOpen_ball).mem_nhds
      ⟨hΦ, mem_ball_self hr⟩

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The oriented edge `o` of the class `C` reads the point `p` near its midpoint. -/
def IsReading (C : g.EdgeClass) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) (o : OrientedEdge τ) : Prop :=
  o.1.1 = p.1 ∧ g.edgeClass o = C ∧ 1 / 3 < (p.2 : Fin 4 → ℝ) o.1.2.1 ∧
    1 / 3 < (p.2 : Fin 4 → ℝ) o.1.2.2

open scoped Classical in
/-- The products of two components of the vector of a point near the midpoint, `0` elsewhere. -/
noncomputable def signedSquare (C : g.EdgeClass) (p : Σ _ : τ, stdSimplex ℝ (Fin 4))
    (k l : CoverIndex τ) : ℝ :=
  if h : ∃ o, g.IsReading C p o then
    g.edgeVector h.choose (p.2 : Fin 4 → ℝ) k * g.edgeVector h.choose (p.2 : Fin 4 → ℝ) l
  else 0

variable {g}

/-- Two readings of one point differ at most in the orientation. -/
theorem IsReading.eq_or {C : g.EdgeClass} {p : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    {o o' : OrientedEdge τ} (h : g.IsReading C p o) (h' : g.IsReading C p o') :
    o' = o ∨ o' = o.reverse := by
  obtain ⟨⟨t, a, b⟩, hab⟩ := o
  obtain ⟨⟨t', a', b'⟩, hab'⟩ := o'
  obtain ⟨rfl, -, ha, hb⟩ := h
  obtain ⟨rfl, -, ha', hb'⟩ := h'
  have key : ∀ i, i ≠ a → i ≠ b → (p.2 : Fin 4 → ℝ) i ≤ 1 / 3 := fun i hia hib => by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, a, b})
      (fun j _ _ => coord_nonneg p.2 j)
    rw [coord_sum, Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at this
    simp only at ha hb
    linarith
  simp only at ha' hb' hab'
  have hma : a' = a ∨ a' = b := by
    by_contra hn
    push Not at hn
    linarith [key a' hn.1 hn.2]
  have hmb : b' = a ∨ b' = b := by
    by_contra hn
    push Not at hn
    linarith [key b' hn.1 hn.2]
  rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl
  · exact absurd rfl hab'
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd rfl hab'

/-- Every reading gives the products of components. -/
theorem IsReading.signedSquare_eq {C : g.EdgeClass} {p : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    {o : OrientedEdge τ} (h : g.IsReading C p o) (k l : CoverIndex τ) :
    g.signedSquare C p k l =
      g.edgeVector o (p.2 : Fin 4 → ℝ) k * g.edgeVector o (p.2 : Fin 4 → ℝ) l := by
  rw [signedSquare, dif_pos ⟨o, h⟩]
  generalize hq : Exists.choose (⟨o, h⟩ : ∃ o, g.IsReading C p o) = o'
  have h' : g.IsReading C p o' := hq ▸ Exists.choose_spec _
  rcases h.eq_or h' with rfl | rfl
  · rfl
  · simp [g.edgeVector_reverse]

/-- The gluing of a face carries a reading to a reading with the same vector. -/
theorem IsReading.exists_of_glued {C : g.EdgeClass} {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    {o : OrientedEdge τ} (h : g.IsReading C p o) (hpq : g.Glued p q) :
    ∃ o', g.IsReading C q o' ∧
      g.edgeVector o' (q.2 : Fin 4 → ℝ) = g.edgeVector o (p.2 : Fin 4 → ℝ) := by
  obtain ⟨ht, hC, ha, hb⟩ := h
  obtain ⟨c, hc, hq, hmap⟩ := hpq
  rw [← ht] at hq hmap
  have hca : c ≠ o.1.2.1 := fun e => by rw [← e, hc] at ha; norm_num at ha
  have hcb : c ≠ o.1.2.2 := fun e => by rw [← e, hc] at hb; norm_num at hb
  refine ⟨g.across o c, ⟨hq, ?_, ?_, ?_⟩,
    g.edgeVector_across o (mem_offEdge.2 ⟨hca, hcb⟩) hc (coord_sum p.2) hmap⟩
  · exact (Subtype.ext (g.endPair_map hca hcb)).trans hC
  · exact (hmap _).symm ▸ ha
  · exact (hmap _).symm ▸ hb

variable (g)

/-- An edge class is not its own reverse if the midpoint of the edge has a chart in `ℝ³`. -/
theorem reverseClass_ne (C : g.EdgeClass) (Φ : OpenPartialHomeomorph g.space
    (EuclideanSpace ℝ (Fin 3))) (hΦ : g.classPoint C ⟨1 / 2, by norm_num, by norm_num⟩ ∈ Φ.source) :
    g.reverseClass C ≠ C := by
  classical
  intro hrev
  obtain ⟨o₀, rfl⟩ := g.exists_edgeClass C
  set C := g.edgeClass o₀
  have hback : ∀ {p q}, g.Glued p q → (∃ o, g.IsReading C q o) → ∃ o, g.IsReading C p o :=
    fun hpq ⟨o, ho⟩ => (ho.exists_of_glued (g.glued_symm hpq)).imp fun _ h => h.1
  let W : Set g.space := {z | Quot.lift (fun p => ∃ o, g.IsReading C p o)
    (fun p q hpq => propext ⟨fun ⟨o, ho⟩ => (ho.exists_of_glued hpq).imp fun _ h => h.1,
      hback hpq⟩) z}
  let Q : g.space → CoverIndex τ → CoverIndex τ → ℝ := Quot.lift (g.signedSquare C)
    fun p q hpq => by
      by_cases hp : ∃ o, g.IsReading C p o
      · obtain ⟨o, ho⟩ := hp
        obtain ⟨o', ho', he⟩ := ho.exists_of_glued hpq
        funext k l
        rw [ho.signedSquare_eq, ho'.signedSquare_eq, he]
      · funext k l
        rw [signedSquare, signedSquare, dif_neg hp, dif_neg fun h => hp (hback hpq h)]
  have hcoord : ∀ i : Fin 4,
      Continuous fun p : Σ _ : τ, stdSimplex ℝ (Fin 4) => (p.2 : Fin 4 → ℝ) i := fun i =>
    continuous_sigma fun t => (continuous_apply i).comp continuous_subtype_val
  have hR : ∀ o, IsOpen {p : Σ _ : τ, stdSimplex ℝ (Fin 4) | g.IsReading C p o} := fun o => by
    refine isOpen_sigma_iff.2 fun t => ?_
    simp only [IsReading, preimage_ofPred_eq]
    by_cases h : o.1.1 = t ∧ g.edgeClass o = C
    · simp only [h.1, h.2, true_and]
      exact (isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)).inter
        (isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val))
    · rw [show {x : stdSimplex ℝ (Fin 4) | _} = ∅ from
        eq_empty_of_forall_notMem fun x hx => h ⟨hx.1, hx.2.1⟩]
      exact isOpen_empty
  have hWopen : IsOpen W := by
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    rw [show Quot.mk g.Glued ⁻¹' W = ⋃ o, {p | g.IsReading C p o} from
      ext fun p => (mem_iUnion (s := fun o => {p | g.IsReading C p o})).symm]
    exact isOpen_iUnion hR
  have hQcont : ∀ k l, ContinuousOn (fun z => Q z k l) W := fun k l => by
    rw [continuousOn_iff_continuous_domRestrict,
      (isQuotientMap_quot_mk.restrictPreimage_isOpen hWopen).continuous_iff,
      continuous_iff_continuousAt]
    rintro ⟨p, hp⟩
    obtain ⟨o, ho⟩ : ∃ o, g.IsReading C p o := hp
    have hc : Continuous fun p : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
        g.edgeVector o (p.2 : Fin 4 → ℝ) k * g.edgeVector o (p.2 : Fin 4 → ℝ) l :=
      ((continuous_apply k).comp ((g.continuous_edgeVector o).comp (continuous_pi hcoord))).mul
        ((continuous_apply l).comp ((g.continuous_edgeVector o).comp (continuous_pi hcoord)))
    refine ((hc.comp continuous_subtype_val).continuousAt).congr ?_
    filter_upwards [((hR o).preimage continuous_subtype_val).mem_nhds ho] with q hq
    exact (hq.signedSquare_eq k l).symm
  -- the vectors vanish at the midpoint alone
  let mid : stdSimplex ℝ (Fin 4) :=
    edgePoint o₀.1.2.1 o₀.1.2.2 (1 / 2) (by norm_num) (by norm_num)
  let m : g.space := Quot.mk g.Glued ⟨o₀.1.1, mid⟩
  have hmid : g.IsReading C ⟨o₀.1.1, mid⟩ o₀ := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [mid, edgePoint_apply_left o₀.2]; norm_num
    · simp only [mid, edgePoint_apply_right o₀.2]; norm_num
  have hmW : m ∈ W := ⟨o₀, hmid⟩
  have hQm : ∀ k, Q m k k = 0 := fun k => by
    change g.signedSquare C _ k k = 0
    rw [hmid.signedSquare_eq, g.edgeVector_of_mem_edge o₀ (coord_sum mid)
      (edgePoint_mem _ _ (1 / 2 : ℝ) (by norm_num) (by norm_num))]
    rcases k with _ | k <;> simp [mid, edgePoint_apply_left o₀.2, edgePoint_apply_right o₀.2]
    norm_num
  have hQne : ∀ z ∈ W, z ≠ m → ∃ k, Q z k k ≠ 0 := fun z => Quot.inductionOn z fun p hp hpm => by
    obtain ⟨o, ho⟩ : ∃ o, g.IsReading C p o := hp
    obtain ⟨k, hk⟩ := Function.ne_iff.1 <| g.edgeVector_ne_zero o (coord_sum p.2) fun hhalf => by
      refine hpm ?_
      have he : p.2 ∈ edgeOf o.1.2.1 o.1.2.2 := fun i hia hib => by
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ {i, o.1.2.1, o.1.2.2}) (fun j _ _ => coord_nonneg p.2 j)
        rw [coord_sum, Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair o.2, hhalf.1,
          hhalf.2] at this
        linarith [coord_nonneg p.2 i]
      obtain ⟨ht, hoC, -, -⟩ := ho
      calc Quot.mk g.Glued p
          = Quot.mk g.Glued ⟨o.1.1, edgePoint o.1.2.1 o.1.2.2 (1 / 2) (by norm_num)
              (by norm_num)⟩ := by
            obtain ⟨t, x⟩ := p
            obtain rfl := ht
            refine congrArg (fun y => Quot.mk g.Glued ⟨o.1.1, y⟩) ?_
            refine (eq_edgePoint_of_mem o.2 he).trans (Subtype.ext (funext fun i => ?_))
            simp only [hhalf.1]
        _ = g.classPoint (g.edgeClass o) ⟨1 / 2, by norm_num, by norm_num⟩ := rfl
        _ = m := by rw [hoC]; rfl
    refine ⟨k, ?_⟩
    change g.signedSquare C p k k ≠ 0
    rw [ho.signedSquare_eq]
    exact mul_self_ne_zero.2 hk
  have hzero : ∀ v : CoverIndex τ → ℝ, -v = v → v = 0 := fun v hv => funext fun k => by
    have := congrFun hv k
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
    linarith
  -- a continuous choice of sign on a punctured ball
  obtain ⟨c, r, e, f, N, hr, hecont, heW, hem, hN, hfcont, hef⟩ :=
    exists_chartBall (m := m) Φ hΦ hWopen hmW
  let B := {y // y ∈ ball c r \ {c}}
  have : SimplyConnectedSpace B := simplyConnectedSpace_puncturedBall c hr
  have : LocallyPathConnectedSpace B :=
    (isOpen_ball.sdiff isClosed_singleton).locallyPathConnectedSpace
  let eB : B → g.space := fun y => e ⟨y.1, y.2.1⟩
  have heB : Continuous eB := hecont.comp (continuous_subtype_val.subtype_mk _)
  have hQB : ∀ k l, Continuous fun y => Q (eB y) k l := fun k l =>
    (hQcont k l).comp_continuous heB fun y => heW _
  let F : CoverIndex τ → B → CoverIndex τ → ℝ := fun k y l => Q (eB y) k l / √(Q (eB y) k k)
  let U : CoverIndex τ → Set B := fun k => {y | 0 < Q (eB y) k k}
  have hrep : ∀ y : B, ∃ v : CoverIndex τ → ℝ, ∀ k l, Q (eB y) k l = v k * v l := fun y => by
    have hy : eB y ∈ W := heW _
    revert hy
    exact Quot.inductionOn (eB y) fun p ⟨o, ho⟩ => ⟨_, ho.signedSquare_eq⟩
  have hF : ∀ k y v, (∀ i l, Q (eB y) i l = v i * v l) → 0 < Q (eB y) k k →
      F k y = (if 0 < v k then (1 : ℤˣ) else -1) • v := fun k y v hv hk => by
    have hk' : v k ≠ 0 := fun e => by rw [hv, e, zero_mul] at hk; exact lt_irrefl _ hk
    funext l
    simp only [F, hv, Real.sqrt_mul_self_eq_abs]
    rcases lt_or_gt_of_ne hk' with h | h
    · rw [if_neg h.not_gt, abs_of_neg h]
      simp [div_neg, hk']
    · rw [if_pos h, abs_of_pos h, one_smul, mul_div_cancel_left₀ _ hk']
  have hU : ∀ k, IsOpen (U k) := fun k => isOpen_lt continuous_const (hQB k k)
  have hcov : ∀ y, ∃ k, y ∈ U k := fun y => by
    obtain ⟨k, hk⟩ := hQne _ (heW _) fun e => y.2.2 (mem_singleton_iff.2 ((hem ⟨y.1, y.2.1⟩).1 e))
    obtain ⟨v, hv⟩ := hrep y
    exact ⟨k, lt_of_le_of_ne (by rw [hv]; exact mul_self_nonneg _) (Ne.symm hk)⟩
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (G := ℤˣ) (f := F) hU hcov
    (fun i j y ⟨hi, hj⟩ => by
      -- the relative sign of two components is locally constant
      obtain ⟨v, hv⟩ := hrep y
      have hi' : v i ≠ 0 := fun e => by simp [U, hv, e] at hi
      have hj' : v j ≠ 0 := fun e => by simp [U, hv, e] at hj
      have hij : Q (eB y) i j ≠ 0 := by rw [hv]; exact mul_ne_zero hi' hj'
      refine ⟨if 0 < Q (eB y) i j then 1 else -1, ?_⟩
      have hsame : ∀ᶠ z in 𝓝 y, (0 < Q (eB z) i j ↔ 0 < Q (eB y) i j) := by
        rcases lt_or_gt_of_ne hij with h | h
        · filter_upwards [(hQB i j).continuousAt.eventually_lt continuousAt_const h] with z hz
          exact iff_of_false hz.not_gt h.not_gt
        · filter_upwards [continuousAt_const.eventually_lt (hQB i j).continuousAt h] with z hz
          exact iff_of_true hz h
      filter_upwards [hsame, (hU i).mem_nhds hi, (hU j).mem_nhds hj] with z hz hzi hzj
      obtain ⟨w, hw⟩ := hrep z
      simp only [← hz, hF i z w hw hzi, hF j z w hw hzj, hw i j]
      have hi0 : w i ≠ 0 := fun e => by simp [U, hw, e] at hzi
      have hj0 : w j ≠ 0 := fun e => by simp [U, hw, e] at hzj
      rcases lt_or_gt_of_ne hi0 with h | h <;> rcases lt_or_gt_of_ne hj0 with h' | h'
      · simp [h.not_gt, h'.not_gt, mul_pos_of_neg_of_neg h h']
      · simp [h.not_gt, h', (mul_neg_of_neg_of_pos h h').not_gt]
      · simp [h, h'.not_gt, (mul_neg_of_pos_of_neg h h').not_gt]
      · simp [h, h', mul_pos h h'])
    (fun i y hy u hu => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      · have hFi : 0 < F i y i := div_pos hy (Real.sqrt_pos.2 hy)
        have := congrFun hu.self_of_nhds i
        simp only [Units.neg_smul, one_smul, Pi.neg_apply] at this
        linarith)
  have hdev_pm : ∀ y v, (∀ i l, Q (eB y) i l = v i * v l) → dev y = v ∨ dev y = -v :=
      fun y v hv => by
    obtain ⟨k, hk⟩ := hcov y
    obtain ⟨u, hu⟩ := hdev k y hk
    rw [hu.self_of_nhds, hF k y v hv hk]
    rcases Int.units_eq_one_or u with rfl | rfl <;> split_ifs <;> simp
  have hdevcont : Continuous dev := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨k, hk⟩ := hcov y
    obtain ⟨u, hu⟩ := hdev k y hk
    refine ContinuousAt.congr ?_ (hu.mono fun z hz => hz.symm)
    refine (continuousAt_pi.2 fun l => ?_).const_smul u
    exact (hQB k l).continuousAt.div (hQB k k).sqrt.continuousAt (Real.sqrt_pos.2 hk).ne'
  -- a half circle over the midpoint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (((continuous_quot_mk (r := g.Glued)).comp (continuous_sigmaMk
      (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := o₀.1.1))).continuousAt.preimage_mem_nhds hN :
      (fun x => Quot.mk g.Glued ⟨o₀.1.1, x⟩) ⁻¹' N ∈ 𝓝 mid)
  set δ := min (ε / 2) (1 / 8) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨d, hda, hdb⟩ : ∃ d, d ≠ o₀.1.2.1 ∧ d ≠ o₀.1.2.2 :=
    (by decide : ∀ a b : Fin 4, ∃ d, d ≠ a ∧ d ≠ b) _ _
  let u : unitInterval → ℝ := fun s => δ * (1 - 2 * s)
  let w : unitInterval → ℝ := fun s => δ * (s * (1 - s))
  let xv : unitInterval → Fin 4 → ℝ := fun s =>
    Pi.single o₀.1.2.1 ((1 - w s + u s) / 2) + Pi.single o₀.1.2.2 ((1 - w s - u s) / 2) +
      Pi.single d (w s)
  have hxa : ∀ s, xv s o₀.1.2.1 = (1 - w s + u s) / 2 := fun s => by
    simp [xv, hda.symm, o₀.2]
  have hxb : ∀ s, xv s o₀.1.2.2 = (1 - w s - u s) / 2 := fun s => by
    simp [xv, hdb.symm, o₀.2.symm]
  have hxd : ∀ s, xv s d = w s := fun s => by simp [xv, hda, hdb]
  have hxo : ∀ s i, i ≠ o₀.1.2.1 → i ≠ o₀.1.2.2 → i ≠ d → xv s i = 0 := fun s i h1 h2 h3 => by
    simp [xv, h1, h2, h3]
  have hu : ∀ s, |u s| ≤ δ := fun s => by
    rw [abs_le]; constructor <;> nlinarith [s.2.1, s.2.2]
  have hw : ∀ s, 0 ≤ w s ∧ w s ≤ δ := fun s => by
    constructor
    · exact mul_nonneg hδ.le (mul_nonneg s.2.1 (sub_nonneg.2 s.2.2))
    · exact mul_le_of_le_one_right hδ.le
        (mul_le_one₀ s.2.2 (sub_nonneg.2 s.2.2) (by linarith [s.2.1]))
  have hx_mem : ∀ s, xv s ∈ stdSimplex ℝ (Fin 4) := fun s => by
    have := abs_le.1 (hu s)
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h1 : i = o₀.1.2.1
      · subst h1; rw [hxa]; linarith [(hw s).2]
      by_cases h2 : i = o₀.1.2.2
      · subst h2; rw [hxb]; linarith [(hw s).2]
      by_cases h3 : i = d
      · subst h3; rw [hxd]; exact (hw s).1
      · rw [hxo s i h1 h2 h3]
    · simp [xv, Finset.sum_add_distrib]
      ring
  let x : unitInterval → stdSimplex ℝ (Fin 4) := fun s => ⟨xv s, hx_mem s⟩
  have hucont : Continuous u := by fun_prop
  have hwcont : Continuous w := by fun_prop
  have hxcont : Continuous x := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    by_cases h1 : i = o₀.1.2.1
    · subst h1; simp only [hxa]; fun_prop
    by_cases h2 : i = o₀.1.2.2
    · subst h2; simp only [hxb]; fun_prop
    by_cases h3 : i = d
    · subst h3; simp only [hxd]; fun_prop
    · simp only [hxo _ i h1 h2 h3]; exact continuous_const
  have hread : ∀ s, g.IsReading C ⟨o₀.1.1, x s⟩ o₀ := fun s => by
    have := abs_le.1 (hu s)
    refine ⟨rfl, rfl, ?_, ?_⟩
    · change 1 / 3 < xv s o₀.1.2.1; rw [hxa]; linarith [(hw s).2]
    · change 1 / 3 < xv s o₀.1.2.2; rw [hxb]; linarith [(hw s).2]
  have hxN : ∀ s, Quot.mk g.Glued ⟨o₀.1.1, x s⟩ ∈ N := fun s => hball <| by
    rw [mem_ball, Subtype.dist_eq]
    refine lt_of_le_of_lt ((dist_pi_le_iff hδ.le).2 fun i => ?_)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    have := abs_le.1 (hu s)
    rw [Real.dist_eq, abs_le]
    change -δ ≤ xv s i - (mid : Fin 4 → ℝ) i ∧ xv s i - (mid : Fin 4 → ℝ) i ≤ δ
    by_cases h1 : i = o₀.1.2.1
    · subst h1
      rw [hxa, show (mid : Fin 4 → ℝ) o₀.1.2.1 = 1 / 2 from edgePoint_apply_left o₀.2 _ _ _]
      constructor <;> linarith [(hw s).1, (hw s).2]
    by_cases h2 : i = o₀.1.2.2
    · subst h2
      rw [hxb, show (mid : Fin 4 → ℝ) o₀.1.2.2 = 1 - 1 / 2 from edgePoint_apply_right o₀.2 _ _ _]
      constructor <;> linarith [(hw s).1, (hw s).2]
    rw [show (mid : Fin 4 → ℝ) i = 0 from
      edgePoint_mem o₀.1.2.1 o₀.1.2.2 (1 / 2) (by norm_num) (by norm_num) i h1 h2, sub_zero]
    by_cases h3 : i = d
    · subst h3; rw [hxd]; constructor <;> linarith [(hw s).1, (hw s).2]
    · rw [hxo s i h1 h2 h3]; constructor <;> linarith
  have hQs : ∀ s k l, Q (Quot.mk g.Glued ⟨o₀.1.1, x s⟩) k l =
      g.edgeVector o₀ (xv s) k * g.edgeVector o₀ (xv s) l := fun s => (hread s).signedSquare_eq
  have hvne : ∀ s, g.edgeVector o₀ (xv s) ≠ 0 := fun s => by
    refine g.edgeVector_ne_zero o₀ (hx_mem s).2 fun h => ?_
    rw [hxa, hxb] at h
    have h1 : u s = 0 := by linarith [h.1, h.2]
    have h2 : w s = 0 := by linarith [h.1, h.2]
    have h1' : (1 : ℝ) - 2 * (s : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_left hδ.ne'
    have h2' : (s : ℝ) * (1 - s) = 0 := (mul_eq_zero.1 h2).resolve_left hδ.ne'
    nlinarith
  let γ : unitInterval → B := fun s =>
    ⟨f (Quot.mk g.Glued ⟨o₀.1.1, x s⟩), (hef _ (hxN s)).1, fun hc => by
      obtain ⟨h, he⟩ := hef _ (hxN s)
      obtain ⟨k, hk⟩ := Function.ne_iff.1 (hvne s)
      have := hQm k
      rw [← (hem ⟨_, h⟩).2 hc, he, hQs] at this
      exact hk (mul_self_eq_zero.1 this)⟩
  have hγ : ∀ s, eB (γ s) = Quot.mk g.Glued ⟨o₀.1.1, x s⟩ := fun s => (hef _ (hxN s)).2
  have hγcont : Continuous γ := (hfcont.comp_continuous
    (continuous_quot_mk.comp (continuous_sigmaMk.comp hxcont)) hxN).subtype_mk _
  let h : unitInterval → CoverIndex τ → ℝ := fun s => g.edgeVector o₀ (xv s)
  have hcont : Continuous h :=
    (g.continuous_edgeVector o₀).comp (continuous_subtype_val.comp hxcont)
  have hpm : ∀ s, dev (γ s) = h s ∨ dev (γ s) = -h s := fun s =>
    hdev_pm _ _ fun i l => by rw [hγ, hQs]
  have hclopen : IsClopen {s | dev (γ s) = h s} := by
    refine ⟨isClosed_eq (hdevcont.comp hγcont) hcont, ?_⟩
    rw [← isClosed_compl_iff, show {s | dev (γ s) = h s}ᶜ = {s | dev (γ s) = -h s} from
      ext fun s => ⟨(hpm s).resolve_left, fun e e' => hvne s (hzero _ (e.symm.trans e'))⟩]
    exact isClosed_eq (hdevcont.comp hγcont) hcont.neg
  -- its two ends are one point with opposite vectors
  have hends : ∀ s : unitInterval, (s : ℝ) = 0 ∨ (s : ℝ) = 1 → w s = 0 := fun s hs => by
    rcases hs with e | e <;> simp [w, e]
  have hval : ∀ s : unitInterval, w s = 0 →
      g.edgeVector o₀ (xv s) = Sum.elim (fun _ => u s) 0 ∧
        (xv s = Pi.single o₀.1.2.1 ((1 + u s) / 2) + Pi.single o₀.1.2.2 ((1 - u s) / 2)) :=
    fun s hs => by
      constructor
      · rw [g.edgeVector_of_mem_edge o₀ (hx_mem s).2 fun i h1 h2 => ?_, hxa, hxb, hs]
        · funext k
          rcases k with _ | k
          · simp; ring
          · simp
        · by_cases h3 : i = d
          · subst h3; rw [hxd, hs]
          · exact hxo s i h1 h2 h3
      · simp [xv, hs]
  have hγ01 : γ 0 = γ 1 := by
    refine Subtype.ext (congrArg f ?_)
    let s₀ : Ioo (0 : ℝ) 1 := ⟨(1 + δ) / 2, by linarith, by linarith⟩
    calc Quot.mk g.Glued ⟨o₀.1.1, x 0⟩ = g.classPoint C s₀ := by
          refine congrArg (fun y => Quot.mk g.Glued ⟨o₀.1.1, y⟩) (Subtype.ext ?_)
          change xv 0 = _
          rw [(hval 0 (hends 0 (Or.inl rfl))).2]
          funext i
          simp only [edgePoint, s₀, u, Set.Icc.coe_zero, Pi.add_apply, Pi.single_apply]
          split_ifs <;> ring
      _ = g.classPoint (g.reverseClass C) s₀ := by rw [hrev]
      _ = Quot.mk g.Glued ⟨o₀.1.1, x 1⟩ := by
          refine (congrArg (fun y => Quot.mk g.Glued ⟨o₀.1.1, y⟩) (Subtype.ext ?_)).symm
          change xv 1 = _
          rw [(hval 1 (hends 1 (Or.inr rfl))).2]
          funext i
          simp only [edgePoint, s₀, u, Set.Icc.coe_one, Pi.add_apply,
            Pi.single_apply]
          split_ifs <;> ring
  have h01 : h 1 = -h 0 := by
    simp only [h, (hval 0 (hends 0 (Or.inl rfl))).1, (hval 1 (hends 1 (Or.inr rfl))).1]
    funext k
    rcases k with _ | k <;> simp [u]
    ring
  rcases isClopen_iff.1 hclopen with he | he
  · have e0 := (hpm 0).resolve_left fun e => (he ▸ e : (0 : unitInterval) ∈ (∅ : Set _)).elim
    have e1 := (hpm 1).resolve_left fun e => (he ▸ e : (1 : unitInterval) ∈ (∅ : Set _)).elim
    rw [hγ01, e1, h01, neg_neg] at e0
    exact hvne 0 (hzero _ e0.symm)
  · have e0 : dev (γ 0) = h 0 := (he ▸ mem_univ (0 : unitInterval) : (0 : unitInterval) ∈ _)
    have e1 : dev (γ 1) = h 1 := (he ▸ mem_univ (1 : unitInterval) : (1 : unitInterval) ∈ _)
    rw [hγ01, e1, h01] at e0
    exact hvne 0 (hzero _ e0)

/-- A gluing reverses no edge if the points of the glued space off the vertices have charts in
`ℝ³`. -/
theorem hasNoReversedEdge_of_forall_exists_chart
    (h : ∀ z : g.space, (∀ t a, z ≠ g.vertex t a) →
      ∃ Φ : OpenPartialHomeomorph g.space (EuclideanSpace ℝ (Fin 3)), z ∈ Φ.source) :
    g.HasNoReversedEdge := fun t i j hij hr => by
  obtain ⟨Φ, hΦ⟩ := h (g.classPoint (g.edgeClass ⟨(t, i, j), hij⟩)
    ⟨1 / 2, by norm_num, by norm_num⟩) fun t a he => by
      have h' := congrArg g.edgeAddresses he
      rw [edgeAddresses_classPoint] at h'
      obtain ⟨o, -, -, ho, hs⟩ := h'.subset (Or.inl rfl)
      have ha : (Pi.single a 1 : Fin 4 → ℝ) o.1.2.1 = 1 / 2 := hs
      rw [Pi.single_apply] at ha
      split_ifs at ha <;> norm_num at ha
  exact g.reverseClass_ne _ Φ hΦ (Subtype.ext hr.symm)

/-- A gluing of a closed 3-manifold reverses no edge. -/
theorem hasNoReversedEdge_of_isClosedManifold (hM : TopManifold.IsClosedManifold 3 g.space) :
    g.HasNoReversedEdge :=
  g.hasNoReversedEdge_of_forall_exists_chart fun z _ =>
    TopManifold.exists_upperHalfSpace_chart_iff.1 (hM.2.2.2 z)

end TetrahedralGluing
