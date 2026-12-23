/-
The turning of the lifts of the meridian of a regular tube.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveTransition
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCoverLemmas
import Canon.Lemmas.NormalSurfaces.SeifertClass.TurningPath
import Canon.Lemmas.Topology.PlanarLocalDegree
import Mathlib.Analysis.Convex.Contractible

/-!
# The turning of a lifted meridian

A regular tube of multiplicity one, untwisted along its fibres, lifts to the plane times the
circle as a family of circles over a disc, and this disc injects into the plane.  If the fibre
lifts with the positive direction of the circle and tube and cover are positive, the disc is
positive too: its rim turns once around the point over the core, and not around the other points
over the core.

## Main results

* `NormalSurfaces.SeifertClass.exists_meridian_lift`: the lifted meridian and its turnings.
-/

open Set Function Topology Filter Manifold3
open scoped Manifold unitInterval ComplexConjugate

noncomputable section

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M}

/-- The parameters of a tube untwisted along its fibres. -/
def straightPoint (V : S.FibredTube) (x : Metric.closedBall (0 : ℂ) 1 × ℝ) : M :=
  V.toFun (⟨((Circle.exp x.2 ^ V.p : Circle) : ℂ) * x.1.1, mem_closedBall_zero_iff.2 (by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 x.1.2)⟩, Circle.exp x.2)

/-- The untwisted parameters are continuous. -/
theorem continuous_straightPoint (V : S.FibredTube) : Continuous (straightPoint V) := by
  refine V.isClosedEmbedding.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _)
    (by fun_prop))
  exact (continuous_subtype_val.comp ((continuous_zpow (G := Circle) V.p).comp
    (Circle.exp.continuous.comp continuous_snd))).mul
    (continuous_subtype_val.comp continuous_fst)

/-- The untwisted parameters agree exactly for equal points of the disc and congruent angles. -/
theorem straightPoint_eq_iff (V : S.FibredTube) {x x' : Metric.closedBall (0 : ℂ) 1 × ℝ} :
    straightPoint V x = straightPoint V x' ↔
      x.1 = x'.1 ∧ Circle.exp x.2 = Circle.exp x'.2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (V.isClosedEmbedding.injective h)
    have h1' := congrArg Subtype.val h1
    simp only at h1' h2
    rw [h2] at h1'
    exact ⟨Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero _) h1'), h2⟩
  · simp only [straightPoint, h.1, h.2]

/-- On a tube of multiplicity one the fibres are the straight circles. -/
theorem fibres_straightPoint_iff (V : S.FibredTube) (hα : V.α = 1)
    {x x' : Metric.closedBall (0 : ℂ) 1 × ℝ} :
    S.fibres (straightPoint V x) (straightPoint V x') ↔ x.1 = x'.1 := by
  rw [straightPoint, straightPoint, V.rel_toFun_iff, hα]
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hθ
    have h1' := congrArg Subtype.val h1
    simp only [solidTorusAct_fst, solidTorusAct_snd, Nat.cast_one, zpow_one] at h1' h2
    rw [h2, mul_zpow, Circle.coe_mul, mul_assoc] at h1'
    exact (Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero _)
      (mul_left_cancel₀ (Circle.coe_ne_zero _) h1'))).symm
  · intro h
    refine ⟨Circle.exp x'.2 * (Circle.exp x.2)⁻¹, Prod.ext (Subtype.ext ?_) ?_⟩
    · simp only [solidTorusAct_fst, h]
      rw [← mul_assoc, ← Circle.coe_mul, ← mul_zpow, inv_mul_cancel_right]
    · simp [solidTorusAct_snd]

/-- The closed disc times the line is simply connected. -/
theorem simplyConnectedSpace_disc_line :
    SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1 × ℝ) := by
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  infer_instance

/-- A lift of the untwisted parameters with its angle along the circle. -/
structure IsStraightLift {G : Type*} [Group G] (P : FibreCover S G) (V : S.FibredTube)
    (L : Metric.closedBall (0 : ℂ) 1 × ℝ → ℂ × Circle)
    (l : Metric.closedBall (0 : ℂ) 1 × ℝ → ℝ) : Prop where
  continuous : Continuous L
  proj_eq : ∀ x, P.proj (L x) = straightPoint V x
  fst_eq : ∀ z s, (L (z, s)).1 = (L (z, 0)).1
  continuous_angle : Continuous l
  exp_angle : ∀ x, Circle.exp (l x) = (L x).2
  period : ∀ z s, l (z, s + 2 * Real.pi) = l (z, s) + 2 * Real.pi

variable {G : Type*} [Group G] {P : FibreCover S G} {V : S.FibredTube}

/-- A connected family of points over one fibre keeps its coordinate in the plane. -/
theorem FibreCover.fst_eq_of_fibres [Countable G] (P : FibreCover S G) {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℂ × Circle} (hf : Continuous f)
    (h : ∀ x x', S.fibres (P.proj (f x)) (P.proj (f x'))) (x x' : X) : (f x).1 = (f x').1 := by
  have hsub : range (fun u => (f u).1) ⊆ range fun q : G => P.planeMap q (f x').1 := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨q, hq⟩ := (P.fibres_iff (f x') (f u)).1 (h x' u)
    exact ⟨q, (P.fst_deck q _).symm.trans hq⟩
  exact ((countable_range _).mono hsub).isTotallyDisconnected _ Subset.rfl
    (isPreconnected_range hf.fst) (mem_range_self x) (mem_range_self x')

/-- The disc coordinates have straight circles over them. -/
theorem exists_isStraightLift [Countable G] (hα : V.α = 1) {t₀ : ℂ × Circle}
    (ht₀ : P.proj t₀ = V.boundaryPoint (1, 1)) {Γ : I → ℂ × Circle} {γ : I → ℝ}
    (hΓ : Continuous Γ) (hΓ₀ : Γ 0 = t₀) (hΓ₁ : Γ 1 = t₀)
    (hΓp : ∀ t : I, P.proj (Γ t) = V.boundaryPoint
      (Circle.exp (2 * Real.pi * (t : ℝ)) ^ V.p, Circle.exp (2 * Real.pi * (t : ℝ))))
    (hγ : Continuous γ) (hγe : ∀ t, Circle.exp (γ t) = (Γ t).2)
    (hturn : γ 1 = γ 0 + 2 * Real.pi) :
    ∃ L l, IsStraightLift P V L l ∧ L (⟨1, by simp⟩, 0) = t₀ := by
  let := P.action
  have := simplyConnectedSpace_disc_line
  have : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1 × ℝ) :=
    @Prod.locallyPathConnectedSpace _ _ _ _
      (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace inferInstance
  set one : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩ with hone
  have hcov := P.isQuotientCoveringMap.isCoveringMap
  have hst : ∀ s, straightPoint V (one, s) =
      V.boundaryPoint (Circle.exp s ^ V.p, Circle.exp s) := fun s => by
    simp [straightPoint, SeifertFibration.FibredTube.boundaryPoint, one]
  obtain ⟨L, hL0, hL⟩ := (hcov.existsUnique_continuousMap_lifts
    ⟨straightPoint V, continuous_straightPoint V⟩ (one, 0) t₀ (by
      rw [ht₀, ContinuousMap.coe_mk, hst, Circle.exp_zero, one_zpow])).exists
  have hp : ∀ x, P.proj (L x) = straightPoint V x := congrFun hL
  have hΓL : Γ = fun t : I => L (one, 2 * Real.pi * (t : ℝ)) :=
    hcov.eq_of_comp_eq hΓ (by fun_prop) (funext fun t => by
      simp only [comp_apply, hΓp, hp, hst]) 0 (by simp [hΓ₀, hL0])
  have hper : (fun x : Metric.closedBall (0 : ℂ) 1 × ℝ => L (x.1, x.2 + 2 * Real.pi)) = L :=
    hcov.eq_of_comp_eq (by fun_prop) L.continuous (funext fun x => by
      simp only [comp_apply, hp, straightPoint, Circle.exp_add, Circle.exp_two_pi, mul_one])
      (one, 0) (by
        have h1 := congrFun hΓL 1
        simp only [Set.Icc.coe_one, mul_one, hΓ₁] at h1
        simp only [zero_add, ← h1, hL0])
  have hfst : ∀ z s, (L (z, s)).1 = (L (z, 0)).1 := fun z s =>
    P.fst_eq_of_fibres (f := fun u => L (z, u)) (by fun_prop)
      (fun u u' => by rw [hp, hp]; exact (fibres_straightPoint_iff V hα).2 rfl) s 0
  obtain ⟨l, hl0, hl⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x => (L x).2, continuous_snd.comp L.continuous⟩ (one, 0) (γ 0) (by
      show Circle.exp (γ 0) = (L (one, 0)).2
      rw [hL0, hγe, hΓ₀])).exists
  have hle : ∀ x, Circle.exp (l x) = (L x).2 := congrFun hl
  have hγl : γ = fun t : I => l (one, 2 * Real.pi * (t : ℝ)) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq hγ (by fun_prop) (funext fun t => by
      simp only [comp_apply, hγe, hle, hΓL]) 0 (by simp [hl0])
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
    (F := fun x : Metric.closedBall (0 : ℂ) 1 × ℝ => l (x.1, x.2 + 2 * Real.pi)) (G := l)
    (by fun_prop) l.continuous fun x => by
      rw [hle, hle]
      exact congrArg Prod.snd (congrFun hper x)
  have hm1 : (m : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
    have h1 := congrFun hγl 1
    have h2 := hm (one, 0)
    simp only [Set.Icc.coe_one, mul_one, zero_add] at h1 h2
    rw [hl0, ← h1, hturn] at h2
    linarith
  exact ⟨L, l, ⟨L.continuous, hp, hfst, l.continuous, hle,
    fun z s => by rw [hm (z, s), hm1]⟩, hL0⟩

namespace IsStraightLift

variable {L : Metric.closedBall (0 : ℂ) 1 × ℝ → ℂ × Circle}
  {l : Metric.closedBall (0 : ℂ) 1 × ℝ → ℝ}

/-- Integer periods of the angle. -/
theorem period_int (h : IsStraightLift P V L l) (z : Metric.closedBall (0 : ℂ) 1) (s : ℝ)
    (k : ℤ) : l (z, s + k * (2 * Real.pi)) = l (z, s) + k * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_one_mul, ← add_assoc, h.period, ih, add_assoc]
  | pred n ih =>
    have := h.period z (s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    push_cast at this ih ⊢
    rw [show s + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = s + -(n : ℝ) * (2 * Real.pi) by
      ring, ih] at this
    linarith

/-- The angle increases along each fibre. -/
theorem strictMono (h : IsStraightLift P V L l) (z : Metric.closedBall (0 : ℂ) 1) :
    StrictMono fun s => l (z, s) := by
  have hc : Continuous fun s => l (z, s) :=
    h.continuous_angle.comp (continuous_const.prodMk continuous_id)
  have hi : Injective fun s => l (z, s) := fun s s' hs => by
    have hL : L (z, s) = L (z, s') := Prod.ext ((h.fst_eq z s).trans (h.fst_eq z s').symm)
      (by rw [← h.exp_angle, ← h.exp_angle, show l (z, s) = l (z, s') from hs])
    obtain ⟨-, he⟩ := (straightPoint_eq_iff V).1 ((h.proj_eq _).symm.trans
      ((congrArg P.proj hL).trans (h.proj_eq _)))
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    have h1 : l (z, s) = l (z, s') + k * (2 * Real.pi) := by
      rw [show s = s' + k * (2 * Real.pi) from hk, h.period_int]
    have hk0 : (k : ℝ) * (2 * Real.pi) = 0 := by
      linarith [show l (z, s) = l (z, s') from hs]
    linarith [show s = s' + k * (2 * Real.pi) from hk]
  refine (hc.strictMono_of_inj hi).resolve_right fun ha => ?_
  have h1 := ha Real.two_pi_pos
  have h2 := h.period z 0
  rw [zero_add] at h2
  simp only [h2] at h1
  linarith [Real.two_pi_pos]

/-- A translate of a point of the disc lies over the disc only as itself, and then the
translation is trivial. -/
theorem planeMap_eq (h : IsStraightLift P V L l) (hα : V.α = 1) {q : G}
    {z z' : Metric.closedBall (0 : ℂ) 1}
    (he : P.planeMap q (L (z, 0)).1 = (L (z', 0)).1) : q = 1 ∧ z = z' := by
  let := P.action
  have hz : z = z' := by
    have := (P.fibres_iff (L (z, 0)) (L (z', 0))).2 ⟨q, (P.fst_deck q _).trans he⟩
    rwa [h.proj_eq, h.proj_eq, fibres_straightPoint_iff V hα] at this
  subst hz
  have hc : Continuous fun s => l (z, s) :=
    h.continuous_angle.comp (continuous_const.prodMk continuous_id)
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (P.deck q (L (z, 0))).2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, l (z, 0) ≤ θ + k * (2 * Real.pi) ∧
      θ + k * (2 * Real.pi) ≤ l (z, 2 * Real.pi) := by
    refine ⟨⌈(l (z, 0) - θ) / (2 * Real.pi)⌉, ?_⟩
    have h0 := h.period z 0
    rw [zero_add] at h0
    have hc1 := Int.le_ceil ((l (z, 0) - θ) / (2 * Real.pi))
    have hc2 := Int.ceil_lt_add_one ((l (z, 0) - θ) / (2 * Real.pi))
    rw [div_le_iff₀ Real.two_pi_pos] at hc1
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ Real.two_pi_pos] at hc2
    constructor <;> linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc Real.two_pi_pos.le hc.continuousOn hk
  have heq : P.deck q (L (z, 0)) = L (z, s) := Prod.ext
    (((P.fst_deck q _).trans he).trans (h.fst_eq z s).symm) (by
      rw [← h.exp_angle, show l (z, s) = θ + k * (2 * Real.pi) from hs, Circle.exp_add,
        Circle.exp_int_mul_two_pi, mul_one, hθ])
  obtain ⟨-, he0⟩ := (straightPoint_eq_iff V).1 ((h.proj_eq (z, 0)).symm.trans
    ((P.proj_deck q _).symm.trans ((congrArg P.proj heq).trans (h.proj_eq _))))
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 he0.symm
  have hLs : L (z, s) = L (z, 0) := Prod.ext (h.fst_eq z s) (by
    rw [← h.exp_angle, ← h.exp_angle, show s = 0 + j * (2 * Real.pi) from hj, h.period_int,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one])
  have := P.isQuotientCoveringMap.isCancelSMul
  exact ⟨IsCancelSMul.eq_one_of_smul (heq.trans hLs), rfl⟩

/-- The disc injects into the plane. -/
theorem fst_injective (h : IsStraightLift P V L l) (hα : V.α = 1) :
    Injective fun z => (L (z, 0)).1 := fun z z' he => by
  refine (h.planeMap_eq hα (q := 1) ?_).2
  rw [← P.fst_deck, P.deck_one]
  exact he

/-- The circle over the centre of the disc lies over the core. -/
theorem proj_mem_core (h : IsStraightLift P V L l) (w : Circle) :
    P.proj ((L (⟨0, by simp⟩, 0)).1, w) ∈ V.core := by
  let := P.action
  rw [V.core_eq_fibre_centre]
  have hc : V.centre = straightPoint V (⟨0, by simp⟩, 0) := by
    simp [straightPoint, SeifertFibration.FibredTube.centre]
  show S.fibres V.centre _
  rw [hc, ← h.proj_eq]
  exact (P.fibres_iff _ _).2 ⟨1, (congrArg Prod.fst (one_smul G _) : _)⟩

end IsStraightLift

/-- The retraction of the plane onto the closed disc along radii. -/
def toDisc (z : ℂ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨((max 1 ‖z‖)⁻¹ : ℝ) * z, mem_closedBall_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _)⟩

/-- The retraction is continuous. -/
theorem continuous_toDisc : Continuous toDisc := by
  refine Continuous.subtype_mk ((Complex.continuous_ofReal.comp ?_).mul continuous_id) _
  exact (continuous_const.max continuous_norm).inv₀ fun z => by positivity

/-- The retraction fixes the disc. -/
theorem toDisc_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    toDisc z = ⟨z, mem_closedBall_zero_iff.2 hz⟩ := by
  refine Subtype.ext ?_
  simp [toDisc, max_eq_left hz]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}
  {L : Metric.closedBall (0 : ℂ) 1 × ℝ → ℂ × Circle}
  {l : Metric.closedBall (0 : ℂ) 1 × ℝ → ℝ}

/-- Untwisting keeps a tube positive. -/
theorem isPositiveAt_straight (hV : V.IsPositive o) :
    IsPositiveAt o (fun a : ℂ × Circle => V.toFun (⟨((a.2 ^ V.p : Circle) : ℂ) * (toDisc a.1).1,
      mem_closedBall_zero_iff.2 (by
        rw [norm_mul, Circle.norm_coe, one_mul]
        exact mem_closedBall_zero_iff.1 (toDisc a.1).2)⟩, a.2)) (0, 1) := by
  set ψ : ℂ × Circle → M := fun a => V.toFun (toDisc a.1, a.2)
  have h := (V.isPositive_iff_isPositiveAt (ψ := ψ) fun x hx => by
    simp only [ψ, toDisc_of_norm_le hx.le]).1 hV
  let Z : ℂ × Circle → ℂ × Circle := fun a => (((a.2 ^ V.p : Circle) : ℂ) * a.1, a.2)
  let f : ℂ × ℝ → ℂ × ℝ := fun v => (((Circle.exp v.2 ^ V.p : Circle) : ℂ) * v.1, v.2)
  have hfc : Continuous f := by
    refine Continuous.prodMk ?_ continuous_snd
    exact (continuous_subtype_val.comp ((continuous_zpow (G := Circle) V.p).comp
      (Circle.exp.continuous.comp continuous_snd))).mul continuous_fst
  have hf : IsOrientationPreservingAt f 0 := by
    refine isOrientationPreservingAt_of_fibred (Eventually.of_forall fun v => hfc.continuousAt)
      (Eventually.of_forall fun v hv => ?_) ?_ ?_
    · exact (mul_eq_zero.1 (hv.trans (by simp [f]))).resolve_left (Circle.coe_ne_zero _)
    · exact (isOrientationPreservingAt_id _).congr (Eventually.of_forall fun z => by simp [f])
    · exact isOrientationPreservingAt_id _
  have h' : IsPositiveAt o (ψ ∘ Z) (0, 1) := by
    refine IsPositiveAt.comp_cover (f := f) ?_ (by simp [f])
      (Eventually.of_forall fun v => by simp [Z, f, coverMap]) hf
    simpa [Z] using h
  refine h'.congr (Eventually.of_forall fun a => congrArg V.toFun ?_)
  refine Prod.ext (Subtype.ext ?_) rfl
  simp only [Z, toDisc, norm_mul, Circle.norm_coe, one_mul]
  ring

/-- **The disc is positive.**  Where tube and cover are positive the disc of a straight lift has
local degree one at its centre. -/
theorem IsStraightLift.isOrientationPreservingAt (h : IsStraightLift P V L l) (hα : V.α = 1)
    (hV : V.IsPositive o) (hP : ∀ a, IsPositiveAt o P.proj a) :
    IsOrientationPreservingAt (fun z => (L (toDisc z, 0)).1 - (L (toDisc 0, 0)).1) 0 := by
  let := P.action
  set ψ : ℂ × Circle → M := fun a => V.toFun (⟨((a.2 ^ V.p : Circle) : ℂ) * (toDisc a.1).1,
      mem_closedBall_zero_iff.2 (by
        rw [norm_mul, Circle.norm_coe, one_mul]
        exact mem_closedBall_zero_iff.1 (toDisc a.1).2)⟩, a.2) with hψdef
  have hψ : IsPositiveAt o ψ (0, 1) := isPositiveAt_straight hV
  have hψe : ∀ v, ψ (coverMap (0, 1) v) = P.proj (L (toDisc v.1, v.2)) := fun v => by
    rw [h.proj_eq]
    simp [ψ, straightPoint, coverMap]
  have hψc : Continuous ψ := by
    refine V.isClosedEmbedding.continuous.comp
      (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd)
    exact (continuous_subtype_val.comp ((continuous_zpow (G := Circle) V.p).comp
      continuous_snd)).mul (continuous_subtype_val.comp (continuous_toDisc.comp continuous_fst))
  have hcL : Continuous fun v : ℂ × ℝ => L (toDisc v.1, v.2) :=
    h.continuous.comp ((continuous_toDisc.comp continuous_fst).prodMk continuous_snd)
  have hcl : Continuous fun v : ℂ × ℝ => l (toDisc v.1, v.2) :=
    h.continuous_angle.comp ((continuous_toDisc.comp continuous_fst).prodMk continuous_snd)
  set b := L (toDisc 0, 0) with hb
  set f : ℂ × ℝ → ℂ × ℝ :=
    fun v => ((L (toDisc v.1, 0)).1 - b.1, l (toDisc v.1, v.2) - l (toDisc 0, 0)) with hfdef
  have hfc : Continuous f :=
    ((continuous_fst.comp (hcL.comp (continuous_fst.prodMk continuous_const))).sub
      continuous_const).prodMk (hcl.sub continuous_const)
  have hf0 : f 0 = 0 := by simp [f, b]
  obtain ⟨e, hbe, he⟩ := P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph b
  have hψ0 : ψ (0, 1) = P.proj b := by
    simpa [coverMap_zero] using hψe 0
  let Z : ℂ × Circle → ℂ × Circle := fun a => e.symm (ψ a)
  have hZ : Z (0, 1) = b := by
    show e.symm (ψ (0, 1)) = b
    rw [hψ0, he, e.left_inv hbe]
  have hev : ψ =ᶠ[𝓝 (0, 1)] P.proj ∘ Z := by
    filter_upwards [hψc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (by
      rw [hψ0, he]; exact e.map_source hbe))] with a ha
    simp only [comp_apply, Z, he, e.right_inv ha]
  have hdeg : IsOrientationPreservingAt f 0 := by
    refine IsPositiveAt.of_comp_cover (Z := Z) (a := (0, 1)) (hZ.symm ▸ hP b) (hψ.congr hev)
      e.open_source (he ▸ P.isQuotientCoveringMap.isCoveringMap.continuous.continuousOn)
      (he ▸ e.injOn) (hZ.symm ▸ hbe) hf0 hfc.continuousAt ?_
    filter_upwards [hcL.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (show L (toDisc (0 : ℂ × ℝ).1, (0 : ℂ × ℝ).2) ∈ e.source from hbe))]
      with v hv
    rw [hZ]
    show e.symm (ψ (coverMap (0, 1) v)) = _
    rw [hψe, he, e.left_inv hv]
    refine Prod.ext ?_ ?_
    · simp [coverMap, f, h.fst_eq _ v.2]
    · simp only [coverMap, f, hb, ← h.exp_angle, ← Circle.exp_add, add_sub_cancel]
  have hi : InjOn (fun z => (f (z, 0)).1) (Metric.ball 0 1) := fun z hz z' hz' he' => by
    have := h.fst_injective hα (sub_left_inj.1 he')
    rw [toDisc_of_norm_le (mem_ball_zero_iff.1 hz).le,
      toDisc_of_norm_le (mem_ball_zero_iff.1 hz').le] at this
    exact congrArg Subtype.val this
  have hfib : ∀ᶠ q in 𝓝 (0 : ℂ × ℝ), (f q).1 = (f 0).1 → q.1 = (0 : ℂ × ℝ).1 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hq'
    exact hi hq (Metric.mem_ball_self one_pos) hq'
  rcases hdeg.signs_of_fibred (d := 1) hfib (Or.inl rfl) Metric.isOpen_ball
    (Metric.mem_ball_self one_pos)
    ((continuous_fst.comp hfc).comp (continuous_id.prodMk continuous_const)).continuousOn hi
    (s := univ) univ_mem ((continuous_snd.comp hfc).comp
      (continuous_const.prodMk continuous_id)).continuousOn (fun t _ t' _ htt => by
      simp only [Int.cast_one, one_mul, f]
      exact sub_lt_sub_right (h.strictMono _ htt) _) with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1
  · norm_num at h1

/-- **The turnings of the lifted meridian.**  A positive regular tube and a positive cover with
the fibre lifting in the positive direction: the lifted meridian is closed and turns once about a
point over the core, and its other translates do not turn about it. -/
theorem exists_meridian_lift [Countable G] (hα : V.α = 1) (hV : V.IsPositive o)
    (hP : ∀ a, IsPositiveAt o P.proj a) {t₀ : ℂ × Circle}
    (ht₀ : P.proj t₀ = V.boundaryPoint (1, 1)) {Γ : I → ℂ × Circle} {γ : I → ℝ}
    (hΓ : Continuous Γ) (hΓ₀ : Γ 0 = t₀) (hΓ₁ : Γ 1 = t₀)
    (hΓp : ∀ t : I, P.proj (Γ t) = V.boundaryPoint
      (Circle.exp (2 * Real.pi * (t : ℝ)) ^ V.p, Circle.exp (2 * Real.pi * (t : ℝ))))
    (hγ : Continuous γ) (hγe : ∀ t, Circle.exp (γ t) = (Γ t).2)
    (hturn : γ 1 = γ 0 + 2 * Real.pi) :
    ∃ (y : ℂ) (m : I → ℂ × Circle), Continuous m ∧ m 0 = t₀ ∧ m 1 = t₀ ∧
      (∀ t : I, P.proj (m t) = V.boundaryPoint (Circle.exp (2 * Real.pi * (t : ℝ)), 1)) ∧
      (∀ w, P.proj (y, w) ∈ V.core) ∧
      turning y (fun t => P.planeMap 1 (m t).1) = 1 ∧
      ∀ q ≠ 1, turning y (fun t => P.planeMap q (m t).1) = 0 := by
  obtain ⟨L, l, h, hL⟩ := exists_isStraightLift hα ht₀ hΓ hΓ₀ hΓ₁ hΓp hγ hγe hturn
  set D : ℂ → ℂ := fun z => (L (toDisc z, 0)).1 with hD
  have hDc : Continuous D := continuous_fst.comp
    (h.continuous.comp (continuous_toDisc.prodMk continuous_const))
  have htd : ∀ u : Circle,
      toDisc u = ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ := fun u =>
    toDisc_of_norm_le (Circle.norm_coe u).le
  have h0 : toDisc 0 = ⟨0, by simp⟩ := toDisc_of_norm_le (by simp)
  set e : I → ℂ := fun t => (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
  have hec : Continuous e := by fun_prop
  refine ⟨D 0, fun t => L (toDisc (e t), 0),
    h.continuous.comp ((continuous_toDisc.comp hec).prodMk continuous_const),
    ?_, ?_, fun t => ?_, ?_, ?_, fun q hq => ?_⟩
  · simp [e, toDisc_of_norm_le, hL]
  · simp [e, toDisc_of_norm_le, hL]
  · simp only [h.proj_eq, e, htd]
    simp [straightPoint, SeifertFibration.FibredTube.boundaryPoint]
  · intro w
    show P.proj ((L (toDisc 0, 0)).1, w) ∈ _
    rw [h0]
    exact h.proj_mem_core w
  · -- once around the centre
    have hone : ∀ z, P.planeMap 1 z = z := fun z => congrArg Prod.fst (P.deck_one (z, 1))
    simp only [hone]
    obtain ⟨ε, hε, hr⟩ := (h.isOrientationPreservingAt hα hV hP).exists_homotopic_id_circle
    set r := min (ε / 2) (1 / 2)
    have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
    obtain ⟨-, g, hg, hgid⟩ := hr r hr0 ((min_le_left _ _).trans_lt (half_lt_self hε))
    have hne : ∀ (ρ : ℝ) (u : Circle), 0 < ρ → ρ ≤ 1 → D (ρ * u) - D 0 ≠ 0 := by
      intro ρ u hρ hρ1 he
      have hn : ‖(ρ : ℂ) * u‖ ≤ 1 := by
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Circle.norm_coe, mul_one]
      have := h.fst_injective hα (sub_eq_zero.1 he)
      rw [toDisc_of_norm_le hn, h0] at this
      have h1 := congrArg Subtype.val this
      simp [hρ.ne', Circle.coe_ne_zero] at h1
    let F : I × Circle → ℂ := fun x => D (((r + x.1 * (1 - r) : ℝ) : ℂ) * x.2) - D 0
    have hF : ∀ x, F x ≠ 0 := fun x => hne _ _
      (by nlinarith [x.1.2.1, x.1.2.2, min_le_right (ε / 2) (1 / 2 : ℝ)])
      (by nlinarith [x.1.2.1, x.1.2.2, min_le_right (ε / 2) (1 / 2 : ℝ)])
    have hFc : Continuous F := (hDc.comp (by fun_prop)).sub continuous_const
    let H : C(I × Circle, Circle) := ⟨fun x => Jordan.dir (F x),
      Jordan.continuousOn_dir.comp_continuous hFc hF⟩
    let g₁ : C(Circle, Circle) := H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
    have hdir : ∀ z : ℂ, z ≠ 0 → z = ‖z‖ * (Jordan.dir z : ℂ) := fun z hz => by
      rw [Jordan.coe_dir hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]
    have hhom : g.Homotopic g₁ := ⟨⟨H, fun u => Circle.ext (mul_left_cancel₀
      (a := (‖F (0, u)‖ : ℂ)) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hF _))) (by
        show (‖F (0, u)‖ : ℂ) * (Jordan.dir (F (0, u)) : ℂ) = _
        rw [← hdir _ (hF _)]
        simpa [F, D] using hg u)), fun u => rfl⟩⟩
    have hu : ∀ u : Circle, D u - D 0 = F (1, u) := fun u => by simp [F]
    rw [show (fun t => (L (toDisc (e t), 0)).1) = fun t => D (e t) from rfl,
      turning_eq_degree (γ := fun t => D (e t)) (f := g₁) (hDc.comp hec)
      (fun t => sub_ne_zero.1 (hu (Circle.exp (2 * Real.pi * (t : ℝ))) ▸ hF _)) fun t => ?_,
      ← Circle.degree_eq_of_homotopic hhom, Circle.degree_eq_of_homotopic hgid, Circle.degree_id]
    · simp
    · rw [show D (e t) - D 0 = F (1, Circle.exp (2 * Real.pi * (t : ℝ))) from hu _]
      exact hdir _ (hF _)
  · -- the other translates
    have hqn : ∀ z, P.planeMap q (D z) ≠ D 0 := fun z hz => hq (h.planeMap_eq hα hz).1
    let H : C(I × I, ℂ) := ⟨fun x => P.planeMap q (D ((1 - x.1 : ℝ) * e x.2 + (x.1 : ℝ))),
      (P.continuous_planeMap q).comp (hDc.comp (by fun_prop))⟩
    have he0 : e 0 = 1 := by simp [e]
    have he1 : e 1 = 1 := by simp [e]
    have := turning_eq_of_homotopy H (fun x => hqn _) (fun s => by simp [H, he0])
      fun s => by simp [H, he1]
    simp only [H, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, zero_add] at this
    exact this.trans (turning_const _)

end NormalSurfaces.SeifertClass
