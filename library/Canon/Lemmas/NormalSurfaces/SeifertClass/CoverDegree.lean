/-
The winding at infinity and the fibre exponent of a lift of a homeomorphism.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap
import Canon.Lemmas.NormalSurfaces.SeifertClass.AxialDegree
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCoverLemmas
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The degree of a lifted homeomorphism

A lift `H` to covers by the plane times the circle of a homeomorphism is read on `ℂ × ℝ` as a
periodic homeomorphism.  The circles far out go to translates of a bounded set, so far out the
plane part has a winding `d` and none along the circles, and when both covers and the
homeomorphism are positive `d` times the exponent `s` of the circle is one.

## Main results

* `NormalSurfaces.SeifertClass.exists_periodic_lift`: a homeomorphism of the solid torus read on
  `ℂ × ℝ`.
* `NormalSurfaces.SeifertClass.FibreCover.exists_degree`: the winding, the exponent and `d s = 1`.
-/

open Manifold3 Filter Topology Metric
open scoped Manifold unitInterval

universe u v

noncomputable section

namespace NormalSurfaces.SeifertClass

/-- The coordinates on `ℂ × ℝ` of the solid torus around the centre `c`, in turns. -/
def planeLine (c : ℂ) (x : ℂ × ℝ) : ℂ × Circle := (c + x.1, Circle.exp (2 * Real.pi * x.2))

/-- The coordinates are continuous. -/
@[fun_prop] theorem continuous_planeLine (c : ℂ) : Continuous (planeLine c) := by
  unfold planeLine
  fun_prop

/-- The coordinates are periodic. -/
theorem planeLine_add_intCast (c z : ℂ) (t : ℝ) (n : ℤ) :
    planeLine c (z, t + n) = planeLine c (z, t) := by
  simp only [planeLine, Prod.mk.injEq, true_and]
  rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (n : ℝ), Circle.exp_int_mul_two_pi, mul_one]

/-- Points with one image differ by a period. -/
theorem eq_or_add_of_planeLine_eq {c : ℂ} {x y : ℂ × ℝ} (h : planeLine c x = planeLine c y) :
    ∃ n : ℤ, x = (y.1, y.2 + n) := by
  simp only [planeLine, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h.2
  refine ⟨n, Prod.ext h.1 (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)⟩
  linear_combination hn

/-- The coordinates are an open quotient map. -/
theorem isOpenQuotientMap_planeLine (c : ℂ) : IsOpenQuotientMap (planeLine c) :=
  ⟨fun y => ⟨(y.1 - c, (y.2 : ℂ).arg / (2 * Real.pi)), by
      simp [planeLine, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩,
    continuous_planeLine c,
    (Homeomorph.addLeft c).isOpenMap.prodMap (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
      |>.comp (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isOpenMap)⟩

/-- A continuous map into the solid torus lifts to `ℂ × ℝ`. -/
theorem exists_lift_planeLine {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (c : ℂ) {f : A → ℂ × Circle} (hf : Continuous f) (a₀ : A)
    (x₀ : ℂ × ℝ) (h₀ : planeLine c x₀ = f a₀) :
    ∃ F : A → ℂ × ℝ, Continuous F ∧ F a₀ = x₀ ∧ ∀ a, planeLine c (F a) = f a := by
  obtain ⟨L, hL₀, hL⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => (f a).2, continuous_snd.comp hf⟩ : C(A, Circle)) a₀ (2 * Real.pi * x₀.2)
    (congrArg Prod.snd h₀)).exists
  refine ⟨fun a => ((f a).1 - c, L a / (2 * Real.pi)), by fun_prop, ?_, fun a => ?_⟩
  · refine Prod.ext ?_ ?_
    · show (f a₀).1 - c = x₀.1
      rw [← h₀]
      simp [planeLine]
    · simp [hL₀, Real.pi_ne_zero]
  · simp only [planeLine, add_sub_cancel, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact Prod.ext rfl (congrFun hL a)

/-- Lifts that agree at one point agree. -/
theorem lift_planeLine_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {c : ℂ}
    {F F' : A → ℂ × ℝ} (hF : Continuous F) (hF' : Continuous F') {a₀ : A} (h₀ : F a₀ = F' a₀)
    (h : ∀ a, planeLine c (F a) = planeLine c (F' a)) (a : A) : F a = F' a := by
  refine Prod.ext (by simpa [planeLine] using congrArg Prod.fst (h a))
    (mul_left_cancel₀ Real.two_pi_pos.ne' (congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun a => 2 * Real.pi * (F a).2) (g₂ := fun a => 2 * Real.pi * (F' a).2) (by fun_prop)
      (by fun_prop) (funext fun b => congrArg Prod.snd (h b)) a₀ (by rw [h₀])) a))

/-- **A homeomorphism of the solid torus read on `ℂ × ℝ`.** -/
theorem exists_periodic_lift (H : ℂ × Circle ≃ₜ ℂ × Circle) (c c' : ℂ) :
    ∃ (F : ℂ × ℝ ≃ₜ ℂ × ℝ) (s : ℤ), (s = 1 ∨ s = -1) ∧
      (∀ z t, F (z, t + 1) = F (z, t) + (0, (s : ℝ))) ∧
      ∀ x, H (planeLine c x) = planeLine c' (F x) := by
  obtain ⟨x₀, hx₀⟩ := (isOpenQuotientMap_planeLine c').surjective (H (planeLine c 0))
  obtain ⟨F, hFc, hF₀, hF⟩ := exists_lift_planeLine c' (f := fun x => H (planeLine c x))
    (by fun_prop) (0 : ℂ × ℝ) x₀ hx₀
  obtain ⟨G, hGc, hG₀, hG⟩ := exists_lift_planeLine c (f := fun x => H.symm (planeLine c' x))
    (by fun_prop) x₀ 0 (by rw [hx₀, H.symm_apply_apply])
  have hGF : ∀ x, G (F x) = x := lift_planeLine_unique (c := c) (hGc.comp hFc) continuous_id
    (a₀ := 0) (by simp [hF₀, hG₀]) fun x => by simp [hG, hF]
  have hFG : ∀ x, F (G x) = x := lift_planeLine_unique (c := c') (hFc.comp hGc) continuous_id
    (a₀ := x₀) (by simp [hF₀, hG₀]) fun x => by simp [hG, hF]
  -- both lifts commute with the periods up to a whole number
  have hper : ∀ (K : ℂ × ℝ → ℂ × ℝ) (f : ℂ × Circle → ℂ × Circle) (e e' : ℂ),
      Continuous K → (∀ x, planeLine e' (K x) = f (planeLine e x)) →
      ∃ m : ℤ, ∀ x : ℂ × ℝ, K (x.1, x.2 + 1) = K x + (0, (m : ℝ)) := by
    intro K f e e' hK hKf
    have h1 : ∀ x : ℂ × ℝ, planeLine e' (K (x.1, x.2 + 1)) = planeLine e' (K x) := fun x => by
      rw [hKf, hKf, show x.2 + 1 = x.2 + ((1 : ℤ) : ℝ) by simp, planeLine_add_intCast]
    obtain ⟨m, hm⟩ := eq_or_add_of_planeLine_eq (h1 0)
    refine ⟨m, lift_planeLine_unique (c := e') (hK.comp (by fun_prop)) (by fun_prop) (a₀ := 0)
      (by rw [hm]; simp [Prod.ext_iff]) fun x => (h1 x).trans ?_⟩
    simp [← planeLine_add_intCast e' (K x).1 (K x).2 m, Prod.add_def]
  obtain ⟨s, hs⟩ := hper F H c c' hFc hF
  obtain ⟨s', hs'⟩ := hper G H.symm c' c hGc hG
  let Fh : ℂ × ℝ ≃ₜ ℂ × ℝ := ⟨⟨F, G, hGF, hFG⟩, hFc, hGc⟩
  have hsn : ∀ (n : ℤ) (z : ℂ) (t : ℝ), G (z, t + n) = G (z, t) + (0, ((n * s' : ℤ) : ℝ)) :=
    fun n z t => apply_add_intCast (F := Fh.symm) (fun z t => hs' (z, t)) z t n
  have h1 : s * s' = 1 := by
    have h : G (F ((0 : ℂ), (0 : ℝ) + 1)) = G (F 0) + (0, ((s * s' : ℤ) : ℝ)) := by
      rw [hs (0, 0), show (((0 : ℂ), (0 : ℝ)) : ℂ × ℝ) = 0 from rfl,
        show F 0 + (0, (s : ℝ)) = ((F 0).1, (F 0).2 + (s : ℝ)) by simp [Prod.ext_iff], hsn]
    rw [hGF, hGF] at h
    have h2 := congrArg Prod.snd h
    simp only [zero_add] at h2
    exact_mod_cast h2.symm
  exact ⟨Fh, s, Int.eq_one_or_neg_one_of_mul_eq_one h1, fun z t => hs (z, t),
    fun x => (hF x).symm⟩

/-- The periods are read off on the circle. -/
theorem exists_angle_of_periodic {F : ℂ × ℝ ≃ₜ ℂ × ℝ} {s : ℤ}
    (hF : ∀ z t, F (z, t + 1) = F (z, t) + (0, (s : ℝ))) {H : ℂ × Circle → ℂ × Circle} {c c' : ℂ}
    (hH : ∀ x, H (planeLine c x) = planeLine c' (F x)) :
    ∃ l : ℂ × Circle → ℝ, Continuous l ∧ ∀ y, (H y).2 = y.2 ^ s * Circle.exp (l y) := by
  have hq := isOpenQuotientMap_planeLine c
  let k : ℂ × ℝ → ℝ := fun x => 2 * Real.pi * ((F x).2 - s * x.2)
  have hk : ∀ x y, planeLine c x = planeLine c y → k x = k y := fun x y h => by
    obtain ⟨n, rfl⟩ := eq_or_add_of_planeLine_eq h
    simp only [k, apply_add_intCast hF, Prod.snd_add, Prod.mk.eta]
    push_cast
    ring
  refine ⟨fun y => k (hq.surjective y).choose, ?_, fun y => ?_⟩
  · refine hq.continuous_comp_iff.1 ?_
    have : (fun y => k (hq.surjective y).choose) ∘ planeLine c = k :=
      funext fun x => hk _ _ (hq.surjective (planeLine c x)).choose_spec
    rw [this]
    exact by fun_prop
  · obtain ⟨x, rfl⟩ := hq.surjective y
    simp only [hk _ x (hq.surjective (planeLine c x)).choose_spec, hH]
    simp only [planeLine, k, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 1
    ring

/-- The logarithmic coordinates on the solid torus without the axis. -/
def logLine (c : ℂ) (x : ℂ × ℝ) : {y : ℂ × Circle // y.1 ≠ c} :=
  ⟨planeLine c (Complex.exp x.1, x.2), by simp [planeLine]⟩

/-- The logarithmic coordinates are an open quotient map. -/
theorem isOpenQuotientMap_logLine (c : ℂ) : IsOpenQuotientMap (logLine c) := by
  refine ⟨fun y => ?_, Continuous.subtype_mk (by fun_prop) _, fun U hU => ?_⟩
  · obtain ⟨x, hx⟩ := (isOpenQuotientMap_planeLine c).surjective y.1
    refine ⟨(Complex.log x.1, x.2), Subtype.ext ?_⟩
    have hx0 : x.1 ≠ 0 := fun h => y.2 (by simp [← hx, planeLine, h])
    simp [logLine, Complex.exp_log hx0, hx]
  · rw [isOpen_induced_iff]
    refine ⟨planeLine c '' (Prod.map Complex.exp id '' U),
      (isOpenQuotientMap_planeLine c).isOpenMap _
        ((Complex.isOpenMap_exp.prodMap IsOpenMap.id) U hU), ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨a', b', hU', he⟩, hy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨a', b', hU', Subtype.ext hy⟩
    · rintro ⟨a, b, hU', rfl⟩
      exact ⟨_, _, ⟨a, b, hU', rfl⟩, rfl⟩

/-- **The winding as a logarithm.**  A logarithm far out with winding `d` around the axis and none
along it makes the map a power times an exponential there. -/
theorem exists_log_factor {F : ℂ × ℝ → ℂ × ℝ} {R : ℝ} (hR : 0 < R) {G : ℂ × ℝ → ℂ} {d : ℤ}
    (hG : IsLogLift (fun x => (F x).1) R G d 0) {H : ℂ × Circle → ℂ × Circle} {c c' : ℂ}
    (hH : ∀ x, H (planeLine c x) = planeLine c' (F x)) :
    ∃ L : ℂ × Circle → ℂ, ContinuousOn L {y | y.1 ≠ c} ∧ ∀ y : ℂ × Circle, R ≤ ‖y.1 - c‖ →
      (H y).1 - c' = (y.1 - c) ^ d * Complex.exp (L y) := by
  classical
  have hq := isOpenQuotientMap_logLine c
  let k : ℂ × ℝ → ℂ := fun x => G x - d * x.1
  have hk : ∀ x y, logLine c x = logLine c y → k x = k y := fun x y h => by
    obtain ⟨n, hn⟩ := eq_or_add_of_planeLine_eq (Subtype.ext_iff.1 h)
    simp only [Prod.mk.injEq] at hn
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hn.1
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨rfl, rfl⟩ : x₁ = y.1 + m * (2 * Real.pi * Complex.I) ∧ x₂ = y.2 + n := ⟨hm, hn.2⟩
    simp only [k, hG.shift, Prod.mk.eta]
    push_cast
    ring
  let L : ℂ × Circle → ℂ := fun y => if h : y.1 ≠ c then k (hq.surjective ⟨y, h⟩).choose else 0
  refine ⟨L, continuousOn_iff_continuous_domRestrict.2 (hq.continuous_comp_iff.1 ?_),
    fun y hy => ?_⟩
  · have : ({y : ℂ × Circle | y.1 ≠ c}.domRestrict L) ∘ logLine c = k := funext fun x => by
      show L (logLine c x).1 = k x
      simp only [L, dif_pos (logLine c x).2]
      exact hk _ _ (hq.surjective _).choose_spec
    rw [this]
    exact hG.continuous.sub (by fun_prop)
  · have hne : y.1 ≠ c := fun h => by
      rw [h, sub_self, norm_zero] at hy
      exact absurd hy (not_le.2 hR)
    obtain ⟨x, hx⟩ := hq.surjective ⟨y, hne⟩
    have hy' : planeLine c (Complex.exp x.1, x.2) = y := congrArg Subtype.val hx
    have hexp : Complex.exp x.1 = y.1 - c := by simp [← hy', planeLine]
    rw [show L y = k x from (dif_pos hne).trans
      (hk _ _ ((hq.surjective ⟨y, hne⟩).choose_spec.trans hx.symm)), ← hexp,
      ← Complex.exp_int_mul, ← Complex.exp_add, add_sub_cancel,
      hG.exp_eq x.1 x.2 (by rwa [hexp]), ← hy', hH]
    simp [planeLine]

namespace FibreCover

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} {G : Type*} [Group G]
  (P : FibreCover S G) {N : Type v} [TopologicalSpace N] {S' : SeifertFibration N} {G' : Type*}
  [Group G'] (P' : FibreCover S' G')

/-- The lift commutes with the deck groups. -/
theorem exists_deck_map {f : M → N} {H : ℂ × Circle ≃ₜ ℂ × Circle}
    (hH : ∀ a, P'.proj (H a) = f (P.proj a)) :
    ∃ τ : G → G', Function.Injective τ ∧ ∀ q a, H (P.deck q a) = P'.deck (τ q) (H a) := by
  choose τ hτ using fun q => P'.exists_deck_eq (a := H (P.deck q (0, 1))) (b := H (0, 1))
    (by rw [hH, hH, P.proj_deck])
  have heq : ∀ q a, H (P.deck q a) = P'.deck (τ q) (H a) := fun q => congrFun <|
    P'.isCoveringMap.eq_of_comp_eq (H.continuous.comp (P.continuous_deck q))
      ((P'.continuous_deck _).comp H.continuous)
      (funext fun a => by simp [hH, P.proj_deck, P'.proj_deck]) (0, 1) (hτ q).symm
  refine ⟨τ, fun q q' h => P.deck_left_injective (0, 1) (H.injective ?_), heq⟩
  rw [heq, heq, h]

/-- **The circles far out.**  On some circles arbitrarily far out the plane part of the lift has a
logarithm of the difference to any point. -/
theorem exists_far_loop [Infinite G] {H : ℂ × Circle ≃ₜ ℂ × Circle} {τ : G → G'}
    (hτ : Function.Injective τ) (heq : ∀ q a, H (P.deck q a) = P'.deck (τ q) (H a))
    (c c' : ℂ) (R : ℝ) :
    ∃ (z : ℂ) (g : ℝ → ℂ), R ≤ ‖z - c‖ ∧ Continuous g ∧ g 1 = g 0 ∧
      ∀ t : ℝ, Complex.exp (g t) = (H (z, Circle.exp (2 * Real.pi * t))).1 - c' := by
  obtain ⟨R₁, hR₁⟩ := ((isCompact_singleton (x := (0 : ℂ))).prod
    (isCompact_univ (X := Circle))).image (continuous_fst.comp H.continuous) |>.isBounded
    |>.subset_closedBall (0 : ℂ)
  have hfin := P.finite_planeMap_image_inter (isCompact_singleton (x := (0 : ℂ)))
    (isCompact_closedBall c R)
  have hfin' := (P'.finite_planeMap_image_inter (isCompact_closedBall (0 : ℂ) R₁)
    (isCompact_singleton (x := c'))).preimage hτ.injOn
  obtain ⟨q, ⟨u, hu⟩, hq, hq'⟩ := ((hτ.tendsto_cofinite.eventually
    (P'.eventually_exists_angle c' R₁)).and
    (hfin.eventually_cofinite_notMem.and hfin'.eventually_cofinite_notMem)).exists
  set z := P.planeMap q 0 with hz
  have hfar : R ≤ ‖z - c‖ := le_of_not_ge fun h => hq ⟨z, ⟨0, rfl, rfl⟩,
    mem_closedBall_iff_norm.2 h⟩
  let w : ℝ → ℂ := fun t => (H (P.deck q⁻¹ (z, Circle.exp (2 * Real.pi * t)))).1
  have hwball : ∀ t, w t ∈ closedBall (0 : ℂ) R₁ := fun t => by
    refine hR₁ ⟨P.deck q⁻¹ (z, Circle.exp (2 * Real.pi * t)), ⟨?_, trivial⟩, rfl⟩
    rw [Set.mem_singleton_iff, P.fst_deck, hz, ← P.planeMap_mul, inv_mul_cancel, P.planeMap_one]
  have hval : ∀ t, (H (z, Circle.exp (2 * Real.pi * t))).1 = P'.planeMap (τ q) (w t) := fun t => by
    rw [← P'.fst_deck, ← heq, ← P.deck_mul, mul_inv_cancel, P.deck_one]
  have hne : ∀ t, (H (z, Circle.exp (2 * Real.pi * t))).1 - c' ≠ 0 := fun t h =>
    hq' ⟨_, ⟨w t, hwball t, rfl⟩, (hval t).symm.trans (sub_eq_zero.1 h)⟩
  have : SimplyConnectedSpace ℝ := inferInstance
  obtain ⟨g, hg, hexp⟩ := CircleLog.exists_continuous_log
    (fun t : ℝ => (H (z, Circle.exp (2 * Real.pi * t))).1 - c') (by fun_prop) hne
  have hwc : Continuous w := continuous_fst.comp (H.continuous.comp
    ((P.continuous_deck _).comp (by fun_prop)))
  refine ⟨z, g, hfar, hg, ?_, hexp⟩
  have hclose : w 1 = w 0 := by simp [w]
  have hturn := hu (fun t : I => w t) (hwc.comp continuous_subtype_val) fun t => hwball _
  rw [turning_eq (γ := fun t : I => P'.planeMap (τ q) (w t))
    ⟨fun t : I => g t, hg.comp continuous_subtype_val⟩
    fun t => by rw [← hval]; exact (hexp t).symm] at hturn
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, hclose, sub_self,
    div_eq_zero_iff, sub_eq_zero, Real.two_pi_pos.ne', or_false] at hturn
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (g 1) = Complex.exp (g 0)
    by rw [hexp, hexp]; simp)
  have hn0 : (n : ℝ) = 0 := by
    have := congrArg Complex.im hn
    simpa [hturn, Real.pi_ne_zero] using this
  rw [hn, show (n : ℂ) = 0 by exact_mod_cast hn0, zero_mul, add_zero]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}

/-- A lift between positive covers of a positive homeomorphism has local degree one. -/
theorem isOrientationPreservingAt_periodic (hP : ∀ a, IsPositiveAt o P.proj a)
    (hP' : ∀ a, IsPositiveAt o' P'.proj a) {f : M ≃ₜ N} (hf : o.HomeomorphPreserves o' f)
    {H : ℂ × Circle ≃ₜ ℂ × Circle} (hH : ∀ a, P'.proj (H a) = f (P.proj a))
    {F : ℂ × ℝ ≃ₜ ℂ × ℝ} {c c' : ℂ} (hF : ∀ x, H (planeLine c x) = planeLine c' (F x)) :
    IsOrientationPreservingAt F 0 := by
  let T : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne'))
  have hT : ∀ x : ℂ × ℝ, T x = (x.1, 2 * Real.pi * x.2) := fun x => rfl
  let φ : ℂ × ℝ → ℂ × ℝ := fun v => T (F (T.symm v)) - T (F 0)
  have hφ : ∀ v, H (coverMap (c, 1) v) = coverMap (H (c, 1)) (φ v) := fun v => by
    obtain ⟨x, rfl⟩ := T.surjective v
    have h0 : H (c, 1) = planeLine c' (F 0) := by
      rw [← hF]
      simp [planeLine]
    rw [h0, show coverMap (c, 1) (T x) = planeLine c x by simp [coverMap, planeLine, hT], hF]
    simp only [φ, T.symm_apply_apply]
    simp only [coverMap, planeLine, hT, Prod.fst_sub, Prod.snd_sub, ← Circle.exp_add,
      add_sub_cancel, Prod.mk.injEq, and_true]
    ring
  have hproj : (P'.proj ∘ H : ℂ × Circle → N) = f ∘ P.proj := funext hH
  have h' : IsPositiveAt o' (P'.proj ∘ H) (c, 1) := by
    rw [hproj]
    exact (hP _).comp_homeomorph hf P.isCoveringMap.continuous.continuousAt
  obtain ⟨e, he, hPe⟩ := P'.isCoveringMap.isLocalHomeomorph (H (c, 1))
  have hφop : IsOrientationPreservingAt φ 0 :=
    (hP' _).of_comp_cover (Z := H) (a := ((c, 1) : ℂ × Circle)) h' e.open_source
      P'.isCoveringMap.continuous.continuousOn (hPe ▸ e.injOn) he (by simp [φ])
      (Continuous.continuousAt (by fun_prop)) (Eventually.of_forall hφ)
  have h1 : IsOrientationPreservingAt (T ∘ F ∘ T.symm) 0 :=
    ((isOrientationPreservingAt_add_right (T (F 0)) _).comp hφop).congr
      (Eventually.of_forall fun v => by simp [φ])
  rw [← map_zero T] at h1
  exact (isOrientationPreservingAt_conj_iff T).1 h1

/-- **The winding of a lift at infinity and the exponent of the fibre.** -/
theorem exists_degree [Infinite G] (hP : ∀ a, IsPositiveAt o P.proj a)
    (hP' : ∀ a, IsPositiveAt o' P'.proj a) {f : M ≃ₜ N} (hf : o.HomeomorphPreserves o' f)
    (H : ℂ × Circle ≃ₜ ℂ × Circle) (hH : ∀ a, P'.proj (H a) = f (P.proj a)) (c c' : ℂ) :
    ∃ d s : ℤ, d * s = 1 ∧ ∃ (L : ℂ × Circle → ℂ) (R : ℝ) (l : ℂ × Circle → ℝ),
      ContinuousOn L {y | y.1 ≠ c} ∧
      (∀ y : ℂ × Circle, R ≤ ‖y.1 - c‖ →
        (H y).1 - c' = (y.1 - c) ^ d * Complex.exp (L y)) ∧
      Continuous l ∧ ∀ y, (H y).2 = y.2 ^ s * Circle.exp (l y) := by
  obtain ⟨τ, hτ, heq⟩ := P.exists_deck_map P' hH
  obtain ⟨F, s, hs, hFper, hF⟩ := exists_periodic_lift H c c'
  obtain ⟨R, G₁, d, hR, hG, -, hdeg⟩ := exists_winding_of_periodic hs hFper fun R => by
    obtain ⟨z, g, hz, hg, hg1, hexp⟩ := P.exists_far_loop P' hτ heq c c' R
    refine ⟨z - c, g, hz, hg, hg1, fun t => ?_⟩
    rw [hexp, show ((z, Circle.exp (2 * Real.pi * t)) : ℂ × Circle) = planeLine c (z - c, t) by
      simp [planeLine], hF]
    simp [planeLine]
  obtain ⟨L, hL, hwind⟩ := exists_log_factor hR hG hF
  obtain ⟨l, hl, hfib⟩ := exists_angle_of_periodic hFper hF
  exact ⟨d, s, hdeg.1 (P.isOrientationPreservingAt_periodic P' hP hP' hf hH hF), L, R, l, hL,
    hwind, hl, hfib⟩

end FibreCover

end NormalSurfaces.SeifertClass
