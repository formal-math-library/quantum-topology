/-
Pairs of points in general position for a map form an open set, in families too.
-/
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Manifold.Intersection
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Pairs in general position

A pair of points of `A` is in general position for a map `f : A → M` when they coincide, or have
different images, or the two sheets through the image are transverse.  In a `C¹` family of maps
this condition is open in the parameter and the pair together, at a pair on the diagonal as soon
as the map is an immersion there.

## Main definitions and results

* `TopologicalFour.IsGoodPair IA IM f p`: the pair is in general position.
* `TopologicalFour.eventually_isGoodPair`: the openness.
* `TopologicalFour.eventually_forall_isGoodPair`: stability on a compact set of pairs.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {F : L × A → M}

variable (IA IM) in
/-- The points coincide, have different images, or lie on transverse sheets. -/
def IsGoodPair (f : A → M) (p : A × A) : Prop :=
  p.1 = p.2 ∨ f p.1 ≠ f p.2 ∨ Surjective (Manifold.sumDeriv IA IA IM f f p.1 p.2)

/-- Surjective maps onto a finite-dimensional space form an open set. -/
theorem isOpen_surjective {D W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    IsOpen {φ : D →L[ℝ] W | Surjective φ} := by
  refine isOpen_iff_mem_nhds.2 fun φ hφ => ?_
  obtain ⟨R, hR⟩ := (φ : D →ₗ[ℝ] W).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hφ)
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have h1 : φ.comp (LinearMap.toContinuousLinearMap R) = 1 :=
    ContinuousLinearMap.ext fun w => LinearMap.congr_fun hR w
  have hcont : Continuous fun ψ : D →L[ℝ] W => ψ.comp (LinearMap.toContinuousLinearMap R) :=
    continuous_id.clm_comp continuous_const
  filter_upwards [hcont.continuousAt.eventually_mem (Units.isOpen.mem_nhds
    (show φ.comp (LinearMap.toContinuousLinearMap R) ∈ _ by rw [h1]; exact isUnit_one))] with ψ hψ
  obtain ⟨u, hu⟩ := hψ
  intro w
  refine ⟨R ((↑u⁻¹ : W →L[ℝ] W) w), ?_⟩
  have h2 := congrArg (fun T : W →L[ℝ] W => T w) u.mul_inv
  simpa [hu] using h2

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EM] in
/-- Surjectivity of a sum of two maps is seen in any linear coordinates. -/
theorem surjective_coprod_conj (e : EM ≃L[ℝ] EM) (e' : EM →L[ℝ] EM) (ea eb : EA ≃L[ℝ] EA)
    (P Q : EA →L[ℝ] EM) (he : ∀ u, e' u = e u) :
    Surjective ⇑(((e : EM →L[ℝ] EM).comp (P.comp (ea : EA →L[ℝ] EA))).comp
        (ContinuousLinearMap.fst ℝ EA EA) +
      (e'.comp (Q.comp (eb : EA →L[ℝ] EA))).comp (ContinuousLinearMap.snd ℝ EA EA)) ↔
      Surjective ⇑(LinearMap.coprod (P : EA →ₗ[ℝ] EM) (Q : EA →ₗ[ℝ] EM)) := by
  refine ⟨fun hs w => ?_, fun hs w => ?_⟩
  · obtain ⟨v, hv⟩ := hs (e w)
    refine ⟨(ea v.1, eb v.2), e.injective ((map_add e _ _).trans ?_)⟩
    simpa [he] using hv
  · obtain ⟨v, hv⟩ := hs (e.symm w)
    refine ⟨(ea.symm v.1, eb.symm v.2), ?_⟩
    simpa [he, ← map_add] using congrArg e hv

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EM] in
/-- The differentials of the members of a family in the coordinates at a point are continuous
there. -/
theorem continuousAt_inTangentCoordinates_mfderiv {p : L × A}
    (hF : ContMDiffAt (𝓘(ℝ, L).prod IA) IM 1 F p) :
    ContinuousAt (inTangentCoordinates IA IM Prod.snd (fun q : L × A => F (q.1, q.2))
      (fun q => mfderiv IA IM (fun y => F (q.1, y)) q.2) p) p :=
  ((hF.comp (p, p.2) ((contMDiffAt_fst.comp (p, p.2) contMDiffAt_fst).prodMk
      contMDiffAt_snd : ContMDiffAt ((𝓘(ℝ, L).prod IA).prod IA) (𝓘(ℝ, L).prod IA) 1
        (fun z : (L × A) × A => (z.1.1, z.2)) (p, p.2))).mfderiv
    (fun (q : L × A) y => F (q.1, y)) Prod.snd contMDiffAt_snd
      (m := 0) (by simp)).continuousAt

omit [FiniteDimensional ℝ EA] in
/-- Two transverse sheets stay transverse at nearby meetings of nearby members of a family. -/
theorem eventually_surjective_sumDeriv {l : L} {a b : A}
    (hFa : ContMDiffAt (𝓘(ℝ, L).prod IA) IM 1 F (l, a))
    (hFb : ContMDiffAt (𝓘(ℝ, L).prod IA) IM 1 F (l, b)) (hab : F (l, a) = F (l, b))
    (h : Surjective (Manifold.sumDeriv IA IA IM (fun y => F (l, y)) (fun y => F (l, y)) a b)) :
    ∀ᶠ q in 𝓝 (l, a, b), F (q.1, q.2.1) = F (q.1, q.2.2) →
      Surjective (Manifold.sumDeriv IA IA IM (fun y => F (q.1, y)) (fun y => F (q.1, y))
        q.2.1 q.2.2) := by
  have hπa : ContinuousAt (fun q : L × A × A => (q.1, q.2.1)) (l, a, b) := by fun_prop
  have hπb : ContinuousAt (fun q : L × A × A => (q.1, q.2.2)) (l, a, b) := by fun_prop
  set D : L × A → L × A → EA →L[ℝ] EM := fun p => inTangentCoordinates IA IM Prod.snd
    (fun q : L × A => F (q.1, q.2)) (fun q => mfderiv IA IM (fun y => F (q.1, y)) q.2) p
  set T : L × A × A → EA × EA →L[ℝ] EM := fun q => (D (l, a) (q.1, q.2.1)).comp
      (ContinuousLinearMap.fst ℝ EA EA) +
    (D (l, b) (q.1, q.2.2)).comp (ContinuousLinearMap.snd ℝ EA EA)
  have hT : ContinuousAt T (l, a, b) :=
    (((continuousAt_inTangentCoordinates_mfderiv hFa).comp_of_eq hπa rfl).clm_comp continuousAt_const).add
      (((continuousAt_inTangentCoordinates_mfderiv hFb).comp_of_eq hπb rfl).clm_comp continuousAt_const)
  have key : ∀ q : L × A × A, q.2.1 ∈ (chartAt HA a).source → q.2.2 ∈ (chartAt HA b).source →
      F (q.1, q.2.1) = F (q.1, q.2.2) → F (q.1, q.2.1) ∈ (chartAt HM (F (l, a))).source →
      (Surjective (T q) ↔ Surjective (Manifold.sumDeriv IA IA IM (fun y => F (q.1, y))
        (fun y => F (q.1, y)) q.2.1 q.2.2)) := by
    intro q h1 h2 hq h3
    have h4 : F (q.1, q.2.2) ∈ (chartAt HM (F (l, b))).source := hab ▸ hq ▸ h3
    simp only [T, D]
    rw [inTangentCoordinates_eq_mfderiv_comp (N := L × A) (f := Prod.snd)
      (g := fun q : L × A => F (q.1, q.2)) (x₀ := (l, a)) (x := (q.1, q.2.1)) h1 h3,
      inTangentCoordinates_eq_mfderiv_comp (N := L × A) (f := Prod.snd)
      (g := fun q : L × A => F (q.1, q.2)) (x₀ := (l, b)) (x := (q.1, q.2.2)) h2 h4]
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := IM) (x := F (l, a))
      (y := F (q.1, q.2.1)) (by rwa [extChartAt_source])
    obtain ⟨ea, hea⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := IA) (x := a)
      ((extChartAt IA a).map_source (by rwa [extChartAt_source] : q.2.1 ∈ _))
    obtain ⟨eb, heb⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := IA) (x := b)
      ((extChartAt IA b).map_source (by rwa [extChartAt_source] : q.2.2 ∈ _))
    have aux : ∀ {x x' y y' : M}, x = x' → y = y' →
        ((mfderiv IM 𝓘(ℝ, EM) (extChartAt IM x') y' : _ →L[ℝ] _) : EM → EM) =
          ((mfderiv IM 𝓘(ℝ, EM) (extChartAt IM x) y : _ →L[ℝ] _) : EM → EM) := by
      rintro x x' y y' rfl rfl
      rfl
    simp only [← he, ← hea, ← heb]
    exact surjective_coprod_conj (EA := EA) (EM := EM) e _ ea eb _ _ fun u =>
      (congrFun (aux (x := F (l, a)) (x' := F (l, b)) (y := F (q.1, q.2.1))
        (y' := F (q.1, q.2.2)) hab hq) u).trans
        (congrArg (fun φ : TangentSpace IM (F (q.1, q.2.1)) →L[ℝ] _ => φ u) he).symm
  have h0 : Surjective (T (l, a, b)) := (key (l, a, b) (mem_chart_source HA a)
    (mem_chart_source HA b) hab (mem_chart_source HM _)).2 h
  filter_upwards [hT.eventually_mem (isOpen_surjective.mem_nhds h0),
    (continuousAt_snd.fst).eventually_mem
      ((chartAt HA a).open_source.mem_nhds (mem_chart_source HA a)),
    (continuousAt_snd.snd).eventually_mem
      ((chartAt HA b).open_source.mem_nhds (mem_chart_source HA b)),
    (hFa.continuousAt.comp_of_eq hπa rfl).eventually_mem
      ((chartAt HM (F (l, a))).open_source.mem_nhds (mem_chart_source HM _))]
    with q hq h1 h2 h3 heq
  exact (key q h1 h2 heq h3).1 hq

omit [IsManifold IA 1 A] [FiniteDimensional ℝ EM] [IsManifold IM 1 M] in
/-- At an immersed point the nearby members of a family are injective nearby. -/
theorem eventually_eq_of_eq [FiniteDimensional ℝ L] {l : L} {a : A}
    (hF : ContMDiffAt (𝓘(ℝ, L).prod IA) IM 1 F (l, a))
    (h : Injective (mfderiv IA IM (fun y => F (l, y)) a)) :
    ∀ᶠ q in 𝓝 (l, a, a), F (q.1, q.2.1) = F (q.1, q.2.2) → q.2.1 = q.2.2 := by
  have hΦ : ContMDiffAt (𝓘(ℝ, L).prod IA) (𝓘(ℝ, L).prod IM) 1
      (fun q : L × A => (q.1, F q)) (l, a) := contMDiffAt_fst.prodMk hF
  have hFd : MDiffAt F (l, a) := hF.mdifferentiableAt one_ne_zero
  obtain ⟨U, hU, hinj⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv hΦ (by
    rw [mfderiv_prodMk mdifferentiableAt_fst hFd, mfderiv_fst]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : mfderiv (𝓘(ℝ, L).prod IA) IM F (l, a) v = 0 := congrArg Prod.snd hv
    rw [mfderiv_prod_eq_add_apply hFd, hv1] at hv2
    erw [map_zero, zero_add] at hv2
    exact Prod.ext hv1 (h (hv2.trans (map_zero _).symm)))
  have h1 : ContinuousAt (fun q : L × A × A => (q.1, q.2.1)) (l, a, a) := by fun_prop
  have h2 : ContinuousAt (fun q : L × A × A => (q.1, q.2.2)) (l, a, a) := by fun_prop
  filter_upwards [h1 hU, h2 hU] with q hq1 hq2 heq
  exact congrArg Prod.snd (hinj hq1 hq2 (Prod.ext rfl heq))

/-- **Good pairs are stable.** -/
theorem eventually_isGoodPair [FiniteDimensional ℝ L] [T2Space A] [T2Space M]
    (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM 1 F) {l : L} {p : A × A}
    (hp : IsGoodPair IA IM (fun y => F (l, y)) p)
    (hd : p.1 = p.2 → Injective (mfderiv IA IM (fun y => F (l, y)) p.1)) :
    ∀ᶠ q in 𝓝 (l, p), IsGoodPair IA IM (fun y => F (q.1, y)) q.2 := by
  obtain ⟨a, b⟩ := p
  by_cases hab : a = b
  · subst hab
    filter_upwards [eventually_eq_of_eq (hF (l, a)) (hd rfl)] with q hq
    exact (em (F (q.1, q.2.1) = F (q.1, q.2.2))).imp hq Or.inl
  rcases hp with hp | hp | hp
  · exact absurd hp hab
  · have h1 : Continuous fun q : L × A × A => (F (q.1, q.2.1), F (q.1, q.2.2)) :=
      (hF.continuous.comp (by fun_prop)).prodMk (hF.continuous.comp (by fun_prop))
    filter_upwards [h1.continuousAt.eventually_mem
      (isClosed_diagonal.isOpen_compl.mem_nhds hp)] with q hq
    exact Or.inr (Or.inl hq)
  · by_cases heq : F (l, a) = F (l, b)
    · filter_upwards [eventually_surjective_sumDeriv (hF (l, a)) (hF (l, b)) heq hp] with q hq
      exact Or.inr ((em (F (q.1, q.2.1) = F (q.1, q.2.2))).symm.imp id hq)
    · have h1 : Continuous fun q : L × A × A => (F (q.1, q.2.1), F (q.1, q.2.2)) :=
        (hF.continuous.comp (by fun_prop)).prodMk (hF.continuous.comp (by fun_prop))
      filter_upwards [h1.continuousAt.eventually_mem
        (isClosed_diagonal.isOpen_compl.mem_nhds heq)] with q hq
      exact Or.inr (Or.inl hq)

/-- Good pairs on a compact set stay good. -/
theorem eventually_forall_isGoodPair [FiniteDimensional ℝ L] [T2Space A] [T2Space M]
    (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM 1 F) {P : Set (A × A)} (hP : IsCompact P) {l : L}
    (hl : ∀ p ∈ P, IsGoodPair IA IM (fun y => F (l, y)) p)
    (hd : ∀ p ∈ P, p.1 = p.2 → Injective (mfderiv IA IM (fun y => F (l, y)) p.1)) :
    ∀ᶠ l' in 𝓝 l, ∀ p ∈ P, IsGoodPair IA IM (fun y => F (l', y)) p :=
  hP.eventually_forall_of_forall_eventually fun p hp =>
    eventually_isGoodPair hF (hl p hp) (hd p hp)

end TopologicalFour
