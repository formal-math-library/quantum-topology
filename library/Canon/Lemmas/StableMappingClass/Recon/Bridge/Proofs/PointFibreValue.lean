/-
The cotangent class on the curves with a moving point over one curve.
-/
import Canon.Lemmas.StableMappingClass.Recon.Automorphisms
import Canon.Lemmas.StableMappingClass.Recon.Bridge.FibreValue
import Canon.Lemmas.StableMappingClass.Recon.Bridge.MovingPointMarks
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Proofs.ForgetSurface

/-!
# The value on a fibre

With more than `2g + 2` marks the curves of a metric and one more point make up the fibre of
forgetting over a smooth curve without automorphisms.  There the pull-back of the cotangent class
pushes forward to `κ₀`, so as soon as this is a non-zero number the cotangent class does not
vanish along the map of the surface that takes a point to the curve marked at it.

## Main results

* `StableMappingClass.Recon.pointClass_eq_extraMarkClass`: the classes are the fibre.
* `StableMappingClass.Recon.simplicialClass_psiClass_point_ne_zero`: the value.
-/

open CategoryTheory Opposite Set Function AlgebraicTopology ModuliIntersectionData
open StableMappingClass.Classifying StableMappingClass.Moduli StableMappingClass.FibreTransfer
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X}
  {g' : MetricField X} (hg' : IsMetric g') {g : ℕ} (hgen : Surface.genus X = g)

/-- **A further point of the curve of a metric gives the class of the moving point.** -/
theorem pointClass_eq_extraMarkClass {m : ℕ} {marks : Fin (m + 1) → X} (hm : Injective marks)
    (hst : 3 ≤ 2 * g + (m + 1)) (q : StableNodalCurve.Moduli 0 3) (x : X) :
    pointClass o' hg' hgen hm hst q x =
      extraMarkClass (structCurve o' hg' hgen marks hm hst) (toIsothermal o' hg' x) := by
  by_cases hx : x ∈ range marks
  · obtain ⟨i, rfl⟩ := hx
    rw [pointClass_of_eq rfl]
    exact (extraMarkClass_mark _ i q).symm
  · rw [pointClass_of_notMem hx]
    refine (extraMarkClass_eq_mk ?_).symm
    show IsPresented _ ∅ (Fin.snoc (toIsothermal o' hg' ∘ marks) _)
    rw [← Fin.comp_snoc]
    exact isPresented_structCurve o' hg' hgen (Fin.snoc_injective_of_injective hm hx)
      (show 3 ≤ 2 * g + (m + 2) by omega)

include hgen in
/-- **The cotangent class does not vanish on the curves with a moving point** over one curve,
when `κ₀` is a non-zero number. -/
theorem simplicialClass_psiClass_point_ne_zero {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) (hG : ForgetFacts M) (hg : 2 ≤ g)
    (hκ₀ : ∃ z : ℂ, z ≠ 0 ∧ kappaClass M 0 g 0 = z • 1)
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hr : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel σ x) = relabelMap g σ (e g n x))
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
    {marks : ℕ → X} (hmarks : Injective marks) {f : C(X, M.space g 1)}
    (hfx : ∀ x, f x = (e g 1).symm (StableNodalCurve.Moduli.mk (structCurve o' hg' hgen ![x]
      (injective_of_subsingleton _) (by omega)))) :
    simplicialClass 2 (cohomologyRingTransport ℂ f (M.psiClass (0 : Fin 1))) ≠ 0 := by
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  obtain ⟨z, hz, hκz⟩ := hκ₀
  let J := 2 * g + 2
  have h₀ : 2 < 2 * g + 0 := by omega
  have h' : 2 < 2 * g + (0 + J + 1) := by omega
  have hst : 3 ≤ 2 * g + (0 + J + 1) := by omega
  let m₀ : Fin (0 + J + 1) → X := fun i => marks i
  have hm₀ : Injective m₀ := fun a b h => Fin.ext (hmarks h)
  obtain ⟨Z, W, _, _, _, _, _, _, a, b, q, ε, hcopy⟩ :=
    exists_isForgetCopy hM hG (m := 0 + J) h' (by omega)
  obtain ⟨hU, hfibre, hqU⟩ := hcopy.isSurfaceFibration h' e hf
  let D := structCurve o' hg' hgen m₀ hm₀ hst
  have hAut : automorphisms D = ⊥ :=
    (automorphisms_eq_bot_of_two_mul_add_two_lt D rfl (by omega)).1
  let y : W := b.symm ((e g (0 + J + 1)).symm (StableNodalCurve.Moduli.mk D))
  have hy : e g (0 + J + 1) (b y) = StableNodalCurve.Moduli.mk D := by simp [y]
  have hqy : ∀ w, q w = y ↔ forgetClass h' (e g (0 + J + 2) (a w)) = .mk D := fun w => by
    rw [← hf, show M.forget h' (a w) = b (q w) from ContinuousMap.congr_fun hcopy.comm w, ← hy,
      (e g _).injective.eq_iff, b.injective.eq_iff]
  -- the fibre as the image of the surface
  let P : X → StableNodalCurve.Moduli g (0 + J + 2) := fun x =>
    pointClass o' hg' hgen hm₀ hst (e 0 3 pt) x
  have hcont : Continuous P :=
    continuous_pointClass o' (g := fun _ : X => g')
      (fun x₀ => ContinuousOn.comp (g := fun w : ℝ × Plane => metricInChart g' x₀ w.2)
        (f := fun w : X × Plane => ((0 : ℝ), w.2)) (hg'.contDiffOn x₀).continuousOn
        (continuous_const.prodMk continuous_snd).continuousOn fun w hw => ⟨trivial, hw.2⟩)
      (fun _ => hg') hgen (m := fun _ : X => m₀) continuous_const (fun _ => hm₀) hst (e 0 3 pt)
      continuous_id
  let j : C(X, Z) := ⟨fun x => a.symm ((e g _).symm (P x)),
    a.symm.continuous.comp ((e g _).symm.continuous.comp hcont)⟩
  have hj : Injective j := fun x x' hxx => by
    refine (toIsothermal o' hg').injective (injective_extraMarkClass (C := D) rfl hAut h' ?_)
    rw [← pointClass_eq_extraMarkClass, ← pointClass_eq_extraMarkClass]
    exact (e g _).symm.injective (a.symm.injective hxx)
  have hjy : range j = q ⁻¹' {y} := by
    ext w
    rw [mem_preimage, mem_singleton_iff, hqy]
    constructor
    · rintro ⟨x, rfl⟩
      show forgetClass h' (e g _ (a (a.symm ((e g _).symm (P x))))) = _
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
      exact forgetClass_pointClass hg' hgen hm₀ hst (e 0 3 pt) x h'
    · intro hw
      obtain ⟨x, hx⟩ := exists_extraMarkClass_eq (C := D) rfl h' hw
      obtain ⟨x', rfl⟩ := (toIsothermal o' hg').surjective x
      refine ⟨x', a.injective ((e g _).injective ?_)⟩
      show e g _ (a (a.symm ((e g _).symm (P x')))) = _
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, ← hx]
      exact pointClass_eq_extraMarkClass hg' hgen hm₀ hst _ x'
  -- the pulled back class pushes forward to `κ₀`
  obtain ⟨hcomm, d, weight, chart, weight', chart', h₁, h₂, hd, hI, hJ, he⟩ := hcopy
  have hω := IsPushforward.transport a b hcomm hI hJ
    (isPushforward_forgetMiddle_kappa hM hG h₀ 0 (J + 1) h')
  rw [hκz, map_smul, map_one, map_smul, map_one] at hω
  let fZ : C(Z, M.space g 1) := (forgetMiddle M h₀ (J + 1)).comp (a : C(Z, M.space g (0 + J + 2)))
  have hω' : IsPushforward q h₁.integral h₂.integral
      (cohomologyRingTransport ℂ fZ (M.psiClass (Fin.last 0))) (z • 1) := by
    rw [show cohomologyRingTransport ℂ fZ (M.psiClass (Fin.last 0)) =
      cohomologyRingTransport ℂ (a : C(Z, M.space g (0 + J + 2)))
        (ComplexCohomology.pullback (forgetMiddle M h₀ (J + 1)) (M.psiClass (Fin.last 0) ^ 1)) by
      rw [pow_one, ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
        cohomologyRingTransport_cohomologyRingTransport]]
    exact hω
  have h2 : IsPureDegree 2 (cohomologyRingTransport ℂ fZ (M.psiClass (Fin.last 0))) :=
    ⟨_, cohomologyRingTransport_of fZ 2 (M.psi (Fin.last 0))⟩
  have hfZ : fZ.comp j = f := ContinuousMap.ext fun x => by
    show forgetMiddle M h₀ (J + 1) (a (a.symm _)) = _
    rw [a.apply_symm_apply, hfx]
    exact (forgetMiddle_pointClass hg' hgen e hr hf h₀ hm₀ hst (e 0 3 pt) x).trans
      (congrArg (e g 1).symm (mk_structCurve_congr hg' hgen _ _ _ fun i => by fin_cases i; rfl))
  have hne := cohomologyMap_simplicialClass_ne_zero (κ := 1) h₁ h₂ hd (by rwa [one_smul]) hU
    hfibre hqU h2 hz hω' (y := y) (show e g _ (b y) ∈ freeSmoothLocus g _ by
      rw [hy]; exact ⟨D, rfl, hAut, rfl⟩) j hj hjy
  rw [cohomologyMap_simplicialClass, ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
    cohomologyRingTransport_cohomologyRingTransport, hfZ] at hne
  exact hne

end StableMappingClass.Recon
