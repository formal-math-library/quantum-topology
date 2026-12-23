/-
Lifts of one family of framed curves lie in one orbit.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.HasTransitions
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Lift

/-!
# Uniqueness of lifts up to families of diffeomorphisms

Two lifts of one family of framed curves differ in every parameter by the conformal diffeomorphism
fixing the discs.  In the patches it is the composite of the maps into the fibres with the
transition of the framed charts, so it is smooth in the parameter, and it restricts to a family of
diffeomorphisms of the bordered surface.

## Main results

* `StableMappingClass.Recon.IsLift.exists_pullFamily_eq`: two lifts have the same orbit.
-/

open Set Filter Topology Function Metric HigherBord StableMappingClass.Moduli
open StableMappingClass.Classifying
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] {o' : Manifold.Orientation (𝓡 2) X}
  {G n d l : ℕ} {κ : QuantumRep.Capping S X n} {K : Set (FramedModuli G n)}
  {μ : MarkCoordinates d K} {lam : Fin n → Plane → ℂ} {g₀ : MetricField X}
  {σ : ExtSimplex l → FramedModuli G n} {g g' : X → ExtSimplex l → PlaneForm}

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space X] [CompactSpace X]
  [PreconnectedSpace X] in
/-- Two patches at a parameter give the conformal diffeomorphism fixing the discs there. -/
theorem LiftPatch.exists_isDiscConformal (P : LiftPatch o' κ μ lam σ g)
    (P' : LiftPatch o' κ μ lam σ g') (hσ : ∀ s, σ s ∈ K) {p : Fin (l + 1) → ℝ}
    (hp : p ∈ P.params) (hp' : p ∈ P'.params) :
    ∃ h, IsDiscConformal o' κ (fun x => g x (simplexPoint p)) (fun x => g' x (simplexPoint p))
      h := by
  obtain ⟨f, hf, -⟩ := P.fibre p hp
  obtain ⟨f', hf', -⟩ := P'.fibre p hp'
  have hc := (P.class_eq p hp).symm.trans (P'.class_eq p hp')
  rw [← Framing.classMap_scale, ← Framing.classMap_scale] at hc
  obtain ⟨e, he⟩ := FramedModuli.mk_eq_mk_iff.1 hc
  obtain ⟨h, hh, -⟩ := hf.exists_isDiscConformal hf' he (by
    change (P'.framing.scale (P'.factor p)).classMap (P'.base p) ∈ K
    rw [Framing.classMap_scale, ← P'.class_eq p hp']
    exact hσ _)
  exact ⟨h, hh⟩

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The diffeomorphisms fixing the discs depend smoothly on the parameter. -/
theorem contMDiff_of_isDiscConformal (hn : 0 < n) (hT : HasTransitions G n d)
    (hσ : ∀ s, σ s ∈ K) (hg : IsLift o' κ μ lam g₀ σ g) (hg' : IsLift o' κ μ lam g₀ σ g')
    {Φ : ExtSimplex l → X ≃ₜ X}
    (hΦ : ∀ s, IsDiscConformal o' κ (fun x => g x s) (fun x => g' x s) (Φ s)) :
    ContMDiff (𝓘(ℝ, Fin (l + 1) → ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun w : (Fin (l + 1) → ℝ) × X => Φ (simplexPoint w.1) w.2 := by
  rintro ⟨p₀, x₀⟩
  obtain ⟨P, hP⟩ := hg.2 p₀
  obtain ⟨P', hP'⟩ := hg'.2 p₀
  have hc := (P.class_eq p₀ hP).symm.trans (P'.class_eq p₀ hP')
  obtain ⟨U, φ, L, τ, O, hU, hbU, hφ, hτ, hO, hL, hT'⟩ := hT P.family P'.family P.framing
    P'.framing P'.chart P.isHolomorphic P'.isHolomorphic P'.isOpen_chart P'.isOpenEmbedding
    (P.base p₀, P.factor p₀) (P'.base p₀, P'.factor p₀) (P'.mem_chart p₀ hP') hc
  -- the parameters in the second chart
  let u : (Fin (l + 1) → ℝ) → Fin n → ℂˣ := fun p =>
    P.factor p / P.factor p₀ * τ (P.base p)
  have hbase : ContinuousAt P.base p₀ :=
    P.continuousOn_base.continuousAt (P.isOpen_params.mem_nhds hP)
  have hfac : ContinuousAt P.factor p₀ :=
    P.continuousOn_factor.continuousAt (P.isOpen_params.mem_nhds hP)
  replace hφ : ContinuousAt φ (P.base p₀) := hφ
  replace hτ : ContinuousAt τ (P.base p₀) := hτ
  have hu : ContinuousAt u p₀ :=
    (hfac.div' continuousAt_const).mul (hτ.comp hbase)
  have hiso : ∀ p, P.base p ∈ U → ∃ e : RiemannSurface.Biholomorph
      (P.family.curve (P.base p)).carrier (P'.family.curve (φ (P.base p))).carrier,
      IsFramedIso ((P.framing.scale (P.factor p)).framedCurve (P.base p))
        ((P'.framing.scale (u p)).framedCurve (φ (P.base p))) e ∧
      ∀ z, P'.family.incl (φ (P.base p)) (e.toEquiv z) = L (P.family.incl (P.base p) z) := by
    intro p hp
    obtain ⟨-, -, e, he, heq⟩ := hT' _ hp
    refine ⟨e, ⟨he.1, fun j => ?_⟩, heq⟩
    have h := he.2 j
    change curveDeriv e.toEquiv ((P.family.curve (P.base p)).mark j)
        ((P.factor p j : ℂ) * P.framing.vector (P.base p) j) =
      (u p j : ℂ) * P'.framing.vector (φ (P.base p)) j
    change curveDeriv e.toEquiv ((P.family.curve (P.base p)).mark j)
        ((P.factor p₀ j : ℂ) * P.framing.vector (P.base p) j) =
      (τ (P.base p) j : ℂ) * P'.framing.vector (φ (P.base p)) j at h
    have e1 : (P.factor p j : ℂ) * P.framing.vector (P.base p) j =
        ((P.factor p j : ℂ) / P.factor p₀ j) •
          ((P.factor p₀ j : ℂ) * P.framing.vector (P.base p) j) := by
      rw [smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (P.factor p₀ j).ne_zero]
    rw [e1, map_smul, h, smul_eq_mul, ← mul_assoc]
    simp [u, Units.val_div_eq_div_val]
  have hu₀ : (φ (P.base p₀), u p₀) = (P'.base p₀, P'.factor p₀) := by
    obtain ⟨hmem, -, -⟩ := hT' _ hbU
    obtain ⟨e, he, -⟩ := hiso p₀ hbU
    have h1 : u p₀ = τ (P.base p₀) := by simp [u]
    have h2 : u p₀ • P'.framing.classMap (φ (P.base p₀)) =
        P'.factor p₀ • P'.framing.classMap (P'.base p₀) := by
      rw [← hc, ← Framing.classMap_scale, ← Framing.classMap_scale]
      exact (FramedModuli.mk_eq_mk_iff.2 ⟨e, he⟩).symm
    exact congrArg Subtype.val (P'.isOpenEmbedding.injective
      (a₁ := ⟨(φ (P.base p₀), u p₀), h1.symm ▸ hmem⟩)
      (a₂ := ⟨(P'.base p₀, P'.factor p₀), P'.mem_chart p₀ hP'⟩) h2)
  have hnear : ∀ᶠ p in 𝓝 p₀, p ∈ P.params ∧ p ∈ P'.params ∧ P.base p ∈ U ∧
      (φ (P.base p), u p) ∈ P'.chart := by
    refine (P.isOpen_params.eventually_mem hP).and ((P'.isOpen_params.eventually_mem hP').and
      ((hbase.eventually_mem (hU.mem_nhds hbU)).and ?_))
    exact ((hφ.comp hbase).prodMk hu).eventually_mem
      (P'.isOpen_chart.mem_nhds (hu₀.symm ▸ P'.mem_chart p₀ hP'))
  -- the local formula
  let F : (Fin (l + 1) → ℝ) × X → X := fun w => P'.inv (w.1, L (P.map w))
  have hval : ∀ p, p ∈ P.params → p ∈ P'.params → P.base p ∈ U →
      (φ (P.base p), u p) ∈ P'.chart → ∀ x,
      Φ (simplexPoint p) x = F (p, x) ∧ P.map (p, x) ∈ O ∧ (p, L (P.map (p, x))) ∈ P'.domain := by
    intro p hp hp' hpU hpc x
    obtain ⟨e, he, heq⟩ := hiso p hpU
    obtain ⟨-, hfib, -⟩ := hT' _ hpU
    obtain ⟨f, hf, hfm⟩ := P.fibre p hp
    obtain ⟨f', hf', hfm'⟩ := P'.fibre p hp'
    have hpar : (φ (P.base p), u p) = (P'.base p, P'.factor p) :=
      congrArg Subtype.val (P'.isOpenEmbedding.injective (a₁ := ⟨(φ (P.base p), u p), hpc⟩)
        (a₂ := ⟨(P'.base p, P'.factor p), P'.mem_chart p hp'⟩) (by
          change u p • P'.framing.classMap (φ (P.base p)) =
            P'.factor p • P'.framing.classMap (P'.base p)
          rw [← P'.class_eq p hp', P.class_eq p hp, ← Framing.classMap_scale,
            ← Framing.classMap_scale]
          exact (FramedModuli.mk_eq_mk_iff.2 ⟨e, he⟩).symm))
    generalize φ (P.base p) = b₁, u p = u₁ at e he heq hpar
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hpar
    have hK : FramedModuli.mk ((P'.framing.scale (P'.factor p)).framedCurve (P'.base p)) ∈ K := by
      change (P'.framing.scale (P'.factor p)).classMap (P'.base p) ∈ K
      rw [Framing.classMap_scale, ← P'.class_eq p hp']
      exact hσ _
    obtain ⟨h, hh, hcomm⟩ := hf.exists_isDiscConformal hf' he hK
    have hx : (Φ (simplexPoint p)) x = h x :=
      (hΦ (simplexPoint p)).unique hn (isMetric_of_good hg.1 _) (isMetric_of_good hg'.1 _) hh x
    have h1 : L (P.map (p, x)) = P'.map (p, h x) := by
      rw [← (hfm x).1, ← heq, ← (hfm' (h x)).1]
      exact congrArg _ (hcomm x).symm
    refine ⟨hx.trans ?_, (hfm x).1 ▸ hfib _, h1 ▸ (hfm' (h x)).2.1⟩
    change h x = P'.inv (p, L (P.map (p, x)))
    rw [h1]
    exact (hfm' (h x)).2.2.symm
  obtain ⟨hp₀, hp₀', hbU₀, hc₀⟩ := hnear.self_of_nhds
  obtain ⟨-, hO₀, hd₀⟩ := hval p₀ hp₀ hp₀' hbU₀ hc₀ x₀
  have hmap : ContMDiffAt (𝓘(ℝ, Fin (l + 1) → ℝ).prod (𝓡 2)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ P.map
      (p₀, x₀) :=
    P.contMDiffOn_map.contMDiffAt
      ((P.isOpen_params.prod isOpen_univ).mem_nhds ⟨hP, mem_univ _⟩)
  have hF : ContMDiffAt (𝓘(ℝ, Fin (l + 1) → ℝ).prod (𝓡 2)) (𝓡 2) ∞ F (p₀, x₀) :=
    (P'.contMDiffOn_inv.contMDiffAt (P'.isOpen_domain.mem_nhds hd₀)).comp (p₀, x₀)
      (contMDiffAt_fst.prodMk
        ((hL.contMDiffAt (hO.mem_nhds hO₀)).comp (p₀, x₀) hmap))
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hnear] with w hw
  exact (hval w.1 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 w.2).1

variable (hκ : o.Preserves o' κ.map)

include hκ in
/-- **Two lifts of one family have the same orbit.** -/
theorem IsLift.exists_pullFamily_eq (hn : 0 < n) (hT : HasTransitions G n d)
    (hσ : ∀ s, σ s ∈ K) (hg : IsLift o' κ μ lam g₀ σ g) (hg' : IsLift o' κ μ lam g₀ σ g') :
    ∃ a : diffeoFamilies o l, pullFamily κ g₀ a g' = g := by
  have hex : ∀ s, ∃ h, IsDiscConformal o' κ (fun x => g x s) (fun x => g' x s) h := fun s => by
    obtain ⟨P, hP⟩ := hg.2 s.1
    obtain ⟨P', hP'⟩ := hg'.2 s.1
    have h := P.exists_isDiscConformal P' hσ hP hP'
    rwa [simplexPoint_val] at h
  choose Φ hΦ using hex
  obtain ⟨a, ha⟩ := exists_diffeoFamilies_extendedFamily_eq κ hκ Φ
    (contMDiff_of_isDiscConformal hn hT hσ hg hg' hΦ) (fun s => (hΦ s).contMDiff_symm)
    (fun s => (hΦ s).conformal.preserves) fun s => (hΦ s).fixes
  refine ⟨a⁻¹, funext fun x => funext fun s => ?_⟩
  change normalise g₀ (pullbackField (extendedFamily κ (a⁻¹)⁻¹ s) fun y => g' y s) x = g x s
  rw [inv_inv, ha]
  obtain ⟨c, hc, he⟩ := (hΦ s).conformal.scale x
  have hdet : formDet (g x s) = formDet (g₀ x) := hg.1.2 x s
  have hpos : 0 < formDet (g x s) := formDet_pos_of_good hg.1 x s
  have e1 : g x s = c • pullbackField (Φ s) (fun y => g' y s) x := he
  have hc2 : formDet (g x s) = c ^ 2 * formDet (pullbackField (Φ s) (fun y => g' y s) x) := by
    rw [e1, formDet_smul]
  simp only [normalise]
  rw [← hdet, hc2, e1]
  congr 1
  have hq : 0 < formDet (pullbackField (Φ s) (fun y => g' y s) x) := by
    nlinarith [pow_pos hc 2]
  rw [mul_div_assoc, div_self hq.ne', mul_one, Real.sqrt_sq hc.le]

end StableMappingClass.Recon
