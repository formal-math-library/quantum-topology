/-
Micro-support of an inverse image on a product with the line cut to the side of a hypersurface
transversal to the line.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Canon.Lemmas.MicrolocalSheaf.Estimates.HalfLine
import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Cuts by a hypersurface transversal to the line

Let `σ` be a `C¹` function on `E × ℝ` whose derivative along the line is nonzero at a zero `y`. A
covector at `y` in the micro-support of the inverse image of `F` cut to `σ ≤ 0` is the pull-back of
one of `F` plus a nonpositive multiple of `dσ`.

## Main results

* `MicrolocalSheaf.microSupport_cutClosed_of_transversal`.
-/

universe w u

open CategoryTheory TopologicalSpace Set Filter Topology
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- A straightening of `σ` near a zero `y` at which it is strictly monotone along the line: an open
embedding of `E × ℝ` over a radial embedding of `E` that carries the sign of the last coordinate
to that of `σ`. -/
theorem exists_straightening {σ : E × ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {y : E × ℝ} (hy : σ y = 0)
    (hσy : fderiv ℝ σ y (0, 1) ≠ 0) :
    ∃ (g : C(E × ℝ, E × ℝ)) (rg : E × ℝ → E × ℝ) (b : C(E, E)) (rb : E → E) (r r' : ℝ),
      0 < r ∧ 0 < r' ∧ IsOpenEmbedding g ∧ ContDiff ℝ 1 g ∧ ContDiffOn ℝ 1 rg (range g) ∧
      (∀ z, rg (g z) = z) ∧ IsOpenEmbedding b ∧ ContDiff ℝ 1 b ∧ ContDiffOn ℝ 1 rb (range b) ∧
      (∀ x, rb (b x) = x) ∧ b 0 = y.1 ∧ g 0 = y ∧ (∀ z, (g z).1 = b z.1) ∧
      (∀ z, σ (g z) ≤ 0 ↔ z.2 ≤ 0) ∧
      HasFDerivAt rb (r⁻¹ • ContinuousLinearMap.id ℝ E) y.1 ∧
      (ContinuousLinearMap.fst ℝ E ℝ).comp (fderiv ℝ g 0) =
        r • ContinuousLinearMap.fst ℝ E ℝ ∧
      (fderiv ℝ σ y).comp (fderiv ℝ g 0) = r' • ContinuousLinearMap.snd ℝ E ℝ := by
  let H : E × ℝ → E × ℝ := fun z => (z.1, σ z)
  have hH : ContDiff ℝ 1 H := contDiff_fst.prodMk hσ
  -- the differential of `H` where `σ` is transversal to the line
  have hD : ∀ z, fderiv ℝ σ z (0, 1) ≠ 0 →
      ∃ D : (E × ℝ) ≃L[ℝ] E × ℝ, HasFDerivAt H (D : E × ℝ →L[ℝ] E × ℝ) z := by
    intro z hz
    let d := fderiv ℝ σ z
    let a := d (0, 1)
    have hsplit : ∀ v : E × ℝ, d v = d (v.1, 0) + v.2 * a := fun v => by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
    refine ⟨ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ E ℝ).prod d)
      ((ContinuousLinearMap.fst ℝ E ℝ).prod (a⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
        (d.comp (ContinuousLinearMap.inl ℝ E ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ))))
      (fun v => ?_) (fun v => ?_), ?_⟩
    · refine Prod.ext rfl ?_
      simp only [ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul, hsplit v]
      field_simp [show a ≠ 0 from hz]
      ring
    · refine Prod.ext rfl ?_
      simp only [ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
      rw [hsplit]
      field_simp [show a ≠ 0 from hz]
      ring
    · exact (hasFDerivAt_fst).prodMk (hσ.differentiable one_ne_zero z).hasFDerivAt
  obtain ⟨D, hDy⟩ := hD y hσy
  let P := (hH.contDiffAt.toOpenPartialHomeomorph H hDy one_ne_zero).restrOpen
    {z | fderiv ℝ σ z (0, 1) ≠ 0} (isOpen_ne_fun
      ((hσ.continuous_fderiv one_ne_zero).clm_apply continuous_const) continuous_const)
  have hP : (P : E × ℝ → E × ℝ) = H := rfl
  have hyP : y ∈ P.source :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hH.contDiffAt hDy one_ne_zero, hσy⟩
  have hPy : P y = (y.1, 0) := Prod.ext rfl hy
  obtain ⟨U, hU, I, hI, hUI⟩ := mem_nhds_prod_iff.1
    (P.open_target.mem_nhds (hPy ▸ P.map_source hyP))
  obtain ⟨b, rb, r, hr, hb, hbU, hbd, hrbd, hrb, hbs, hbr, hrbr⟩ := exists_radial_embedding y.1 hU
  obtain ⟨c, rc, r', hr', hc, hcI, hcd, hrcd, hrc, hcs, hcr, -⟩ := exists_radial_embedding 0 hI
  let m : E × ℝ → E × ℝ := fun z => (b z.1, c z.2)
  have hmt : ∀ z, m z ∈ P.target := fun z =>
    hUI ⟨hbU (mem_range_self _), hcI (mem_range_self _)⟩
  have hm : IsOpenEmbedding m := hb.prodMap hc
  have hmd : ContDiff ℝ 1 m := (hbd.comp contDiff_fst).prodMk (hcd.comp contDiff_snd)
  let g : E × ℝ → E × ℝ := fun z => P.symm (m z)
  have hHg : ∀ z, H (g z) = m z := fun z => by
    rw [← hP]
    exact P.right_inv (hmt z)
  have hgd : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.2 fun z => by
    obtain ⟨D', hD'⟩ := hD (g z) (P.map_target (hmt z)).2
    exact ContDiffAt.comp z (P.contDiffAt_symm (hmt z) hD' hH.contDiffAt) hmd.contDiffAt
  let rg : E × ℝ → E × ℝ := fun z => (rb z.1, rc (σ z))
  have hrg : ∀ z, rg (g z) = z := fun z => by
    refine Prod.ext ?_ ?_
    · show rb (H (g z)).1 = z.1
      rw [hHg]
      exact hrb _
    · show rc (H (g z)).2 = z.2
      rw [hHg]
      exact hrc _
  have hopen : IsOpenMap g := fun W hW => by
    rw [show g '' W = P.symm '' (m '' W) by simp only [g, image_image]]
    exact P.isOpen_image_symm_of_subset_target (hm.isOpenMap _ hW)
      (by rintro _ ⟨z, -, rfl⟩; exact hmt z)
  have hrgd : ContDiffOn ℝ 1 rg (range g) := by
    refine ContDiffOn.prodMk (hrbd.comp contDiffOn_fst ?_) (hrcd.comp hσ.contDiffOn ?_)
    · rintro _ ⟨z, rfl⟩
      exact ⟨z.1, (congrArg Prod.fst (hHg z)).symm⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨z.2, (congrArg Prod.snd (hHg z)).symm⟩
  have hb0 : b 0 = y.1 := by
    obtain ⟨s, -, h⟩ := hbs 0
    simpa using h
  have hg0 : g 0 = y := by
    obtain ⟨s, -, h⟩ := hcs 0
    have : m 0 = (y.1, 0) := Prod.ext hb0 (by simpa [m] using h)
    show P.symm (m 0) = y
    rw [this, ← hPy, P.left_inv hyP]
  have hg' := ((hgd.differentiable one_ne_zero) 0).hasFDerivAt
  refine ⟨⟨g, hgd.continuous⟩, rg, b, rb, r, r', hr, hr',
    IsOpenEmbedding.of_continuous_injective_isOpenMap hgd.continuous
      (fun p q h => by rw [← hrg p, ← hrg q]; exact congrArg rg h) hopen,
    hgd, hrgd, hrg, hb, hbd, hrbd, hrb, hb0, hg0, fun z => congrArg Prod.fst (hHg z),
    fun z => ?_, hrbr, ?_, ?_⟩
  · obtain ⟨s, hs, h⟩ := hcs z.2
    show (H (g z)).2 ≤ 0 ↔ _
    rw [hHg]
    show c z.2 ≤ 0 ↔ _
    rw [h, zero_add, smul_eq_mul]
    exact mul_nonpos_iff.trans ⟨fun h => by rcases h with h | h <;> linarith [h.1, h.2],
      fun h => Or.inl ⟨hs.le, h⟩⟩
  · refine ((hasFDerivAt_fst.comp (0 : E × ℝ) hg').unique ?_)
    have : Prod.fst ∘ g = fun z => b z.1 := funext fun z => congrArg Prod.fst (hHg z)
    rw [this]
    exact (HasFDerivAt.comp (0 : E × ℝ) hbr hasFDerivAt_fst).congr_fderiv (by ext <;> simp)
  · have hσ' : HasFDerivAt σ (fderiv ℝ σ y) (g 0) := by
      rw [hg0]
      exact (hσ.differentiable one_ne_zero y).hasFDerivAt
    refine (hσ'.comp (0 : E × ℝ) hg').unique ?_
    have : σ ∘ g = fun z => c z.2 := funext fun z => congrArg Prod.snd (hHg z)
    rw [this]
    exact (HasFDerivAt.comp (0 : E × ℝ) hcr hasFDerivAt_snd).congr_fderiv (by ext <;> simp)

/-- A covector at a zero of `σ` transversal to the line in the micro-support of an inverse image
cut to `σ ≤ 0`. -/
theorem microSupport_cutClosed_of_transversal (F : DPlus k (TopCat.of E)) {σ : E × ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) {C : Closeds (TopCat.of (E × ℝ))} (hC : ∀ z : E × ℝ, z ∈ C ↔ σ z ≤ 0)
    {y : E × ℝ} (hy : σ y = 0) (hσy : fderiv ℝ σ y (0, 1) ≠ 0) {η : E × ℝ →L[ℝ] ℝ}
    (hq : (modelCovectorHomeomorph (E × ℝ)).symm (y, η) ∈ microSupport 𝓘(ℝ, E × ℝ)
      (DerivedCategory.Plus.ι.obj ((cutClosedPlus k C).obj
        ((inverseImagePlus k (lineProj E)).obj F)))) :
    ∃ ξ : E →L[ℝ] ℝ, (modelCovectorHomeomorph E).symm (y.1, ξ) ∈
        microSupport 𝓘(ℝ, E) (DerivedCategory.Plus.ι.obj F) ∧
      ∃ a ≤ (0 : ℝ), η = ξ.comp (ContinuousLinearMap.fst ℝ E ℝ) + a • fderiv ℝ σ y := by
  obtain ⟨g, rg, b, rb, r, r', hr, hr', hg, hgd, hrgd, hrg, hb, hbd, hrbd, hrb, hb0, hg0, hgfst,
    hgσ, hrbr, hT₁, hT₂⟩ := exists_straightening hσ hy hσy
  set d := fderiv ℝ σ y
  set a := η (0, 1) / d (0, 1)
  set ξ := (η - a • d).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hη : η = ξ.comp (ContinuousLinearMap.fst ℝ E ℝ) + a • d := by
    ext
    · simp [ξ]
    · simp [ξ, a, hσy, Prod.mk_zero_zero]
  -- the straightened covector
  have hT : η.comp (fderiv ℝ g 0) =
      r • ξ.comp (ContinuousLinearMap.fst ℝ E ℝ) + (a * r') • ContinuousLinearMap.snd ℝ E ℝ := by
    conv_lhs => rw [hη]
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc,
      hT₁, hT₂, ContinuousLinearMap.comp_smul, mul_smul]
  have hTR : (fderiv ℝ g 0).comp (fderiv ℝ rg y) = ContinuousLinearMap.id ℝ (E × ℝ) := by
    have hnhds : range g ∈ 𝓝 y := hg0 ▸ hg.isOpen_range.mem_nhds (mem_range_self 0)
    have hr0 : rg y = 0 := by rw [← hg0, hrg]
    have h := (hr0.symm ▸ ((hgd.differentiable one_ne_zero) 0).hasFDerivAt :
      HasFDerivAt g (fderiv ℝ g 0) (rg y)).comp y
        ((hrgd.differentiableOn one_ne_zero).differentiableAt hnhds).hasFDerivAt
    refine h.unique ((hasFDerivAt_id y).congr_of_eventuallyEq ?_)
    filter_upwards [hnhds]
    rintro _ ⟨z, rfl⟩
    simp [hrg]
  have h₁ : (modelCovectorHomeomorph (E × ℝ)).symm ((0 : E × ℝ), η.comp (fderiv ℝ g 0)) ∈
      microSupport 𝓘(ℝ, E × ℝ) (DerivedCategory.Plus.ι.obj
        ((inverseImagePlus k (TopCat.ofHom g)).obj ((cutClosedPlus k C).obj
          ((inverseImagePlus k (lineProj E)).obj F)))) := by
    refine (mem_microSupport_inverseImagePlus_iff hg hgd hrgd hrg _ _ _).2 ?_
    rw [hg0, ContinuousLinearMap.comp_assoc, hTR, ContinuousLinearMap.comp_id]
    exact hq
  let e := (cutClosedPlusPullbackIso (TopCat.ofHom g : TopCat.of (E × ℝ) ⟶ TopCat.of (E × ℝ))
      C).app ((inverseImagePlus k (lineProj E)).obj F) ≪≫
    (cutClosedPlus k _).mapIso ((inverseImagePlusSquareIso (f := TopCat.ofHom g)
      (g := lineProj E) (f' := lineProj E) (g' := TopCat.ofHom b)
      (by ext z; exact hgfst z)).app F)
  replace h₁ := (microSupport_congr (I := 𝓘(ℝ, E × ℝ))
    (DerivedCategory.Plus.ι.mapIso e)).subset h₁
  obtain ⟨hξ, -, hpos, -⟩ := microSupport_cutClosed_inverseImage_line
    ((inverseImagePlus k (TopCat.ofHom b)).obj F) (J := ⟨Iio 0, isOpen_Iio⟩) ordConnected_Iio
    (fun z => by
      show z ∈ (C.preimage g.continuous : Closeds (TopCat.of (E × ℝ))) ↔ z.2 ∈ closure (Iio (0 : ℝ))
      rw [closure_Iio, mem_Iic]
      exact (hC (g z)).trans (hgσ z)) h₁
  refine ⟨ξ, ?_, a, ?_, hη⟩
  · have h := (mem_microSupport_inverseImagePlus_iff hb hbd hrbd hrb F (0 : E)
      ((η.comp (fderiv ℝ g 0)).comp (ContinuousLinearMap.inl ℝ E ℝ))).1 hξ
    have e : ((η.comp (fderiv ℝ g 0)).comp (ContinuousLinearMap.inl ℝ E ℝ)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ E) = ξ := by
      rw [hT]
      ext v
      simp [hr.ne']
    rw [show (b : E → E) 0 = y.1 from hb0, hrbr.fderiv] at h
    exact e ▸ h
  · by_contra ha
    have hval : η.comp (fderiv ℝ g 0) ((0 : E), (1 : ℝ)) = a * r' := by
      rw [hT]
      simp
    have h := hpos (show 0 < η.comp (fderiv ℝ g 0) ((0 : E), (1 : ℝ)) by
      rw [hval]
      exact mul_pos (not_le.1 ha) hr') (-1) (by simp)
    exact absurd h (by norm_num [modelCovectorHomeomorph])

end MicrolocalSheaf
