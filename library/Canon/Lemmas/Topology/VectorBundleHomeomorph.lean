/-
A fibrewise linear isomorphism of vector bundles of finite rank is a homeomorphism.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.VectorBundle.Basic

/-!
# Fibrewise isomorphisms of vector bundles

A continuous map between the total spaces of two real vector bundles of finite rank over the
same base that covers the identity and is a linear isomorphism on every fibre is a
homeomorphism.  In local trivializations the map is a family of invertible linear maps that
depends continuously on the point of the base, and so does the family of the inverses, because
inversion is continuous on the invertible linear maps of a space of finite dimension.

## Main results

* `Bundle.isHomeomorph_of_bijective_linear`: the map of total spaces is a homeomorphism.
-/

open Bundle Set Topology

namespace Bundle

variable {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₁ : B → Type*} [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)]
  [∀ b, TopologicalSpace (E₁ b)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁]
  {E₂ : B → Type*} [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [∀ b, TopologicalSpace (E₂ b)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂]

/-- A continuous map of vector bundles of finite rank over the same base that is a linear
isomorphism on every fibre is a homeomorphism of the total spaces. -/
theorem isHomeomorph_of_bijective_linear (φ : ∀ b, E₁ b →ₗ[ℝ] E₂ b)
    (hbij : ∀ b, Function.Bijective (φ b))
    (hcont : Continuous fun p : TotalSpace F₁ E₁ ↦ (⟨p.proj, φ p.proj p.2⟩ : TotalSpace F₂ E₂)) :
    IsHomeomorph fun p : TotalSpace F₁ E₁ ↦ (⟨p.proj, φ p.proj p.2⟩ : TotalSpace F₂ E₂) := by
  set Φ : TotalSpace F₁ E₁ → TotalSpace F₂ E₂ := fun p ↦ ⟨p.proj, φ p.proj p.2⟩ with hΦ
  let ψ : ∀ b, E₂ b → E₁ b := fun b ↦ (LinearEquiv.ofBijective (φ b) (hbij b)).symm
  let Ψ : TotalSpace F₂ E₂ → TotalSpace F₁ E₁ := fun q ↦ ⟨q.proj, ψ q.proj q.2⟩
  have hΨΦ : ∀ p, Ψ (Φ p) = p := fun p ↦ by
    obtain ⟨b, v⟩ := p
    exact congrArg (TotalSpace.mk b) ((LinearEquiv.ofBijective (φ b) (hbij b)).symm_apply_apply v)
  have hΦΨ : ∀ q, Φ (Ψ q) = q := fun q ↦ by
    obtain ⟨b, w⟩ := q
    exact congrArg (TotalSpace.mk b) ((LinearEquiv.ofBijective (φ b) (hbij b)).apply_symm_apply w)
  suffices hΨ : Continuous Ψ from
    (Homeomorph.mk ⟨Φ, Ψ, hΨΦ, hΦΨ⟩ hcont hΨ).isHomeomorph
  have : CompleteSpace F₁ := FiniteDimensional.complete ℝ F₁
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  set e₁ := trivializationAt F₁ E₁ q₀.proj with he₁
  set e₂ := trivializationAt F₂ E₂ q₀.proj with he₂
  set U : Set B := e₁.baseSet ∩ e₂.baseSet with hU
  have hUo : IsOpen U := e₁.open_baseSet.inter e₂.open_baseSet
  have hx₀ : q₀.proj ∈ U :=
    ⟨mem_baseSet_trivializationAt F₁ E₁ q₀.proj, mem_baseSet_trivializationAt F₂ E₂ q₀.proj⟩
  let L : B → F₁ →L[ℝ] F₂ := fun b ↦
    LinearMap.toContinuousLinearMap (e₂.linearMapAt ℝ b ∘ₗ φ b ∘ₗ e₁.symmₗ ℝ b)
  let K : B → F₂ →L[ℝ] F₁ := fun b ↦
    LinearMap.toContinuousLinearMap (e₁.linearMapAt ℝ b ∘ₗ
      ((LinearEquiv.ofBijective (φ b) (hbij b)).symm : E₂ b →ₗ[ℝ] E₁ b) ∘ₗ e₂.symmₗ ℝ b)
  have hKL : ∀ b ∈ U, (K b).comp (L b) = ContinuousLinearMap.id ℝ F₁ := fun b hb ↦ by
    ext a
    simp only [K, L, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [e₂.symmₗ_linearMapAt hb.2]
    erw [(LinearEquiv.ofBijective (φ b) (hbij b)).symm_apply_apply]
    exact e₁.linearMapAt_symmₗ hb.1 a
  have hLK : ∀ b ∈ U, (L b).comp (K b) = ContinuousLinearMap.id ℝ F₂ := fun b hb ↦ by
    ext a
    simp only [K, L, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [e₁.symmₗ_linearMapAt hb.1]
    erw [(LinearEquiv.ofBijective (φ b) (hbij b)).apply_symm_apply]
    exact e₂.linearMapAt_symmₗ hb.2 a
  have hLc : ContinuousOn L U := by
    rw [continuousOn_clm_apply]
    intro a
    have h : ContinuousOn (fun b ↦ (e₂ (Φ (TotalSpace.mk' F₁ b (e₁.symm b a)))).2) U := by
      refine (e₂.continuousOn.comp (hcont.comp_continuousOn (e₁.continuousOn_symm.comp
        (Continuous.prodMk_left a).continuousOn fun b hb ↦ ?_)) fun b hb ↦ ?_).snd
      · exact mk_mem_prod hb.1 (mem_univ a)
      · exact e₂.mem_source.2 hb.2
    refine h.congr fun b hb ↦ ?_
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    rw [e₂.coe_linearMapAt_of_mem hb.2, e₁.symmₗ_apply hb.1]
  have hKc : ContinuousOn K U := by
    let T : B → F₁ →L[ℝ] F₁ := fun b ↦ (K q₀.proj).comp (L b)
    have hTc : ContinuousOn T U := continuousOn_const.clm_comp hLc
    have hT : ∀ b ∈ U, ∃ u : (F₁ →L[ℝ] F₁)ˣ, (u : F₁ →L[ℝ] F₁) = T b ∧
        ((u⁻¹ : (F₁ →L[ℝ] F₁)ˣ) : F₁ →L[ℝ] F₁) = (K b).comp (L q₀.proj) := fun b hb ↦
      ⟨⟨T b, (K b).comp (L q₀.proj), by
          show ((K q₀.proj).comp (L b)).comp ((K b).comp (L q₀.proj)) = ContinuousLinearMap.id ℝ F₁
          rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (L b), hLK b hb,
            ContinuousLinearMap.id_comp, hKL _ hx₀], by
          show ((K b).comp (L q₀.proj)).comp ((K q₀.proj).comp (L b)) = ContinuousLinearMap.id ℝ F₁
          rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (L q₀.proj),
            hLK _ hx₀, ContinuousLinearMap.id_comp, hKL b hb]⟩, rfl, rfl⟩
    have hinv : ContinuousOn (fun b ↦ Ring.inverse (T b)) U := fun b hb ↦ by
      obtain ⟨u, hu, -⟩ := hT b hb
      have h := NormedRing.inverse_continuousAt u
      rw [hu] at h
      exact h.comp_continuousWithinAt (hTc b hb)
    refine (hinv.clm_comp (continuousOn_const (c := K q₀.proj))).congr fun b hb ↦ ?_
    obtain ⟨u, hu, hu'⟩ := hT b hb
    show K b = (Ring.inverse (T b)).comp (K q₀.proj)
    rw [← hu, Ring.inverse_unit, hu', ContinuousLinearMap.comp_assoc, hLK _ hx₀,
      ContinuousLinearMap.comp_id]
  have hS : IsOpen (TotalSpace.proj ⁻¹' U : Set (TotalSpace F₂ E₂)) :=
    hUo.preimage (FiberBundle.continuous_proj F₂ E₂)
  refine ContinuousOn.continuousAt ?_ (hS.mem_nhds hx₀)
  have h : ContinuousOn (fun q : TotalSpace F₂ E₂ ↦
      TotalSpace.mk' F₁ q.proj (e₁.symm q.proj (K q.proj (e₂ q).2)))
      (TotalSpace.proj ⁻¹' U) := by
    refine e₁.continuousOn_symm.comp (f := fun q : TotalSpace F₂ E₂ ↦
      ((q.proj, K q.proj (e₂ q).2) : B × F₁))
      ((FiberBundle.continuous_proj F₂ E₂).continuousOn.prodMk
        ((hKc.comp (FiberBundle.continuous_proj F₂ E₂).continuousOn fun q hq ↦ hq).clm_apply
          (e₂.continuousOn.mono fun q hq ↦ e₂.mem_source.2 hq.2).snd)) fun q hq ↦ ?_
    exact mk_mem_prod hq.1 (mem_univ _)
  refine h.congr fun q hq ↦ ?_
  obtain ⟨b, w⟩ := q
  refine congrArg (TotalSpace.mk b) ?_
  simp only [K, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
  have h2 : (e₂ ⟨b, w⟩).2 = e₂.linearMapAt ℝ b w := by rw [e₂.coe_linearMapAt_of_mem hq.2]
  rw [h2, e₂.symmₗ_linearMapAt hq.2, ← e₁.symmₗ_apply (R := ℝ) hq.1,
    e₁.symmₗ_linearMapAt hq.1]
  rfl

end Bundle
