/-
Local trivialisations of vector bundles of finite rank from families of continuous sections.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.Basic

/-!
# Local trivialisations from continuous sections

A family of linear isomorphisms from one fibre of a vector bundle of finite rank with the fibres
over an open set, under which every fixed vector becomes a continuous section, is a homeomorphism
of the product of the open set with the fibre onto the part of the total space over it.

## Main results

* `Bundle.isHomeomorph_of_continuous_sections`: the statement above.
-/

namespace Bundle

variable {M : Type*} [TopologicalSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℂ F E]

/-- Linear isomorphisms `φ x : E x₀ ≃ E x` for `x` in `U`, which take each vector to a continuous
section, trivialise the bundle over `U`: `(x, v) ↦ φ x v` is a homeomorphism of `U × E x₀` onto
the preimage of `U` in the total space. -/
theorem isHomeomorph_of_continuous_sections {x₀ : M} {U : Set M}
    (φ : ∀ x : U, E x₀ ≃ₗ[ℂ] E x) (h : ∀ v, Continuous fun x : U => (⟨x, φ x v⟩ : TotalSpace F E)) :
    IsHomeomorph fun q : U × E x₀ =>
      (⟨⟨q.1, φ q.1 q.2⟩, q.1.2⟩ : ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace F E))) := by
  let L := (trivializationAt F E x₀).continuousLinearEquivAt ℂ x₀
    (mem_baseSet_trivializationAt F E x₀)
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let e : M → Trivialization F (π F E) := trivializationAt F E
  let g : M → U → (F →L[ℂ] F) := fun x₁ x => LinearMap.toContinuousLinearMap
    ((e x₁).linearMapAt ℂ x.1 ∘ₗ (φ x).toLinearMap ∘ₗ L.symm.toLinearEquiv.toLinearMap)
  have hgc : ∀ x₁, ContinuousOn (g x₁) {x | x.1 ∈ (e x₁).baseSet} := fun x₁ => by
    refine continuousOn_clm_apply.2 fun w => ?_
    refine (continuous_snd.comp_continuousOn ((e x₁).continuousOn.comp
      (h (L.symm w)).continuousOn fun x hx => (e x₁).mem_source.2 hx)).congr fun x hx => ?_
    simp only [g, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, Function.comp_apply, Trivialization.coe_linearMapAt_of_mem _ hx]
    rfl
  have hval : ∀ x₁ (x : U), x.1 ∈ (e x₁).baseSet → ∀ v,
      g x₁ x (L v) = (e x₁ ⟨x.1, φ x v⟩).2 := fun x₁ x hx v => by
    simp only [g, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
      Trivialization.coe_linearMapAt_of_mem _ hx]
    exact congrArg (fun u => (e x₁ ⟨x.1, φ x u⟩).2) (L.symm_apply_apply v)
  have hunit : ∀ x₁ (x : U), x.1 ∈ (e x₁).baseSet → IsUnit (g x₁ x) := fun x₁ x hx =>
    ⟨(((L.symm.toLinearEquiv.trans (φ x)).trans
        ((e x₁).linearEquivAt ℂ x.1 hx)).toContinuousLinearEquiv).toUnit,
      ContinuousLinearMap.ext fun w => by
        simp [g, Trivialization.coe_linearMapAt_of_mem _ hx]
        rfl⟩
  let Φ : U × E x₀ ≃ ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace F E)) :=
    { toFun := fun q => ⟨⟨q.1, φ q.1 q.2⟩, q.1.2⟩
      invFun := fun p => (⟨p.1.proj, p.2⟩, (φ ⟨p.1.proj, p.2⟩).symm p.1.snd)
      left_inv := fun q => Prod.ext rfl ((φ q.1).symm_apply_apply q.2)
      right_inv := fun p => Subtype.ext (congrArg (TotalSpace.mk p.1.proj)
        ((φ ⟨p.1.proj, p.2⟩).apply_symm_apply p.1.snd)) }
  have hto : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q₀ =>
      (FiberBundle.continuousAt_totalSpace F _).2
        ⟨(continuous_subtype_val.comp continuous_fst).continuousAt, ?_⟩) _
    set x₁ := q₀.1.1
    have hn : {q : U × E x₀ | q.1.1 ∈ (e x₁).baseSet} ∈ nhds q₀ :=
      ((e x₁).open_baseSet.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds
        (mem_baseSet_trivializationAt F E x₁)
    refine ((((hgc x₁).comp continuousOn_fst fun q hq => hq).clm_apply
      (L.continuous.comp continuous_snd).continuousOn).congr fun q hq => ?_).continuousAt hn
    exact (hval x₁ q.1 hq q.2).symm
  have hinv : Continuous Φ.symm := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    set x₁ := p₀.1.proj
    let W : Set ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace F E)) :=
      {p | p.1.proj ∈ (e x₁).baseSet}
    have hpr : Continuous fun p : ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace F E)) =>
        (⟨p.1.proj, p.2⟩ : U) :=
      Continuous.subtype_mk ((FiberBundle.continuous_proj F E).comp continuous_subtype_val) _
    have hW : W ∈ nhds p₀ := ((e x₁).open_baseSet.preimage
      (continuous_subtype_val.comp hpr)).mem_nhds (mem_baseSet_trivializationAt F E x₁)
    refine hpr.continuousAt.prodMk ?_
    have hgi : ContinuousOn (fun p : ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace F E)) =>
        Ring.inverse (g x₁ ⟨p.1.proj, p.2⟩)) W := fun p hp =>
      ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) (x := p) (s := W)
        (f := fun p : ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace F E)) =>
          g x₁ ⟨p.1.proj, p.2⟩)
        (NormedRing.inverse_continuousAt (hunit x₁ ⟨p.1.proj, p.2⟩ hp).unit)
        (((hgc x₁).comp hpr.continuousOn fun q hq => hq) p hp)
    have he : ContinuousOn (fun p : ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace F E)) =>
        (e x₁ p.1).2) W :=
      continuous_snd.comp_continuousOn
        ((e x₁).continuousOn.comp continuous_subtype_val.continuousOn fun p hp =>
          (e x₁).mem_source.2 hp)
    refine ((L.symm.continuous.comp_continuousOn (hgi.clm_apply he)).congr
      fun p hp => ?_).continuousAt hW
    obtain ⟨⟨x, v⟩, rfl⟩ := Φ.surjective p
    change (φ x).symm (φ x v) = L.symm (Ring.inverse (g x₁ x) ((e x₁ ⟨x.1, φ x v⟩).2))
    rw [LinearEquiv.symm_apply_apply, ← hval x₁ x hp v, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, Ring.inverse_mul_cancel _ (hunit x₁ x hp)]
    exact (L.symm_apply_apply v).symm
  exact (Homeomorph.mk Φ hto hinv).isHomeomorph

end Bundle
