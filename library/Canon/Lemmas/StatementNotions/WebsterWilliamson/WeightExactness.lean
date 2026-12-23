import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ComparedWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.SpectralMaps
import Canon.StatementNotions.WebsterWilliamson.WeilWeights
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The homology of the parts of a given weight

The part of weight `v` is a left exact functor of the representations of the Weil group. It also
preserves the cokernels of maps between representations that are spanned by the generalised
eigenvectors of the geometric Frobenius automorphism. So for complexes of such representations it
commutes with homology.

## Main definitions and results

* `WebsterWilliamson.IsSpanned V`: the representation `V` is the sum of the generalised eigenspaces.
* `WebsterWilliamson.nonempty_homology_weightFunctor_iso`: the homology of the parts of weight `v`.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace WebsterWilliamson

variable {K : Type} [Field K] {V W : Rep.{1} K (Multiplicative ℤ)}

/-- The representation is the sum of the generalised eigenspaces of the geometric Frobenius
automorphism. -/
def IsSpanned (V : Rep.{1} K (Multiplicative ℤ)) : Prop :=
  ⨆ α, Module.End.maxGenEigenspace (V.ρ (.ofAdd 1)) α = ⊤

variable [CharZero K] {q : ℕ} {v : ℤ}

/-- The elements of weight `v` in the image of a spanned representation are images of elements of
weight `v`. -/
theorem IsSpanned.exists_mem_weightEigenspace (hV : IsSpanned V) (f : V ⟶ W) {x : V}
    (hx : f.hom x ∈ weightEigenspace q v W) : ∃ y ∈ weightEigenspace q v V, f.hom y = f.hom x := by
  let Ω : Set K := {α | IsWeilNumber q v α}
  let t : Module.End K V := V.ρ (.ofAdd 1)
  let t' : Module.End K W := W.ρ (.ofAdd 1)
  have h : spectralPart Ω t ⊔ spectralPart Ωᶜ t = ⊤ := by
    rw [spectralPart, spectralPart, ← iSup_union, Set.union_compl_self, iSup_univ]
    exact hV
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : x ∈ _)
  have h₁ : f.hom z ∈ spectralPart Ω t' := by
    have := Submodule.sub_mem _ hx (apply_mem_weightEigenspace f y hy)
    rwa [map_add, add_sub_cancel_left] at this
  have h₂ : f.hom z ∈ spectralPart Ωᶜ t' :=
    map_mem_spectralPart Ωᶜ (f := f.hom.toLinearMap) (fun x ↦ Rep.hom_comm_apply f _ x) z hz
  have h₃ := Submodule.disjoint_def.1 (t'.independent_maxGenEigenspace.disjoint_biSup_biSup
    disjoint_compl_right) _ h₁ h₂
  exact ⟨y, hy, by rw [map_add, h₃, add_zero]⟩

omit [CharZero K] in
theorem mem_maxGenEigenspace_of_injective (f : V ⟶ W) (hf : Function.Injective f.hom) {α : K}
    {x : V} (hx : f.hom x ∈ Module.End.maxGenEigenspace (W.ρ (.ofAdd 1)) α) :
    x ∈ Module.End.maxGenEigenspace (V.ρ (.ofAdd 1)) α := by
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  have h : (W.ρ (.ofAdd 1) - α • 1) ∘ₗ f.hom.toLinearMap =
      f.hom.toLinearMap ∘ₗ (V.ρ (.ofAdd 1) - α • 1) := LinearMap.ext fun y ↦ by
    simp [Rep.hom_comm_apply]
  exact ⟨n, hf ((congr($(Module.End.commute_pow_left_of_commute h n) x).symm.trans hn).trans
    (map_zero f.hom).symm)⟩

omit [CharZero K] in
theorem exists_of_exact {S : ShortComplex (Rep.{1} K (Multiplicative ℤ))} (hS : S.Exact) (x : S.X₂)
    (hx : S.g.hom x = 0) : ∃ y, S.f.hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (hS.map (forget₂ _ (ModuleCat.{1} K))) x hx

/-- The elements of weight `v` of a subrepresentation. -/
theorem exists_mem_weightEigenspace_of_shortExact
    {S : ShortComplex (Rep.{1} K (Multiplicative ℤ))} (hS : S.ShortExact) {x : S.X₂}
    (hx : x ∈ weightEigenspace q v S.X₂) (h : S.g.hom x = 0) :
    ∃ y ∈ weightEigenspace q v S.X₁, S.f.hom y = x := by
  rw [weightEigenspace, iSup_subtype', Submodule.mem_iSup_iff_exists_finsupp] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have h₀ (α : {α : K // IsWeilNumber q v α}) : S.g.hom (z α) ∈
      Module.End.maxGenEigenspace (S.X₃.ρ (.ofAdd 1)) α.1 :=
    map_maxGenEigenspace_le (φ := S.X₂.ρ (.ofAdd 1)) S.g.hom.toLinearMap
      (S.g.hom.isIntertwining' _) α.1 (Submodule.mem_map_of_mem (hz α))
  have h₁ := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    ((Module.End.independent_maxGenEigenspace (S.X₃.ρ (.ofAdd 1))).comp Subtype.val_injective)
    z.support (fun α ↦ S.g.hom (z α)) (fun α _ ↦ h₀ α) (by rw [← map_sum]; exact h)
  have h₂ α : S.g.hom (z α) = 0 := by
    by_cases hα : α ∈ z.support
    · exact h₁ α hα
    · rw [Finsupp.notMem_support_iff.1 hα, map_zero]
  choose y hy using fun α ↦ exists_of_exact hS.exact (z α) (h₂ α)
  refine ⟨∑ α ∈ z.support, y α, Submodule.sum_mem _ fun α _ ↦ ?_, by simp [hy, Finsupp.sum]⟩
  refine Submodule.mem_iSup_of_mem α.1 (Submodule.mem_iSup_of_mem α.2 ?_)
  exact mem_maxGenEigenspace_of_injective S.f ((Rep.mono_iff_injective _).1 hS.mono_f)
    (hy α ▸ hz α)

variable (q v)

instance : PreservesFiniteLimits (weightFunctor q v : Rep.{1} K (Multiplicative ℤ) ⥤ _) := by
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS ↦ ⟨?_, ?_⟩
  · refine (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ?_
    obtain ⟨y, hy, h⟩ := exists_mem_weightEigenspace_of_shortExact hS x.2 (congrArg Subtype.val hx)
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  · refine (ModuleCat.mono_iff_injective _).2 fun x y h ↦ Subtype.ext ?_
    exact (Rep.mono_iff_injective _).1 hS.mono_f (congrArg Subtype.val h)

/-- The part of weight `v` preserves cokernels of maps between spanned representations. -/
theorem preservesColimit_weightFunctor (f : V ⟶ W) (hV : IsSpanned V) (hW : IsSpanned W) :
    PreservesColimit (parallelPair f 0) (weightFunctor q v) := by
  refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f) ?_
  refine (CokernelCofork.isColimitMapCoconeEquiv _ _).2 ?_
  let S := (ShortComplex.mk _ _ (cokernel.condition f)).map (weightFunctor q v)
  have hS : S.Exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ by
    obtain ⟨y, hy⟩ := exists_of_exact (ShortComplex.exact_cokernel f) x.1 (congrArg Subtype.val hx)
    obtain ⟨z, hz, h⟩ := hV.exists_mem_weightEigenspace f (x := y) (hy ▸ x.2)
    exact ⟨⟨z, hz⟩, Subtype.ext (h.trans hy)⟩
  have : Epi S.g := (ModuleCat.epi_iff_surjective _).2 fun x ↦ by
    obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective (cokernel.π f)).1 inferInstance x.1
    obtain ⟨z, hz, h⟩ := hW.exists_mem_weightEigenspace (cokernel.π f) (x := y) (hy ▸ x.2)
    exact ⟨⟨z, hz⟩, Subtype.ext (h.trans hy)⟩
  exact hS.gIsCokernel

/-- **The homology of the parts of weight `v`** of a complex of spanned representations. -/
theorem nonempty_homology_weightFunctor_iso
    (M : CochainComplex (Rep.{1} K (Multiplicative ℤ)) ℤ) (hM : ∀ i, IsSpanned (M.X i)) (i : ℤ) :
    Nonempty ((((weightFunctor q v).mapHomologicalComplex _).obj M).homology i ≅
      (weightFunctor q v).obj (M.homology i)) := by
  have : (weightFunctor q v).PreservesRightHomologyOf (M.sc i) := ⟨fun h ↦ 
    ⟨preservesColimit_weightFunctor q v _ (hM _) (hM _), inferInstance⟩⟩
  exact ⟨(M.sc i).mapHomologyIso' (weightFunctor q v)⟩

end WebsterWilliamson
