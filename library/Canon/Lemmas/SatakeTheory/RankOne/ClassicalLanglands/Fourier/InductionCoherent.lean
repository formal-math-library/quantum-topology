import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InductionAffine

/-!
# Induced D-modules of finitely generated modules are coherent

If a quasi-coherent module has finitely generated sections on an affine open then so does the
induced D-module, the classes of `1 ⊗ m` for generators `m` generating it over the operators.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] sectionsAlgebra inductionSectionsModule

omit [Smooth X.hom] in
/-- A map of quasi-coherent D-modules that is surjective on the sections over affine opens
covering the scheme is an epimorphism. -/
theorem epi_of_forall_surjective {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N)
    {ι : Type*} (U : ι → X.left.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, Function.Surjective (f.val.app (op (U i)))) : Epi f := by
  let q := cokernel.π f
  let C := cokernel f
  have hC : isQuasicoherentDModule X C := isQuasicoherentDModule_cokernel f hM hN
  have : ((forgetAction X).obj C).IsQuasicoherent := hC
  have hz : IsZero ((forgetAction X).obj C) := by
    refine Scheme.Modules.isZero_of_forall_isZeroAt fun x => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (show x ∈ (⊤ : X.left.Opens) from trivial))
    rw [Scheme.Modules.isZeroAt_iff_notMem_support (hU i) hi, Module.notMem_support_iff']
    intro z
    obtain ⟨y, hy⟩ := app_surjective_of_epi (hU i) q hN hC z
    obtain ⟨w, rfl⟩ := h i y
    refine ⟨1, fun hp => (hU i).primeIdealOf ⟨x, hi⟩ |>.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hp isUnit_one), ?_⟩
    rw [one_smul, ← hy]
    exact congr(($(cokernel.condition f)).val.app (op (U i)) w)
  refine Preadditive.epi_of_isZero_cokernel f ?_
  have : (forgetAction X).Faithful :=
    have : (forgetAction X ⋙ Scheme.Modules.toAbSheaf (X := X.left)).Faithful :=
      inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).Faithful
    Functor.Faithful.of_comp _ (Scheme.Modules.toAbSheaf (X := X.left))
  rw [IsZero.iff_id_eq_zero] at hz ⊢
  apply (forgetAction X).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact hz

end SatakeTheory.RankOne.ClassicalLanglands

end
