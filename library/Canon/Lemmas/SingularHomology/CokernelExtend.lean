/-
Cokernels of monomorphisms of complexes and extension of the degrees by zero.
-/
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Cokernels of monomorphisms of complexes and extension of the degrees

For a monomorphism `f : K ⟶ L` of homological complexes in an abelian category and an embedding
of complex shapes, such as the embedding of the degrees `ℕ` into the degrees `ℤ`, the extension
of `f` by zero is again a monomorphism, its cokernel is the extension by zero of the cokernel of
`f`, and the homology of the cokernel does not change.

## Main definitions

* `HomologicalComplex.cokernelExtendMapIso`: the cokernel of the extension is the extension of
  the cokernel.
* `HomologicalComplex.homologyCokernelExtendMapIso`: the homology of the cokernel of the
  extension, in a degree which comes from the smaller shape, is the homology of the cokernel.

## Main results

* `HomologicalComplex.extendCokernelShortComplex_shortExact`: the extension by zero of the
  sequence `0 → K → L → L / K → 0` is exact.
* `HomologicalComplex.isZero_cokernel_extendMap_X`: the cokernel of the extension vanishes in
  the degrees which are added.
-/

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- The short complex `K → L → L / K` of a morphism of complexes. -/
noncomputable abbrev cokernelShortComplex {K L : HomologicalComplex C c} (f : K ⟶ L) :
    ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk f (cokernel.π f) (cokernel.condition f)

/-- The sequence `0 → K → L → L / K → 0` of a monomorphism of complexes is exact. -/
theorem cokernelShortComplex_shortExact {K L : HomologicalComplex C c} (f : K ⟶ L) [Mono f] :
    (cokernelShortComplex f).ShortExact :=
  { exact := ShortComplex.exact_cokernel f }

section Extend

variable {ι' : Type*} {c' : ComplexShape ι'} (e : c.Embedding c') {K L : HomologicalComplex C c}
  (f : K ⟶ L)

/-- The extension by zero of the sequence `K → L → L / K` to a larger set of degrees. -/
noncomputable abbrev extendCokernelShortComplex : ShortComplex (HomologicalComplex C c') :=
  ShortComplex.mk (extendMap f e) (extendMap (cokernel.π f) e)
    (by rw [← extendMap_comp, cokernel.condition, extendMap_zero])

/-- The extension by zero of the sequence `0 → K → L → L / K → 0` of a monomorphism of complexes
is exact. -/
theorem extendCokernelShortComplex_shortExact [Mono f] :
    (extendCokernelShortComplex e f).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun i' => ?_
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    have h := (shortExact_iff_degreewise_shortExact _).1 (cokernelShortComplex_shortExact f) i
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (extendXIso K e hi).symm
      (extendXIso L e hi).symm (extendXIso (cokernel f) e hi).symm ?_ ?_) h
    · change (extendXIso K e hi).inv ≫ (extendMap f e).f i' = f.f i ≫ (extendXIso L e hi).inv
      rw [extendMap_f f e hi, Iso.inv_hom_id_assoc]
    · change (extendXIso L e hi).inv ≫ (extendMap (cokernel.π f) e).f i' =
        (cokernel.π f).f i ≫ (extendXIso (cokernel f) e hi).inv
      rw [extendMap_f (cokernel.π f) e hi, Iso.inv_hom_id_assoc]
  · have hz : ∀ M : HomologicalComplex C c, IsZero ((M.extend e).X i') := fun M =>
      M.isZero_extend_X e i' fun i hi => hi' ⟨i, hi⟩
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ (hz L)
        mono_f := ⟨fun _ _ _ => (hz K).eq_of_tgt _ _⟩
        epi_g := ⟨fun _ _ _ => (hz (cokernel f)).eq_of_src _ _⟩ }

/-- The cokernel of the extension by zero of a monomorphism of complexes is the extension by
zero of its cokernel. -/
noncomputable def cokernelExtendMapIso [Mono f] :
    cokernel (extendMap f e) ≅ (cokernel f).extend e :=
  have := (extendCokernelShortComplex_shortExact e f).epi_g
  (cokernelIsCokernel (extendMap f e)).coconePointUniqueUpToIso
    (extendCokernelShortComplex_shortExact e f).exact.gIsCokernel

/-- Extending a monomorphism of complexes by zero to a larger set of degrees does not change
the homology of its cokernel. -/
noncomputable def homologyCokernelExtendMapIso [Mono f] {j : ι} {j' : ι'} (hj : e.f j = j') :
    (cokernel (extendMap f e)).homology j' ≅ (cokernel f).homology j :=
  (homologyFunctor C c' j').mapIso (cokernelExtendMapIso e f) ≪≫
    (cokernel f).extendHomologyIso e hj

/-- The cokernel of the extension by zero of a morphism of complexes vanishes in the degrees
which are added. -/
theorem isZero_cokernel_extendMap_X (i' : ι') (hi' : ∀ i, e.f i ≠ i') :
    IsZero ((cokernel (extendMap f e)).X i') := by
  have hepi : Epi ((cokernel.π (extendMap f e)).f i') := inferInstance
  exact IsZero.of_epi_eq_zero ((cokernel.π (extendMap f e)).f i')
    ((L.isZero_extend_X e i' hi').eq_of_src _ _)

end Extend

end HomologicalComplex
