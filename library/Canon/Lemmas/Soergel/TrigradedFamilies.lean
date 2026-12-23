/-
Triply graded complexes and families of cochain complexes.
-/
import Canon.Lemmas.Checks.Soergel.TrigradedCategory

/-!
# Triply graded complexes as families of cochain complexes

The differential of a triply graded complex keeps the first two degrees.  So the complex consists of
one cochain complex for each value of these.

## Main results

* `Soergel.TrigradedComplex.exists_cochains`: every family of cochain complexes occurs.
* `Soergel.TrigradedComplex.existsUnique_linearEquiv`: the family determines the triply graded
  complex, up to exactly one isomorphism.
-/

open CategoryTheory Checks.Hochschild Trigraded DirectSum

noncomputable section

namespace Soergel.TrigradedComplex

variable {k : Type} [CommRing k]

/-- **Every family of cochain complexes**, indexed by the first two degrees, is that of a triply
graded complex: the parts are the terms, with their differentials. -/
theorem exists_cochains (K : ℤ → ℤ → CochainComplex (ModuleCat.{0} k) ℤ) :
    ∃ (C : TrigradedComplex k) (e : ∀ a j b, C.piece a j b ≃ₗ[k] (K a j).X b),
      ∀ a j b (z : C.piece a j b),
        e a j (b + 1) ⟨C.d z, C.d_mem a j b z z.2⟩ = (K a j).d b (b + 1) (e a j b z) := by
  let F (p : ℤ × ℤ) := K p.1 p.2
  refine ⟨(ofFamily F).complex, fun a j b => (familyTermIso F (a, j) b).symm.toLinearEquiv,
    fun a j b z => ?_⟩
  have h : (cochainComplex (ofFamily F) (a, j)).d b (b + 1) z =
      ⟨(ofFamily F).complex.d z.1, (ofFamily F).complex.d_mem a j b z z.2⟩ :=
    termIncl_injective (ofFamily F) (a, j) (b + 1) (termIncl_d (ofFamily F) (a, j) b z)
  exact (congrArg ((familyTermIso F (a, j) (b + 1)).inv : _ → (K a j).X (b + 1)) h).symm.trans
    (ConcreteCategory.congr_hom ((familyIso F (a, j)).inv.comm b (b + 1)) z).symm

/-- **The parts determine the complex**: isomorphisms of the parts of two triply graded complexes
that commute with the differentials are those of exactly one isomorphism. -/
theorem existsUnique_linearEquiv (C C' : TrigradedComplex k)
    (e : ∀ a j b, C.piece a j b ≃ₗ[k] C'.piece a j b)
    (he : ∀ a j b (z : C.piece a j b),
      (e a j (b + 1) ⟨C.d z, C.d_mem a j b z z.2⟩ : C') = C'.d (e a j b z)) :
    ∃! φ : C ≃ₗ[k] C', (∀ z, φ (C.d z) = C'.d (φ z)) ∧
      ∀ a j b (z : C.piece a j b), φ z = e a j b z := by
  classical
  let P (t : ℤ × ℤ × ℤ) := C.piece t.1 t.2.1 t.2.2
  let P' (t : ℤ × ℤ × ℤ) := C'.piece t.1 t.2.1 t.2.2
  let φ : C ≃ₗ[k] C' := (LinearEquiv.ofBijective (coeLinearMap P) C.isInternal).symm ≪≫ₗ
    DFinsupp.mapRange.linearEquiv (fun t : ℤ × ℤ × ℤ => e t.1 t.2.1 t.2.2) ≪≫ₗ
      LinearEquiv.ofBijective (coeLinearMap P') C'.isInternal
  have hφ a j b (z : C.piece a j b) : φ z = e a j b z := by
    have h : (LinearEquiv.ofBijective (coeLinearMap P) C.isInternal).symm z =
        lof k _ (fun t => P t) (a, j, b) z :=
      (LinearEquiv.symm_apply_eq _).2 (coeLinearMap_lof P (a, j, b) z).symm
    change coeLinearMap P' (DFinsupp.mapRange.linearMap (fun t : ℤ × ℤ × ℤ =>
      (e t.1 t.2.1 t.2.2).toLinearMap) ((LinearEquiv.ofBijective (coeLinearMap P)
        C.isInternal).symm z)) = _
    rw [h]
    exact (congrArg (coeLinearMap P') (DFinsupp.mapRange_single
      (hf := fun t => map_zero (e t.1 t.2.1 t.2.2)))).trans
        (coeLinearMap_lof P' (a, j, b) (e a j b z))
  refine ⟨φ, ⟨fun z => ?_, hφ⟩, fun ψ hψ => LinearEquiv.toLinearMap_injective
    (Internal.ext_of_isInternal _ C.isInternal fun t z hz => ?_)⟩
  · exact LinearMap.congr_fun (f := φ.toLinearMap ∘ₗ C.d) (g := C'.d ∘ₗ φ.toLinearMap)
      (Internal.ext_of_isInternal _ C.isInternal fun t z hz =>
        (hφ _ _ _ ⟨C.d z, C.d_mem _ _ _ z hz⟩).trans ((he _ _ _ ⟨z, hz⟩).trans
          (congrArg C'.d (hφ _ _ _ ⟨z, hz⟩).symm))) z
  · exact (hψ.2 _ _ _ ⟨z, hz⟩).trans (hφ _ _ _ ⟨z, hz⟩).symm

end Soergel.TrigradedComplex

end
