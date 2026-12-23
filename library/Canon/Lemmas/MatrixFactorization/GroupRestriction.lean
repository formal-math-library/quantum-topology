/-
The restriction of the acting group, compared with the pullback of factorizations.
-/
import Canon.MatrixFactorization.Equivariant.Restriction
import Canon.MatrixFactorization.Equivariant.Pullback

/-!
# The restriction of the group and the pullback

The restriction of the group along a composite is done in two steps.  Where the homomorphism forgets
copies of the Borel subgroup, the restriction is the pullback along the identity map of the space.

## Main results

* `MatrixFactorization.EquivariantHomotopyCategory.restrictGroup_comp`: the composite.
* `MatrixFactorization.EquivariantHomotopyCategory.restrictGroup_eq_pullbackHomotopy`: the
  comparison with the pullback.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ ℓ' ℓ'' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}

theorem heq_of_field_heq {A B A' B' : MixedFactorization S F} (hA : A = A') (hB : B = B')
    {a : A ⟶ B} {b : A' ⟶ B'} (h : HEq a.field b.field) : HEq a b := by
  subst hA hB
  exact heq_of_eq (Hom.ext (eq_of_heq h))

theorem restrictGroupObj_comp (X : MixedFactorization S F) (c : Fin ℓ → Fin ℓ')
    (c' : Fin ℓ' → Fin ℓ'') :
    X.restrictGroupObj (c' ∘ c) = (X.restrictGroupObj c).restrictGroupObj c' := by
  have h := Forms.reindex_reindex (fun a : Root n ℓ => a.moveTo (c a.copy)) id
    (fun a : Root n ℓ' => a.moveTo (c' a.copy)) id X.diff
  unfold restrictGroupObj
  congr 1
  exact h.symm

end EquivariantFactorization

namespace EquivariantHomotopyCategory

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}

/-- **The restriction along a composite is done in two steps.** -/
theorem restrictGroup_comp (c : Fin ℓ → Fin ℓ') (c' : Fin ℓ' → Fin ℓ'') :
    @restrictGroup _ _ _ _ _ _ S F (c' ∘ c) = restrictGroup c ⋙ restrictGroup c' := by
  have h : EquivariantFactorization.restrictGroup (S := S) (F := F) (c' ∘ c) =
      EquivariantFactorization.restrictGroup c ⋙
        EquivariantFactorization.restrictGroup (S := S.restrictGroup c) (F := F) c' :=
    Functor.hext (fun X => X.restrictGroupObj_comp c c') fun X Y f =>
      EquivariantFactorization.heq_of_field_heq (X.restrictGroupObj_comp c c')
        (Y.restrictGroupObj_comp c c') (heq_of_eq
          (Forms.reindex_reindex (fun a : Root n ℓ => a.moveTo (c a.copy)) id
            (fun a : Root n ℓ' => a.moveTo (c' a.copy)) id f.field).symm)
  exact CategoryTheory.Quotient.lift_unique' _ _ _
    (congrArg (· ⋙ CategoryTheory.Quotient.functor _) h)

/-- **Where copies of the Borel subgroup are forgotten, the restriction is the pullback** along the
identity map of the space, the forgotten copies acting trivially on the source. -/
theorem restrictGroup_eq_pullbackHomotopy (c : Fin ℓ ↪o Fin ℓ') :
    @restrictGroup _ _ _ _ _ _ S F c =
      (⟨id, c, fun _ h => h, fun _ _ => rfl⟩ :
        BorelSpace.Morphism (S.restrictGroup c) S).pullbackHomotopy := by
  let φ : BorelSpace.Morphism (S.restrictGroup c) S := ⟨id, c, fun _ h => h, fun _ _ => rfl⟩
  have hf {W : Type} [AddCommGroup W] [Module ℂ W] (m : Finset (Root n ℓ) → S.Point → W) :
      BorelSpace.restrictForms (S := S) c m = φ.comap m :=
    (Forms.comap_eq_reindex id (Root.mapCopy c) (Root.mapCopy_strictMono c) m).symm
  have ho (X : MixedFactorization S F) : X.restrictGroupObj c = φ.pullbackObj X := by
    have h := hf X.diff
    unfold EquivariantFactorization.restrictGroupObj BorelSpace.Morphism.pullbackObj
    congr 1
  have h : EquivariantFactorization.restrictGroup (S := S) (F := F) c = φ.pullback :=
    Functor.hext ho fun X Y f =>
      EquivariantFactorization.heq_of_field_heq (ho X) (ho Y) (heq_of_eq (hf f.field))
  exact CategoryTheory.Quotient.lift_unique' _ _ _
    (congrArg (· ⋙ CategoryTheory.Quotient.functor _) h)

end EquivariantHomotopyCategory

end MatrixFactorization
