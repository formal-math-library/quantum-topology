import Canon.Other.Proofs.Lemmas.Algebra.Homology.AlternatingFaces
import Canon.Other.Proofs.Lemmas.Algebra.Homology.DoubleChains
import Mathlib.Data.Finsupp.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# Double complexes of simplicial abelian groups

A complex of simplicial abelian groups gives a double complex: the alternating sums of the faces
and the maps of the complex with the sign of the simplicial degree. The free simplicial abelian
group on a simplicial set is the simplicial group of formal combinations.

## Main definitions

* `Canon.DoubleChains.ofSimplicial`
* `Canon.finsuppSimplicial`
-/

open CategoryTheory Simplicial Opposite

namespace Canon

/-- The formal combinations of the simplices of a simplicial set. -/
noncomputable def finsuppSimplicial (S : SimplexCategoryᵒᵖ ⥤ Type) :
    SimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (S.obj n →₀ ℤ)
  map f := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom fun x ↦ S.map f x)
  map_id n := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    show Finsupp.mapDomain _ x = x
    rw [show (fun a ↦ S.map (𝟙 n) a) = id from funext fun a ↦ by simp]
    exact Finsupp.mapDomain_id)
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    show Finsupp.mapDomain _ x = Finsupp.mapDomain _ (Finsupp.mapDomain _ x)
    rw [← Finsupp.mapDomain_comp]
    congr 1
    funext a
    simp)

/-- A map of simplicial sets on formal combinations. -/
noncomputable def finsuppSimplicialMap {S T : SimplexCategoryᵒᵖ ⥤ Type} (φ : S ⟶ T) :
    finsuppSimplicial S ⟶ finsuppSimplicial T where
  app n := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom fun x ↦ φ.app n x)
  naturality n n' f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
    show Finsupp.mapDomain _ (Finsupp.mapDomain _ x) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ x)
    refine Finsupp.mapDomain_comp.symm.trans (Eq.trans ?_ Finsupp.mapDomain_comp)
    exact congrArg (Finsupp.mapDomain · x) (funext fun a ↦ φ.naturality_apply f a))

namespace DoubleChains

variable (X : ℕ → SimplicialObject AddCommGrpCat.{0}) (d : ∀ j, X (j + 1) ⟶ X j)
  (hd : ∀ q j x, ((d j).app (op ⦋q⦌)).hom (((d (j + 1)).app (op ⦋q⦌)).hom x) = 0)

/-- The double complex of a complex of simplicial abelian groups. -/
noncomputable def ofSimplicial : DoubleChains fun q j ↦ (X j) _⦋q⦌ where
  d₁ q j := faceBoundary (X j) q
  d₂ q j := (-1 : ℤ) ^ q • ((d j).app (op ⦋q⦌)).hom
  d₁_d₁ _ j x := faceBoundary_faceBoundary (X j) x
  d₂_d₂ q j x := by simp [map_zsmul, hd]
  anticomm q j x := by
    show faceBoundary _ q ((-1 : ℤ) ^ (q + 1) • _) + (-1 : ℤ) ^ q • _ = 0
    rw [map_zsmul, faceBoundary_app]
    rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

theorem mem_cycles₂_ofSimplicial {q j : ℕ} {x : (X (j + 1)) _⦋q⦌} :
    x ∈ (ofSimplicial X d hd).cycles₂ q (j + 1) ↔ ((d j).app (op ⦋q⦌)).hom x = 0 := by
  show (-1 : ℤ) ^ q • ((d j).app (op ⦋q⦌)).hom x = 0 ↔ _
  rcases neg_one_pow_eq_or ℤ q with h | h <;> simp [h]

theorem mem_range_d₂_ofSimplicial {q j : ℕ} {x : (X j) _⦋q⦌} :
    x ∈ ((ofSimplicial X d hd).d₂ q j).range ↔ x ∈ ((d j).app (op ⦋q⦌)).hom.range := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(-1 : ℤ) ^ q • y, map_zsmul _ _ y⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(-1 : ℤ) ^ q • y, ?_⟩
    show (-1 : ℤ) ^ q • ((d j).app (op ⦋q⦌)).hom ((-1 : ℤ) ^ q • y) = _
    rw [map_zsmul, smul_smul, ← mul_pow]
    simp

variable {X} {Y : ℕ → SimplicialObject AddCommGrpCat.{0}} (d' : ∀ j, Y (j + 1) ⟶ Y j)
  (hd' : ∀ q j x, ((d' j).app (op ⦋q⦌)).hom (((d' (j + 1)).app (op ⦋q⦌)).hom x) = 0)

/-- Maps of complexes of simplicial groups commute with the total differentials. -/
theorem total_ofSimplicial_map (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ q j x, ((d' j).app (op ⦋q⦌)).hom (((f (j + 1)).app (op ⦋q⦌)).hom x) =
      ((f j).app (op ⦋q⦌)).hom (((d j).app (op ⦋q⦌)).hom x)) (x : ∀ q j, (X j) _⦋q⦌) :
    (ofSimplicial Y d' hd').total (fun q j ↦ ((f j).app (op ⦋q⦌)).hom (x q j)) =
      fun q j ↦ ((f j).app (op ⦋q⦌)).hom ((ofSimplicial X d hd).total x q j) := by
  funext q j
  simp only [total_apply, map_add]
  congr 1
  · exact faceBoundary_app (f j) _
  · show (-1 : ℤ) ^ q • _ = ((f j).app _).hom ((-1 : ℤ) ^ q • _)
    rw [map_zsmul, hf]

end DoubleChains

end Canon
