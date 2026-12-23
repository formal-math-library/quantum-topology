import Canon.Lemmas.SatakeTheory.Existence.AgreementLocus

/-!
# Distinct points of a separated scheme

Points of a separated scheme of finite type over a domain that are not equal are disjoint over a
localisation, and they stay distinct after injective maps to reduced algebras.

## Main results

* `SatakeTheory.exists_liesOffGraphs_of_ne`, `SatakeTheory.liesOffGraphs_of_ne`
* `SatakeTheory.testPoint_eq_of_injective`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

/-- Points that agree after an injective map of reduced algebras agree. -/
theorem testPoint_eq_of_injective {A B : CommAlgCat.{u} k} (hA : _root_.IsReduced A)
    (hB : _root_.IsReduced B) {f : A ⟶ B} (hf : Function.Injective f.hom) {x y : testScheme A ⟶ X}
    (h : testHom f ≫ x = testHom f ≫ y) : x = y := by
  obtain ⟨t, ht⟩ := exists_finset_agree x y
  have h₁ : testHom (𝟙 A) = 𝟙 (testScheme A) := (algSpec (CommRingCat.of k)).map_id _
  have h₂ := (ht A (𝟙 A) hA).1.2 fun a ha => hf (((ht B f hB).1.1 h a ha).trans (map_zero _).symm)
  rwa [h₁, Category.id_comp, Category.id_comp] at h₂

/-- Distinct points over a domain are disjoint over a localisation. -/
theorem exists_liesOffGraphs_of_ne {A : CommAlgCat.{u} k} [IsDomain A] {x y : testScheme A ⟶ X}
    (h : x ≠ y) : ∃ a : A, a ≠ 0 ∧ ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B), _root_.IsReduced B →
      IsUnit (f.hom a) → LiesOffGraphs (fun _ : PUnit.{1} => (testHom f ≫ x).left) (𝟙 _)
        (testHom f ≫ y).left := by
  obtain ⟨t, ht⟩ := exists_finset_agree x y
  have h₁ : testHom (𝟙 A) = 𝟙 (testScheme A) := (algSpec (CommRingCat.of k)).map_id _
  have h₂ := (ht A (𝟙 A) inferInstance).1
  rw [h₁, Category.id_comp, Category.id_comp] at h₂
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ t, a ≠ 0 := by
    by_contra! h'
    exact h (h₂.2 h')
  exact ⟨a, ha', fun B f hB hu => (ht B f hB).2.2
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨a, ha, rfl⟩) hu)⟩

/-- Distinct points over a field are disjoint. -/
theorem liesOffGraphs_of_ne {A : CommAlgCat.{u} k} (hA : IsField A) {x y : testScheme A ⟶ X}
    (h : x ≠ y) : LiesOffGraphs (fun _ : PUnit.{1} => x.left) (𝟙 _) y.left := by
  have := hA.isDomain
  obtain ⟨a, ha, h'⟩ := exists_liesOffGraphs_of_ne h
  have h₁ : testHom (𝟙 A) = 𝟙 (testScheme A) := (algSpec (CommRingCat.of k)).map_id _
  obtain ⟨b, hb⟩ := hA.mul_inv_cancel ha
  have := h' A (𝟙 A) inferInstance (.of_mul_eq_one b hb)
  rwa [h₁, Category.id_comp, Category.id_comp] at this

end SatakeTheory
