import Canon.Lemmas.CategoryTheory.Monoidal.TensorTuple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Fintype.Pi

/-!
# Functors that agree on parts

Suppose that the values of two functors at each object are the sums of their values at parts of the
object.  If the functors agree on the parts, they agree.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_of_parts`: functors that agree on parts.
* `SatakeTheory.MainEquivalence.sum_tensorTupleMap`: tensor products of sums.
-/

open CategoryTheory Limits MonoidalCategory

namespace SatakeTheory.MainEquivalence

section Parts

variable {𝒜 𝒰 : Type*} [Category* 𝒜] [Category* 𝒰] [Preadditive 𝒰]

/-- The value of a functor at an object is the **sum of its values at parts** of the object. -/
def IsSumFor (F : 𝒜 ⥤ 𝒰) {X : 𝒜} {J : Type*} [Fintype J] {Y : J → 𝒜} (i : ∀ j, Y j ⟶ X)
    (p : ∀ j, X ⟶ Y j) : Prop :=
  ∑ j, F.map (p j ≫ i j) = 𝟙 _

variable {F F' : 𝒜 ⥤ 𝒰} {X : 𝒜} {J : Type*} [Fintype J] {Y : J → 𝒜} {i : ∀ j, Y j ⟶ X}
  {p : ∀ j, X ⟶ Y j}

/-- Maps from a sum are determined by the parts. -/
theorem IsSumFor.hom_ext (h : IsSumFor F i p) {Z : 𝒰} {f g : F.obj X ⟶ Z}
    (hfg : ∀ j, F.map (i j) ≫ f = F.map (i j) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [F.map_comp, Category.assoc, Category.assoc, hfg]

/-- A sum of zero objects. -/
theorem IsSumFor.isZero (h : IsSumFor F i p) (hY : ∀ j, IsZero (F.obj (Y j))) :
    IsZero (F.obj X) :=
  (IsZero.iff_id_eq_zero _).2 (h.hom_ext fun j => (hY j).eq_of_src _ _)

/-- Maps of the values at parts extend to the sums. -/
theorem IsSumFor.exists_hom (h : IsSumFor F' i p) {Q : ObjectProperty 𝒜} (hY : ∀ j, Q (Y j))
    (φ : ∀ X, F.obj X ⟶ F'.obj X) (hφ : ∀ {X X' : 𝒜}, Q X → Q X' → ∀ m : X ⟶ X',
      F.map m ≫ φ X' = φ X ≫ F'.map m) :
    ∃ Ψ : F.obj X ⟶ F'.obj X, ∀ {Z}, Q Z → ∀ m : Z ⟶ X, F.map m ≫ Ψ = φ Z ≫ F'.map m := by
  refine ⟨∑ l, F.map (p l) ≫ φ (Y l) ≫ F'.map (i l), fun {Z} hZ m => ?_⟩
  rw [← Category.comp_id (F'.map m), ← h, Preadditive.comp_sum, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← F.map_comp_assoc, reassoc_of% hφ hZ (hY l), ← F'.map_comp, ← F'.map_comp, Category.assoc]

/-- **Functors that agree on parts** agree on their sums. -/
theorem exists_iso_of_parts {Q : ObjectProperty 𝒜} (Φ : Q.ι ⋙ F ≅ Q.ι ⋙ F')
    (h : ∀ X, ∃ (J : Type) (_ : Fintype J) (Y : J → 𝒜) (i : ∀ j, Y j ⟶ X) (p : ∀ j, X ⟶ Y j),
      IsSumFor F i p ∧ IsSumFor F' i p ∧
        ∀ j, Q (Y j) ∨ IsZero (F.obj (Y j)) ∧ IsZero (F'.obj (Y j))) :
    ∃ Ψ : F ≅ F', ∀ X : Q.FullSubcategory, Ψ.hom.app X.obj = Φ.hom.app X := by
  classical
  let R : ObjectProperty 𝒜 := fun X => Q X ∨ IsZero (F.obj X) ∧ IsZero (F'.obj X)
  let φ (X : 𝒜) : F.obj X ⟶ F'.obj X := if h : Q X then Φ.hom.app ⟨X, h⟩ else 0
  let φ' (X : 𝒜) : F'.obj X ⟶ F.obj X := if h : Q X then Φ.inv.app ⟨X, h⟩ else 0
  have hφ {X X' : 𝒜} (h : R X) (h' : R X') (m : X ⟶ X') : F.map m ≫ φ X' = φ X ≫ F'.map m := by
    obtain h | h := h
    · obtain h' | h' := h'
      · simp only [φ, dif_pos h, dif_pos h']
        exact Φ.hom.naturality (Q.homMk m : (⟨X, h⟩ : Q.FullSubcategory) ⟶ ⟨X', h'⟩)
      · exact h'.2.eq_of_tgt _ _
    · exact h.1.eq_of_src _ _
  have hφ' {X X' : 𝒜} (h : R X) (h' : R X') (m : X ⟶ X') :
      F'.map m ≫ φ' X' = φ' X ≫ F.map m := by
    obtain h | h := h
    · obtain h' | h' := h'
      · simp only [φ', dif_pos h, dif_pos h']
        exact Φ.inv.naturality (Q.homMk m : (⟨X, h⟩ : Q.FullSubcategory) ⟶ ⟨X', h'⟩)
      · exact h'.1.eq_of_tgt _ _
    · exact h.2.eq_of_src _ _
  have h₁ {X : 𝒜} (h : R X) : φ X ≫ φ' X = 𝟙 _ := by
    obtain h | h := h
    · simp only [φ, φ', dif_pos h]
      exact Φ.hom_inv_id_app _
    · exact h.1.eq_of_src _ _
  have h₂ {X : 𝒜} (h : R X) : φ' X ≫ φ X = 𝟙 _ := by
    obtain h | h := h
    · simp only [φ, φ', dif_pos h]
      exact Φ.inv_hom_id_app _
    · exact h.2.eq_of_src _ _
  choose J _ Y i p hF hF' hY using h
  choose Ψ hΨ using fun X => (hF' X).exists_hom (hY X) φ hφ
  choose Ψ' hΨ' using fun X => (hF X).exists_hom (hY X) φ' hφ'
  refine ⟨NatIso.ofComponents (fun X => ⟨Ψ X, Ψ' X, (hF X).hom_ext fun j => ?_,
    (hF' X).hom_ext fun j => ?_⟩) fun {X X'} m => (hF X).hom_ext fun j => ?_, fun X => ?_⟩
  · rw [reassoc_of% hΨ X (hY X j), hΨ' X (hY X j), reassoc_of% h₁ (hY X j), Category.comp_id]
  · rw [reassoc_of% hΨ' X (hY X j), hΨ X (hY X j), reassoc_of% h₂ (hY X j), Category.comp_id]
  · change F.map (i X j) ≫ F.map m ≫ Ψ X' = F.map (i X j) ≫ Ψ X ≫ F'.map m
    rw [← F.map_comp_assoc, hΨ X' (hY X j), reassoc_of% hΨ X (hY X j), F'.map_comp]
  · have h := hΨ X.obj (Or.inl X.property) (𝟙 _)
    rw [F.map_id, F'.map_id, Category.id_comp, Category.comp_id] at h
    exact h.trans (dif_pos X.property)

/-- Maps to a sum are determined by the parts. -/
theorem IsSumFor.hom_ext_to (h : IsSumFor F i p) {Z : 𝒰} {f g : Z ⟶ F.obj X}
    (hfg : ∀ j, f ≫ F.map (p j) = g ≫ F.map (p j)) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← h, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [F.map_comp, reassoc_of% hfg]

/-- Transformations that commute with the maps of the parts of the source commute with a map. -/
theorem IsSumFor.map_comp_eq_of_source {𝒜' 𝒞 : Type*} [Category* 𝒜'] [Category* 𝒞] {F F' : 𝒞 ⥤ 𝒰}
    {N : 𝒜 ⥤ 𝒞} (h : IsSumFor (N ⋙ F) i p) {N' : 𝒜' ⥤ 𝒞} {X' : 𝒜'} {Y' : J → 𝒜'}
    {i' : ∀ j, Y' j ⟶ X'} {t : N.obj X ⟶ N'.obj X'} {t' : ∀ j, N.obj (Y j) ⟶ N'.obj (Y' j)}
    (ht : ∀ j, N.map (i j) ≫ t = t' j ≫ N'.map (i' j)) (Ψ : N ⋙ F ⟶ N ⋙ F')
    (Ψ' : N' ⋙ F ⟶ N' ⋙ F')
    (h' : ∀ j, F.map (t' j) ≫ Ψ'.app (Y' j) = Ψ.app (Y j) ≫ F'.map (t' j)) :
    F.map t ≫ Ψ'.app X' = Ψ.app X ≫ F'.map t :=
  h.hom_ext fun j => by
    have h₁ : F.map (N'.map (i' j)) ≫ Ψ'.app X' = Ψ'.app (Y' j) ≫ F'.map (N'.map (i' j)) :=
      Ψ'.naturality (i' j)
    have h₂ : F.map (N.map (i j)) ≫ Ψ.app X = Ψ.app (Y j) ≫ F'.map (N.map (i j)) :=
      Ψ.naturality (i j)
    change F.map (N.map (i j)) ≫ F.map t ≫ _ = F.map (N.map (i j)) ≫ _
    rw [← F.map_comp_assoc, ht, F.map_comp_assoc, h₁, reassoc_of% h', reassoc_of% h₂,
      ← F'.map_comp, ← F'.map_comp, ht]

/-- Transformations that commute with the maps of the parts of the target commute with a map. -/
theorem IsSumFor.map_comp_eq_of_target {𝒜' 𝒞 : Type*} [Category* 𝒜'] [Category* 𝒞] {F F' : 𝒞 ⥤ 𝒰}
    {N : 𝒜 ⥤ 𝒞} (h : IsSumFor (N ⋙ F') i p) {N' : 𝒜' ⥤ 𝒞} {X' : 𝒜'} {Y' : J → 𝒜'}
    {p' : ∀ j, X' ⟶ Y' j} {t : N'.obj X' ⟶ N.obj X} {t' : ∀ j, N'.obj (Y' j) ⟶ N.obj (Y j)}
    (ht : ∀ j, N'.map (p' j) ≫ t' j = t ≫ N.map (p j)) (Ψ' : N' ⋙ F ⟶ N' ⋙ F')
    (Ψ : N ⋙ F ⟶ N ⋙ F')
    (h' : ∀ j, F.map (t' j) ≫ Ψ.app (Y j) = Ψ'.app (Y' j) ≫ F'.map (t' j)) :
    F.map t ≫ Ψ.app X = Ψ'.app X' ≫ F'.map t :=
  h.hom_ext_to fun j => by
    have h₁ : F.map (N.map (p j)) ≫ Ψ.app (Y j) = Ψ.app X ≫ F'.map (N.map (p j)) :=
      Ψ.naturality (p j)
    have h₂ : F.map (N'.map (p' j)) ≫ Ψ'.app (Y' j) = Ψ'.app X' ≫ F'.map (N'.map (p' j)) :=
      Ψ'.naturality (p' j)
    change (F.map t ≫ Ψ.app X) ≫ F'.map (N.map (p j)) = (_ ≫ F'.map t) ≫ F'.map (N.map (p j))
    rw [Category.assoc, ← h₁, ← F.map_comp_assoc, ← ht, F.map_comp_assoc, h', reassoc_of% h₂,
      Category.assoc, ← F'.map_comp, ← F'.map_comp, ht]

end Parts

/-- **Tensor products of sums.** -/
theorem sum_tensorTupleMap {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {n : ℕ} {a b : Fin n → C} {J : Fin n → Type*} [∀ i, Fintype (J i)]
    (f : ∀ i, J i → (a i ⟶ b i)) :
    ∑ r : ∀ i, J i, tensorTupleMap (fun i => f i (r i)) = tensorTupleMap fun i => ∑ j, f i j := by
  induction n with
  | zero => exact Fintype.sum_unique _
  | succ n ih =>
    rw [← (Fin.consEquiv J).sum_comp, Fintype.sum_prod_type]
    change ∑ j, ∑ r : ∀ i : Fin n, J i.succ, (f 0 j ⊗ₘ tensorTupleMap fun i => f i.succ (r i)) =
      (∑ j, f 0 j) ⊗ₘ tensorTupleMap fun i : Fin n => ∑ j, f i.succ j
    simp only [← tensor_sum, ih, ← sum_tensor]

end SatakeTheory.MainEquivalence
