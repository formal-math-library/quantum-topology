import Canon.Other.Proofs.Lemmas.Category.Split.Extension
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Products.Basic

/-!
# Split categories with the same fusion rules

Two linear monoidal categories split by families with the same index set are equivalent as linear
categories. If moreover the products of the members decompose with the same multiplicities, the
equivalence can be chosen with a natural isomorphism comparing the two tensor products, the two
associators being left aside.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v v' u u' u''

variable {k : Type*} [Field k] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear k Q] {ι : Type u''} {s : ι → P}
  {t : ι → Q}

namespace IsSplittingFamily

/-- Morphisms between members commute with every choice of morphisms on the members, for linear
functors. -/
theorem map_comm (hs : IsSplittingFamily k s) {R : Type*} [Category R] [Preadditive R]
    [Linear k R] (H H' : P ⥤ R) [H.Additive] [H.Linear k] [H'.Additive] [H'.Linear k]
    (e : ∀ x, H.obj (s x) ⟶ H'.obj (s x)) {x y : ι} (f : s x ⟶ s y) :
    H.map f ≫ e y = e x ≫ H'.map f := by
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨c, rfl⟩ := hs.exists_smul x f
    simp
  · simp [hs.eq_zero x y hxy f]

/-- Functors which agree on the members of a splitting family are isomorphic. -/
theorem nonempty_iso (hs : IsSplittingFamily k s) {R : Type*} [Category R] [Preadditive R]
    [Linear k R] (H H' : P ⥤ R) [H.Additive] [H.Linear k] [H'.Additive] [H'.Linear k]
    (e : ∀ x, H.obj (s x) ≅ H'.obj (s x)) : Nonempty (H ≅ H') :=
  nonempty_iso_of_decomposition (fun X => by
    obtain ⟨n, idx, p, q, h⟩ := hs.exists_sum_eq_id X
    exact ⟨Fin n, inferInstance, idx, p, q, by simp [← Functor.map_comp, ← Functor.map_sum, h],
      by simp [← Functor.map_comp, ← Functor.map_sum, h]⟩) e
    fun x y f => hs.map_comm H H' (fun x => (e x).hom) f

/-- Categories split by families with the same index set are linearly equivalent, compatibly
with the families. -/
theorem exists_equivalence [HasFiniteBiproducts P] [HasFiniteBiproducts Q]
    (hs : IsSplittingFamily k s) (ht : IsSplittingFamily k t) :
    ∃ G : P ⥤ Q, G.Additive ∧ G.Linear k ∧ G.IsEquivalence ∧
      ∀ x, Nonempty (G.obj (s x) ≅ t x) := by
  obtain ⟨G, hGa, hGl, hG⟩ := hs.exists_functor (A := Q) t
  obtain ⟨G', hGa', hGl', hG'⟩ := ht.exists_functor (A := P) s
  obtain ⟨η⟩ := hs.nonempty_iso (𝟭 P) (G ⋙ G')
    fun x => (hG' x).some.symm ≪≫ G'.mapIso (hG x).some.symm
  obtain ⟨θ⟩ := ht.nonempty_iso (G' ⋙ G) (𝟭 Q) fun x => G.mapIso (hG' x).some ≪≫ (hG x).some
  exact ⟨G, hGa, hGl, (CategoryTheory.Equivalence.mk G G' η θ).isEquivalence_functor, hG⟩

variable [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear k Q]

/-- A functor between split monoidal categories matching the multiplicities of the products of
the members has a natural comparison of the tensor products. -/
theorem nonempty_tensor_iso (hs : IsSplittingFamily k s) (G : P ⥤ Q) [G.Additive] [G.Linear k]
    (e : ∀ x y, G.obj (s x) ⊗ G.obj (s y) ≅ G.obj (s x ⊗ s y)) :
    Nonempty (G.prod G ⋙ tensor Q ≅ tensor P ⋙ G) := by
  refine nonempty_iso_of_decomposition (J := ι × ι) (w := fun a => (s a.1, s a.2)) (fun X => ?_)
    (fun a => e a.1 a.2) fun a b f => ?_
  · obtain ⟨n, idx, p, q, h⟩ := hs.exists_sum_eq_id X.1
    obtain ⟨m, idx', p', q', h'⟩ := hs.exists_sum_eq_id X.2
    refine ⟨Fin n × Fin m, inferInstance, fun a => (idx a.1, idx' a.2),
      fun a => (p a.1, p' a.2), fun a => (q a.1, q' a.2), ?_, ?_⟩
    · calc _ = ∑ a : Fin n × Fin m, G.map (p a.1 ≫ q a.1) ⊗ₘ G.map (p' a.2 ≫ q' a.2) := by
            simp [tensorHom_comp_tensorHom]
        _ = G.map (∑ a, p a ≫ q a) ⊗ₘ G.map (∑ a, p' a ≫ q' a) := by
            simp only [Functor.map_sum, sum_tensor, tensor_sum, Fintype.sum_prod_type]
            exact Finset.sum_comm
        _ = _ := by rw [h, h']; simp
    · calc _ = ∑ a : Fin n × Fin m, G.map ((p a.1 ≫ q a.1) ⊗ₘ (p' a.2 ≫ q' a.2)) := by
            simp [← Functor.map_comp, tensorHom_comp_tensorHom]
        _ = G.map ((∑ a, p a ≫ q a) ⊗ₘ (∑ a, p' a ≫ q' a)) := by
            simp only [sum_tensor, tensor_sum, Fintype.sum_prod_type, Functor.map_sum]
            exact Finset.sum_comm
        _ = _ := by rw [h, h']; simp
  · obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    obtain ⟨f₁, f₂⟩ := f
    change (G.map f₁ ⊗ₘ G.map f₂) ≫ (e b₁ b₂).hom = (e a₁ a₂).hom ≫ G.map (f₁ ⊗ₘ f₂)
    by_cases h₁ : a₁ = b₁
    · subst h₁
      by_cases h₂ : a₂ = b₂
      · subst h₂
        obtain ⟨c₁, rfl⟩ := hs.exists_smul a₁ f₁
        obtain ⟨c₂, rfl⟩ := hs.exists_smul a₂ f₂
        simp [tensorHom_def, smul_smul]
      · simp [hs.eq_zero _ _ h₂ f₂, tensorHom_def]
    · simp [hs.eq_zero _ _ h₁ f₁, tensorHom_def]

end IsSplittingFamily

end Canon
