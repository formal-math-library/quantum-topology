/-
Labelled extensions of Tambara–Yamagami type, with and without a group of labels.
-/
import Canon.Lemmas.TambaraYamagami.GroupOfSimples
import Canon.Lemmas.TambaraYamagami.Structure
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Published3.TambaraYamagami.Labelling

/-!
# Labellings of the simple objects by a set and by a group

* `Published3.Links.TambaraYamagami.isLabelling_iff`: a labelling of the simple objects by a group
  is a labelling by its elements that is multiplicative up to isomorphism.
-/

namespace Published3.Links.TambaraYamagami

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w w' uA v u

variable (k : Type w') [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] {γ : Grading G C}
  {A : Type uA} [Group A] {I : A → C} {M : C}

include k in
/-- In a graded fusion category the objects `I a`, for `a` in a group, and `M` are a labelling of
Tambara–Yamagami type exactly when they list the simple objects of the two degrees, those of degree
`1` being invertible, and `I a ⊗ I b ≅ I (a * b)`. -/
theorem isLabelling_iff : Published3.TambaraYamagami.IsLabelling γ I M ↔
    (∃ g, _root_.TambaraYamagami.IsLabelling γ g I M) ∧
      ∀ a b, Nonempty (I a ⊗ I b ≅ I (a * b)) := by
  have := IsLocallyFinite.hasKernels k C
  constructor
  · intro h
    obtain ⟨g, hg, huniq⟩ := (Nat.card_eq_two_iff' (1 : G)).1 h.card_eq_two
    obtain ⟨x, hx, hI⟩ := h.isGroupOfSimples
    obtain rfl : (fun a => (x a).obj) = I := funext hI
    refine ⟨⟨g, hg, fun y => ?_, fun a => ?_, fun a => (x a).property, fun a => ?_,
      fun a b ⟨e⟩ => ?_, fun X hX hX1 => ?_, h.simple, ?_,
      fun X hX hXg => (h.component_iff g hg X hX).1 hXg⟩, fun a b => ?_⟩
    · by_cases hy : y = 1
      · exact .inl hy
      · exact .inr (huniq y hy)
    · exact (SemisimpleAbelian.simple_fullSubcategory_iff k (γ.component 1) (x a)).1 (hx.1 a)
    · exact (hx.2.2.2.1 (x a) (hx.1 a)).map (γ.component 1).ι
    · exact (hx.2.1 (x a) (hx.1 a)).unique ⟨Iso.refl _⟩ ⟨(γ.component 1).isoMk e⟩
    · obtain ⟨a, ⟨e⟩, -⟩ := hx.2.1 ⟨X, hX1⟩
        ((SemisimpleAbelian.simple_fullSubcategory_iff k (γ.component 1) ⟨X, hX1⟩).2 hX)
      exact ⟨a, ⟨(γ.component 1).ι.mapIso e⟩⟩
    · exact (h.component_iff g hg M h.simple).2 ⟨Iso.refl M⟩
    · obtain ⟨e⟩ := hx.2.2.1 a b
      exact ⟨(γ.component 1).ι.mapIso e⟩
  · rintro ⟨⟨g, h⟩, hmul⟩
    have : Finite A := by
      have := SimpleClass.finite_of_isFiniteAbelian k C
      have hs := h.simple
      exact Finite.of_injective (fun a => SimpleClass.mk (I a)) fun a b hab =>
        h.injective a b ((SimpleClass.mk_eq_mk_iff _ _).1 hab)
    refine ⟨(Nat.card_eq_two_iff' (1 : G)).2 ⟨g, h.ne_one, fun y hy =>
      (h.eq_one_or y).resolve_left hy⟩, fun y hy X hX => ?_, h.simple_M, _,
      γ.isGroupOfSimples_of_labelling k (IsFusion.simple_unit k C) I
        (fun a => ⟨h.mem a, h.simple a⟩) (fun X hX1 hX => ?_) fun a b => ?_, fun _ => rfl⟩
    · obtain rfl := (h.eq_one_or y).resolve_left hy
      exact ⟨h.unique_M X hX, fun ⟨e⟩ => γ.of_iso e.symm h.mem_M⟩
    · obtain ⟨a, ⟨e⟩⟩ := h.surjective X hX hX1
      exact ⟨a, ⟨e⟩, fun b ⟨e'⟩ => h.injective b a ⟨e'.symm ≪≫ e⟩⟩
    · obtain ⟨e⟩ := hmul a b
      exact ⟨e.symm⟩

end Published3.Links.TambaraYamagami
