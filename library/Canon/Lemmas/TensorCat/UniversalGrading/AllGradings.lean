import Canon.Lemmas.TensorCat.UniversalGrading.Factorization
import Canon.TensorCat.UniversalGrading

/-!
# The universal grading among all gradings

A grading of a fusion category is universal when it is faithful and maps to every faithful grading
by exactly one homomorphism. The gradings of the category by a group depend functorially on the
group, and the universal grading is also defined as the one that represents this functor: every
grading, faithful or not, is its image under exactly one homomorphism.

* `TensorCat.Grading.isUniversal_iff_forall_existsUnique`: the two definitions agree.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat.Grading

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {U : Type u} [Group U]

include k

/-- **Universal gradings.** A grading of a fusion category over an algebraically closed field is
universal exactly when every grading of the category, faithful or not, is obtained from it by
exactly one homomorphism of groups, that is when it represents the functor that sends a group to
the gradings by it. -/
theorem isUniversal_iff_forall_existsUnique (γ : Grading U C) :
    γ.IsUniversal ↔ ∀ (G : Type u) [Group G] (δ : Grading G C),
      ∃! π : U →* G, ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X := by
  have key : ∀ {V : Type u} [Group V] (ε : Grading V C), ε.IsUniversal →
      ∀ (G : Type u) [Group G] (δ : Grading G C),
        ∃! π : V →* G, ∀ (u : V) (X : C), ε.component u X → δ.component (π u) X := by
    intro V _ ε hε G _ δ
    obtain ⟨d, hmul, hd, hfaith⟩ := ε.exists_simpleClassDegree k
    obtain ⟨d', hmul', hd', -⟩ := δ.exists_simpleClassDegree k
    have h1 := component_one_le_adjointPart_of_factors k ε fun G _ δ hδ => (hε.2 G δ hδ).exists
    have hker : ∀ a, d a = 1 → a ∈ adjointClasses k C := fun a ha =>
      (ofSimpleClasses_out_iff k _ a).1 (h1 _ (by
        rw [hd]; exact (ofSimpleClasses_out_iff k _ a).2 ha))
    obtain ⟨π, hπ, huniq⟩ :=
      exists_unique_monoidHom_of_degree k d (hfaith.1 hε.1) hmul hker d' hmul'
    exact ⟨π, component_le_of_forall_simple hd hd' π hπ, fun π' h =>
      huniq π' ((forall_simple_component_iff k hd hd' π').1 fun u X _ hu => h u X hu)⟩
  refine ⟨fun hγ G _ δ => key γ hγ G δ, fun h => ⟨fun u => ?_, fun G _ δ _ => h G δ⟩⟩
  obtain ⟨V, hV, ε, hε, hε1, -⟩ := exists_universalGrading.{w, u} k (C := C)
  have hε' : ε.IsUniversal := ⟨hε, fun G _ δ hδ =>
    (existsUnique_component_le_and_surjective k ε hε hε1.le δ hδ).1⟩
  obtain ⟨π, hπ, -⟩ := h V ε
  obtain ⟨ρ, hρ, -⟩ := key ε hε' U γ
  obtain ⟨_, -, hid⟩ := h U γ
  have hρπ : ρ.comp π = MonoidHom.id U :=
    (hid _ fun u X hu => hρ _ X (hπ u X hu)).trans (hid (MonoidHom.id U) fun _ _ hu => hu).symm
  obtain ⟨X, hX, hX0⟩ := hε (π u)
  have := hρ _ X hX
  exact ⟨X, by rwa [show ρ (π u) = u from DFunLike.congr_fun hρπ u] at this, hX0⟩

end TensorCat.Grading
