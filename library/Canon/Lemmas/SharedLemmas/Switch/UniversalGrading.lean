import Canon.Lemmas.SharedLemmas.Switch.UniversalGrading.IdentityAut
import Canon.TensorCat.UniversalGrading

/-!
# The universal grading of a fusion category, by its adjoint subcategory

Let `C` be a fusion category over an algebraically closed field. A faithful grading of `C` is
universal exactly when its simple objects of degree `1` lie in the adjoint subcategory.

* `SharedLemmas.UniversalGrading.isUniversal_of_degree`: such a grading is universal;
* `SharedLemmas.UniversalGrading.exists_degree_of_isUniversal`: the converse;
* `TensorCat.exists_isUniversal_grading_switched`: existence and uniqueness of the universal
  grading, and its characters as the monoidal automorphisms of the identity functor.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory hiding fusionCoeff
open CategoryTheory.Limits TensorCat

universe w w₁ w₂ v u

namespace SharedLemmas.UniversalGrading

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {U : Type w₁} [Group U] {γ : Grading U C}

include k in
/-- A map of the groups respects two gradings exactly when it respects the degrees of the simple
objects, whether the first is asked of all objects or of the simple ones only. -/
theorem forall_component_iff {G : Type w₂} [Group G] {δ : Grading G C} {d : SimpleClass C → U}
    {d' : SimpleClass C → G} (hγ : ∀ g, γ.component g = ofSimpleClasses {a | d a = g})
    (hδ : ∀ g, δ.component g = ofSimpleClasses {a | d' a = g}) (π : U → G) :
    ((∀ (u : U) (X : C), γ.component u X → δ.component (π u) X) ↔ ∀ a, π (d a) = d' a) ∧
    ((∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) ↔
      ∀ a, π (d a) = d' a) := by
  have h1 : (∀ a, π (d a) = d' a) → ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X := by
    simp only [hγ, hδ]
    rintro h u X hu a ha
    have h1 : d a = u := hu a ha
    exact (h1 ▸ h a).symm
  have h2 : (∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) →
      ∀ a, π (d a) = d' a := by
    simp only [hγ, hδ]
    exact fun h a => ((ofSimpleClasses_out_iff k _ a).1
      (h (d a) a.out inferInstance ((ofSimpleClasses_out_iff k _ a).2 rfl))).symm
  exact ⟨⟨fun h => h2 fun u X _ => h u X, h1⟩, ⟨h2, fun h u X _ => h1 h u X⟩⟩

variable [IsAlgClosed k] [RightRigidCategory C] [HasBinaryBiproducts C]

/-- A grading is universal when every degree occurs and the simple objects of degree `1` lie in the
adjoint subcategory. -/
theorem isUniversal_of_degree {d : SimpleClass C → U} (hsurj : Function.Surjective d)
    (hd : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y)
    (hγ : ∀ g, γ.component g = ofSimpleClasses {a | d a = g})
    (hone : ∀ a, d a = 1 → adjointSubcategory C a.out) : γ.IsUniversal := by
  refine ⟨fun u => ?_, fun G _ δ _ => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj u
    refine ⟨a.out, ?_, Simple.not_isZero _⟩
    rw [hγ]
    exact (ofSimpleClasses_out_iff k _ a).2 rfl
  · obtain ⟨d', hd', hδ, -⟩ := exists_degree k δ
    simp only [(forall_component_iff k hγ hδ _).1]
    exact existsUnique_monoidHom_degree k hsurj hd hone hd'

/-- In a universal grading every degree occurs and the simple objects of degree `1` lie in the
adjoint subcategory. -/
theorem exists_degree_of_isUniversal (hγ : γ.IsUniversal) :
    ∃ d : SimpleClass C → U, Function.Surjective d ∧
      (∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y) ∧
      (∀ g, γ.component g = ofSimpleClasses {a | d a = g}) ∧
      ∀ a, d a = 1 → adjointSubcategory C a.out := by
  obtain ⟨d, hd, hcomp, hfaith⟩ := exists_degree k γ
  obtain ⟨V, _, d₀, hsurj₀, hd₀, hone₀⟩ := exists_degree_adjointSubcategory k (C := C)
  obtain ⟨π, hπ, -⟩ := hγ.2 V (Grading.ofSimpleClassDegree k d₀ hd₀)
    (isUniversal_of_degree k hsurj₀ hd₀ (fun _ => rfl) hone₀).1
  refine ⟨d, hfaith.1 hγ.1, hd, hcomp, fun a ha => hone₀ a ?_⟩
  rw [← (forall_component_iff k hcomp (fun _ => rfl) π).1.1 hπ a, ha, map_one]

end SharedLemmas.UniversalGrading

namespace TensorCat

open SharedLemmas.UniversalGrading

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

include k

/-- **The universal grading of a fusion category** exists and is unique, and the monoidal natural
automorphisms of the identity functor are the characters of its group.

Route: the book deduces existence from common refinements of faithful gradings. Here the group is
built from the fusion rules (`FusionClosure.exists_universalGrading`) and universality is read off
the adjoint subcategory, which has degree `1` in every grading and is all of that degree in the
grading constructed (`SharedLemmas.UniversalGrading.isUniversal_of_degree`). The characters are
`SharedLemmas.UniversalGrading.exists_mulEquiv_aut`. -/
theorem exists_isUniversal_grading_switched :
    (∃ (U : Type u) (_ : Group U) (γ : Grading U C), γ.IsUniversal) ∧
    (∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
      ∀ (G : Type w₂) [Group G] (δ : Grading G C), δ.IsFaithful →
        (∃! π : U →* G, ∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) ∧
        ∀ π : U →* G, (∀ (u : U) (X : C), Simple X → γ.component u X → δ.component (π u) X) →
          Function.Surjective π) ∧
    (∀ (U : Type w₁) [Group U] (γ : Grading U C) (U' : Type w₂) [Group U'] (γ' : Grading U' C),
      γ.IsUniversal → γ'.IsUniversal →
        ∃! e : U ≃* U', ∀ (u : U) (X : C), γ.component u X ↔ γ'.component (e u) X) ∧
    ∀ (U : Type w₁) [Group U] (γ : Grading U C), γ.IsUniversal →
      ∃ e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ),
        ∀ (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (u : U) (X : C), γ.component u X →
          ψ.hom.hom.app X = ((e ψ u : kˣ) : k) • 𝟙 X := by
  let := IsMultitensor.rigidCategory k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := hasBinaryBiproducts_of_finite_biproducts C
  refine ⟨?_, fun U _ γ hγ G _ δ hδ => ?_, fun U _ γ U' _ γ' hγ hγ' => ?_, fun U _ γ hγ => ?_⟩
  · obtain ⟨U, hU, d, hsurj, hd, hone⟩ := exists_degree_adjointSubcategory k (C := C)
    exact ⟨U, hU, .ofSimpleClassDegree k d hd,
      isUniversal_of_degree k hsurj hd (fun _ => rfl) hone⟩
  · obtain ⟨d, hsurj, hd, hcomp, hone⟩ := exists_degree_of_isUniversal k hγ
    obtain ⟨d', hd', hcomp', hfaith⟩ := exists_degree k δ
    simp only [(forall_component_iff k hcomp hcomp' _).2]
    refine ⟨existsUnique_monoidHom_degree k hsurj hd hone hd', fun π hπ g => ?_⟩
    obtain ⟨a, rfl⟩ := hfaith.1 hδ g
    exact ⟨d a, hπ a⟩
  · obtain ⟨d, hsurj, hd, hcomp, hone⟩ := exists_degree_of_isUniversal k hγ
    obtain ⟨d', hsurj', hd', hcomp', hone'⟩ := exists_degree_of_isUniversal k hγ'
    obtain ⟨π, hπ, -⟩ := existsUnique_monoidHom_degree k hsurj hd hone hd'
    obtain ⟨ρ, hρ, -⟩ := existsUnique_monoidHom_degree k hsurj' hd' hone' hd
    let e : U ≃* U' := π.toMulEquiv ρ
      (MonoidHom.ext fun u => by obtain ⟨a, rfl⟩ := hsurj u; simp [hπ, hρ])
      (MonoidHom.ext fun u => by obtain ⟨a, rfl⟩ := hsurj' u; simp [hπ, hρ])
    have he : ∀ a, e (d a) = d' a := hπ
    refine ⟨e, fun u X => ?_, fun e' he' => MulEquiv.ext fun u => ?_⟩
    · simp only [hcomp, hcomp', ofSimpleClasses, Set.mem_ofPred_eq, ← he, e.injective.eq_iff]
    · obtain ⟨a, rfl⟩ := hsurj u
      have h := (forall_component_iff k hcomp hcomp' e').1.1 fun u X => (he' u X).1
      exact (h a).trans (he a).symm
  · obtain ⟨d, hsurj, hd, hcomp, hone⟩ := exists_degree_of_isUniversal k hγ
    obtain ⟨e, he⟩ := exists_mulEquiv_aut k hsurj hd hone
    refine ⟨e, fun ψ u X hX => eq_smul_id_of_forall_out k (T := fun X => ψ.hom.hom.app X)
      (fun f => ψ.hom.hom.naturality f) fun a ha => ?_⟩
    rw [hcomp] at hX
    rw [← show d a = u from hX a ha]
    exact he ψ a

end TensorCat
