/-
Duals of projective covers in rigid monoidal categories.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.ProjectiveCover
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Duals of projective covers

A projective cover of an object `X` is an epimorphism `p : P ⟶ X` from a projective object
that is essential: a morphism `z` to `P` is an epimorphism as soon as `z ≫ p` is one.
Everything is in terms of Mathlib and of `TensorCat.HasFiniteLength`; no notion is defined
here.

* `TensorCat.projective_of_exactPairing`: in a monoidal category in which every object has a
  right dual, a dual `Q` of a projective object `P` that has a dual on the other side is
  projective.
* `TensorCat.eq_zero_or_eq_id_of_essential`: an idempotent endomorphism of the source of an
  essential epimorphism onto a simple object is zero or the identity.
* `TensorCat.exists_cover_rightDual`: in a rigid linear abelian monoidal category with
  finite-dimensional morphism spaces, objects of finite length and enough projectives, the
  dual of the projective cover of a simple object is the projective cover of a simple object.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Projective

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring on the left with an object that has a dual on the left preserves
epimorphisms. -/
theorem epi_whiskerLeft_of_exactPairing (X P : C) [ExactPairing X P] {Z Z' : C} (e : Z ⟶ Z')
    [Epi e] : Epi (P ◁ e) := by
  have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction X P)
  exact (tensorLeft P).map_epi e

/-- Tensoring on the right with an object that has a dual on the right preserves
epimorphisms. -/
theorem epi_whiskerRight_of_exactPairing (Y Y' : C) [ExactPairing Y Y'] {Z Z' : C} (e : Z ⟶ Z')
    [Epi e] : Epi (e ▷ Y) := by
  have := Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction Y Y')
  exact (tensorRight Y).map_epi e

/-- The tensor product of a projective object with an object that has a dual which has a
dual, both on the right, is projective. -/
theorem projective_tensor_of_exactPairing (P Z Z' Z'' : C) [Projective P] [ExactPairing Z Z']
    [ExactPairing Z' Z''] : Projective (P ⊗ Z) := by
  have := Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction Z' Z'')
  exact (tensorRightAdjunction Z Z').map_projective P inferInstance

/-- The dual of a projective object is projective: in a monoidal category in which every
object has a right dual, if `Q` is a right dual of a projective object `P` and `P` has a left
dual, then `Q` is projective. A morphism from `Q` to `Z'` is a morphism from the unit object
to `P ⊗ Z'`, which lifts along an epimorphism `P ⊗ Z ⟶ P ⊗ Z'` because the projective object
`P ⊗ Z'` is a direct summand of `P ⊗ Z`. -/
theorem projective_of_exactPairing (P Q : C) [Projective P] [ExactPairing P Q]
    (hl : ∃ X : C, Nonempty (ExactPairing X P))
    (hr : ∀ Z : C, ∃ Z' : C, Nonempty (ExactPairing Z Z')) : Projective Q := by
  refine ⟨fun {E Z'} f e _ => ?_⟩
  obtain ⟨W, ⟨_⟩⟩ := hr Z'
  obtain ⟨W', ⟨_⟩⟩ := hr W
  obtain ⟨X, ⟨_⟩⟩ := hl
  have := projective_tensor_of_exactPairing P Z' W W'
  have := epi_whiskerLeft_of_exactPairing X P e
  refine ⟨(ρ_ Q).inv ≫ (tensorLeftHomEquiv (𝟙_ C) P Q E).symm
    (tensorLeftHomEquiv (𝟙_ C) P Q Z' ((ρ_ Q).hom ≫ f) ≫
      Projective.factorThru (𝟙 (P ⊗ Z')) (P ◁ e)), ?_⟩
  have h := tensorLeftHomEquiv_naturality (X := 𝟙_ C) (Y := P) (Y' := Q)
    ((tensorLeftHomEquiv (𝟙_ C) P Q E).symm
      (tensorLeftHomEquiv (𝟙_ C) P Q Z' ((ρ_ Q).hom ≫ f) ≫
        Projective.factorThru (𝟙 (P ⊗ Z')) (P ◁ e))) e
  rw [Equiv.apply_symm_apply, Category.assoc, Projective.factorThru_comp, Category.comp_id,
    Equiv.apply_eq_iff_eq] at h
  rw [Category.assoc, h, Iso.inv_hom_id_assoc]

end Projective

section Idempotent

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An idempotent endomorphism of the source of an essential epimorphism onto a simple object
is zero or the identity. -/
theorem eq_zero_or_eq_id_of_essential {P S : C} [Simple S] (p : P ⟶ S) [Epi p]
    (hp : ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) (u : P ⟶ P) (hu : u ≫ u = u) :
    u = 0 ∨ u = 𝟙 P := by
  by_cases h : u ≫ p = 0
  · left
    have h1 : Epi ((𝟙 P - u) ≫ p) := by
      rw [Preadditive.sub_comp, h, sub_zero, Category.id_comp]
      infer_instance
    have := hp _ _ h1
    rw [← cancel_epi (𝟙 P - u), Preadditive.sub_comp, Category.id_comp, hu, sub_self,
      comp_zero]
  · right
    have := hp _ _ (epi_of_nonzero_to_simple h)
    rw [← cancel_epi u, hu, Category.comp_id]

end Idempotent

section Rigid

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C]

/-- If the idempotent endomorphisms of an object are zero and the identity, then so are the
idempotent endomorphisms of its dual: every endomorphism of the dual is the dual of an
endomorphism, and passing to the dual reverses composition. -/
theorem eq_zero_or_eq_id_rightDual {P : C}
    (hP : ∀ u : P ⟶ P, u ≫ u = u → u = 0 ∨ u = 𝟙 P) (e : (Pᘁ : C) ⟶ (Pᘁ : C))
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 (Pᘁ : C) := by
  obtain ⟨v, rfl⟩ := rightAdjointMate_surjective e
  have hv : v ≫ v = v := rightAdjointMate_injective (by rw [comp_rightAdjointMate]; exact he)
  rcases hP v hv with rfl | rfl
  · left
    simp [rightAdjointMate]
  · right
    exact rightAdjointMate_id

omit [MonoidalPreadditive C] in
/-- The dual of an object that is not zero is not zero. -/
theorem not_isZero_rightDual {P : C} (hP : ¬ IsZero P) : ¬ IsZero (Pᘁ : C) := fun hz => by
  have h : ((𝟙 P)ᘁ : (Pᘁ : C) ⟶ (Pᘁ : C)) = (0 : P ⟶ P)ᘁ := hz.eq_of_src _ _
  exact hP ((IsZero.iff_id_eq_zero P).2 (rightAdjointMate_injective h))

end Rigid

section Cover

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

/-- In a rigid linear abelian monoidal category with finite-dimensional morphism spaces,
objects of finite length and enough projectives, the dual of a projective cover `P` of a
simple object is a projective cover of a simple object `T`. The dual `Pᘁ` is projective and
not zero, so it has a simple quotient `T`; the projective cover of `T` is a direct summand of
`Pᘁ`, hence all of `Pᘁ`, because the only idempotent endomorphisms of `P`, and so of `Pᘁ`,
are zero and the identity. -/
theorem exists_cover_rightDual [EnoughProjectives C]
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (hlen : ∀ X : C, HasFiniteLength X)
    {P S : C} [Simple S] (p : P ⟶ S) [Projective P] [Epi p]
    (hp : ∀ (Z : C) (z : Z ⟶ P), Epi (z ≫ p) → Epi z) :
    ∃ (T : C) (_ : Simple T) (q : (Pᘁ : C) ⟶ T), Projective (Pᘁ : C) ∧ Epi q ∧
      ∀ (Z : C) (z : Z ⟶ (Pᘁ : C)), Epi (z ≫ q) → Epi z := by
  have hQ : Projective (Pᘁ : C) := projective_of_exactPairing P (Pᘁ : C)
    ⟨(ᘁP : C), ⟨inferInstance⟩⟩ fun Z => ⟨(Zᘁ : C), ⟨inferInstance⟩⟩
  have hP0 : ¬ IsZero P := fun hz =>
    Simple.not_isZero S (IsZero.of_epi_eq_zero p (hz.eq_of_src _ _))
  have hQ0 : ¬ IsZero (Pᘁ : C) := not_isZero_rightDual hP0
  cases hlen (Pᘁ : C) with
  | zero _ h => exact absurd h hQ0
  | @step X _ T i s w hi hs hX hT =>
    obtain ⟨hs⟩ := hs
    have hse : Epi s := epi_of_isColimit_cofork hs
    obtain ⟨Q₀, q₀, hQ₀, hq₀e, hq₀⟩ := exists_projectiveCover k hfin (X := T)
      ⟨Projective.over T, Projective.π T, inferInstance, inferInstance⟩
    obtain ⟨g, hgq⟩ : ∃ g : (Pᘁ : C) ⟶ Q₀, g ≫ q₀ = s :=
      ⟨Projective.factorThru s q₀, Projective.factorThru_comp _ _⟩
    have hg : Epi g := hq₀ _ _ (by rw [hgq]; exact hse)
    obtain ⟨t, htg⟩ : ∃ t : Q₀ ⟶ (Pᘁ : C), t ≫ g = 𝟙 Q₀ :=
      ⟨Projective.factorThru (𝟙 Q₀) g, Projective.factorThru_comp _ _⟩
    have hid : ∀ e : (Pᘁ : C) ⟶ (Pᘁ : C), e ≫ e = e → e = 0 ∨ e = 𝟙 (Pᘁ : C) :=
      eq_zero_or_eq_id_rightDual fun u hu => eq_zero_or_eq_id_of_essential p hp u hu
    have hQ₀0 : ¬ IsZero Q₀ := fun hz =>
      Simple.not_isZero T (IsZero.of_epi_eq_zero q₀ (hz.eq_of_src _ _))
    have hgt : g ≫ t = 𝟙 (Pᘁ : C) := by
      rcases hid (g ≫ t) (by rw [Category.assoc, reassoc_of% htg]) with h0 | h1
      · exfalso
        apply hQ₀0
        rw [IsZero.iff_id_eq_zero]
        calc 𝟙 Q₀ = t ≫ (g ≫ t) ≫ g := by rw [Category.assoc, htg, Category.comp_id, htg]
          _ = 0 := by rw [h0, zero_comp, comp_zero]
      · exact h1
    refine ⟨T, hT, s, hQ, hse, fun Z z hz => ?_⟩
    have h1 : Epi ((z ≫ g) ≫ q₀) := by
      rw [Category.assoc, hgq]
      exact hz
    have h2 : Epi (z ≫ g) := hq₀ _ _ h1
    have h3 : IsIso t := ⟨g, htg, hgt⟩
    have h4 : z = (z ≫ g) ≫ t := by rw [Category.assoc, hgt, Category.comp_id]
    rw [h4]
    exact epi_comp _ _

end Cover

end TensorCat
