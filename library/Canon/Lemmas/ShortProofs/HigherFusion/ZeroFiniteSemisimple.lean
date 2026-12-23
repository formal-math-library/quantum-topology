import Canon.Lemmas.HigherFusion.FusionTwo.ZeroGrayCat
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory

/-!
# The zero 2-category is finite semisimple

The linear 2-category with one object, one 1-morphism and one 2-morphism is finite semisimple: it
is its own zero object and direct sum, and it has no simple objects.
-/

universe w

open CategoryTheory Bicategory Limits HigherFusion HigherFusion.ZeroModel

namespace ShortProofs.HigherFusion.ZeroModel

variable (k : Type w) [Field k]

theorem subsingleton_hom₂ : ∀ {a b : twoCat k} (p q : a ⟶ b), Subsingleton (p ⟶ q) :=
  @fun (a b : LocallyDiscrete (Discrete PUnit.{1})) (p q : a ⟶ b) =>
    (inferInstance : Subsingleton (p ⟶ q))

theorem subsingleton_hom₁ : ∀ a b : twoCat k, Subsingleton (a ⟶ b) :=
  fun (a b : LocallyDiscrete (Discrete PUnit.{1})) =>
    (⟨fun f g => Discrete.ext (Subsingleton.elim f.as g.as)⟩ : Subsingleton (a ⟶ b))

/-- The zero 2-category is finite semisimple. -/
theorem isFiniteSemisimpleTwoCategory :
    IsFiniteSemisimpleTwoCategory ((grayCat k).hom 0 0).Obj k :=
  { isFiniteSemisimple := isFiniteSemisimple k 0 0
    hasAdjoints := hasAdjoints k
    hasFiniteDirectSums :=
      have h : IsLocallyAdditive (twoCat k).Obj :=
        { homBiproducts := fun a b =>
            (isFiniteSemisimple k 0 0 a b).1.toHasFiniteBiproducts
          whiskerLeft_add := fun _ _ _ _ _ => (subsingleton_hom₂ k _ _).elim _ _
          add_whiskerRight := fun _ _ _ => (subsingleton_hom₂ k _ _).elim _ _ }
      { h with
        exists_isZero := ⟨⟨⟨⟨⟩⟩⟩, isZero_hom k _⟩
        nonempty_binaryDirectSum := fun X Y => by
          have o : ∀ a b : LocallyDiscrete (Discrete PUnit.{1}), a = b := by
            rintro ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩
            rfl
          have e : ∀ {a b : (twoCat k).Obj} (f g : a ⟶ b), f ≅ g :=
            fun f g => (isZero_hom k f).iso (isZero_hom k g)
          exact ⟨
            { pt := X
              ι₁ := 𝟙 X
              ι₂ := eqToHom (o Y X)
              π₁ := 𝟙 X
              π₂ := eqToHom (o X Y)
              ιπ₁ := e _ _
              ιπ₂ := e _ _
              isZero_ι₁_π₂ := isZero_hom k _
              isZero_ι₂_π₁ := isZero_hom k _
              bicone := { pt := 𝟙 X, fst := 0, snd := 0, inl := 0, inr := 0
                          inl_fst := (subsingleton_hom₂ k _ _).elim _ _
                          inl_snd := (subsingleton_hom₂ k _ _).elim _ _
                          inr_fst := (subsingleton_hom₂ k _ _).elim _ _
                          inr_snd := (subsingleton_hom₂ k _ _).elim _ _ }
              isBilimit := isBinaryBilimitOfTotal _ ((subsingleton_hom₂ k _ _).elim _ _)
              biconeIso := e _ _ }⟩ }
    separableMonadsSplit := fun a p _ _ => by
      have e : ∀ {a b : (twoCat k).Obj} (f g : a ⟶ b), f ≅ g :=
        fun f g => (isZero_hom k f).iso (isZero_hom k g)
      let ad : Bicategory.Adjunction (𝟙 a) (𝟙 a) := Bicategory.Adjunction.id a
      exact ⟨a, 𝟙 a, 𝟙 a, { adj := ad, ψ := e _ _
                            unit_ψ := (subsingleton_hom₂ k _ _).elim _ _
                            mul_ψ := (subsingleton_hom₂ k _ _).elim _ _ },
        ⟨⟨⟨eqToHom ((subsingleton_hom₁ k _ _).elim _ _),
          (subsingleton_hom₂ k _ _).elim _ _⟩⟩⟩⟩
    finite_equivalenceClasses := by
      have : IsEmpty {X : ((grayCat k).hom 0 0).Obj // Simple (𝟙 X)} :=
        ⟨fun X => (@Simple.not_isZero _ _ _ _ X.2) (isZero_hom k _)⟩
      exact Finite.of_surjective _ Quot.mk_surjective }

end ShortProofs.HigherFusion.ZeroModel
