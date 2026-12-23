import Canon.Other.Proofs.Category.Fusion.CocycleTwist
import Canon.TensorCat.CocycleTwist

/-!
# The twist of a graded category by a 3-cocycle

The proofs grade a linear monoidal category by a finite group with the projections of the objects to
their homogeneous parts, and multiply the associativity isomorphisms by the values of a normalised
3-cocycle. For an official grading with the same homogeneous objects the result is the official
twist.

## Main results

* `Published3.Links.CocycleTwist.proj_eq`: the projections agree.
* `Published3.Links.CocycleTwist.twist_eq`: the twists agree.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.CocycleTwist

universe w' w v u

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C} {P : Canon.DegreeDecomposition C G}

/-- If the projections of the proofs fix the homogeneous objects of an official grading, they are
the projections of that grading. -/
theorem proj_eq (h : ∀ g X, γ.component g X → P.proj g X = 𝟙 X) (g : G) (X : C) :
    P.proj g X = γ.proj g X := by
  refine (γ.existsUnique_proj g X).unique ⟨fun Z f hZ => ?_, fun b Z f hb hZ => ?_⟩
    (γ.existsUnique_proj g X).choose_spec.1
  · rw [P.naturality, h g Z hZ, Category.id_comp]
  · rw [P.naturality, ← Category.id_comp (P.proj g Z), ← h b Z hZ, P.proj_comp, if_neg hb,
      Limits.zero_comp]

/-- A sum over the degrees of an object, of terms that vanish with its homogeneous parts, is a sum
over the group. -/
theorem sum_degrees {X Y Z : C} {f : G → (Y ⟶ Z)} (hf : ∀ a, γ.proj a X = 0 → f a = 0) :
    ∑ a ∈ γ.degrees X, f a = ∑ a, f a :=
  Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hf a (γ.proj_eq_zero_of_notMem_degrees ha)

variable [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Twists by a 3-cocycle.** Let the homogeneous objects of an official grading by a finite group
be homogeneous of the same degrees for the projections of the proofs. Then the official twist by a
normalised cocycle is the same category with the monoidal structure that the proofs twist. -/
theorem twist_eq (h : ∀ g X, γ.component g X → P.proj g X = 𝟙 X) (ω : Canon.ThreeCocycle G kˣ)
    (hω : ω.IsNormalized) :
    γ.Twist (fun a b c => ω a b c) ω.isThreeCocycle =
      ⟨C, inferInstance, inferInstance, inferInstance, P.twistedMonoidalCategory ω hω⟩ := by
  have hs (u : G → k) (hu : ∀ a, u a = 1) (X : C) : γ.scale u X = 𝟙 X := by
    simp_rw [Grading.scale, hu, one_smul, γ.sum_degrees_proj]
  have h₃ (X Y Z : C) : γ.scale₃ (fun a b c => (ω a b c : k)) X Y Z = P.twistScalar ω X Y Z := by
    simp_rw [Grading.scale₃, Canon.DegreeDecomposition.twistScalar, proj_eq h]
    rw [sum_degrees fun a ha => by simp [ha]]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_degrees fun b hb => by simp [hb]]
    exact Finset.sum_congr rfl fun b _ => sum_degrees fun c hc => by simp [hc]
  have ha : γ.twistAssociator (fun a b c => ω a b c) = P.twistAssociator ω := by
    ext X Y Z
    exact congrArg (· ≫ (α_ X Y Z).hom) (h₃ X Y Z)
  have hl : γ.twistLeftUnitor (fun a b c => ω a b c) = leftUnitor := by
    ext X
    exact (congrArg (_ ≫ ·) (hs _ (fun a => by simp [hω 1 a]) X)).trans (Category.comp_id _)
  have hr : γ.twistRightUnitor (fun a b c => ω a b c) = rightUnitor := by
    ext X
    exact (congrArg (_ ≫ ·) (hs _ (fun a => by simp [hω a 1]) X)).trans (Category.comp_id _)
  have e : (γ.twistMonoidal (fun a b c => ω a b c) ω.isThreeCocycle).toMonoidalCategoryStruct =
      (P.twistedMonoidalCategory ω hω).toMonoidalCategoryStruct := by
    change MonoidalCategoryStruct.mk _ _ _ _ _ (γ.twistAssociator _) (γ.twistLeftUnitor _)
      (γ.twistRightUnitor _) = _
    rw [ha, hl, hr]
    rfl
  unfold Grading.Twist
  congr 4
  cases hA : γ.twistMonoidal (fun a b c => ω a b c) ω.isThreeCocycle
  cases hB : P.twistedMonoidalCategory ω hω
  rw [hA, hB] at e
  cases e
  rfl

end Published3.Links.CocycleTwist
