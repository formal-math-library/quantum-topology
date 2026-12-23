import Canon.Lemmas.SatakeTheory.Existence.AlgebraExchange
import Canon.Lemmas.SatakeTheory.Existence.CoendAlgebra
import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin

/-!
# The exchange of a coend

Let the convolutions of two values on the diagonal of a monoidal functor of two variables in both
orders be compared by an isomorphism of both variables.  Then the coend has an exchange: it is a
commutative algebra over one label.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main result

* `SatakeTheory.OneLabelFunctor.IsCoendAlgebra.nonempty_exchange`: the exchange.
-/

universe w v₁ u₁ v u

open CategoryTheory Functor Opposite MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open scoped CategoryTheory.Prod
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {E : OneLabelFunctor (Cᵒᵖ × C) P}
  {Λ : Type*} {V : Λ → C} {A : StepAlgebra P} {ι : ∀ W, E.toFunctor.obj (op W, W) ⟶ A.obj}

attribute [local instance] isHomLift_map isStronglyCocartesian_fst isStronglyCocartesian_snd
  isStronglyCocartesian_mul

/-- **The coend of a commutative monoidal functor is commutative.** -/
theorem IsCoendAlgebra.nonempty_exchange (hP : HasTuples P) (h : E.IsCoendAlgebra V A ι)
    (β : ∀ l m, V l ⊗ V m ≅ V m ⊗ V l)
    (hβ : ∀ l m, E.IsExchangedBy (V := (op (V l), V l)) (W := (op (V m), V m))
      ((β l m).inv.op ×ₘ (β l m).hom)) : Nonempty (StepAlgebra.Exchange A) := by
  have hP' := hP.hasStepTuples
  have hιl := h.isHomLift
  have hm := fun {p : ℕ} (i : Fin p) => h.isStronglyCocartesian_member i
  have hm₀ : P.IsStronglyCocartesian (firstSteps 1) (A.member (0 : Fin 2)) := firstSteps_one ▸ hm 0
  have hm₁ : P.IsStronglyCocartesian (lastSteps 1) (A.member (1 : Fin 2)) := lastSteps_one ▸ hm 1
  choose t ht ht₀ ht₁ using fun V W => (hP'.existsUnique_pair (A.member (0 : Fin 2))
    (A.member 1) (𝟙 (steps 2)) (E.fst (op V, V) (op W, W) ≫ ι V) (E.snd _ _ ≫ ι W)).exists
  have hsum := isSumOver_pair hP' (fun l => hιl _) h.keepsSums A.member (fun i => hm i) t ht ht₀ ht₁
  obtain ⟨J, join, hjoin⟩ := hP'.exists_lift (joinSteps 1 (Equiv.refl _)) (A.obj_tuple 2)
  have hJ := IsHomLift.codomain_eq P (joinSteps 1 (Equiv.refl _)) join
  -- the joins of summands
  choose s hs hs₀ hs₁ using fun l m => exists_swap (F := E) hP (op (V l), V l) (op (V m), V m)
  choose J' J'' a a' ρ δ ha ha' hρ hδ haρ haδ has using fun l m =>
    hβ l m (s l m) (hs₀ l m) (hs₁ l m)
  have htj : ∀ l m, P.IsHomLift (joinSteps 1 (Equiv.refl _)) (t (V l) (V m) ≫ join) := fun l m =>
    isHomLift_comp (ht _ _) hjoin.toIsHomLift (Category.id_comp _).symm
  choose χ hχ hχa using fun l m => exists_fac (g := 𝟙 _) (ha l m) (htj l m)
    (Category.comp_id _).symm
  obtain ⟨x, ⟨hx, hxt⟩, -⟩ := hsum (joinSteps 1 (Equiv.swap 0 1))
    (fun _ => Option.some_ne_none _) hJ (fun y => a' (y 0) (y 1) ≫ χ (y 0) (y 1)) fun y =>
      isHomLift_comp (ha' _ _).toIsHomLift (hχ _ _) (Category.comp_id _).symm
  refine ⟨⟨J, join, hjoin, x, hx, fun {F} σ _ => ?_, fun κ hκ hκ' => ?_⟩⟩
  · -- labels apart
    have e := joinSteps_separateLabels.{w} (n := 1) (Equiv.swap 0 1) (Equiv.refl _)
    have hl : P.IsHomLift (joinSteps 1 (Equiv.swap 0 1) ≫ separateLabels 1) (join ≫ σ) :=
      isHomLift_comp hjoin.toIsHomLift inferInstance e
    have hl' : P.IsHomLift (joinSteps 1 (Equiv.swap 0 1) ≫ separateLabels 1) (x ≫ σ) :=
      inferInstance
    refine (hsum _ (fun _ => Option.some_ne_none _)
      (IsHomLift.codomain_eq P (separateLabels 1) σ) (fun y => t _ _ ≫ join ≫ σ)
      fun y => isHomLift_comp (ht _ _) hl (Category.id_comp _).symm).unique ⟨hl', fun y => ?_⟩
        ⟨hl, fun y => rfl⟩
    obtain ⟨ω, -, hω⟩ := exists_fac (g := 𝟙 _) (hρ (y 0) (y 1)) (ψ := χ _ _ ≫ σ)
      (isHomLift_comp (g := separateLabels 1) (hχ _ _) inferInstance (Category.id_comp _).symm)
      (Category.comp_id _).symm
    rw [← Category.assoc, hxt, Category.assoc, ← hω, ← reassoc_of% haρ, hω, reassoc_of% hχa]
  · -- labels together
    have hl : P.IsHomLift (joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1)
        (A.map (selectSteps (Equiv.swap (0 : Fin 2) 1).toEmbedding) ≫ A.mul) :=
      isHomLift_comp (A.isHomLift_map _) A.isHomLift_mul StepAlgebra.joinSteps_swap_mergeLabels
    have hl' : P.IsHomLift (joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1) (x ≫ κ) :=
      isHomLift_comp hx hκ rfl
    have hK : P.obj A.obj = steps 1 := IsHomLift.codomain_eq P convolvePair A.mul
    have key : ∀ l m, a' l m ≫ χ l m ≫ κ =
        t (V l) (V m) ≫ A.map (selectSteps (Equiv.swap (0 : Fin 2) 1).toEmbedding) ≫ A.mul := by
      intro l m
      have e₁ : χ l m ≫ κ = δ l m ≫ ι (V l ⊗ V m) := by
        refine eq_of_fac (g := mergeLabels 1) (ha l m)
          (isHomLift_comp (hχ l m) hκ (Category.id_comp _).symm)
          (isHomLift_comp (hδ l m).toIsHomLift (hιl _) (Category.comp_id _).symm) ?_
        rw [reassoc_of% hχa, hκ', reassoc_of% haδ]
        exact h.isMulAt (V l) (V m) _ (ht _ _) (ht₀ _ _) (ht₁ _ _)
      have e₂ : t (V l) (V m) ≫ A.map (selectSteps (Equiv.swap (0 : Fin 2) 1).toEmbedding) =
          s l m ≫ t (V m) (V l) := by
        refine hP.hom_ext_pair (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide)
          (show (0 : Fin 2) ≠ 1 by decide) (positionMap_steps (0 : Fin 2) ▸ hm (0 : Fin 2))
          (positionMap_steps (1 : Fin 2) ▸ hm (1 : Fin 2)) ?_ ?_
        · rw [Category.assoc, A.map_selectSteps_comp, Category.assoc, ht₀, reassoc_of% hs₀]
          exact ht₁ _ _
        · rw [Category.assoc, A.map_selectSteps_comp, Category.assoc, ht₁, reassoc_of% hs₁]
          exact ht₀ _ _
      rw [e₁, ← Category.assoc (t _ _), e₂, Category.assoc,
        h.isMulAt (V m) (V l) _ (ht _ _) (ht₀ _ _) (ht₁ _ _), ← reassoc_of% has]
      exact congrArg (a' l m ≫ δ l m ≫ ·) (h.isDinatural.map_iso (β l m)).symm
    refine (hsum _ (fun _ => Option.some_ne_none _) hK (fun y => t _ _ ≫ _) fun y =>
      isHomLift_comp (ht _ _) hl (Category.id_comp _).symm).unique
        ⟨hl', fun y => ?_⟩ ⟨hl, fun y => rfl⟩
    rw [← Category.assoc, hxt, Category.assoc]
    exact key _ _

end SatakeTheory.OneLabelFunctor
