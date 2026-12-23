/-
Sphericality of a ribbon structure: for the two-sided duals given by the braiding and the
twist, the left trace of an endomorphism is its right trace.
-/
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# A ribbon structure is spherical

Let `θ` be an automorphism of the identity functor of a braided monoidal category with duals.
A right dual `X'` of `X` becomes a left dual through `Pivotal.twistedSwap X X' (θ.app X)`, and
`TensorCat.ribbonTrace θ` is the right trace for this two-sided dual.

* `TensorCat.IsTwist.ribbonTrace_eq_rightTrace_dual`: for a twist, the trace of an endomorphism
  `g` of the dual `X'` is the loop through `X' ⊗ X` closed by the twisted coevaluation and the
  given evaluation.
* `TensorCat.IsRibbon.leftTrace_eq_ribbonTrace`, `TensorCat.IsRibbon.leftTrace_eq_rightTrace`:
  for a ribbon structure the left trace of `f : X ⟶ X` is its trace, hence its right trace.
* `TensorCat.IsRibbon.leftTrace_id`: the left dimension of `X` is `TensorCat.ribbonDim θ X`.
* `TensorCat.IsRibbon.ribbonTrace_braiding_inv_self`: for a ribbon structure the trace of the
  inverse braiding of `X` with itself is the trace of the inverse twist of `X`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [RightRigidCategory C] in
/-- For a twist `θ` and a right dual `X'` of `X`: the twist on `X'`, then the double braiding,
then the evaluation, is the inverse twist on `X` followed by the evaluation. -/
theorem IsTwist.whiskerRight_app_comp_monodromy_comp_evaluation (h : IsTwist θ) (X X' : C)
    [ExactPairing X X'] :
    θ.hom.app X' ▷ X ≫ Pivotal.monodromy X' X ≫ ε_ X X' = X' ◁ θ.inv.app X ≫ ε_ X X' := by
  have hnat : θ.hom.app (X' ⊗ X) ≫ ε_ X X' = ε_ X X' := by
    have := θ.hom.naturality (ε_ X X')
    rw [h.app_unit] at this
    simpa using this.symm
  rw [h X' X] at hnat
  exact Pivotal.whiskerRight_comp_monodromy_comp_evaluation X X' (θ.app X) (θ.hom.app X')
    (by simpa [Pivotal.monodromy] using hnat)

/-- For a twist `θ`, the trace of an endomorphism `g` of a right dual `X'` of `X` is the loop
through `X' ⊗ X` closed by the coevaluation of the twisted pairing `(X', X)` and the given
evaluation `X' ⊗ X ⟶ 𝟙`. -/
theorem IsTwist.ribbonTrace_eq_rightTrace_dual (h : IsTwist θ) (X X' : C) [ExactPairing X X']
    (g : X' ⟶ X') :
    ribbonTrace θ g = @Pivotal.rightTrace C _ _ X' X (Pivotal.twistedSwap X X' (θ.app X)) _ g := by
  let _ := Pivotal.twistedSwap X X' (θ.app X)
  have hcore := h.whiskerRight_app_comp_monodromy_comp_evaluation X X'
  dsimp only [Pivotal.monodromy] at hcore
  dsimp only [Pivotal.rightTrace]
  rw [Pivotal.twistedSwap_coevaluation]
  calc
    _ = (η_ X X' ≫ (β_ X' X).inv) ≫ (g ≫ θ.hom.app X') ▷ X ≫ (β_ X' X).hom ≫
          Pivotal.swapEvaluation X X' :=
      @ribbonTrace_eq_of_exactPairing C _ _ _ _ θ X' X (exactPairing_swap X X') _
    _ = (η_ X X' ≫ (β_ X' X).inv) ≫ g ▷ X ≫ (θ.hom.app X' ▷ X ≫ ((β_ X' X).hom ≫
          (β_ X X').hom) ≫ ε_ X X') := by
      simp [Pivotal.swapEvaluation]
    _ = (η_ X X' ≫ (β_ X' X).inv) ≫ (g ▷ X ≫ X' ◁ θ.inv.app X) ≫ ε_ X X' := by
      rw [hcore]; simp
    _ = _ := by
      rw [← whisker_exchange]; simp

/-- A ribbon structure is spherical: for the two-sided dual `X'` of `X` given by the braiding
and the twist, the left trace of an endomorphism of `X` is its trace. -/
theorem IsRibbon.leftTrace_eq_ribbonTrace (h : IsRibbon θ) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) :
    @Pivotal.leftTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (θ.app X)) f = ribbonTrace θ f := by
  let _ := Pivotal.twistedSwap X X' (θ.app X)
  rw [← Pivotal.rightTrace_rightMate X X' f, ← h.1.ribbonTrace_eq_rightTrace_dual X X',
    ribbonTrace_rightMate h]

/-- A ribbon structure is spherical: for the two-sided dual `X'` of `X` given by the braiding
and the twist, the left and the right trace of an endomorphism of `X` agree. -/
theorem IsRibbon.leftTrace_eq_rightTrace (h : IsRibbon θ) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) :
    @Pivotal.leftTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (θ.app X)) f =
      @Pivotal.rightTrace C _ _ X X' _ (Pivotal.twistedSwap X X' (θ.app X)) f := by
  rw [h.leftTrace_eq_ribbonTrace, ribbonTrace_eq_rightTrace_of_exactPairing θ X X']

/-- For a ribbon structure, the left dimension of `X`, computed with the chosen dual and the
twisted pairing, is the dimension of `X`. -/
theorem IsRibbon.leftTrace_id (h : IsRibbon θ) (X : C) :
    @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) = ribbonDim θ X :=
  h.leftTrace_eq_ribbonTrace X Xᘁ (𝟙 X)

/-- If automorphisms `t` of `X` and `t'` of `Xᘁ` satisfy the two evaluation identities of a
ribbon structure, then the double braiding on `Xᘁ ⊗ X` followed by the evaluation is the
evaluation after `t⁻¹ ∘ t⁻¹` on `X`. -/
theorem monodromy_comp_evaluation_of_iso (X : C) (t : X ≅ X) (t' : (Xᘁ : C) ≅ (Xᘁ : C))
    (h1 : t'.hom ▷ X ≫ ((β_ (Xᘁ : C) X).hom ≫ (β_ X (Xᘁ : C)).hom) ≫ ε_ X (Xᘁ : C) =
      (Xᘁ : C) ◁ t.inv ≫ ε_ X (Xᘁ : C))
    (h2 : t'.hom ▷ X ≫ ε_ X (Xᘁ : C) = (Xᘁ : C) ◁ t.hom ≫ ε_ X (Xᘁ : C)) :
    (β_ (Xᘁ : C) X).hom ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) =
      (Xᘁ : C) ◁ (t.inv ≫ t.inv) ≫ ε_ X (Xᘁ : C) := by
  have h3 : t'.inv ▷ X ≫ ε_ X (Xᘁ : C) = (Xᘁ : C) ◁ t.inv ≫ ε_ X (Xᘁ : C) := by
    calc t'.inv ▷ X ≫ ε_ X (Xᘁ : C)
        = t'.inv ▷ X ≫ (Xᘁ : C) ◁ t.inv ≫ (Xᘁ : C) ◁ t.hom ≫ ε_ X (Xᘁ : C) := by simp
      _ = (Xᘁ : C) ◁ t.inv ≫ t'.inv ▷ X ≫ (Xᘁ : C) ◁ t.hom ≫ ε_ X (Xᘁ : C) := by
          rw [← whisker_exchange_assoc]
      _ = (Xᘁ : C) ◁ t.inv ≫ t'.inv ▷ X ≫ t'.hom ▷ X ≫ ε_ X (Xᘁ : C) := by rw [h2]
      _ = (Xᘁ : C) ◁ t.inv ≫ ε_ X (Xᘁ : C) := by simp
  calc (β_ (Xᘁ : C) X).hom ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)
      = t'.inv ▷ X ≫ t'.hom ▷ X ≫ ((β_ (Xᘁ : C) X).hom ≫ (β_ X (Xᘁ : C)).hom) ≫
          ε_ X (Xᘁ : C) := by simp
    _ = t'.inv ▷ X ≫ (Xᘁ : C) ◁ t.inv ≫ ε_ X (Xᘁ : C) := by rw [h1]
    _ = (Xᘁ : C) ◁ t.inv ≫ t'.inv ▷ X ≫ ε_ X (Xᘁ : C) := by rw [← whisker_exchange_assoc]
    _ = (Xᘁ : C) ◁ (t.inv ≫ t.inv) ≫ ε_ X (Xᘁ : C) := by
        rw [h3, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The inverse braiding of `X` with itself, closed on its second strand.  If the double
braiding on `Xᘁ ⊗ X` followed by the evaluation is the evaluation after `t⁻¹ ∘ t⁻¹`, then the
composite `X ⟶ X ⊗ X ⊗ Xᘁ ⟶ X ⊗ X ⊗ Xᘁ ⟶ X` of the coevaluation of `X`, the inverse braiding
on the first two factors, and on the last two factors `t ⊗ 𝟙`, the braiding and the evaluation
of `X`, is `t⁻¹`. -/
theorem braiding_inv_self_closed (X : C) (t : X ≅ X)
    (hmon : (β_ (Xᘁ : C) X).hom ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) =
      (Xᘁ : C) ◁ (t.inv ≫ t.inv) ≫ ε_ X (Xᘁ : C)) :
    (ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).inv ≫ (β_ X X).inv ▷ (Xᘁ : C) ≫
        (α_ X X (Xᘁ : C)).hom ≫
          X ◁ (t.hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ≫ (ρ_ X).hom =
      t.inv := by
  have hev : t.hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) =
      (β_ (Xᘁ : C) X).inv ≫ (Xᘁ : C) ◁ t.inv ≫ ε_ X (Xᘁ : C) := by
    calc t.hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)
        = t.hom ▷ (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv ≫ (β_ (Xᘁ : C) X).hom ≫
            (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by rw [Iso.inv_hom_id_assoc]
      _ = (β_ (Xᘁ : C) X).inv ≫ (Xᘁ : C) ◁ t.hom ≫
            (Xᘁ : C) ◁ (t.inv ≫ t.inv) ≫ ε_ X (Xᘁ : C) := by
          rw [hmon, braiding_inv_naturality_left_assoc]
      _ = _ := by simp
  have hex := hexagon_reverse_inv X (Xᘁ : C) X
  have hnat := braiding_inv_naturality_right X (η_ X (Xᘁ : C))
  have hzig := ExactPairing.evaluation_coevaluation X (Xᘁ : C)
  calc
    _ = (ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).inv ≫
          ((β_ X X).inv ▷ (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).hom ≫ X ◁ (β_ (Xᘁ : C) X).inv) ≫
            X ◁ (Xᘁ : C) ◁ t.inv ≫ X ◁ ε_ X (Xᘁ : C) ≫ (ρ_ X).hom := by
      rw [hev]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ X).inv ≫ (X ◁ η_ X (Xᘁ : C) ≫ (β_ (X ⊗ (Xᘁ : C)) X).inv) ≫
          (α_ X (Xᘁ : C) X).hom ≫ X ◁ (Xᘁ : C) ◁ t.inv ≫ X ◁ ε_ X (Xᘁ : C) ≫
            (ρ_ X).hom := by
      rw [← hex]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom ≫
          X ◁ (Xᘁ : C) ◁ t.inv ≫ X ◁ ε_ X (Xᘁ : C) ≫ (ρ_ X).hom := by
      rw [hnat, braiding_inv_tensorUnit_left]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = t.inv ≫ (λ_ X).inv ≫ (η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom ≫
          X ◁ ε_ X (Xᘁ : C)) ≫ (ρ_ X).hom := by
      rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
        ← leftUnitor_inv_naturality_assoc]
      simp only [Category.assoc]
    _ = t.inv := by
      rw [hzig]
      simp

/-- For a ribbon structure, the trace of the inverse braiding of `X` with itself is the trace
of the inverse twist of `X`: a negative kink is removed at the cost of an inverse twist. -/
theorem IsRibbon.ribbonTrace_braiding_inv_self (h : IsRibbon θ) (X : C) :
    ribbonTrace θ (β_ X X).inv = ribbonTrace θ (θ.inv.app X) := by
  have hmon := monodromy_comp_evaluation_of_iso X (θ.app X) (θ.app (Xᘁ : C))
    (h.1.whiskerRight_app_comp_monodromy_comp_evaluation X (Xᘁ : C))
    (h.whiskerRight_app_comp_evaluation X (Xᘁ : C))
  rw [ribbonTrace_eq_ribbonTrace_rightPartialTrace h.1 (β_ X X).inv]
  exact congrArg (ribbonTrace θ) (braiding_inv_self_closed X (θ.app X) hmon)

end TensorCat
