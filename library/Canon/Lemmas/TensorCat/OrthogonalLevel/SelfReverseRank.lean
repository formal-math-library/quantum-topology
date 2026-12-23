/-
A category labelled by the weights of `SO(2n+1)` at level `2n+1` is its own reverse.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Categorification
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Labelling
import Canon.Lemmas.TensorCat.OrthogonalLevel.SelfReverse
import Canon.Lemmas.TensorCat.VecG.CenterLift

/-!
# Odd orthogonal groups at equal rank and level

* `TensorCat.OrthogonalLevel.isBraidedEquivalent_revBraided_of_isVectorLabelling`: a braided
  category labelled by the weights of `SO(2n+1)` at level `2n+1` is braided equivalent to its
  reverse.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TubaWenzl TensorCat.RepParity

namespace TubaWenzl

/-- The permutation of a label set keeps the parity of the number of boxes. -/
theorem IsLabelSetB.even_card_add {n M : ℕ} {two : Bool} {S : Set YoungDiagram}
    {σ : Equiv.Perm YoungDiagram} (hS : IsLabelSetB n two M S σ) (hc : IsConnectedBelow S)
    {μ : YoungDiagram} (hμ : μ ∈ S) : Even (μ.card + (σ μ).card) := by
  induction h : μ.card generalizing μ with
  | zero =>
    have hbot := (hS.colDiagram (j := 0) (Nat.zero_le _)).2
    rw [colDiagram_zero] at hbot
    obtain rfl : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.1 h)
    rw [hbot, h]
    exact Even.zero
  | succ m ih =>
    obtain ⟨ν, hν, hle, hcard⟩ := hc μ hμ (by omega)
    have h1 := ((hS.adjacent_iff ν hν μ hμ).1 (Or.inl ⟨hle, hcard⟩)).1
    have h2 := ih hν (by omega)
    rw [Nat.even_iff] at h2 ⊢
    rw [Nat.odd_iff] at h1
    omega

end TubaWenzl

namespace TensorCat.OrthogonalLevel

universe w v u

/-- The objects with the trivial action of `ℤˣ` are those of the category. -/
instance {C : Type u} [Category.{v} C] : (Action.trivialFunctor C ℤˣ).Full :=
  ⟨fun f => ⟨f.hom, Action.Hom.ext rfl⟩⟩

variable {n : ℕ}

/-- **A braided category labelled by the weights of `SO(2n+1)` at level `2n+1` is braided equivalent
to its reverse.** -/
theorem isBraidedEquivalent_revBraided_of_isVectorLabelling (hn : 1 ≤ n) {A : Type w} [Ring A]
    {B : Set A} (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {L : (Fin n → ℤ) → 𝒞.C} {X : 𝒞.C}
    [Simple X] (hL : IsVectorLabelling (weightsB n true (2 * n + 1)) (loopsB n true (2 * n + 1))
      L X) :
    IsBraidedEquivalent ℂ 𝒞.C (RevBraided 𝒞.C) := by
  have := 𝒞.isTensor
  have := 𝒞.isSemisimple
  have := 𝒞.isTensor.monoidalPreadditiveB
  have := 𝒞.isTensor.monoidalLinear
  have := isSemisimple_action ℂ (C := 𝒞.C)
  have := isTensor_action ℂ (C := 𝒞.C)
  have : ∀ Y Z : Action 𝒞.C ℤˣ, FiniteDimensional ℂ (Y ⟶ Z) :=
    (inferInstance : IsLocallyFinite ℂ (Action 𝒞.C ℤˣ)).finite_hom
  obtain ⟨σ, hS⟩ := exists_isLabelSetB_completedLabels hn (M := 2 * n + 1) (by omega)
  have hlab := hL.isBoxRuleLabelling hn hS
  have hN : 3 ≤ 2 * n + 1 := by omega
  have hc := isConnectedBelow_completedLabels hN hN
  obtain ⟨γ, hγ⟩ := exists_parityGrading ℂ hlab hc
  have hrev : IsBraidedEquivalent ℂ (γ.component 1).FullSubcategory
      (RevBraided (γ.component 1).FullSubcategory) :=
    isBraidedEquivalent_component_one_revBraided hN 𝒞.withSign hlab γ hγ
  -- the even simple objects are those with the trivial action
  have key (W : Action 𝒞.C ℤˣ) (hW : Simple W) :
      (γ.component 1 W ∧ ∃ Y, Nonempty (W ≅ Action.trivial ℤˣ Y)) ∨
        γ.component (Multiplicative.ofAdd 1) W ∧
          ∃ Y, Nonempty (W ≅ scalarAction (signChar ℂ) Y) := by
    obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, -⟩ := hlab.2.2.2.2.1 W hW
    have hp := hS.even_card_add hc hμ
    have h1 := γ.of_iso e.symm (hγ μ hμ)
    rcases Nat.even_or_odd μ.card with h | h
    · have hb : boxParity μ = 1 := by
        rw [boxParity, (ZMod.natCast_eq_zero_iff_even).2 h]
        rfl
      have h2 : signChar ℂ ^ (σ μ).card = 1 :=
        (signChar_pow_eq_iff (b := 0)).2 ((Nat.even_add.1 hp).1 h)
      rw [signLabel, h2] at e
      exact Or.inl ⟨hb ▸ h1, _, ⟨e ≪≫ scalarActionIso (isScalarAction_one _)⟩⟩
    · have hb : boxParity μ = Multiplicative.ofAdd 1 := by
        rw [boxParity, (ZMod.natCast_eq_one_iff_odd).2 h]
      have h2 : signChar ℂ ^ (σ μ).card = signChar ℂ ^ 1 :=
        signChar_pow_eq_iff.2 (by
          rw [Nat.odd_iff] at h
          rw [Nat.even_iff] at hp ⊢
          omega)
      rw [signLabel, h2, pow_one] at e
      exact Or.inr ⟨hb ▸ h1, _, ⟨e⟩⟩
  let Q := γ.component 1
  have hsimple (Y : 𝒞.C) (hY : Simple Y) : Q (Action.trivial ℤˣ Y) :=
    γ.of_iso (scalarActionIso (isScalarAction_one (k := ℂ) Y))
      ((key _ ((simple_scalarAction_iff 1 Y).2 hY)).elim And.left fun ⟨_, _, e⟩ =>
        absurd (nonempty_scalarAction_iso_iff.1 e).1.symm signChar_ne_one)
  have hsum (Y : 𝒞.C) : Q ((Action.trivialFunctor 𝒞.C ℤˣ).obj Y) := by
    obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Y
    exact γ.of_iso ((Action.trivialFunctor 𝒞.C ℤˣ).mapIso e.symm) (γ.biproduct_mem 1
      ((Action.trivialFunctor 𝒞.C ℤˣ).mapBicone b) (isBilimitOfPreserves _ hb)
      fun j => hsimple _ (hT j))
  -- the even part is the category itself
  let F : 𝒞.C ⥤ Q.FullSubcategory := Q.lift (Action.trivialFunctor 𝒞.C ℤˣ) hsum
  let _ : F.Braided :=
    { SubcategoryLift.monoidal _ (Action.trivialFunctor 𝒞.C ℤˣ) hsum with
      braided := fun U V =>
        ObjectProperty.hom_ext _ (Functor.Braided.braided (F := Action.trivialFunctor 𝒞.C ℤˣ) U V) }
  have : F.Additive := SubcategoryLift.additive _ (Action.trivialFunctor 𝒞.C ℤˣ) _
  have : F.Linear ℂ := SubcategoryLift.linear _ (Action.trivialFunctor 𝒞.C ℤˣ) _
  have : F.Full := ⟨fun {U V} f => ⟨(Action.trivialFunctor 𝒞.C ℤˣ).preimage f.hom,
    ObjectProperty.hom_ext _ ((Action.trivialFunctor 𝒞.C ℤˣ).map_preimage f.hom)⟩⟩
  have : F.Faithful := ⟨fun {U V} f f' h =>
    (Action.trivialFunctor 𝒞.C ℤˣ).map_injective (congrArg (fun m => m.hom) h)⟩
  have : HasFiniteBiproducts 𝒞.C := .of_hasFiniteProducts
  have : F.EssSurj := Functor.essSurj_of_sum_comp_eq_id F fun Y => by
    obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Y.obj
    have hY : Q b.pt := γ.of_iso e Y.property
    have heven (j) : ∃ Z, Nonempty (T j ≅ Action.trivial ℤˣ Z) := by
      refine (key _ (hT j)).elim And.right fun h => ?_
      have := hT j
      exact absurd (γ.isZero_of_mem_of_mem (by decide) h.1
        (γ.of_retract (b.ι j) (b.π j) (by simp) hY)) (Simple.not_isZero (T j))
    choose Z i using heven
    refine ⟨Fin m, inferInstance, Z,
      fun j => ObjectProperty.homMk (e.hom ≫ b.π j ≫ (i j).some.hom),
      fun j => ObjectProperty.homMk ((i j).some.inv ≫ b.ι j ≫ e.inv), ?_⟩
    apply Q.ι.map_injective
    rw [Q.ι.map_sum, Q.ι.map_id]
    have ht : ∑ j, e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv = 𝟙 Y.obj := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
        e.hom_inv_id]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans ht
    change (e.hom ≫ b.π j ≫ (i j).some.hom) ≫ (i j).some.inv ≫ b.ι j ≫ e.inv = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have : F.IsEquivalence := { }
  have hF : IsBraidedEquivalent ℂ 𝒞.C Q.FullSubcategory :=
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  have hF' : IsBraidedEquivalent ℂ (RevBraided 𝒞.C) (RevBraided Q.FullSubcategory) :=
    ⟨RevBraided.map F, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  exact (hF.trans hrev).trans hF'.symm

end TensorCat.OrthogonalLevel
