/-
The pairing of the coend turns the product into the coproduct.
-/
import Canon.Lemmas.TensorCat.BraidingTranspose
import Canon.Lemmas.TensorCat.DualCoendTensor
import Canon.Lemmas.TensorCat.CoendHopfPairing
import Canon.Lemmas.TensorCat.CoendCointegral
import Canon.Lemmas.TensorCat.LegFamily

/-!
# The pairing of the coend is a Hopf pairing

For the coend `F = ∫ X ⊗ X∨` of a braided rigid category with its pairing `ω`, product `m`, unit
and coproduct, `ω(ab, y) = ω(a, ω(b, y₁) y₂)` and `ω(a, 1) = ev(a)`.

* `TensorCat.dualCoendBraidLM_comp_tangle`: the identity of the tangles.
* `TensorCat.IsDualCoend.pairing_mul`: the product against the coproduct.
* `TensorCat.IsDualCoend.pairing_unit`: the unit against the counit.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The loop of `M` around `Y`, before the last evaluation of `Y`: the double braiding of `M∨`
with `Y`, followed by the evaluation of `M`. -/
theorem coendComulLeg_comp_tangle [LeftRigidCategory C] (M Y : C) :
    (M ⊗ (ᘁM : C)) ◁ coendComulLeg Y ≫ (α_ _ _ _).inv ≫
        coendPairingTangle M Y ▷ (Y ⊗ (ᘁY : C)) ≫ (λ_ _).hom =
      (α_ _ _ _).inv ≫ (𝟙 _ ⊗≫ M ◁ ((β_ (ᘁM : C) Y).hom ≫ (β_ Y (ᘁM : C)).hom) ⊗≫
        ε_ (ᘁM : C) M ▷ Y ⊗≫ 𝟙 _) ▷ (ᘁY : C) := by
  set K : (M ⊗ (ᘁM : C)) ⊗ Y ⟶ Y := 𝟙 _ ⊗≫ M ◁ ((β_ (ᘁM : C) Y).hom ≫ (β_ Y (ᘁM : C)).hom) ⊗≫
    ε_ (ᘁM : C) M ▷ Y ⊗≫ 𝟙 _ with hK
  have hT : coendPairingTangle M Y = (α_ _ _ _).inv ≫ K ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y := by
    simp only [coendPairingTangle, hK, MonoidalCategory.tensorHom_def]
    monoidal
  calc _ = 𝟙 _ ⊗≫ (((M ⊗ (ᘁM : C)) ⊗ Y) ◁ η_ (ᘁY : C) Y ≫ K ▷ ((ᘁY : C) ⊗ Y)) ▷ (ᘁY : C) ⊗≫
        ε_ (ᘁY : C) Y ▷ Y ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
        simp only [coendComulLeg, hT]; monoidal
    _ = 𝟙 _ ⊗≫ (K ▷ 𝟙_ C ⊗≫ (Y ◁ η_ (ᘁY : C) Y ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁY : C) Y ▷ Y)) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = (α_ _ _ _).inv ≫ K ▷ (ᘁY : C) := by
        rw [ExactPairing.coevaluation_evaluation]; monoidal

/-- The loop of `L ⊗ M` around `Y` is the loop of `L` around what the loop of `M` leaves of
`Y`. -/
theorem dualCoendBraidLM_comp_tangle [LeftRigidCategory C] (L M Y : C) :
    dualCoendBraidLM L M ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle (L ⊗ M) Y =
      (α_ _ _ _).hom ≫ (L ⊗ (ᘁL : C)) ◁ ((M ⊗ (ᘁM : C)) ◁ coendComulLeg Y ≫ (α_ _ _ _).inv ≫
        coendPairingTangle M Y ▷ (Y ⊗ (ᘁY : C)) ≫ (λ_ _).hom) ≫ coendPairingTangle L Y := by
  rw [coendComulLeg_comp_tangle]
  set K : (M ⊗ (ᘁM : C)) ⊗ Y ⟶ Y := 𝟙 _ ⊗≫ M ◁ ((β_ (ᘁM : C) Y).hom ≫ (β_ Y (ᘁM : C)).hom) ⊗≫
    ε_ (ᘁM : C) M ▷ Y ⊗≫ 𝟙 _ with hK
  let d : ((ᘁM : C) ⊗ (ᘁL : C)) ⟶ (ᘁ(L ⊗ M) : C) := (leftDualTensorIso L M).inv
  -- the loop of `L ⊗ M` read on the dual strands `M∨ ⊗ L∨`
  have hd : (L ⊗ M) ◁ d ▷ (Y ⊗ (ᘁY : C)) ≫ (α_ _ _ _).inv ≫ coendPairingTangle (L ⊗ M) Y =
      𝟙 _ ⊗≫ (L ⊗ M) ◁ (((β_ ((ᘁM : C) ⊗ (ᘁL : C)) Y).hom ≫
        (β_ Y ((ᘁM : C) ⊗ (ᘁL : C))).hom) ▷ (ᘁY : C)) ⊗≫
      (((L ⊗ M) ◁ d ≫ ε_ (ᘁ(L ⊗ M) : C) (L ⊗ M)) ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ _).hom := by
    calc _ = 𝟙 _ ⊗≫ (L ⊗ M) ◁ ((d ▷ Y ≫ (β_ (ᘁ(L ⊗ M) : C) Y).hom ≫
          (β_ Y (ᘁ(L ⊗ M) : C)).hom) ▷ (ᘁY : C)) ⊗≫
          (ε_ (ᘁ(L ⊗ M) : C) (L ⊗ M) ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ _).hom := by
          simp only [coendPairingTangle]; monoidal
      _ = _ := by
          rw [whiskerRight_comp_doubleBraiding]
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
  -- the crossing of `L∨` with `Y` passes the loop of `M`
  have hnat : (β_ (ᘁL : C) ((M ⊗ (ᘁM : C)) ⊗ Y)).hom ≫ K ▷ (ᘁL : C) ≫ (β_ Y (ᘁL : C)).hom =
      (ᘁL : C) ◁ K ≫ (β_ (ᘁL : C) Y).hom ≫ (β_ Y (ᘁL : C)).hom :=
    (BraidedCategory.braiding_naturality_right_assoc (ᘁL : C) K _).symm
  calc dualCoendBraidLM L M ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle (L ⊗ M) Y
      = 𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ (Y ⊗ (ᘁY : C)) ⊗≫
          ((L ⊗ M) ◁ d ▷ (Y ⊗ (ᘁY : C)) ≫ (α_ _ _ _).inv ≫
            coendPairingTangle (L ⊗ M) Y) := by
        simp only [dualCoendBraidLM, d]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((β_ (ᘁL : C) ((M ⊗ (ᘁM : C)) ⊗ Y)).hom ≫ K ▷ (ᘁL : C) ≫
          (β_ Y (ᘁL : C)).hom) ▷ (ᘁY : C) ⊗≫
          (ε_ (ᘁL : C) L ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ _).hom := by
        rw [hd, leftDualTensorIso_inv_comp_evaluation, doubleBraiding_tensor_left,
          BraidedCategory.braiding_tensor_right_hom (ᘁL : C) (M ⊗ (ᘁM : C)) Y, hK]
        simp only [MonoidalCategory.tensorHom_def]
        calc _ = 𝟙 _ ⊗≫ L ◁ (β_ (ᘁL : C) (M ⊗ (ᘁM : C))).hom ▷ Y ▷ (ᘁY : C) ⊗≫
              L ◁ M ◁ ((ᘁM : C) ◁ (β_ (ᘁL : C) Y).hom) ▷ (ᘁY : C) ⊗≫
              L ◁ M ◁ (((β_ (ᘁM : C) Y).hom ≫ (β_ Y (ᘁM : C)).hom) ▷ (ᘁL : C)) ▷ (ᘁY : C) ⊗≫
              L ◁ ((M ⊗ (ᘁM : C)) ◁ (β_ Y (ᘁL : C)).hom ≫
                ε_ (ᘁM : C) M ▷ ((ᘁL : C) ⊗ Y)) ▷ (ᘁY : C) ⊗≫
              ε_ (ᘁL : C) L ▷ (Y ⊗ (ᘁY : C)) ⊗≫ ε_ (ᘁY : C) Y ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by
            rw [whisker_exchange]
            monoidal
    _ = _ := by
        rw [hnat]
        simp only [coendPairingTangle, MonoidalCategory.tensorHom_def]
        monoidal

omit [BraidedCategory C] in
/-- Morphisms out of `(F ⊗ F) ⊗ F` that agree on every triple of legs are equal. -/
theorem IsLegFamily.triple_hom_ext [RigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hi : IsLegFamily i) {Z : C}
    {a b : (F ⊗ F) ⊗ F ⟶ Z}
    (h : ∀ L M Y : C, ((i L ⊗ₘ i M) ⊗ₘ i Y) ≫ a = ((i L ⊗ₘ i M) ⊗ₘ i Y) ≫ b) : a = b := by
  rw [← cancel_epi (α_ F F F).inv]
  refine hi.right_hom_ext fun L => ?_
  apply (tensorLeftHomEquiv (F ⊗ F) (ᘁ(L ⊗ (ᘁL : C)) : C) (L ⊗ (ᘁL : C)) Z).injective
  refine hi.pair_hom_ext fun M Y => ?_
  apply (tensorLeftHomEquiv _ (ᘁ(L ⊗ (ᘁL : C)) : C) (L ⊗ (ᘁL : C)) Z).symm.injective
  rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have e : ∀ c : (F ⊗ F) ⊗ F ⟶ Z, (L ⊗ (ᘁL : C)) ◁ (i M ⊗ₘ i Y) ≫
      i L ▷ (F ⊗ F) ≫ (α_ F F F).inv ≫ c =
        (α_ _ _ _).inv ≫ ((i L ⊗ₘ i M) ⊗ₘ i Y) ≫ c := fun c => by
    rw [← MonoidalCategory.associator_inv_naturality_assoc, whisker_exchange_assoc,
      ← MonoidalCategory.tensorHom_def_assoc]
  exact (e a).trans ((congrArg _ (h L M Y)).trans (e b).symm)

omit [BraidedCategory C] in
/-- Morphisms out of `(F ⊗ F) ⊗ F` that agree on every triple of legs are equal. -/
theorem IsDualCoend.triple_hom_ext [RigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {Z : C}
    {a b : (F ⊗ F) ⊗ F ⟶ Z}
    (h : ∀ L M Y : C, ((i L ⊗ₘ i M) ⊗ₘ i Y) ≫ a = ((i L ⊗ₘ i M) ⊗ₘ i Y) ≫ b) : a = b :=
  hF.isLegFamily.triple_hom_ext h

/-- The pairing turns the product into the coproduct. -/
theorem IsLegFamily.pairing_mul [RigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hi : IsLegFamily i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) {m : F ⊗ F ⟶ F}
    (hm : IsLegMul i m) {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) :
    m ▷ F ≫ ω = (α_ F F F).hom ≫
      F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω := by
  refine hi.triple_hom_ext fun L M Y => ?_
  have hLM := hm.left L M
  have hinner : (i M ⊗ₘ i Y) ≫ F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom =
      ((M ⊗ (ᘁM : C)) ◁ coendComulLeg Y ≫ (α_ _ _ _).inv ≫
        coendPairingTangle M Y ▷ (Y ⊗ (ᘁY : C)) ≫ (λ_ _).hom) ≫ i Y := by
    have e1 : (i M ⊗ₘ i Y) ≫ F ◁ Δ = (M ⊗ (ᘁM : C)) ◁ coendComulLeg Y ≫
        (i M ⊗ₘ (i Y ⊗ₘ i Y)) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        hΔ, Category.comp_id, Category.id_comp]
    calc _ = (M ⊗ (ᘁM : C)) ◁ coendComulLeg Y ≫ (i M ⊗ₘ (i Y ⊗ₘ i Y)) ≫
          (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom := by rw [reassoc_of% e1]
      _ = (M ⊗ (ᘁM : C)) ◁ coendComulLeg Y ≫ (α_ _ _ _).inv ≫
          (((i M ⊗ₘ i Y) ≫ ω) ⊗ₘ i Y) ≫ (λ_ F).hom := by
        rw [MonoidalCategory.associator_inv_naturality_assoc, ← tensorHom_id ω F,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = _ := by
        rw [hω, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
        simp only [Category.assoc]
  calc ((i L ⊗ₘ i M) ⊗ₘ i Y) ≫ m ▷ F ≫ ω
      = (dualCoendBraidLM L M ≫ i (L ⊗ M) ⊗ₘ i Y) ≫ ω := by
        rw [← tensorHom_id m F, tensorHom_comp_tensorHom_assoc, hLM, Category.comp_id]
    _ = dualCoendBraidLM L M ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle (L ⊗ M) Y := by
        rw [← hω, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = _ := by
        rw [dualCoendBraidLM_comp_tangle, MonoidalCategory.associator_naturality_assoc,
          ← hω L Y, ← id_tensorHom (L ⊗ (ᘁL : C)), ← id_tensorHom F,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hinner,
          Category.id_comp, Category.comp_id]

/-- The pairing of the coend turns the product into the coproduct. -/
theorem IsDualCoend.pairing_mul [RigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hF m) {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) :
    m ▷ F ≫ ω = (α_ F F F).hom ≫
      F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω :=
  hF.isLegFamily.pairing_mul hω hm.isLegMul hΔ

/-- Pairing with the unit is the counit. -/
theorem IsLegFamily.pairing_unit [LeftRigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hi : IsLegFamily i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) {e : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) :
    (ρ_ F).inv ≫ F ◁ coendUnit (𝟭 C) i ≫ ω = e := by
  refine hi.hom_ext fun X => ?_
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  let c : 𝟙_ C ⟶ 𝟙_ C ⊗ (ᘁ(𝟙_ C) : C) :=
    η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv
  have hu : coendUnit (𝟭 C) i = c ≫ i (𝟙_ C) := by simp [coendUnit, c]
  have hc : c ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) = 𝟙 _ := by
    have h := ev_unit_comp (C := C) (𝟙 (𝟙_ C ⊗ (ᘁ(𝟙_ C) : C)))
    have : IsIso (ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)) := by
      have hz := ExactPairing.coevaluation_evaluation (ᘁ(𝟙_ C) : C) (𝟙_ C)
      refine ⟨c, by simpa [c] using h, ?_⟩
      calc c ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
            (α_ _ _ _).inv ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ _).hom := by
            simp only [c, unitors_equal]; monoidal
        _ = 𝟙 _ := by rw [hz]; simp
    rw [← cancel_epi (ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)), Category.comp_id]
    conv_rhs => rw [← Category.id_comp (ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C))]
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (by simpa [c] using h)
  calc i X ≫ (ρ_ F).inv ≫ F ◁ coendUnit (𝟭 C) i ≫ ω
      = (ρ_ _).inv ≫ (X ⊗ (ᘁX : C)) ◁ c ≫ (i X ⊗ₘ i (𝟙_ C)) ≫ ω := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hu,
          MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.tensorHom_def',
          Category.assoc]
    _ = (ρ_ _).inv ≫ (X ⊗ (ᘁX : C)) ◁ c ≫
          (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
        rw [hω]
        simp only [coendPairingTangle, braiding_tensorUnit_left, braiding_tensorUnit_right]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = _ := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, hc, Category.id_comp, he,
          tensorHom_id, whiskerRight_id]
        simp [unitors_equal]

/-- Pairing with the unit of the coend is its counit. -/
theorem IsDualCoend.pairing_unit [LeftRigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) {e : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) :
    (ρ_ F).inv ≫ F ◁ coendUnit (𝟭 C) i ≫ ω = e :=
  hF.isLegFamily.pairing_unit hω he

end TensorCat
