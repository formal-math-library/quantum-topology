import Canon.Lyubashenko.Proofs.Contraction.Slices
import Canon.TensorCat.CoendHopfPairing

/-!
# Closing a pair of neighbouring strands through the coend

A pair of neighbouring strands of one colour and opposite directions maps to the coend of
`Xᘁ ⊗ X`, after a twisted braiding when it is `X ⊗ Xᘁ`.  A family on the lines that is dinatural
in the colour of the pair factors through this leg in one way, also beside other strands.

## Main definitions

* `Lyubashenko.Contraction.pairLine`: the two strands, with a colour for either direction.
* `Lyubashenko.Contraction.legS`: the slice of the leg.
* `Lyubashenko.Contraction.pointS`: the slice of an element of the coend.

## Main results

* `Lyubashenko.Contraction.existsUnique_legS_comp`: factorisation through the legs beside other
  strands.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- Two strands of opposite directions, the left one upward when the flag holds, with one colour
for the upward and one for the downward strand. -/
abbrev pairLine : Bool → C → C → List (TangleEnd C)
  | true, A, B => [(A, true), (B, false)]
  | false, A, B => [(B, false), (A, true)]

/-- A morphism on the upward strand of a pair, as a word of one slice. -/
def upW : Bool → ∀ {A B : C}, (A ⟶ B) → List (Sl C)
  | true, _, B, g => [upS [] [(B, false)] g]
  | false, _, B, g => [upS [(B, false)] [] g]

/-- The mate of a morphism on the downward strand of a pair, as a word of one slice. -/
def downW : Bool → ∀ {A B : C}, (A ⟶ B) → List (Sl C)
  | true, A, _, g => [downS [(A, true)] [] g]
  | false, A, _, g => [downS [] [(A, true)] g]

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem isPath_upW : ∀ (d : Bool) {A B : C} (g : A ⟶ B),
    IsPath (pairLine d A B) (upW d g) (pairLine d B B)
  | true, _, _, _ => ⟨rfl, rfl⟩
  | false, _, _, _ => ⟨rfl, rfl⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem isPath_downW : ∀ (d : Bool) {A B : C} (g : A ⟶ B),
    IsPath (pairLine d A B) (downW d g) (pairLine d A A)
  | true, _, _, _ => ⟨rfl, rfl⟩
  | false, _, _, _ => ⟨rfl, rfl⟩

/-- A pair as `Bᘁ ⊗ A`, through the twisted braiding when the left strand points up. -/
def pairIso : ∀ (d : Bool) (A B : C), lineObj (pairLine d A B) ≅ (Bᘁ : C) ⊗ A
  | false, A, B => whiskerLeftIso (Bᘁ : C) (ρ_ A)
  | true, A, B =>
    whiskerLeftIso A (ρ_ (Bᘁ : C)) ≪≫ whiskerRightIso (twist A) (Bᘁ : C) ≪≫ β_ A (Bᘁ : C)

/-- The passage to `Bᘁ ⊗ A` is natural in the upward strand. -/
theorem evalPath_upW_comp_pairIso : ∀ (d : Bool) {A B : C} (g : A ⟶ B),
    evalPath id boxMap (upW d g) (isPath_upW d g) ≫ (pairIso d B B).hom =
      (pairIso d A B).hom ≫ (Bᘁ : C) ◁ g
  | true, A, B, g => by
    change (𝟙 (endsObject id [(A, true), (B, false)]) ≫
        Slice.eval id boxMap (upS [] [(B, false)] g) ≫
        𝟙 (endsObject id [(B, true), (B, false)])) ≫ (B ◁ (ρ_ (Bᘁ : C)).hom ≫
          (twist B).hom ▷ (Bᘁ : C) ≫ (β_ B (Bᘁ : C)).hom) =
      (A ◁ (ρ_ (Bᘁ : C)).hom ≫ (twist A).hom ▷ (Bᘁ : C) ≫ (β_ A (Bᘁ : C)).hom) ≫ (Bᘁ : C) ◁ g
    simp only [upS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject]
    calc
      _ = 𝟙 _ ⊗≫ ((g ≫ (twist B).hom) ▷ (Bᘁ : C) ≫ (β_ B (Bᘁ : C)).hom) := by monoidal
      _ = _ := by
        rw [twist_naturality, comp_whiskerRight, Category.assoc,
          BraidedCategory.braiding_naturality_left]
        monoidal
  | false, A, B, g => by
    change (𝟙 (endsObject id [(B, false), (A, true)]) ≫
        Slice.eval id boxMap (upS [(B, false)] [] g) ≫
        𝟙 (endsObject id [(B, false), (B, true)])) ≫ (Bᘁ : C) ◁ (ρ_ B).hom =
      (Bᘁ : C) ◁ (ρ_ A).hom ≫ (Bᘁ : C) ◁ g
    simp only [upS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject]
    monoidal

/-- The passage to `Bᘁ ⊗ A` is natural in the downward strand. -/
theorem evalPath_downW_comp_pairIso : ∀ (d : Bool) {A B : C} (g : A ⟶ B),
    evalPath id boxMap (downW d g) (isPath_downW d g) ≫ (pairIso d A A).hom =
      (pairIso d A B).hom ≫ (gᘁ) ▷ A
  | true, A, B, g => by
    change (𝟙 (endsObject id [(A, true), (B, false)]) ≫
        Slice.eval id boxMap (downS [(A, true)] [] g) ≫
        𝟙 (endsObject id [(A, true), (A, false)])) ≫ (A ◁ (ρ_ (Aᘁ : C)).hom ≫
          (twist A).hom ▷ (Aᘁ : C) ≫ (β_ A (Aᘁ : C)).hom) =
      (A ◁ (ρ_ (Bᘁ : C)).hom ≫ (twist A).hom ▷ (Bᘁ : C) ≫ (β_ A (Bᘁ : C)).hom) ≫ (gᘁ) ▷ A
    simp only [downS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject]
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ (gᘁ) ≫ (twist A).hom ▷ (Aᘁ : C)) ⊗≫ (β_ A (Aᘁ : C)).hom := by monoidal
      _ = _ := by
        rw [whisker_exchange]
        simp only [monoidalComp, MonoidalCoherence.iso]
        simp [BraidedCategory.braiding_naturality_right]
  | false, A, B, g => by
    change (𝟙 (endsObject id [(B, false), (A, true)]) ≫
        Slice.eval id boxMap (downS [] [(A, true)] g) ≫
        𝟙 (endsObject id [(A, false), (A, true)])) ≫ (Aᘁ : C) ◁ (ρ_ A).hom =
      (Bᘁ : C) ◁ (ρ_ A).hom ≫ (gᘁ) ▷ A
    simp only [downS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
      Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject]
    monoidal

variable {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F)

/-- The leg of the coend on a pair of strands of one colour, as a coupon. -/
def legBox (d : Bool) (X : C) : Box C (pairLine d X X) [(F, true)] :=
  (pairIso d X X).hom ≫ j X ≫ (ρ_ F).inv

/-- The slice of a leg. -/
def legS (l r : List (TangleEnd C)) (d : Bool) (X : C) : Sl C :=
  ⟨l, .coupon (legBox j d X), r⟩

/-- The slice of an element of the coend. -/
def pointS (l r : List (TangleEnd C)) (α : 𝟙_ C ⟶ F) : Sl C :=
  ⟨l, .coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv), r⟩

/-- The object of a line split into a middle part and the strands on its two sides. -/
def padIso (l r s : List (TangleEnd C)) :
    lineObj (l ++ (s ++ r)) ≅ lineObj l ⊗ (lineObj s ⊗ lineObj r) :=
  tensorListAppendIso _ l (s ++ r) ≪≫ whiskerLeftIso _ (tensorListAppendIso _ s r)

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem padEnds_eq_padIso (l r : List (TangleEnd C)) {s t : List (TangleEnd C)}
    (f : lineObj s ⟶ lineObj t) :
    padEnds id l r f =
      (padIso l r s).hom ≫ lineObj l ◁ (f ▷ lineObj r) ≫ (padIso l r t).inv := by
  simp [padEnds, padIso]

variable {j}

/-- Morphisms out of an object beside two others correspond to morphisms out of the object
alone. -/
def sidesEquiv (P Q Z W : C) :
    (P ⊗ (W ⊗ Q) ⟶ Z) ≃ (W ⟶ ((Pᘁ : C) ⊗ Z) ⊗ (Qᘁ : C)) :=
  letI : ExactPairing (Pᘁ : C) P := leftExactPairing P
  (tensorLeftHomEquiv (W ⊗ Q) (Pᘁ : C) P Z).trans (tensorRightHomEquiv W Q (Qᘁ : C) _)

/-- The correspondence is natural in the middle object. -/
theorem sidesEquiv_comp (P Q Z : C) {W W' : C} (f : W ⟶ W') (h : P ⊗ (W' ⊗ Q) ⟶ Z) :
    sidesEquiv P Q Z W (P ◁ (f ▷ Q) ≫ h) = f ≫ sidesEquiv P Q Z W' h := by
  let : ExactPairing (Pᘁ : C) P := leftExactPairing P
  apply (sidesEquiv P Q Z W).symm.injective
  rw [Equiv.symm_apply_apply]
  show _ = (tensorLeftHomEquiv _ _ _ _).symm
    ((tensorRightHomEquiv _ _ _ _).symm (f ≫ sidesEquiv P Q Z W' h))
  rw [tensorRightHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality]
  show _ = P ◁ (f ▷ Q) ≫ (sidesEquiv P Q Z W').symm (sidesEquiv P Q Z W' h)
  rw [Equiv.symm_apply_apply]

/-- Beside two objects the legs of the coend are universal. -/
theorem existsUnique_whisker_comp (hj : IsRightDualCoend F j) (P Q : C) {Z : C}
    (k : ∀ X : C, P ⊗ (((Xᘁ : C) ⊗ X) ⊗ Q) ⟶ Z)
    (hk : ∀ ⦃A B : C⦄ (g : A ⟶ B),
      P ◁ (((gᘁ) ▷ A) ▷ Q) ≫ k A = P ◁ (((Bᘁ : C) ◁ g) ▷ Q) ≫ k B) :
    ∃! h : P ⊗ (F ⊗ Q) ⟶ Z, ∀ X : C, P ◁ (j X ▷ Q) ≫ h = k X := by
  obtain ⟨a, ha, hu⟩ := hj.universal (fun X => sidesEquiv P Q Z _ (k X)) fun A B g => by
    rw [← sidesEquiv_comp, ← sidesEquiv_comp, hk g]
  refine ⟨(sidesEquiv P Q Z F).symm a, fun X => ?_, fun b hb => ?_⟩
  · apply (sidesEquiv P Q Z _).injective
    rw [sidesEquiv_comp, Equiv.apply_symm_apply, ha]
  · rw [Equiv.eq_symm_apply]
    exact hu _ fun X => by rw [← sidesEquiv_comp, hb]

/-- The legs beside two objects are jointly epimorphic. -/
theorem whisker_hom_ext (hj : IsRightDualCoend F j) (P Q : C) {Z : C}
    {a b : P ⊗ (F ⊗ Q) ⟶ Z} (h : ∀ X : C, P ◁ (j X ▷ Q) ≫ a = P ◁ (j X ▷ Q) ≫ b) : a = b := by
  obtain ⟨c, -, hu⟩ := existsUnique_whisker_comp hj P Q (fun X => P ◁ (j X ▷ Q) ≫ b)
    fun A B g => by
      simp only [← whiskerLeft_comp_assoc, ← comp_whiskerRight, hj.dinatural g]
  rw [hu a h, hu b fun _ => rfl]

variable (j) in
/-- The slice of a leg as a leg beside the objects of the strands on its two sides. -/
theorem eval_legS (l r : List (TangleEnd C)) (d : Bool) (X : C) :
    (legS j l r d X).eval id boxMap =
      (padIso l r _ ≪≫ whiskerLeftIso _ (whiskerRightIso (pairIso d X X) _)).hom ≫
        lineObj l ◁ (j X ▷ lineObj r) ≫
          (padIso l r [(F, true)] ≪≫ whiskerLeftIso _ (whiskerRightIso (ρ_ F) _)).inv := by
  refine (padEnds_eq_padIso l r (legBox j d X)).trans ?_
  have k : ∀ {L M U V W T : C} (P Q : C) (a : L ≅ P ⊗ (U ⊗ Q)) (b : M ≅ P ⊗ (W ⊗ Q))
      (p : U ≅ V) (q : W ≅ T) (f : V ⟶ T),
      a.hom ≫ P ◁ ((p.hom ≫ f ≫ q.inv) ▷ Q) ≫ b.inv =
        (a ≪≫ whiskerLeftIso P (whiskerRightIso p Q)).hom ≫ P ◁ (f ▷ Q) ≫
          (b ≪≫ whiskerLeftIso P (whiskerRightIso q Q)).inv := by
    intros; simp
  exact k _ _ _ _ (pairIso d X X) (ρ_ F) (j X)

/-- The slices of legs at one place are jointly epimorphic. -/
theorem legS_hom_ext (hj : IsRightDualCoend F j) (l r : List (TangleEnd C)) (d : Bool)
    {a b : lineObj (l ++ (F, true) :: r) ⟶ 𝟙_ C}
    (h : ∀ X : C, (legS j l r d X).eval id boxMap ≫ a = (legS j l r d X).eval id boxMap ≫ b) :
    a = b := by
  have k : ∀ {A B P Q : C} (f : A ⟶ B) (p : A ≅ P) (q : B ≅ Q) (m : P ⟶ Q)
      (x y : B ⟶ 𝟙_ C), f = p.hom ≫ m ≫ q.inv → f ≫ x = f ≫ y →
        m ≫ q.inv ≫ x = m ≫ q.inv ≫ y := by
    intro _ _ _ _ f p q m x y hf hm
    subst hf
    simpa using hm
  let ψ : lineObj (l ++ (F, true) :: r) ≅ lineObj l ⊗ (F ⊗ lineObj r) :=
    padIso l r [(F, true)] ≪≫ whiskerLeftIso _ (whiskerRightIso (ρ_ F) _)
  exact (cancel_epi ψ.inv).1 (whisker_hom_ext hj _ _ fun X =>
    k _ _ _ _ _ _ (eval_legS j l r d X) (h X))

/-- A family on lines that is dinatural in the colour of a pair of neighbouring strands factors
through the legs on that pair in one way. -/
theorem existsUnique_legS_comp (hj : IsRightDualCoend F j) (l r : List (TangleEnd C)) (d : Bool)
    (K : ∀ X : C, lineObj (l ++ (pairLine d X X ++ r)) ⟶ 𝟙_ C)
    (hK : ∀ ⦃A B : C⦄ (g : A ⟶ B),
      padEnds id l r (evalPath id boxMap (upW d g) (isPath_upW d g)) ≫ K B =
        padEnds id l r (evalPath id boxMap (downW d g) (isPath_downW d g)) ≫ K A) :
    ∃! h : lineObj (l ++ (F, true) :: r) ⟶ 𝟙_ C,
      ∀ X : C, (legS j l r d X).eval id boxMap ≫ h = K X := by
  let φ (A B : C) : lineObj (l ++ (pairLine d A B ++ r)) ≅
      lineObj l ⊗ (((Bᘁ : C) ⊗ A) ⊗ lineObj r) :=
    padIso l r _ ≪≫ whiskerLeftIso _ (whiskerRightIso (pairIso d A B) _)
  let ψ : lineObj (l ++ (F, true) :: r) ≅ lineObj l ⊗ (F ⊗ lineObj r) :=
    padIso l r [(F, true)] ≪≫ whiskerLeftIso _ (whiskerRightIso (ρ_ F) _)
  have hleg (X : C) := eval_legS j l r d X
  have hmap : ∀ {A B A' B' : C} (f : lineObj (pairLine d A B) ⟶ lineObj (pairLine d A' B'))
      (f' : (Bᘁ : C) ⊗ A ⟶ (B'ᘁ : C) ⊗ A'),
      f ≫ (pairIso d A' B').hom = (pairIso d A B).hom ≫ f' →
      padEnds id l r f = (φ A B).hom ≫ lineObj l ◁ (f' ▷ lineObj r) ≫ (φ A' B').inv := by
    intro A B A' B' f f' h
    have h' : f = (pairIso d A B).hom ≫ f' ≫ (pairIso d A' B').inv := by
      rw [← reassoc_of% h]; simp
    rw [padEnds_eq_padIso, h']
    simp [φ]
  have hk : ∀ ⦃A B : C⦄ (g : A ⟶ B),
      lineObj l ◁ (((gᘁ) ▷ A) ▷ lineObj r) ≫ (φ A A).inv ≫ K A =
        lineObj l ◁ (((Bᘁ : C) ◁ g) ▷ lineObj r) ≫ (φ B B).inv ≫ K B := by
    intro A B g
    have h := hK g
    rw [hmap _ _ (evalPath_upW_comp_pairIso d g),
      hmap _ _ (evalPath_downW_comp_pairIso d g)] at h
    simpa using h.symm
  obtain ⟨a, ha, hu⟩ := existsUnique_whisker_comp hj _ _ (fun X => (φ X X).inv ≫ K X) hk
  refine ⟨ψ.hom ≫ a, fun X => ?_, fun b hb => ?_⟩
  · have k : ∀ {A B P Q : C} (f : A ⟶ B) (p : A ≅ P) (q : B ≅ Q) (m : P ⟶ Q) (x : Q ⟶ 𝟙_ C)
        (y : A ⟶ 𝟙_ C), f = p.hom ≫ m ≫ q.inv → m ≫ x = p.inv ≫ y → f ≫ q.hom ≫ x = y := by
      intro _ _ _ _ f p q m x y hf hm
      subst hf
      simp [hm]
    exact k _ _ _ _ _ _ (hleg X) (ha X)
  · rw [← Iso.inv_comp_eq]
    refine hu _ fun X => ?_
    have k : ∀ {A B P Q : C} (f : A ⟶ B) (p : A ≅ P) (q : B ≅ Q) (m : P ⟶ Q) (x : B ⟶ 𝟙_ C)
        (y : A ⟶ 𝟙_ C), f = p.hom ≫ m ≫ q.inv → f ≫ x = y →
          m ≫ q.inv ≫ x = p.inv ≫ y := by
      intro _ _ _ _ f p q m x y hf hx
      subst hx; subst hf
      simp
    exact k _ _ _ _ _ _ (hleg X) (hb X)

end Lyubashenko.Contraction
