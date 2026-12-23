import Canon.Lemmas.Kontsevich.Combinatorial.PlatSlabs
import Canon.Lemmas.QuiverSeries.Bridge.PairClosure
import Canon.Lemmas.QuiverSeries.RibbonSkein.QuadState
import Canon.Lemmas.Tangle.Ribbon.Eval

/-!
# The symmetrically coloured value of a plat on four strands

For a symmetric power of an object with Hecke crossings the plat of a plat word on four strands
is the dimension times `platSeq q a W`, and this sequence is in quiver form. The cups of the plat
are followed by the crossings as states of four cables; after the first generator is replaced by
the third the first cable is passive and the other three move by coordinates.
-/

open CategoryTheory MonoidalCategory BraidedCategory Finset TangleB TangleB.RibbonCat
  Autonomous Autonomous.WordCat Kontsevich.Plat

namespace QuiverSeries.RibbonSkein

universe w v u

/-- The normalised value of the plat of a word on four strands in the `j`-th symmetric colour. -/
noncomputable def platSeq {K : Type*} [Field K] (q a : K) (W : List (Fin 3 × Bool)) : ℕ → K :=
  closeCoord q a (wordCoord q a (W.map reduceLetter)).2

/-- **The values of a plat on four strands are in quiver form.** -/
theorem isQuiverSeq_platSeq {K : Type*} [Field K] {q a : K} (hq : ∀ n, 0 < n → q ^ n ≠ 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) (W : List (Fin 3 × Bool)) : IsQuiverSeq q a (platSeq q a W) :=
  isQuiverSeq_wordCoord hq hq0 ha _

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The signs of a state of four cables. -/
abbrev signList (w : Bool × Bool × Bool × Bool) : List Bool := [w.1, w.2.1, w.2.2.1, w.2.2.2]

/-- A state of four cables as a morphism to the product of its signs. -/
def padQuad {S : C} (x : QuadState S) : 𝟙_ C ⟶ listObj (valuationObj S) (signList x.1) :=
  x.2 ≫ valuationObj S x.1.1 ◁ (valuationObj S x.1.2.1 ◁
    (valuationObj S x.1.2.2.1 ◁ (ρ_ (valuationObj S x.1.2.2.2)).inv))

variable (θ : 𝟭 C ≅ 𝟭 C) (S : C)

/-- The state of the two cups of a plat. -/
def cupsState : QuadState S :=
  ⟨(false, true, false, true),
    twoCups (A := valuationObj S false) (B := valuationObj S true) (turnedCup θ S)⟩

/-- The state of the two cups of the other signs. -/
def cupsState' : QuadState S :=
  ⟨(true, false, true, false),
    twoCups (A := valuationObj S true) (B := valuationObj S false) (η_ S (Sᘁ : C))⟩

/-- Three cables beside a passive one that is born with them by a turned cup. -/
def quadLift (x : TriState S) : QuadState S :=
  ⟨(false, x.1), turnedCup θ S ≫ valuationObj S false ◁ x.2⟩

/-- The box of a crossing is the crossing between the unitors of the words of two letters. -/
theorem valuation_box (sgn s t : Bool) :
    (valuation θ S).box (sgn, s, t) = valuationObj S s ◁ (ρ_ (valuationObj S t)).hom ≫
      crossing sgn (valuationObj S s) (valuationObj S t) ≫
        valuationObj S t ◁ (ρ_ (valuationObj S s)).inv := by
  cases sgn <;> rfl

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A cup born on the left of an equal cup gives two cups beside each other. -/
theorem cup_cup {A B : C} (e : 𝟙_ C ⟶ A ⊗ B) :
    𝟙 (𝟙_ C) ≫ ((λ_ (𝟙_ C)).inv ≫ (e ≫ A ◁ (ρ_ B).inv) ▷ 𝟙_ C ≫
        (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).hom ≫
          A ◁ ((α_ B (𝟙_ C) (𝟙_ C)).hom ≫ B ◁ (λ_ (𝟙_ C)).hom)) ≫
      𝟙 (A ⊗ B ⊗ 𝟙_ C) ≫ ((λ_ (A ⊗ B ⊗ 𝟙_ C)).inv ≫
          (e ≫ A ◁ (ρ_ B).inv) ▷ (A ⊗ B ⊗ 𝟙_ C) ≫
            (α_ A (B ⊗ 𝟙_ C) (A ⊗ B ⊗ 𝟙_ C)).hom ≫
              A ◁ ((α_ B (𝟙_ C) (A ⊗ B ⊗ 𝟙_ C)).hom ≫ B ◁ (λ_ (A ⊗ B ⊗ 𝟙_ C)).hom)) ≫
        𝟙 _ = twoCups e ≫ A ◁ (B ◁ (A ◁ (ρ_ B).inv)) := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ e ≫ e ▷ (A ⊗ B)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; simp only [twoCups]; monoidal

/-- The two cups of a plat give the state of two turned cups. -/
theorem path_cupSlabs_two :
    (valuation θ S).path (cupSlabs 2) (isPath_cupSlabs 2) = padQuad (cupsState θ S) :=
  cup_cup (A := valuationObj S false) (B := valuationObj S true) (turnedCup θ S)

/-- A crossing of two neighbours of four strands in the valuation of a slab. -/
theorem padQuad_comp_slab (x : QuadState S) (l : Fin 3 × Bool)
    (h : IsPath (S := RibbonCat.sig) (signList x.1) [letterSlab (n := 2) (signList x.1) l]
      (signList (quadCrossFun S l.1 l.2 x).1)) :
    padQuad x ≫ (valuation θ S).path _ h = padQuad (quadCrossFun S l.1 l.2 x) := by
  obtain ⟨⟨a, b, c, d⟩, m⟩ := x
  obtain ⟨i, sgn⟩ := l
  fin_cases i
  · show padQuad ⟨(a, b, c, d), m⟩ ≫ 𝟙 _ ≫ ((appIso (valuationObj S) [a, b] [c, d]).hom ≫
        (valuation θ S).box (sgn, a, b) ▷ listObj (valuationObj S) [c, d] ≫
          (appIso (valuationObj S) [b, a] [c, d]).inv) ≫ 𝟙 _ = _
    rw [valuation_box]
    simp only [appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, padQuad,
      quadCrossFun, crossLeft]
    dsimp only [listObj, signList, signObj]
    monoidal
  · show padQuad ⟨(a, b, c, d), m⟩ ≫ 𝟙 _ ≫ (valuationObj S a ◁
        ((appIso (valuationObj S) [b, c] [d]).hom ≫
          (valuation θ S).box (sgn, b, c) ▷ listObj (valuationObj S) [d] ≫
            (appIso (valuationObj S) [c, b] [d]).inv)) ≫ 𝟙 _ = _
    rw [valuation_box]
    simp only [appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, padQuad,
      quadCrossFun, crossLeft]
    dsimp only [listObj, signList, signObj]
    monoidal
  · show padQuad ⟨(a, b, c, d), m⟩ ≫ 𝟙 _ ≫ (valuationObj S a ◁ (valuationObj S b ◁
        ((appIso (valuationObj S) [c, d] []).hom ≫
          (valuation θ S).box (sgn, c, d) ▷ listObj (valuationObj S) [] ≫
            (appIso (valuationObj S) [d, c] []).inv))) ≫ 𝟙 _ = _
    rw [valuation_box]
    simp only [appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, padQuad,
      quadCrossFun]
    dsimp only [listObj, signList, signObj]
    monoidal

/-- The signs above a letter are those of the crossing. -/
theorem strandSigns_cons_signList {x : QuadState S} (l : Fin 3 × Bool) {W : List (Fin 3 × Bool)}
    (hs : strandSigns (n := 2) W = signList x.1) :
    strandSigns (n := 2) (l :: W) = signList (quadCrossFun S l.1 l.2 x).1 := by
  obtain ⟨⟨a, b, c, d⟩, m⟩ := x
  obtain ⟨i, sgn⟩ := l
  refine (strandSigns_cons (n := 2) (i, sgn) W).trans ?_
  rw [hs]
  fin_cases i <;> rfl

/-- **The cups and crossings of a word are the states of four cables.** -/
theorem exists_path_eq_padQuad : ∀ W : List (Fin 3 × Bool),
    strandSigns (n := 2) W = signList (wordPerm (quadCross S) W (cupsState θ S)).1 ∧
    ∃ h : IsPath (S := RibbonCat.sig) [] (cupSlabs 2 ++ letterSlabs (n := 2) W)
        (signList (wordPerm (quadCross S) W (cupsState θ S)).1),
      (valuation θ S).path _ h = padQuad (wordPerm (quadCross S) W (cupsState θ S)) := by
  intro W
  induction W with
  | nil =>
    refine ⟨strandSigns_nil (n := 2), isPath_cupSlabs 2, ?_⟩
    exact path_cupSlabs_two θ S
  | cons l W ih =>
    obtain ⟨hs, h, e⟩ := ih
    rw [wordPerm_cons, Equiv.Perm.mul_apply, letterPerm_quadCross]
    set x := wordPerm (quadCross S) W (cupsState θ S)
    have hs' := strandSigns_cons_signList S l hs
    have hl : IsPath (S := RibbonCat.sig) (signList x.1) [letterSlab (n := 2) (signList x.1) l]
        (signList (quadCrossFun S l.1 l.2 x).1) := by
      obtain ⟨⟨a, b, c, d⟩, m⟩ := x
      obtain ⟨i, sgn⟩ := l
      fin_cases i <;> exact ⟨rfl, rfl⟩
    have heq : cupSlabs 2 ++ letterSlabs (n := 2) (l :: W) =
        (cupSlabs 2 ++ letterSlabs (n := 2) W) ++ [letterSlab (n := 2) (signList x.1) l] := by
      rw [letterSlabs, hs, List.append_assoc]
    refine ⟨hs', heq ▸ h.append hl, ?_⟩
    rw [(valuation θ S).path_congr heq _ (h.append hl), (valuation θ S).path_append h hl, e]
    exact padQuad_comp_slab θ S x l hl

/-- The value of the plat, from the state of four cables. -/
theorem padQuad_comp_caps (m : 𝟙_ C ⟶ valuationObj S false ⊗ signObj S (true, false, true)) :
    padQuad (⟨(false, true, false, true), m⟩ : QuadState S) ≫
        (valuation θ S).path (capSlabs 2) (isPath_capSlabs 2) =
      m ≫ (α_ (Sᘁ : C) S ((Sᘁ : C) ⊗ S)).inv ≫ ε_ S (Sᘁ : C) ▷ ((Sᘁ : C) ⊗ S) ≫
        (λ_ ((Sᘁ : C) ⊗ S)).hom ≫ ε_ S (Sᘁ : C) := by
  show padQuad (⟨(false, true, false, true), m⟩ : QuadState S) ≫
    𝟙 _ ≫ ((appIso (valuationObj S) [false, true] [false, true]).hom ≫
      ((Sᘁ : C) ◁ (ρ_ S).hom ≫ ε_ S (Sᘁ : C)) ▷ listObj (valuationObj S) [false, true] ≫
        (appIso (valuationObj S) [] [false, true]).inv) ≫
    𝟙 _ ≫ ((appIso (valuationObj S) [false, true] []).hom ≫
      ((Sᘁ : C) ◁ (ρ_ S).hom ≫ ε_ S (Sᘁ : C)) ▷ listObj (valuationObj S) [] ≫
        (appIso (valuationObj S) [] []).inv) ≫ 𝟙 _ = _
  simp only [appIso_cons_hom, appIso_nil_hom, appIso_nil_inv, padQuad]
  dsimp only [listObj, signList, signObj, valuationObj]
  monoidal

/-- The crossings of the last three cables pass the turned cup. -/
theorem quadCrossFun_quadLift (l : Fin 3 × Bool) (hl : l.1 ≠ 0) (x : TriState S) :
    quadCrossFun S l.1 l.2 (quadLift θ S x) =
      quadLift θ S (triCross S (decide (l.1 ≠ 1)) l.2 x) := by
  obtain ⟨⟨b, c, d⟩, m⟩ := x
  obtain ⟨i, sgn⟩ := l
  fin_cases i
  · exact absurd rfl hl
  all_goals
    refine congrArg (Sigma.mk _) ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp ..).symm)

/-- The first cable keeps its sign under the last two generators. -/
theorem wordPerm_fst_fst : ∀ (W : List (Fin 3 × Bool)) (x : QuadState S),
    (∀ l ∈ W, l.1 ≠ 0) → (wordPerm (quadCross S) W x).1.1 = x.1.1
  | [], _, _ => rfl
  | l :: W, x, hW => by
    rw [wordPerm_cons, Equiv.Perm.mul_apply, letterPerm_quadCross,
      ← wordPerm_fst_fst W x fun l hl => hW l (List.mem_cons_of_mem _ hl)]
    generalize wordPerm (quadCross S) W x = y
    obtain ⟨⟨a, b, c, d⟩, m⟩ := y
    obtain ⟨i, sgn⟩ := l
    fin_cases i
    · exact absurd rfl (hW _ (List.mem_cons_self ..))
    all_goals rfl

/-- A reduced word has no first generator. -/
theorem reduceLetter_fst_ne_zero (W : List (Fin 3 × Bool)) :
    ∀ l ∈ W.map reduceLetter, l.1 ≠ 0 := by
  simp only [List.mem_map]
  rintro _ ⟨⟨i, b⟩, -, rfl⟩
  fin_cases i <;> simp [reduceLetter]

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {K : Type w} [Field K] [Linear K C]
  [MonoidalLinear K C] {X : C} {q a : K} {j : ℕ}
variable {θ} (hX : IsHeckeObject θ X q a) (V : SymPowerData X q j)
include hX

omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] hX in
/-- The negative web without crossings is the identity. -/
theorem negWeb_zero : negWeb V 0 = 𝟙 (V.obj ⊗ V.obj) := by
  simp [negWeb, cableMor, blockCross, End.asHom, End.one_def, V.incl_proj]

/-- The turned cup is a multiple of the negatively crossed cup. -/
theorem turnedCup_eq : turnedCup θ V.obj =
    (twistFactor q a j)⁻¹ • (η_ V.obj (V.objᘁ : C) ≫ crossing false V.obj (V.objᘁ : C)) := by
  have hinv : θ.inv.app V.obj = (twistFactor q a j)⁻¹ • 𝟙 V.obj := by
    calc θ.inv.app V.obj
        = ((twistFactor q a j)⁻¹ * twistFactor q a j) • θ.inv.app V.obj := by
          rw [inv_mul_cancel₀ (hX.twistFactor_ne_zero j), one_smul]
      _ = (twistFactor q a j)⁻¹ • (θ.hom.app V.obj ≫ θ.inv.app V.obj) := by
          rw [hX.twist_obj V, Linear.smul_comp, smul_smul]
          exact congrArg _ (Category.id_comp _).symm
      _ = _ := by rw [Iso.hom_inv_id_app]; rfl
  refine (Pivotal.twistedSwap_coevaluation V.obj (V.objᘁ : C) (θ.app V.obj)).trans ?_
  rw [Iso.app_inv, hinv, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.comp_smul, Category.comp_id]
  rfl

/-- The turned cup is a multiple of the positively crossed cup. -/
theorem turnedCup_eq' : turnedCup θ V.obj =
    twistFactor q a j • (η_ V.obj (V.objᘁ : C) ≫ crossing true V.obj (V.objᘁ : C)) := by
  have hκ := hX.twistFactor_ne_zero j
  have hm := comp_monodromy_eq_smul hX.isRibbon.1 (hX.twist_obj V) (hX.twist_dual V) (s := (1 : K))
    (by rw [hX.isRibbon.1.app_unit, one_smul]) hκ hκ (η_ V.obj (V.objᘁ : C))
  rw [turnedCup_eq hX V, ← cancel_mono (β_ (V.objᘁ : C) V.obj).hom]
  simp only [Linear.smul_comp, Category.assoc, crossing, Bool.false_eq_true, if_false, if_true,
    Iso.inv_hom_id, Category.comp_id, hm, smul_smul]
  congr 1
  rw [show a ^ j * q ^ (j * (j - 1)) = twistFactor q a j from rfl]
  field_simp

/-- The states of two cups are exchanged by `x`. -/
theorem quadCross_cupsState :
    (quadCross V.obj 0 * (quadCross V.obj 2)⁻¹) (cupsState θ V.obj) = cupsState' V.obj ∧
    (quadCross V.obj 0 * (quadCross V.obj 2)⁻¹) (cupsState' V.obj) = cupsState θ V.obj := by
  have hκ := hX.twistFactor_ne_zero j
  refine ⟨quadCross_twoCups V.obj false true _ _ (c := (twistFactor q a j)⁻¹) (inv_ne_zero hκ)
    ?_ ?_, quadCross_twoCups V.obj true false _ _ (c := (twistFactor q a j)⁻¹) (inv_ne_zero hκ)
    ?_ ?_⟩
  · show turnedCup θ V.obj ≫ crossing true (V.objᘁ : C) V.obj =
      (twistFactor q a j)⁻¹ • η_ V.obj (V.objᘁ : C)
    rw [turnedCup_eq hX V, Linear.smul_comp, Category.assoc]
    exact congrArg _ ((congrArg (_ ≫ ·) (crossing_comp_crossing false _ _)).trans
      (Category.comp_id _))
  · show turnedCup θ V.obj ≫ crossing false (V.objᘁ : C) V.obj =
      (twistFactor q a j)⁻¹⁻¹ • η_ V.obj (V.objᘁ : C)
    rw [turnedCup_eq' hX V, Linear.smul_comp, Category.assoc, inv_inv]
    exact congrArg _ ((congrArg (_ ≫ ·) (crossing_comp_crossing true _ _)).trans
      (Category.comp_id _))
  · show η_ V.obj (V.objᘁ : C) ≫ crossing true V.obj (V.objᘁ : C) =
      (twistFactor q a j)⁻¹ • turnedCup θ V.obj
    rw [turnedCup_eq' hX V, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  · show η_ V.obj (V.objᘁ : C) ≫ crossing false V.obj (V.objᘁ : C) =
      (twistFactor q a j)⁻¹⁻¹ • turnedCup θ V.obj
    rw [turnedCup_eq hX V, smul_smul, inv_inv, mul_inv_cancel₀ hκ, one_smul]

/-- The two cups are the lift of the coordinates of two cups. -/
theorem cupsState_eq : cupsState θ V.obj = quadLift θ V.obj (triState V (1, cupsCoord q a)) := by
  refine congrArg (Sigma.mk _) ?_
  have hw : webSum V (cupsCoord q a) = twistFactor q a j • 𝟙 (V.obj ⊗ V.obj) := by
    rw [webSum, Finset.sum_eq_single 0 (fun i _ hi => by simp [cupsCoord, hi])
      (fun h => absurd (mem_range.2 (Nat.succ_pos j)) h), negWeb_zero V]
    simp [cupsCoord]
  show twoCups (turnedCup θ V.obj) = turnedCup θ V.obj ≫ _ ◁
    (cupState V.obj (V.objᘁ : C) (webSum V (cupsCoord q a)) ≫
      V.obj ◁ crossing true V.obj (V.objᘁ : C))
  rw [hw, cupState_smul, twoCups]
  refine congrArg (fun f => turnedCup θ V.obj ≫ _ ◁ f) ?_
  rw [turnedCup_eq' hX V]
  simp [cupState]

variable [IsIdempotentComplete C]

/-- A word without the first generator moves the coordinates. -/
theorem wordPerm_cupsState : ∀ W : List (Fin 3 × Bool), (∀ l ∈ W, l.1 ≠ 0) →
    wordPerm (quadCross V.obj) W (cupsState θ V.obj) =
      quadLift θ V.obj (triState V (wordCoord q a W))
  | [], _ => cupsState_eq hX V
  | l :: W, hW => by
    rw [wordPerm_cons, Equiv.Perm.mul_apply,
      wordPerm_cupsState W fun l hl => hW l (List.mem_cons_of_mem _ hl), letterPerm_quadCross,
      quadCrossFun_quadLift θ V.obj l (hW l (List.mem_cons_self ..)), hX.triCross_triState V]
    rfl

/-- The partial trace of a combination of negative webs. -/
theorem ribbonPartialTrace_webSum (c : ℕ → ℕ → K) :
    ribbonPartialTrace θ V.obj (webSum V c) =
      (twistFactor q a j * closeCoord q a c j) • 𝟙 V.obj := by
  let _ := TensorCat.twistedPairing θ V.obj
  rw [webSum, closeCoord, Finset.mul_sum, Finset.sum_smul]
  refine (Pivotal.rightPartialTrace_sum V.obj (V.objᘁ : C) _ _).trans (Finset.sum_congr rfl ?_)
  intro i hi
  refine (ribbonPartialTrace_smul _ _).trans ?_
  rw [hX.ribbonPartialTrace_negWeb V (Nat.lt_succ_iff.1 (mem_range.1 hi)), smul_smul]
  congr 1
  have := hX.twistFactor_ne_zero j; have := hX.twistFactor_ne_zero i
  field_simp

/-- The closure of three cables with the middle one downward. -/
theorem triState_comp_cap (c : ℕ → ℕ → K) :
    (cupState V.obj (V.objᘁ : C) (webSum V c) ≫ V.obj ◁ crossing true V.obj (V.objᘁ : C)) ≫
        V.obj ◁ ε_ V.obj (V.objᘁ : C) ≫ (ρ_ V.obj).hom =
      closeCoord q a c j • 𝟙 V.obj := by
  have hκ := hX.twistFactor_ne_zero j
  have key : ribbonPartialTrace θ V.obj (webSum V c) = twistFactor q a j •
      ((cupState V.obj (V.objᘁ : C) (webSum V c) ≫ V.obj ◁ crossing true V.obj (V.objᘁ : C)) ≫
        V.obj ◁ ε_ V.obj (V.objᘁ : C) ≫ (ρ_ V.obj).hom) := by
    have he : @ExactPairing.evaluation C _ _ (V.objᘁ : C) V.obj
        (TensorCat.twistedPairing θ V.obj) = twistFactor q a j •
          ((β_ V.obj (V.objᘁ : C)).hom ≫ ε_ V.obj (V.objᘁ : C)) := by
      refine (Pivotal.twistedSwap_evaluation V.obj (V.objᘁ : C) (θ.app V.obj)).trans ?_
      rw [Iso.app_hom, hX.twist_obj V, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
        Linear.smul_comp, Category.id_comp]
      rfl
    unfold ribbonPartialTrace Pivotal.rightPartialTrace
    rw [he]
    simp [cupState, crossing]
  rw [ribbonPartialTrace_webSum hX V] at key
  calc _ = (twistFactor q a j)⁻¹ • ((twistFactor q a j * closeCoord q a c j) • 𝟙 V.obj) := by
        rw [key, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = _ := by rw [smul_smul, inv_mul_cancel_left₀ hκ]

/-- **The value of a plat on four strands.** -/
theorem IsHeckeObject.eval_platSlabs {W : List (Fin 3 × Bool)}
    (hW : IsPlatWord (n := 2) W)
    (h : IsPath (S := RibbonCat.sig) [] (platSlabs (n := 2) W) []) :
    (eval hX.isRibbon V.obj).map (ofWord (platSlabs (n := 2) W) h) =
      platSeq q a W j • TensorCat.ribbonDim θ V.obj := by
  set S := V.obj
  obtain ⟨hs, hp, e⟩ := exists_path_eq_padQuad θ S W
  rw [strandSigns_of_isPlatWord hW] at hs
  set S₀ : Set (QuadState S) := {cupsState θ S, cupsState' S}
  have hswap := quadCross_cupsState hX V
  obtain ⟨m', hm', e'⟩ := exists_wordPerm_map_reduceLetter (quadCross_braid₀₁ S)
    (quadCross_braid₁₂ S) (quadCross_comm S) (S₀ := S₀)
    (fun m => ⟨fun hm => by
        rcases hm with hm | hm
        · exact Or.inr ((Equiv.injective _ (hm.trans hswap.2.symm)))
        · exact Or.inl ((Equiv.injective _ (hm.trans hswap.1.symm))),
      fun hm => by
        rcases hm with rfl | rfl
        · exact Or.inr hswap.1
        · exact Or.inl hswap.2⟩)
    (fun m => ⟨fun hm => by
        rcases hm with hm | hm
        · exact Or.inl (Equiv.injective _ (hm.trans (quadCross_conj_twoCups S _ _ _).symm))
        · exact Or.inr (Equiv.injective _ (hm.trans (quadCross_conj_twoCups S _ _ _).symm)),
      fun hm => by
        rcases hm with rfl | rfl
        · exact Or.inl (quadCross_conj_twoCups S _ _ _)
        · exact Or.inr (quadCross_conj_twoCups S _ _ _)⟩) W (m := cupsState θ S) (Or.inl rfl)
  obtain rfl : m' = cupsState θ S := by
    refine hm'.resolve_right fun hbad => ?_
    have h1 := wordPerm_fst_fst S (W.map reduceLetter) m' (reduceLetter_fst_ne_zero W)
    rw [← e', hbad] at h1
    simp only [signList, pairWord, List.cons.injEq] at hs
    rw [← hs.1] at h1
    exact Bool.false_ne_true h1
  rw [wordPerm_cupsState hX V _ (reduceLetter_fst_ne_zero W)] at e'
  unfold platSeq
  generalize wordCoord q a (W.map reduceLetter) = p at e'
  generalize wordPerm (quadCross S) W (cupsState θ S) = x at hs hp e e'
  subst e'
  obtain ⟨p, c⟩ := p
  have hp1 : p = 1 := by
    fin_cases p <;> first | rfl | exact absurd hs (by simp [quadLift, triState, signList, pairWord])
  subst hp1
  refine ((valuation θ S).path_congr (List.append_assoc ..).symm h
    (hp.append (isPath_capSlabs 2))).trans ?_
  refine ((valuation θ S).path_append hp (isPath_capSlabs 2) _).trans ?_
  refine (congrArg (· ≫ _) e).trans ?_
  refine (padQuad_comp_caps θ S _).trans ?_
  show (turnedCup θ S ≫ (Sᘁ : C) ◁ (cupState S (Sᘁ : C) (webSum V c) ≫
    S ◁ crossing true S (Sᘁ : C))) ≫ (α_ (Sᘁ : C) S ((Sᘁ : C) ⊗ S)).inv ≫
      ε_ S (Sᘁ : C) ▷ ((Sᘁ : C) ⊗ S) ≫ (λ_ ((Sᘁ : C) ⊗ S)).hom ≫ ε_ S (Sᘁ : C) = _
  have hx : (α_ (Sᘁ : C) S ((Sᘁ : C) ⊗ S)).inv ≫ ε_ S (Sᘁ : C) ▷ ((Sᘁ : C) ⊗ S) ≫
      (λ_ ((Sᘁ : C) ⊗ S)).hom ≫ ε_ S (Sᘁ : C) =
      (Sᘁ : C) ◁ (S ◁ ε_ S (Sᘁ : C) ≫ (ρ_ S).hom) ≫ ε_ S (Sᘁ : C) := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
    monoidal
  rw [hx, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, triState_comp_cap hX V,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul]
  refine congrArg _ ((congrArg (turnedCup θ S ≫ ·) (Category.id_comp _)).trans ?_)
  rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation, turnedCup_eq' hX V,
    Category.id_comp, hX.twist_obj V, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  simp [crossing, twistFactor]
  rfl

end Linear

end QuiverSeries.RibbonSkein
