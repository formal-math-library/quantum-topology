/-
The value of the plat of a closed braid is the trace of the braid.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.PlatSlabs
import Canon.Lemmas.Kontsevich.Plat.PlatWordBase
import Canon.Lemmas.QuiverSeries.Bridge.PairClosure
import Canon.Lemmas.Tangle.Ribbon.Eval

/-!
# The value of the plat of a closed braid

In a ribbon category the word of the plat of the reversed word of a braid has as its value the
trace of the braid acting on the tensor power of the colour.

* `QuiverSeries.eval_platSlabs_platWord`: this statement.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
  Kontsevich.Plat Braid

universe v u

namespace QuiverSeries

/-- The slabs of the three letters of a letter of a plat word, between passive strands. -/
def pairBlock (L R : List Bool) (b : Bool) : List (Slab RibbonCat.sig) :=
  [⟨L ++ [false], .box (false, true, false), true :: R⟩,
    ⟨L, .box (b, false, false), true :: true :: R⟩,
    ⟨L ++ [false], .box (true, false, true), true :: R⟩]

/-- The pairs of a sum are the pairs of the two summands. -/
theorem pairWord_add (a b : ℕ) : pairWord (a + b) = pairWord a ++ pairWord b := by
  induction a with
  | zero => simp [pairWord]
  | succ a ih => simp [Nat.succ_add, pairWord, ih]

/-- The length of the word of pairs. -/
theorem length_pairWord (a : ℕ) : (pairWord a).length = 2 * a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [pairWord, ih]; omega

/-- Reading a list beyond a prefix. -/
theorem getD_append_add (L l : List Bool) (k : ℕ) :
    (L ++ l).getD (L.length + k) false = l.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- A letter between signs with a prefix. -/
theorem letterSlab_append {n : ℕ} (L l : List Bool) (k : ℕ) (a : Fin (2 * n - 1) × Bool)
    (ha : (a.1 : ℕ) = L.length + k) :
    letterSlab (L ++ l) a =
      ⟨L ++ l.take k, .box (a.2, l.getD k false, l.getD (k + 1) false), l.drop (k + 2)⟩ := by
  unfold letterSlab
  rw [ha, getD_append_add, show L.length + k + 1 = L.length + (k + 1) by omega, getD_append_add,
    List.take_length_add_append, show L.length + k + 2 = L.length + (k + 2) by omega,
    List.drop_length_add_append]

/-- The slabs of a plat word grow by the block of the first letter. -/
theorem letterSlabs_platWord_cons {n i m : ℕ} (hi : i + 2 + m = n) (b : Bool)
    (v : List (Fin (n - 1) × Bool)) :
    letterSlabs (platWord ((⟨i, by omega⟩, b) :: v)) =
      letterSlabs (platWord v) ++ pairBlock (pairWord i) (pairWord m) b := by
  have hs : strandSigns (platWord v) =
      pairWord i ++ (false :: true :: false :: true :: pairWord m) := by
    rw [strandSigns_of_isPlatWord (isPlatWord_platWord v), ← hi,
      show i + 2 + m = i + (2 + m) by omega, pairWord_add, pairWord_add]
    rfl
  have hL : ∀ k, (pairWord i).length + k = 2 * i + k := fun k => by rw [length_pairWord]
  rw [platWord_cons]
  simp only [platLetter, List.cons_append, List.nil_append, letterSlabs, List.append_assoc]
  refine congrArg (letterSlabs (platWord v) ++ ·) ?_
  have h3 := letterSlab_append (n := n) (pairWord i) (false :: true :: false :: true :: pairWord m)
    1 (⟨2 * i + 1, by omega⟩, false) (hL 1).symm
  have e2 : strandSigns ((⟨2 * i + 1, by omega⟩, false) :: platWord v : List _) =
      pairWord i ++ (false :: false :: true :: true :: pairWord m) := by
    rw [strandSigns_cons, hs]
    simp only [← hL 1, getD_append_add, List.take_length_add_append,
      show (pairWord i).length + 1 + 1 = (pairWord i).length + 2 by omega,
      show (pairWord i).length + 1 + 2 = (pairWord i).length + 3 by omega,
      List.drop_length_add_append]
    simp
  have h2 := letterSlab_append (n := n) (pairWord i) (false :: false :: true :: true :: pairWord m)
    0 (⟨2 * i, by omega⟩, b) (hL 0).symm
  have e1 : strandSigns ((⟨2 * i, by omega⟩, b) :: (⟨2 * i + 1, by omega⟩, false) ::
        platWord v : List _) =
      pairWord i ++ (false :: false :: true :: true :: pairWord m) := by
    rw [strandSigns_cons, e2]
    dsimp only
    rw [← length_pairWord i, show (pairWord i).length = (pairWord i).length + 0 from rfl,
      getD_append_add, Nat.add_assoc, Nat.add_assoc, getD_append_add,
      List.take_length_add_append, List.drop_length_add_append]
    simp
  have h1 := letterSlab_append (n := n) (pairWord i) (false :: false :: true :: true :: pairWord m)
    1 (⟨2 * i + 1, by omega⟩, true) (hL 1).symm
  rw [hs] at *
  rw [e2, e1, h3, h2, h1]
  simp [pairBlock]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (S : C)

/-- The list product of pairs as a power of the pair. -/
def pairIso : (n : ℕ) →
    (listObj (valuation θ S).obj (pairWord n) ≅ BraidRep.tensorPow ((Sᘁ : C) ⊗ S) n)
  | 0 => Iso.refl (𝟙_ C)
  | n + 1 => (α_ (Sᘁ : C) S (listObj (valuation θ S).obj (pairWord n))).symm ≪≫
      whiskerLeftIso ((Sᘁ : C) ⊗ S) (pairIso n)

open RibbonSkein (turnedCup)

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A cup born to the left of further strands, with the unit objects of list products. -/
theorem cup_step {A B Z Z' : C} (c : 𝟙_ C ⟶ A ⊗ B) (e : Z ≅ Z') :
    ((λ_ Z).inv ≫ (c ≫ A ◁ (ρ_ B).inv) ▷ Z ≫ (α_ A (B ⊗ 𝟙_ C) Z).hom ≫
        A ◁ ((α_ B (𝟙_ C) Z).hom ≫ B ◁ (λ_ Z).hom)) ≫ (α_ A B Z).inv ≫ (A ⊗ B) ◁ e.hom =
      e.hom ≫ (λ_ Z').inv ≫ c ▷ Z' := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
  monoidal

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A cap to the left of further strands, with the unit objects of list products. -/
theorem cap_step {A B : C} (e : A ⊗ B ⟶ 𝟙_ C) (Z : C) :
    (A ◁ (B ◁ (λ_ Z).inv ≫ (α_ B (𝟙_ C) Z).inv) ≫ (α_ A (B ⊗ 𝟙_ C) Z).inv) ≫
        (A ◁ (ρ_ B).hom ≫ e) ▷ Z ≫ (λ_ Z).hom =
      (α_ A B Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom := by
  monoidal

omit [RightRigidCategory C] in
/-- One more sorted cup. -/
theorem sorted_cup_step {A B X Y W : C} (c : 𝟙_ C ⟶ A ⊗ B) (H : 𝟙_ C ⟶ X ⊗ Y)
    (T : X ⊗ Y ⟶ W) :
    H ≫ T ≫ (λ_ W).inv ≫ c ▷ W =
      ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ H) ≫ (pairExchange A B X Y).hom) ≫
        (pairExchange A B X Y).inv ≫ (A ⊗ B) ◁ T := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, tensorHom_def',
    ← leftUnitor_inv_naturality_assoc, Category.assoc]

omit [RightRigidCategory C] in
/-- One more sorted cap. -/
theorem sorted_cap_step {A B X Y L W : C} (e : A ⊗ B ⟶ 𝟙_ C) (E : X ⊗ Y ⟶ 𝟙_ C) (f : L ⟶ W)
    (T : W ⟶ X ⊗ Y) :
    ((α_ A B L).inv ≫ e ▷ L ≫ (λ_ L).hom) ≫ f ≫ T ≫ E =
      ((α_ A B L).inv ≫ (A ⊗ B) ◁ f) ≫ ((A ⊗ B) ◁ T ≫ (pairExchange A B X Y).hom) ≫
        (pairExchange A B X Y).inv ≫ (e ⊗ₘ E) ≫ (λ_ (𝟙_ C)).hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_def, whisker_exchange_assoc]
  simp

/-- The value of the cups. -/
theorem path_cupSlabs : ∀ n : ℕ,
    (valuation θ S).path (cupSlabs n) (isPath_cupSlabs n) ≫ (pairIso θ S n).hom =
      splitCups (turnedCup θ S) n ≫ (pairSplit (Sᘁ : C) S n).inv
  | 0 => by
    simp [cupSlabs, Valuation.path, pairIso, splitCups, pairSplit, pairWord]
  | n + 1 => by
    have hstep : IsPath (S := RibbonCat.sig) (pairWord n) [cupSlab n] (pairWord (n + 1)) :=
      ⟨rfl, rfl⟩
    have e : (valuation θ S).path (cupSlabs (n + 1)) (isPath_cupSlabs (n + 1)) =
        (valuation θ S).path (cupSlabs n) (isPath_cupSlabs n) ≫
          (valuation θ S).path [cupSlab n] hstep :=
      ((valuation θ S).path_congr (by simp [cupSlabs, List.range_succ]) _
        ((isPath_cupSlabs n).append hstep)).trans ((valuation θ S).path_append _ _ _)
    have e2 : (valuation θ S).path [cupSlab n] hstep ≫ (pairIso θ S (n + 1)).hom =
        (pairIso θ S n).hom ≫ (λ_ _).inv ≫
          turnedCup θ S ▷ BraidRep.tensorPow ((Sᘁ : C) ⊗ S) n := by
      refine Eq.trans ?_ (cup_step (turnedCup θ S) (pairIso θ S n))
      refine congrArg (· ≫ _) ?_
      exact (Category.id_comp _).trans (Category.comp_id _)
    refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e2).trans
      (((reassoc_of% (path_cupSlabs n)) _).trans ?_)))
    exact sorted_cup_step (turnedCup θ S) (splitCups (turnedCup θ S) n) (pairSplit (Sᘁ : C) S n).inv

/-- The value of the caps. -/
theorem path_capSlabs : ∀ n : ℕ,
    (valuation θ S).path (capSlabs n) (isPath_capSlabs n) =
      (pairIso θ S n).hom ≫ (pairSplit (Sᘁ : C) S n).hom ≫ splitCaps (ε_ S (Sᘁ : C)) n
  | 0 => by
    simp [capSlabs, Valuation.path, pairIso, splitCaps, pairSplit, pairWord]
  | n + 1 => by
    have hstep : IsPath (S := RibbonCat.sig) (pairWord (n + 1)) [capSlab n] (pairWord n) :=
      ⟨rfl, rfl⟩
    have e : (valuation θ S).path (capSlabs (n + 1)) (isPath_capSlabs (n + 1)) =
        (valuation θ S).path [capSlab n] hstep ≫
          (valuation θ S).path (capSlabs n) (isPath_capSlabs n) :=
      ((valuation θ S).path_congr (by simp [capSlabs, List.range_succ]) _
        (hstep.append (isPath_capSlabs n))).trans ((valuation θ S).path_append _ _ _)
    have e2 : (valuation θ S).path [capSlab n] hstep =
        (α_ (Sᘁ : C) S _).inv ≫ ε_ S (Sᘁ : C) ▷ listObj (valuation θ S).obj (pairWord n) ≫
          (λ_ _).hom := by
      refine Eq.trans ?_ (cap_step (ε_ S (Sᘁ : C)) (listObj (valuation θ S).obj (pairWord n)))
      exact (Category.id_comp _).trans (Category.comp_id _)
    refine e.trans ((congrArg₂ (· ≫ ·) e2 (path_capSlabs n)).trans ?_)
    exact sorted_cap_step (ε_ S (Sᘁ : C)) (splitCaps (ε_ S (Sᘁ : C)) n) (pairIso θ S n).hom
      (pairSplit (Sᘁ : C) S n).hom

omit [RightRigidCategory C] in
/-- A morphism of the left factors of all pairs but the first, among the pairs. -/
theorem pairSplit_conj_rest (A B : C) (n : ℕ)
    (g : BraidRep.tensorPow A n ⟶ BraidRep.tensorPow A n) :
    (pairSplit A B (n + 1)).hom ≫ (A ◁ g) ▷ BraidRep.tensorPow B (n + 1) ≫
        (pairSplit A B (n + 1)).inv =
      (A ⊗ B) ◁ ((pairSplit A B n).hom ≫ g ▷ BraidRep.tensorPow B n ≫
        (pairSplit A B n).inv) := by
  have h := pairExchange_natural_right A B g (𝟙 (BraidRep.tensorPow B n))
  simp only [MonoidalCategory.whiskerLeft_id, tensorHom_id] at h
  change ((A ⊗ B) ◁ _ ≫ (pairExchange A B _ _).hom) ≫ (A ◁ g) ▷ (B ⊗ _) ≫
    (pairExchange A B _ _).inv ≫ (A ⊗ B) ◁ _ = _
  simp only [Category.assoc]
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp]

/-- The value of the slabs of three letters with nothing beside them. -/
theorem path_pairBlock_nil (b : Bool)
    (h : IsPath (S := RibbonCat.sig) [false, true, false, true] (pairBlock [] [] b)
      [false, true, false, true]) :
    (valuation θ S).path (pairBlock [] [] b) h =
      ((Sᘁ : C) ◁ S ◁ (Sᘁ : C) ◁ (ρ_ S).hom ≫ (α_ (Sᘁ : C) S ((Sᘁ : C) ⊗ S)).inv) ≫
        ((pairExchange (Sᘁ : C) S (Sᘁ : C) S).hom ≫
          (cond b (β_ (Sᘁ : C) (Sᘁ : C)) (β_ (Sᘁ : C) (Sᘁ : C)).symm).hom ▷ (S ⊗ S) ≫
            (pairExchange (Sᘁ : C) S (Sᘁ : C) S).inv) ≫
        (α_ (Sᘁ : C) S ((Sᘁ : C) ⊗ S)).hom ≫ (Sᘁ : C) ◁ S ◁ (Sᘁ : C) ◁ (ρ_ S).inv := by
  rw [pairExchange_hom, pairExchange_inv]
  change 𝟙 _ ≫ ((valuation θ S).obj false ◁
      ((appIso (valuation θ S).obj [true, false] [true]).hom ≫
        (valuation θ S).box (false, true, false) ▷ listObj (valuation θ S).obj [true] ≫
        (appIso (valuation θ S).obj [false, true] [true]).inv)) ≫
    𝟙 _ ≫ ((appIso (valuation θ S).obj [false, false] [true, true]).hom ≫
      (valuation θ S).box (b, false, false) ▷ listObj (valuation θ S).obj [true, true] ≫
      (appIso (valuation θ S).obj [false, false] [true, true]).inv) ≫
    𝟙 _ ≫ ((valuation θ S).obj false ◁
      ((appIso (valuation θ S).obj [false, true] [true]).hom ≫
        (valuation θ S).box (true, false, true) ▷ listObj (valuation θ S).obj [true] ≫
        (appIso (valuation θ S).obj [true, false] [true]).inv)) ≫
    𝟙 _ = _
  simp only [appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv]
  cases b <;> dsimp [valuation, valuationObj, listObj] <;> monoidal

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A morphism of two pairs between further strands. -/
theorem block_step {A B Z Z' : C} (e : Z ≅ Z') (M : (A ⊗ B) ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ (A ⊗ B)) :
    ((A ◁ (B ◁ (A ◁ (B ◁ (λ_ Z).inv ≫ (α_ B (𝟙_ C) Z).inv) ≫ (α_ A (B ⊗ 𝟙_ C) Z).inv) ≫
          (α_ B (A ⊗ B ⊗ 𝟙_ C) Z).inv) ≫ (α_ A (B ⊗ A ⊗ B ⊗ 𝟙_ C) Z).inv) ≫
        ((A ◁ B ◁ A ◁ (ρ_ B).hom ≫ (α_ A B (A ⊗ B)).inv) ≫ M ≫
          (α_ A B (A ⊗ B)).hom ≫ A ◁ B ◁ A ◁ (ρ_ B).inv) ▷ Z ≫
        ((α_ A (B ⊗ A ⊗ B ⊗ 𝟙_ C) Z).hom ≫ A ◁ ((α_ B (A ⊗ B ⊗ 𝟙_ C) Z).hom ≫
          B ◁ ((α_ A (B ⊗ 𝟙_ C) Z).hom ≫ A ◁ ((α_ B (𝟙_ C) Z).hom ≫ B ◁ (λ_ Z).hom))))) ≫
      (α_ A B (A ⊗ B ⊗ Z)).inv ≫ (A ⊗ B) ◁ ((α_ A B Z).inv ≫ (A ⊗ B) ◁ e.hom) =
    ((α_ A B (A ⊗ B ⊗ Z)).inv ≫ (A ⊗ B) ◁ ((α_ A B Z).inv ≫ (A ⊗ B) ◁ e.hom)) ≫
      (α_ (A ⊗ B) (A ⊗ B) Z').inv ≫ M ▷ Z' ≫ (α_ (A ⊗ B) (A ⊗ B) Z').hom := by
  calc
    _ = 𝟙 _ ⊗≫ (M ▷ Z ≫ ((A ⊗ B) ⊗ (A ⊗ B)) ◁ e.hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

omit [BraidedCategory C] [RightRigidCategory C] in
/-- One more pair on the left of conjugate morphisms. -/
theorem pair_step {A B L T : C} (e : L ≅ T) (X : L ⟶ L) (R : T ⟶ T)
    (h : X ≫ e.hom = e.hom ≫ R) :
    (A ◁ B ◁ X) ≫ (α_ A B L).inv ≫ (A ⊗ B) ◁ e.hom =
      ((α_ A B L).inv ≫ (A ⊗ B) ◁ e.hom) ≫ (A ⊗ B) ◁ R := by
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← h,
    MonoidalCategory.whiskerLeft_comp, associator_inv_naturality_right_assoc]

/-- The value of a block of three letters. -/
theorem path_pairBlock (m : ℕ) (b : Bool) : ∀ (i : ℕ)
    (h : IsPath (S := RibbonCat.sig) (pairWord (m + 1 + i + 1))
      (pairBlock (pairWord i) (pairWord m) b) (pairWord (m + 1 + i + 1))),
    (valuation θ S).path _ h ≫ (pairIso θ S (m + 1 + i + 1)).hom =
      (pairIso θ S (m + 1 + i + 1)).hom ≫ (pairSplit (Sᘁ : C) S (m + 1 + i + 1)).hom ≫
        (cond b (BraidRep.gen (Sᘁ : C) (m + 1 + i) ⟨i, by omega⟩)
          (BraidRep.gen (Sᘁ : C) (m + 1 + i) ⟨i, by omega⟩).symm).hom ▷
            BraidRep.tensorPow S (m + 1 + i + 1) ≫
        (pairSplit (Sᘁ : C) S (m + 1 + i + 1)).inv
  | 0, h => by
    have e : (cond b (BraidRep.gen (Sᘁ : C) (m + 1) ⟨0, by omega⟩)
          (BraidRep.gen (Sᘁ : C) (m + 1) ⟨0, by omega⟩).symm).hom =
        (α_ (Sᘁ : C) (Sᘁ : C) _).inv ≫
          (cond b (β_ (Sᘁ : C) (Sᘁ : C)) (β_ (Sᘁ : C) (Sᘁ : C)).symm).hom ▷ _ ≫
            (α_ (Sᘁ : C) (Sᘁ : C) _).hom := by
      cases b
      · change (BraidRep.braidFirst (Sᘁ : C) _).inv = _
        simp [BraidRep.braidFirst]
      · rfl
    have h0 : IsPath (S := RibbonCat.sig) [false, true, false, true] (pairBlock [] [] b)
        [false, true, false, true] := by cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have e0 : (valuation θ S).path (pairBlock (pairWord 0) (pairWord m) b) h =
        (appIso (valuation θ S).obj [false, true, false, true] (pairWord m)).hom ≫
          (valuation θ S).path (pairBlock [] [] b) h0 ▷ listObj (valuation θ S).obj (pairWord m) ≫
          (appIso (valuation θ S).obj [false, true, false, true] (pairWord m)).inv :=
      ((valuation θ S).path_congr (by simp [pairBlock, Slab.addRight, pairWord]) _
        (h0.addRight (pairWord m))).trans ((valuation θ S).path_addRight (pairWord m) h0 _)
    refine Eq.trans (congrArg (· ≫ _) e0) (Eq.trans ?_ (congrArg (_ ≫ ·)
      ((congrArg (fun g => _ ≫ g ▷ _ ≫ _) e).trans (pairSplit_conj_first _ _ _ _))).symm)
    refine (congrArg (fun x => (_ ≫ x ▷ _ ≫ _) ≫ _) (path_pairBlock_nil θ S b h0)).trans ?_
    exact block_step (pairIso θ S m) _
  | i + 1, h => by
    have h1 : IsPath (S := RibbonCat.sig) (pairWord (m + 1 + i + 1))
        (pairBlock (pairWord i) (pairWord m) b) (pairWord (m + 1 + i + 1)) := by
      have hv := isPath_letterSlabs (n := m + 1 + i + 1)
        (platWord [((⟨i, by omega⟩ : Fin (m + 1 + i + 1 - 1)), b)])
      rwa [strandSigns_of_isPlatWord (isPlatWord_platWord _),
        letterSlabs_platWord_cons (i := i) (m := m) (by omega) b [], platWord_nil, letterSlabs,
        List.nil_append] at hv
    have e0 : (valuation θ S).path (pairBlock (pairWord (i + 1)) (pairWord m) b) h =
        (Sᘁ : C) ◁ S ◁ (valuation θ S).path _ h1 :=
      ((valuation θ S).path_congr (by simp [pairBlock, Slab.addLeft, pairWord]) _
        ((h1.addLeft [true]).addLeft [false])).trans
        (((valuation θ S).path_addLeft_single false (h1.addLeft [true]) _).trans
          (congrArg _ ((valuation θ S).path_addLeft_single true h1 _)))
    have e : (cond b (BraidRep.gen (Sᘁ : C) (m + 1 + i + 1) ⟨i + 1, by omega⟩)
          (BraidRep.gen (Sᘁ : C) (m + 1 + i + 1) ⟨i + 1, by omega⟩).symm).hom =
        (Sᘁ : C) ◁ (cond b (BraidRep.gen (Sᘁ : C) (m + 1 + i) ⟨i, by omega⟩)
          (BraidRep.gen (Sᘁ : C) (m + 1 + i) ⟨i, by omega⟩).symm).hom := by
      cases b <;> rfl
    rw [e0]
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      ((congrArg (fun g => _ ≫ g ▷ _ ≫ _) e).trans (pairSplit_conj_rest _ _ _ _))).symm
    change ((Sᘁ : C) ◁ S ◁ _) ≫ (α_ (Sᘁ : C) S _).inv ≫ ((Sᘁ : C) ⊗ S) ◁ _ =
      ((α_ (Sᘁ : C) S _).inv ≫ ((Sᘁ : C) ⊗ S) ◁ _) ≫ _
    exact pair_step (pairIso θ S (m + 1 + i + 1)) _ _ (path_pairBlock m b i h1)

/-- The path of the slabs of a plat word of pairs. -/
theorem isPath_letterSlabs_platWord {n : ℕ} (v : List (Fin (n - 1) × Bool)) :
    IsPath (S := RibbonCat.sig) (pairWord n) (letterSlabs (platWord v)) (pairWord n) := by
  have h := isPath_letterSlabs (platWord v)
  rwa [strandSigns_of_isPlatWord (isPlatWord_platWord v)] at h

/-- The value of the letters of a plat word. -/
theorem path_letterSlabs_platWord : ∀ {n : ℕ} (v : List (Fin (n - 1) × Bool)),
    (valuation θ S).path _ (isPath_letterSlabs_platWord v) ≫ (pairIso θ S n).hom =
      (pairIso θ S n).hom ≫ (pairSplit (Sᘁ : C) S n).hom ≫
        (BraidRep.rep (Sᘁ : C) n (BraidGroup.mk n (FreeGroup.mk v))).hom ▷
          BraidRep.tensorPow S n ≫ (pairSplit (Sᘁ : C) S n).inv := by
  intro n v
  induction v with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, rep_one_hom]
    simp [letterSlabs, Valuation.path]
  | cons a v ih =>
    obtain ⟨⟨i, hi⟩, b⟩ := a
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 + i + 1 := ⟨n - i - 2, by omega⟩
    subst hm
    have hv := isPath_letterSlabs_platWord v
    have hfull := isPath_letterSlabs_platWord ((⟨i, hi⟩, b) :: v)
    have hcons := letterSlabs_platWord_cons (n := m + 1 + i + 1) (i := i) (m := m) (by omega) b v
    obtain ⟨Y, hv', hb⟩ := isPath_append_iff.1 (hcons ▸ hfull)
    obtain rfl := isPath_tgt_unique hv' hv
    rw [(valuation θ S).path_congr hcons _ (hv.append hb), (valuation θ S).path_append hv hb,
      Category.assoc, path_pairBlock θ S m b i hb, reassoc_of% ih]
    have hmul : BraidGroup.mk (m + 1 + i + 1) (FreeGroup.mk ((⟨i, hi⟩, b) :: v)) =
        BraidGroup.mk (m + 1 + i + 1) (FreeGroup.mk [(⟨i, hi⟩, b)]) *
          BraidGroup.mk (m + 1 + i + 1) (FreeGroup.mk v) := by
      rw [← map_mul, FreeGroup.mul_mk]; rfl
    have hgen : (BraidRep.rep (Sᘁ : C) (m + 1 + i + 1)
          (BraidGroup.mk (m + 1 + i + 1) (FreeGroup.mk [(⟨i, hi⟩, b)]))).hom =
        (cond b (BraidRep.gen (Sᘁ : C) (m + 1 + i) ⟨i, by omega⟩)
          (BraidRep.gen (Sᘁ : C) (m + 1 + i) ⟨i, by omega⟩).symm).hom := by
      have hσ : BraidGroup.mk (m + 1 + i + 1) (FreeGroup.mk [(⟨i, hi⟩, true)]) =
          BraidGroup.σ (n := m + 1 + i + 1) ⟨i, hi⟩ := rfl
      cases b with
      | true => rw [hσ, BraidRep.rep_σ]; rfl
      | false =>
        have hσ' : BraidGroup.mk (m + 1 + i + 1) (FreeGroup.mk [(⟨i, hi⟩, false)]) =
            (BraidGroup.σ (n := m + 1 + i + 1) ⟨i, hi⟩)⁻¹ := by
          rw [← hσ, ← map_inv, FreeGroup.inv_mk]; rfl
        rw [hσ', map_inv, BraidRep.rep_σ]; rfl
    rw [hmul, rep_mul_hom, hgen, comp_whiskerRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **The plat of a closed braid.** The value of the plat of the reversed word is the trace of the
braid. -/
theorem eval_platSlabs_platWord (hθ : TensorCat.IsRibbon θ) {n : ℕ}
    (w : List (Fin (n - 1) × Bool))
    (h : IsPath (S := RibbonCat.sig) [] (platSlabs (platWord w.reverse)) []) :
    (eval hθ S).map (ofWord (platSlabs (platWord w.reverse)) h) =
      TensorCat.ribbonTrace θ (BraidRep.rep S n (BraidGroup.mk n (FreeGroup.mk w))).hom := by
  have hl := isPath_letterSlabs_platWord w.reverse
  refine ((valuation θ S).path_append (isPath_cupSlabs n) (hl.append (isPath_capSlabs n)) h).trans
    ?_
  rw [(valuation θ S).path_append hl (isPath_capSlabs n), path_capSlabs,
    reassoc_of% path_letterSlabs_platWord, reassoc_of% path_cupSlabs]
  simp only [Iso.inv_hom_id_assoc]
  rw [splitCups_rep_comp_splitCaps S hθ, List.reverse_reverse]

end QuiverSeries
