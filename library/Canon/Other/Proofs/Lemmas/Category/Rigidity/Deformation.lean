import Canon.Other.Proofs.Lemmas.Category.Rigidity.Cocycle
import Canon.Other.Proofs.Lemmas.Category.Rigidity.SeriesTransport

/-!
# Formal deformations are trivial when natural cocycles are coboundaries

The lowest non-zero coefficient of a deformed associator is a natural `3`-cocycle. If it is a
coboundary, transport along the tensor automorphism `1 + tⁿ g` removes it. The composites of these
transports converge coefficient by coefficient, and the deformed units are then absorbed by a
series endomorphism of the unit.
-/

open CategoryTheory MonoidalCategory Finset Limits

namespace Canon

universe v u

open FormalSeriesCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace FormalSeriesCat

/-- Two series agree in the coefficients below `n`. -/
def EqBelow {X Y : FormalSeriesCat C} (n : ℕ) (f g : X ⟶ Y) : Prop :=
  ∀ i < n, coeff f i = coeff g i

theorem EqBelow.comp {X Y Z : FormalSeriesCat C} {n : ℕ} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : EqBelow n f f') (hg : EqBelow n g g') : EqBelow n (f ≫ g) (f' ≫ g') := fun i hi => by
  rw [coeff_comp, coeff_comp]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

theorem EqBelow.refl {X Y : FormalSeriesCat C} (n : ℕ) (f : X ⟶ Y) : EqBelow n f f :=
  fun _ _ => rfl

theorem EqBelow.trans {X Y : FormalSeriesCat C} {n : ℕ} {f g h : X ⟶ Y} (h₁ : EqBelow n f g)
    (h₂ : EqBelow n g h) : EqBelow n f h :=
  fun i hi => (h₁ i hi).trans (h₂ i hi)

theorem EqBelow.symm {X Y : FormalSeriesCat C} {n : ℕ} {f g : X ⟶ Y} (h : EqBelow n f g) :
    EqBelow n g f :=
  fun i hi => (h i hi).symm

/-- The series `a + b tⁿ`. -/
def constAdd {X Y : C} (n : ℕ) (a b : X ⟶ Y) : of X ⟶ of Y :=
  fun i => if i = 0 then a else if i = n then b else 0

theorem coeff_constAdd {X Y : C} (n : ℕ) (a b : X ⟶ Y) (i : ℕ) :
    coeff (constAdd n a b) i = if i = 0 then a else if i = n then b else 0 :=
  rfl

theorem eqBelow_constAdd {X Y : C} {n : ℕ} (hn : n ≠ 0) {f : of X ⟶ of Y} {a : X ⟶ Y}
    (h : EqBelow n f (const a)) : EqBelow (n + 1) f (constAdd n a (coeff f n)) := fun i hi => by
  rw [coeff_constAdd]
  rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | rfl
  · rw [h i hlt, coeff_const]
    split_ifs <;> first | rfl | omega
  · rw [if_neg hn, if_pos rfl]

theorem constAdd_comp {X Y Z : C} {n : ℕ} (hn : n ≠ 0) (a b : X ⟶ Y) (a' b' : Y ⟶ Z) :
    EqBelow (n + 1) (constAdd n a b ≫ constAdd n a' b')
      (constAdd n (a ≫ a') (a ≫ b' + b ≫ a')) := fun i hi => by
  rw [coeff_comp, coeff_constAdd]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [coeff_constAdd]
  rw [if_neg hi0]
  by_cases hin : i = n
  · subst hin
    rw [if_pos rfl, ← sum_subset (s₁ := {(0, i), (i, 0)}) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp) (fun p hp hne => ?_)]
    · rw [sum_pair (by simp [hn])]
      simp [coeff_constAdd, hn]
    · rw [mem_antidiagonal] at hp
      have h1 : p.1 ≠ 0 := fun e => hne (by
        rw [mem_insert, mem_singleton]; exact .inl (Prod.ext e (by omega)))
      have h2 : p.2 ≠ 0 := fun e => hne (by
        rw [mem_insert, mem_singleton]; exact .inr (Prod.ext (by omega) e))
      rw [coeff_constAdd, if_neg h1, if_neg (by omega), zero_comp]
  · rw [if_neg hin]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rw [coeff_constAdd, coeff_constAdd]
    split_ifs <;> first | omega | simp

theorem EqBelow.comp_constAdd {X Y Z : C} {n : ℕ} (hn : n ≠ 0) {f : of X ⟶ of Y}
    {g : of Y ⟶ of Z} {a b : X ⟶ Y} {a' b' : Y ⟶ Z} (hf : EqBelow (n + 1) f (constAdd n a b))
    (hg : EqBelow (n + 1) g (constAdd n a' b')) :
    EqBelow (n + 1) (f ≫ g) (constAdd n (a ≫ a') (a ≫ b' + b ≫ a')) :=
  (hf.comp hg).trans (constAdd_comp hn a b a' b')

theorem eqBelow_const {X Y : C} (n : ℕ) (a : X ⟶ Y) :
    EqBelow (n + 1) (const a) (constAdd n a 0) := fun i _ => by
  rw [coeff_const, coeff_constAdd]
  split_ifs <;> rfl

variable [MonoidalCategory C]

theorem EqBelow.whiskerRight {X Y : FormalSeriesCat C} {n : ℕ} {f g : X ⟶ Y} (h : EqBelow n f g)
    (W : C) : EqBelow n (FormalSeriesCat.whiskerRight f W) (FormalSeriesCat.whiskerRight g W) :=
  fun i hi => by rw [coeff_whiskerRight, coeff_whiskerRight, h i hi]

theorem EqBelow.whiskerLeft {X Y : FormalSeriesCat C} {n : ℕ} {f g : X ⟶ Y} (h : EqBelow n f g)
    (W : C) : EqBelow n (FormalSeriesCat.whiskerLeft W f) (FormalSeriesCat.whiskerLeft W g) :=
  fun i hi => by rw [coeff_whiskerLeft, coeff_whiskerLeft, h i hi]

variable [MonoidalPreadditive C]

theorem whiskerRight_constAdd {X Y : C} (n : ℕ) (a b : X ⟶ Y) (W : C) :
    FormalSeriesCat.whiskerRight (constAdd n a b) W = constAdd n (a ▷ W) (b ▷ W) := by
  ext i
  rw [coeff_whiskerRight, coeff_constAdd, coeff_constAdd]
  split_ifs <;> simp

theorem whiskerLeft_constAdd {X Y : C} (n : ℕ) (W : C) (a b : X ⟶ Y) :
    FormalSeriesCat.whiskerLeft W (constAdd n a b) = constAdd n (W ◁ a) (W ◁ b) := by
  ext i
  rw [coeff_whiskerLeft, coeff_constAdd, coeff_constAdd]
  split_ifs <;> simp

end FormalSeriesCat

namespace FormalDeformation

variable [MonoidalCategory C] [MonoidalPreadditive C] {D : FormalDeformation C}

/-- The associator of a deformation which is constant below `n` has a natural cocycle in degree
`n`. -/
theorem isAssociatorCocycle_coeff (D : FormalDeformation C) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ X Y Z, EqBelow n (D.associator X Y Z).hom (const (α_ X Y Z).hom)) :
    IsNaturalTriple (fun X Y Z => coeff (D.associator X Y Z).hom n) ∧
      IsAssociatorCocycle fun X Y Z => coeff (D.associator X Y Z).hom n := by
  refine ⟨fun {X X' Y Y' Z Z'} a b c => ?_, fun W X Y Z => ?_⟩
  · have := congrArg (coeff · n) (D.associator_naturality a b c)
    simpa only [coeff_const_comp, coeff_comp_const] using this
  have hA := fun X Y Z => eqBelow_constAdd hn (h X Y Z)
  have h1 := (hA W X Y).whiskerRight Z
  have h3 := (hA X Y Z).whiskerLeft W
  rw [whiskerRight_constAdd] at h1
  rw [whiskerLeft_constAdd] at h3
  have hl := h1.comp_constAdd hn ((hA W (X ⊗ Y) Z).comp_constAdd hn h3) n n.lt_succ_self
  have hr := (hA (W ⊗ X) Y Z).comp_constAdd hn (hA W X (Y ⊗ Z)) n n.lt_succ_self
  rw [D.pentagon] at hl
  have e := hl.symm.trans hr
  rw [coeff_constAdd, coeff_constAdd, if_neg hn, if_neg hn, if_pos rfl, if_pos rfl] at e
  simp only [Preadditive.comp_add] at e
  rw [← add_comm ((α_ (W ⊗ X) Y Z).hom ≫ _)]
  rw [← e]
  abel

/-- A family of series endomorphisms of tensor products makes a deformation constant below `n`. -/
def ConstBelow (D : FormalDeformation C) (n : ℕ) (M : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y)) :
    Prop :=
  ∀ X Y Z, EqBelow n
    (FormalSeriesCat.whiskerRight (M X Y) Z ≫ M (X ⊗ Y) Z ≫ (D.associator X Y Z).hom)
    (const (α_ X Y Z).hom ≫ FormalSeriesCat.whiskerLeft X (M Y Z) ≫ M X (Y ⊗ Z))

/-- One step of the removal of the associator coefficients. -/
theorem exists_constBelow_succ
    (H : ∀ f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z), IsNaturalTriple f → IsAssociatorCocycle f →
      ∃ g, IsNaturalPair g ∧ f = associatorCoboundary g)
    {n : ℕ} (hn : n ≠ 0) {M : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y)}
    (h0 : ∀ X Y, coeff (M X Y) 0 = 𝟙 _) (hM : IsNaturalFamily M) (hc : D.ConstBelow n M) :
    ∃ M' : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y), (∀ X Y, coeff (M' X Y) 0 = 𝟙 _) ∧
      IsNaturalFamily M' ∧ D.ConstBelow (n + 1) M' ∧ ∀ X Y, EqBelow n (M' X Y) (M X Y) := by
  let D' := D.transport M h0 hM
  have hD' : ∀ X Y Z, (D'.associator X Y Z).hom ≫
      FormalSeriesCat.whiskerLeft X (M Y Z) ≫ M X (Y ⊗ Z) =
      FormalSeriesCat.whiskerRight (M X Y) Z ≫ M (X ⊗ Y) Z ≫ (D.associator X Y Z).hom := by
    intro X Y Z
    simp only [D', transport, Iso.trans_hom, Iso.symm_hom, FormalSeriesCat.whiskerRightIso,
      FormalSeriesCat.whiskerLeftIso, familyIso_hom, Category.assoc]
    rw [reassoc_of% (whiskerLeft_comp_whiskerLeft X (familyIso M h0 Y Z).inv (M Y Z)),
      show (familyIso M h0 Y Z).inv ≫ M Y Z = 𝟙 _ from (familyIso M h0 Y Z).inv_hom_id,
      FormalSeriesCat.whiskerLeft_id, Category.id_comp,
      show (familyIso M h0 X (Y ⊗ Z)).inv ≫ M X (Y ⊗ Z) = 𝟙 _ from
        (familyIso M h0 X (Y ⊗ Z)).inv_hom_id, Category.comp_id]
  have hA : ∀ X Y Z, EqBelow n (D'.associator X Y Z).hom (const (α_ X Y Z).hom) := by
    intro X Y Z
    have := (hD' X Y Z) ▸ hc X Y Z
    have hinv := this.comp (EqBelow.refl n ((familyIso M h0 X (Y ⊗ Z)).inv ≫
      (FormalSeriesCat.whiskerLeftIso X (familyIso M h0 Y Z)).inv))
    simpa [FormalSeriesCat.whiskerLeftIso, ← familyIso_hom M h0,
      whiskerLeft_comp_whiskerLeft, FormalSeriesCat.whiskerLeft_id] using hinv
  obtain ⟨hnat, hcoc⟩ := D'.isAssociatorCocycle_coeff hn hA
  obtain ⟨g, hg, hfg⟩ := H _ hnat hcoc
  let δ : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y) := fun X Y => constAdd n (𝟙 _) (-g X Y)
  have hδ : IsNaturalFamily δ := fun {X X' Y Y'} a b => by
    ext i
    rw [coeff_const_comp, coeff_comp_const, coeff_constAdd, coeff_constAdd]
    split_ifs
    · simp
    · simp [hg a b]
    · simp
  refine ⟨fun X Y => δ X Y ≫ M X Y, fun X Y => ?_, fun {X X' Y Y'} a b => ?_, fun X Y Z => ?_,
    fun X Y => ?_⟩
  · rw [coeff_comp_zero, h0, coeff_constAdd, if_pos rfl, Category.comp_id]
  · rw [reassoc_of% (hδ a b), hM a b, Category.assoc]
  · have key : EqBelow (n + 1)
        (FormalSeriesCat.whiskerRight (δ X Y) Z ≫ δ (X ⊗ Y) Z ≫ (D'.associator X Y Z).hom)
        (const (α_ X Y Z).hom ≫ FormalSeriesCat.whiskerLeft X (δ Y Z) ≫ δ X (Y ⊗ Z)) := by
      simp only [δ, whiskerRight_constAdd, whiskerLeft_constAdd, id_whiskerRight,
        MonoidalCategory.whiskerLeft_id]
      have hl := (EqBelow.refl (n + 1) (constAdd n (𝟙 ((X ⊗ Y) ⊗ Z)) ((-g X Y) ▷ Z))).comp_constAdd
        hn ((EqBelow.refl (n + 1) (constAdd n (𝟙 ((X ⊗ Y) ⊗ Z)) (-g (X ⊗ Y) Z))).comp_constAdd hn
          (eqBelow_constAdd hn (hA X Y Z)))
      have hr := (eqBelow_const n (α_ X Y Z).hom).comp_constAdd hn
        ((EqBelow.refl (n + 1) (constAdd n (𝟙 (X ⊗ (Y ⊗ Z))) (X ◁ (-g Y Z)))).comp_constAdd hn
          (EqBelow.refl (n + 1) (constAdd n (𝟙 (X ⊗ (Y ⊗ Z))) (-g X (Y ⊗ Z)))))
      refine hl.trans ?_
      intro i hi
      rw [hr i hi]
      congr 2
      · simp
      · have := congrFun (congrFun (congrFun hfg X) Y) Z
        have n1 : (-g X Y) ▷ Z = -(g X Y ▷ Z) := (tensorRight Z).map_neg
        have n2 : X ◁ (-g Y Z) = -(X ◁ g Y Z) := (tensorLeft X).map_neg
        simp only [this, associatorCoboundary, Preadditive.comp_add, Preadditive.comp_sub,
          Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.comp_id,
          n1, n2, add_zero]
        abel
    have := key.comp (EqBelow.refl (n + 1)
      (FormalSeriesCat.whiskerLeft X (M Y Z) ≫ M X (Y ⊗ Z)))
    simp only [Category.assoc, hD'] at this
    dsimp only
    simp only [← whiskerRight_comp_whiskerRight, ← whiskerLeft_comp_whiskerLeft, Category.assoc]
    rw [reassoc_of% (hδ.comm_whiskerRight (M X Y) Z),
      reassoc_of% (hδ.comm_whiskerLeft X (M Y Z))]
    exact this
  · intro i hi
    have h1 : EqBelow n (δ X Y) (𝟙 _) := fun j hj => by
      rw [coeff_constAdd, coeff_id, if_neg (show j ≠ n by omega)]
    have := h1.comp (EqBelow.refl n (M X Y))
    rw [Category.id_comp] at this
    exact this i hi

/-- A deformation is equivalent to one with a constant associator. -/
theorem exists_isEquivalent_associator_const
    (H : ∀ f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z), IsNaturalTriple f → IsAssociatorCocycle f →
      ∃ g, IsNaturalPair g ∧ f = associatorCoboundary g) (D : FormalDeformation C) :
    ∃ D' : FormalDeformation C, D.IsEquivalent D' ∧
      ∀ X Y Z, (D'.associator X Y Z).hom = const (α_ X Y Z).hom := by
  let P : ℕ → (∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y)) → Prop := fun n M =>
    (∀ X Y, coeff (M X Y) 0 = 𝟙 _) ∧ IsNaturalFamily M ∧ D.ConstBelow (n + 1) M
  have h1 : P 0 fun X Y => 𝟙 _ := by
    refine ⟨fun X Y => rfl, fun f g => by simp, fun X Y Z i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp [coeff_comp_zero, coeff_whiskerRight, coeff_whiskerLeft, D.associator_coeff_zero,
      coeff_const, coeff_id]
  have step : ∀ n M, P n M → ∃ M', P (n + 1) M' ∧ ∀ X Y, EqBelow (n + 1) (M' X Y) (M X Y) :=
    fun n M ⟨h0, hM, hc⟩ => by
      obtain ⟨M', a, b, c, d⟩ := exists_constBelow_succ H n.succ_ne_zero h0 hM hc
      exact ⟨M', ⟨a, b, c⟩, d⟩
  choose next hnext hstable using step
  let seq : ∀ n, {M // P n M} := fun n =>
    Nat.rec ⟨_, h1⟩ (fun n M => ⟨next n M.1 M.2, hnext n M.1 M.2⟩) n
  let M : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y) := fun X Y i => coeff ((seq i).1 X Y) i
  have hlim : ∀ n X Y, EqBelow (n + 1) (M X Y) ((seq n).1 X Y) := fun n X Y => by
    induction n with
    | zero => intro i hi; obtain rfl : i = 0 := by omega
              rfl
    | succ n ih =>
      intro i hi
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | rfl
      · exact (ih i hlt).trans (hstable n _ _ X Y i hlt).symm
      · rfl
  have h0 : ∀ X Y, coeff (M X Y) 0 = 𝟙 _ := fun X Y => rfl
  have hM : IsNaturalFamily M := fun {X X' Y Y'} f g => by
    ext i
    have := congrArg (coeff · i) ((seq i).2.2.1 f g)
    simp only [coeff_const_comp, coeff_comp_const] at this ⊢
    exact this
  refine ⟨D.transport M h0 hM, ⟨⟨familyIso M h0, Iso.refl _, h0, rfl, hM, fun X Y Z => ?_,
    fun X => ?_, fun X => ?_⟩⟩, fun X Y Z => ?_⟩
  · simp only [transport, Iso.trans_hom, Iso.symm_hom, FormalSeriesCat.whiskerRightIso,
      FormalSeriesCat.whiskerLeftIso, Category.assoc]
    rw [reassoc_of% (whiskerLeft_comp_whiskerLeft X (familyIso M h0 Y Z).inv
      (familyIso M h0 Y Z).hom), Iso.inv_hom_id, FormalSeriesCat.whiskerLeft_id, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id]
  · simp [transport, FormalSeriesCat.whiskerRight_id]
  · simp [transport, FormalSeriesCat.whiskerLeft_id]
  · have key : FormalSeriesCat.whiskerRight (M X Y) Z ≫ M (X ⊗ Y) Z ≫ (D.associator X Y Z).hom =
        const (α_ X Y Z).hom ≫ FormalSeriesCat.whiskerLeft X (M Y Z) ≫ M X (Y ⊗ Z) := by
      ext i
      have hl := ((hlim i X Y).whiskerRight Z).comp
        ((hlim i (X ⊗ Y) Z).comp (EqBelow.refl _ (D.associator X Y Z).hom)) i i.lt_succ_self
      have hr := (EqBelow.refl (i + 1) (const (α_ X Y Z).hom)).comp
        (((hlim i Y Z).whiskerLeft X).comp (hlim i X (Y ⊗ Z))) i i.lt_succ_self
      rw [hl, hr]
      exact (seq i).2.2.2 X Y Z i i.lt_succ_self
    simp only [transport, Iso.trans_hom, Iso.symm_hom, FormalSeriesCat.whiskerRightIso,
      FormalSeriesCat.whiskerLeftIso, familyIso_hom]
    rw [reassoc_of% key, show M X (Y ⊗ Z) = (familyIso M h0 X (Y ⊗ Z)).hom from rfl,
      Iso.hom_inv_id_assoc, show M Y Z = (familyIso M h0 Y Z).hom from rfl,
      whiskerLeft_comp_whiskerLeft, Iso.hom_inv_id, FormalSeriesCat.whiskerLeft_id,
      Category.comp_id]

/-- A deformation whose associator is constant is trivial. -/
theorem isTrivial_of_associator_const (D : FormalDeformation C)
    (hA : ∀ X Y Z, (D.associator X Y Z).hom = const (α_ X Y Z).hom) : D.IsTrivial := by
  let u : ∀ Y : C, of (𝟙_ C ⊗ Y) ≅ of (𝟙_ C ⊗ Y) := fun Y =>
    constIso (λ_ Y) ≪≫ (D.leftUnitor Y).symm
  let v : ∀ X : C, of (X ⊗ 𝟙_ C) ≅ of (X ⊗ 𝟙_ C) := fun X =>
    constIso (ρ_ X) ≪≫ (D.rightUnitor X).symm
  let e : of (𝟙_ C) ≅ of (𝟙_ C) :=
    (constIso (λ_ (𝟙_ C))).symm ≪≫ v (𝟙_ C) ≪≫ constIso (λ_ (𝟙_ C))
  have key : ∀ X Y, FormalSeriesCat.whiskerLeft X (u Y).hom =
      const (α_ X (𝟙_ C) Y).inv ≫ FormalSeriesCat.whiskerRight (v X).hom Y ≫
        const (α_ X (𝟙_ C) Y).hom := fun X Y => by
    have h1 : const (α_ X (𝟙_ C) Y).hom ≫ FormalSeriesCat.whiskerLeft X (D.leftUnitor Y).hom =
        FormalSeriesCat.whiskerRight (D.rightUnitor X).hom Y := by rw [← hA]; exact D.triangle X Y
    have h2 : FormalSeriesCat.whiskerLeft X (const (λ_ Y).hom) =
        const (α_ X (𝟙_ C) Y).inv ≫ FormalSeriesCat.whiskerRight (const (ρ_ X).hom) Y := by
      simp [FormalSeriesCat.whiskerLeft_const, FormalSeriesCat.whiskerRight_const, const_comp]
    have h3 : FormalSeriesCat.whiskerLeft X (D.leftUnitor Y).inv =
        FormalSeriesCat.whiskerRight (D.rightUnitor X).inv Y ≫ const (α_ X (𝟙_ C) Y).hom := by
      have := congrArg (fun m => FormalSeriesCat.whiskerRight (D.rightUnitor X).inv Y ≫ m ≫
        FormalSeriesCat.whiskerLeft X (D.leftUnitor Y).inv) h1
      simp only [Category.assoc, whiskerLeft_comp_whiskerLeft, Iso.hom_inv_id,
        FormalSeriesCat.whiskerLeft_id, Category.comp_id,
        reassoc_of% (whiskerRight_comp_whiskerRight (D.rightUnitor X).inv (D.rightUnitor X).hom Y),
        Iso.inv_hom_id, FormalSeriesCat.whiskerRight_id, Category.id_comp] at this
      exact this.symm
    simp only [u, v, Iso.trans_hom, Iso.symm_hom, constIso_hom, ← whiskerLeft_comp_whiskerLeft,
      ← whiskerRight_comp_whiskerRight, h2, h3, Category.assoc]
  have hl : ∀ {X Y : C} (f : of X ⟶ of Y),
      FormalSeriesCat.whiskerLeft (𝟙_ C) f ≫ const (λ_ Y).hom = const (λ_ X).hom ≫ f :=
    fun f => comm_of_coeff _ _ _ _ fun i => by simp [coeff_whiskerLeft, const_comp]
  have hr : ∀ {X Y : C} (f : of X ⟶ of Y),
      FormalSeriesCat.whiskerRight f (𝟙_ C) ≫ const (ρ_ Y).hom = const (ρ_ X).hom ≫ f :=
    fun f => comm_of_coeff _ _ _ _ fun i => by simp [coeff_whiskerRight, const_comp]
  have hu : ∀ Y, FormalSeriesCat.whiskerRight e.hom Y = (u Y).hom := fun Y => by
    have h := hl (u Y).hom
    rw [key] at h
    rw [← Category.id_comp (u Y).hom, ← const_id, ← (λ_ (𝟙_ C ⊗ Y)).inv_hom_id, ← const_comp,
      Category.assoc, ← h]
    simp [e, constIso, ← whiskerRight_comp_whiskerRight, FormalSeriesCat.whiskerRight_const,
      const_comp, reassoc_of% (const_comp (λ_ (𝟙_ C ⊗ Y)).inv (α_ (𝟙_ C) (𝟙_ C) Y).inv)]
  have hv : ∀ X, FormalSeriesCat.whiskerLeft X e.hom = (v X).hom := fun X => by
    have h := key X (𝟙_ C)
    rw [← hu] at h
    have hn := (FormalDeformation.trivial C).associator_natural (𝟙 (of X)) e.hom (𝟙 (of (𝟙_ C)))
    have h2 : FormalSeriesCat.whiskerRight (FormalSeriesCat.whiskerLeft X e.hom) (𝟙_ C) =
        FormalSeriesCat.whiskerRight (v X).hom (𝟙_ C) := by
      refine (cancel_mono (constIso (α_ X (𝟙_ C) (𝟙_ C))).hom).mp ?_
      refine hn.2.1.trans ?_
      change const (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ _ = _
      rw [h, ← Category.assoc, const_comp, Iso.hom_inv_id, const_id, Category.id_comp]
      rfl
    have h4 := hr (FormalSeriesCat.whiskerLeft X e.hom)
    rw [h2, hr] at h4
    exact ((cancel_epi (constIso (ρ_ (X ⊗ 𝟙_ C))).hom).mp h4).symm
  refine ⟨⟨fun X Y => Iso.refl _, e, fun X Y => rfl, ?_, fun f g => by simp, fun X Y Z => ?_,
    fun X => ?_, fun X => ?_⟩⟩
  · have h := congrArg (coeff · 0) (D.rightUnitor (𝟙_ C)).hom_inv_id
    simp only [coeff_comp_zero, D.rightUnitor_coeff_zero, coeff_id, if_true] at h
    have h' : coeff (D.rightUnitor (𝟙_ C)).inv 0 = (ρ_ (𝟙_ C)).inv := (Iso.hom_comp_eq_id _).mp h
    simp [e, v, coeff_comp_zero, constIso, coeff_const, h']
  · simp [trivial, constIso_hom, hA, FormalSeriesCat.whiskerRight_id,
      FormalSeriesCat.whiskerLeft_id]
  · simp [trivial, hu, u, FormalSeriesCat.constIso_hom]
  · simp [trivial, hv, v, FormalSeriesCat.constIso_hom]

/-- Formal deformations are trivial when natural cocycles are coboundaries. -/
theorem isTrivial_of_cocycle
    (H : ∀ f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z), IsNaturalTriple f → IsAssociatorCocycle f →
      ∃ g, IsNaturalPair g ∧ f = associatorCoboundary g) (D : FormalDeformation C) :
    D.IsTrivial := by
  obtain ⟨D', h, hA⟩ := exists_isEquivalent_associator_const H D
  exact isEquivalent_equivalence.trans h (isTrivial_of_associator_const D' hA)

end FormalDeformation

end Canon
