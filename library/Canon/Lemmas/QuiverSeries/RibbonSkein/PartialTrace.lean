import Canon.Lemmas.Pivotal.Cabling
import Canon.Lemmas.QuiverSeries.RibbonSkein.HeckeObject
import Canon.Lemmas.QuiverSeries.RibbonSkein.RibbonPartialTrace

/-!
# Partial traces of symmetrisers

In a ribbon category the partial trace over the right factor is `ribbonPartialTrace`. The file
gives the double braiding into an object with scalar twists, the partial trace of the inverse
crossing, and, for an object with Hecke crossings, the partial traces of the symmetrisers: over
one strand the symmetriser of `i + 1` strands becomes a multiple `stepTrace q a i` of that of `i`
strands.
-/

open CategoryTheory MonoidalCategory BraidedCategory BraidRep

namespace QuiverSeries.RibbonSkein

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

variable {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ)

/-- Morphisms on the untraced factor leave the partial trace. -/
theorem ribbonPartialTrace_comp_left {X U V W : C} (g : U ⟶ V) (h : V ⊗ X ⟶ W ⊗ X) :
    ribbonPartialTrace θ X (g ▷ X ≫ h) = g ≫ ribbonPartialTrace θ X h :=
  @Pivotal.rightPartialTrace_comp_left C _ _ X Xᘁ _ (TensorCat.twistedPairing θ X) _ _ _ g h

/-- Morphisms on the untraced factor leave the partial trace. -/
theorem ribbonPartialTrace_comp_right {X U V W : C} (h : V ⊗ X ⟶ W ⊗ X) (g : W ⟶ U) :
    ribbonPartialTrace θ X (h ≫ g ▷ X) = ribbonPartialTrace θ X h ≫ g :=
  @Pivotal.rightPartialTrace_comp_right C _ _ X Xᘁ _ (TensorCat.twistedPairing θ X) _ _ _ h g

/-- A morphism on the traced factor goes round it. -/
theorem ribbonPartialTrace_cyclic {X Y V W : C} (p : X ⟶ Y) (h : V ⊗ Y ⟶ W ⊗ X) :
    ribbonPartialTrace θ X (V ◁ p ≫ h) = ribbonPartialTrace θ Y (h ≫ W ◁ p) :=
  @Pivotal.rightPartialTrace_cyclic C _ _ X Xᘁ Y Yᘁ _ (TensorCat.twistedPairing θ X) _
    (TensorCat.twistedPairing θ Y) _ _ p (TensorCat.matesAgree_twistedPairing θ p) h

/-- A bystander on the left stays outside the partial trace. -/
theorem ribbonPartialTrace_whiskerLeft {X V W : C} (Z : C) (h : V ⊗ X ⟶ W ⊗ X) :
    ribbonPartialTrace θ X ((α_ Z V X).hom ≫ Z ◁ h ≫ (α_ Z W X).inv) =
      Z ◁ ribbonPartialTrace θ X h :=
  @Pivotal.rightPartialTrace_whiskerLeft C _ _ X Xᘁ _ (TensorCat.twistedPairing θ X) _ _ Z h

/-- The crossing closes to the twist. -/
theorem ribbonPartialTrace_braiding (X : C) :
    ribbonPartialTrace θ X (β_ X X).hom = θ.hom.app X :=
  Pivotal.rightPartialTrace_braiding_self X Xᘁ (θ.app X)

variable [Preadditive C] [MonoidalPreadditive C] {K : Type w} [Field K] [Linear K C]
  [MonoidalLinear K C]

/-- The partial trace is linear. -/
theorem ribbonPartialTrace_smul {X V W : C} (c : K) (h : V ⊗ X ⟶ W ⊗ X) :
    ribbonPartialTrace θ X (c • h) = c • ribbonPartialTrace θ X h :=
  @Pivotal.rightPartialTrace_smul C _ _ _ _ K _ _ _ X Xᘁ _ (TensorCat.twistedPairing θ X) _ _ c h

omit [MonoidalLinear K C] in
/-- The partial trace is additive. -/
theorem ribbonPartialTrace_add {X V W : C} (g h : V ⊗ X ⟶ W ⊗ X) :
    ribbonPartialTrace θ X (g + h) = ribbonPartialTrace θ X g + ribbonPartialTrace θ X h :=
  @Pivotal.rightPartialTrace_add C _ _ _ _ X Xᘁ _ (TensorCat.twistedPairing θ X) _ _ g h

/-- The partial trace of the identity is the dimension. -/
theorem ribbonPartialTrace_id {X : C} {d : K}
    (hd : TensorCat.ribbonDim θ X = d • 𝟙 (𝟙_ C)) (V : C) :
    ribbonPartialTrace θ X (𝟙 (V ⊗ X)) = d • 𝟙 V := by
  let _ := TensorCat.twistedPairing θ X
  rw [← id_tensorHom_id, ribbonPartialTrace, Pivotal.rightPartialTrace_tensorHom,
    ← TensorCat.ribbonTrace_eq_rightTrace]
  simp only [TensorCat.ribbonDim] at hd
  simp [hd]

omit [RightRigidCategory C] in
include hθ in
/-- The double braiding into an object of scalar twist. -/
theorem monodromy_comp_eq_smul {A B S : C} {a b s : K} (hA : θ.hom.app A = a • 𝟙 A)
    (hB : θ.hom.app B = b • 𝟙 B) (hS : θ.hom.app S = s • 𝟙 S) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : A ⊗ B ⟶ S) : (β_ A B).hom ≫ (β_ B A).hom ≫ f = (s / (a * b)) • f := by
  have h : θ.hom.app (A ⊗ B) ≫ f = f ≫ θ.hom.app S := (θ.hom.naturality f).symm
  rw [hθ, hS, hA, hB] at h
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.assoc, smul_smul] at h
  calc (β_ A B).hom ≫ (β_ B A).hom ≫ f
      = (b * a)⁻¹ • ((b * a) • ((β_ A B).hom ≫ (β_ B A).hom ≫ f)) := by
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hb ha), one_smul]
    _ = _ := by rw [h]; simp [smul_smul, div_eq_mul_inv, mul_comm a b]; ring_nf

omit [RightRigidCategory C] in
include hθ in
/-- The double braiding out of an object of scalar twist. -/
theorem comp_monodromy_eq_smul {A B S : C} {a b s : K} (hA : θ.hom.app A = a • 𝟙 A)
    (hB : θ.hom.app B = b • 𝟙 B) (hS : θ.hom.app S = s • 𝟙 S) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : S ⟶ A ⊗ B) : f ≫ (β_ A B).hom ≫ (β_ B A).hom = (s / (a * b)) • f := by
  have h : θ.hom.app S ≫ f = f ≫ θ.hom.app (A ⊗ B) := (θ.hom.naturality f).symm
  rw [hθ, hS, hA, hB] at h
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at h
  calc f ≫ (β_ A B).hom ≫ (β_ B A).hom
      = (b * a)⁻¹ • ((b * a) • (f ≫ (β_ A B).hom ≫ (β_ B A).hom)) := by
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hb ha), one_smul]
    _ = _ := by rw [← h]; simp [smul_smul, div_eq_mul_inv, mul_comm a b]; ring_nf

include hθ in
/-- The inverse crossing closes to the inverse twist. -/
theorem ribbonPartialTrace_braiding_inv {X : C} {c : K} (hc : c ≠ 0)
    (hX : θ.hom.app X = c • 𝟙 X) (hX' : θ.hom.app (Xᘁ : C) = c • 𝟙 (Xᘁ : C)) :
    ribbonPartialTrace θ X (β_ X X).inv = c⁻¹ • 𝟙 X := by
  have hev := monodromy_comp_eq_smul hθ hX' hX
    (s := (1 : K)) (by rw [hθ.app_unit, one_smul]) hc hc (ε_ X (Xᘁ : C))
  have hbr : (β_ (Xᘁ : C) X).inv ≫ ε_ X (Xᘁ : C) =
      (c * c) • ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) := by
    rw [← cancel_epi (β_ (Xᘁ : C) X).hom, Linear.comp_smul, hev, smul_smul, mul_one_div,
      div_self (mul_ne_zero hc hc), one_smul, Iso.hom_inv_id_assoc]
  have hinv : θ.inv.app X = c⁻¹ • 𝟙 X := by
    rw [← cancel_epi (θ.hom.app X), Iso.hom_inv_id_app, hX]
    simp [smul_smul, hc]
  refine Eq.trans ?_ hinv
  refine Eq.trans ?_ (@Pivotal.rightPartialTrace_braiding_self C _ _ (reverseBraiding C) X Xᘁ _
    (θ.app X).symm)
  dsimp only [ribbonPartialTrace, Pivotal.rightPartialTrace]
  rw [TensorCat.twistedPairing, Pivotal.twistedSwap_evaluation,
    @Pivotal.twistedSwap_evaluation C _ _ (reverseBraiding C)]
  dsimp only [Pivotal.swapEvaluation, Iso.app_hom, Iso.app_inv, Iso.symm_hom]
  show _ = (ρ_ X).inv ≫ X ◁ η_ X Xᘁ ≫ (α_ X X Xᘁ).inv ≫ (β_ X X).inv ▷ Xᘁ ≫
    (α_ X X Xᘁ).hom ≫ X ◁ (θ.inv.app X ▷ Xᘁ ≫ (β_ (Xᘁ : C) X).inv ≫ ε_ X (Xᘁ : C)) ≫ (ρ_ X).hom
  rw [hbr, hX, hinv]
  simp [smul_smul, hc]

section Hecke

variable {X : C} {q a : K}

variable (q a) in
/-- The factor by which the closure of one strand multiplies the symmetriser. -/
def stepTrace (l : ℕ) : K :=
  (a * q ^ l - a⁻¹ * (q ^ l)⁻¹) / (q ^ (l + 1) - (q ^ (l + 1))⁻¹)

variable (X) in
/-- A single strand as a tensor power. -/
def oneIso : X ≅ tensorPow X 1 := (ρ_ X).symm

variable (X) in
/-- Two strands as a tensor power. -/
def twoIso : X ⊗ X ≅ tensorPow X 2 := whiskerLeftIso X (oneIso X)

variable (X) in
/-- A power with one more strand on the right. -/
def lastIso (i : ℕ) : tensorPow X i ⊗ X ≅ tensorPow X (i + 1) :=
  whiskerLeftIso (tensorPow X i) (oneIso X) ≪≫ powSplit X (rfl : i + 1 = i + 1)

variable (hX : IsHeckeObject θ X q a)
include hX

omit hX [RightRigidCategory C] in
/-- The symmetriser of the first strands, on a power with one strand split off. -/
theorem lastIso_symAt (i : ℕ) : (lastIso X i).hom ≫ symAt X q (i + 1) 0 i ≫ (lastIso X i).inv =
    symPow X q i ▷ X := by
  rw [← powSplit_inv_symPow_left X q (rfl : i + 1 = i + 1)]
  simp only [lastIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id]
  exact Category.comp_id _

omit hX [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The last generator, with the last strand split off. -/
theorem lastIso_genNat (i : ℕ) :
    (lastIso X (i + 1)).hom ≫ genNat X (i + 1 + 1) i ≫ (lastIso X (i + 1)).inv =
      (lastIso X i).inv ▷ X ≫ (α_ _ X X).hom ≫ tensorPow X i ◁ (β_ X X).hom ≫
        (α_ _ X X).inv ≫ (lastIso X i).hom ▷ X := by
  have hn : i + 2 = i + 1 + 1 := rfl
  have h2 : (powSplit X hn).hom ≫ placeNat X (β_ X X).hom (i + 1 + 1) i =
      tensorPow X i ◁ placeNat X (β_ X X).hom 2 0 ≫ (powSplit X hn).hom :=
    (whiskerLeft_placeNat_powSplit X hn (β_ X X).hom 0).symm
  have hs := powSplit_assoc X (rfl : i + 1 = i + 1) (rfl : i + 1 + 1 = i + 1 + 1)
    (rfl : 1 + 1 = 2) hn
  have hone : ((oneIso X).hom ⊗ₘ (oneIso X).hom) ≫ (powSplit X (rfl : 1 + 1 = 2)).hom =
      (twoIso X).hom := by
    rw [powSplit_succ_hom X (Nat.zero_add 1), powSplit_zero_hom]
    rw [show (twoIso X).hom = X ◁ (ρ_ X).inv from rfl]
    dsimp only [oneIso, tensorPow, Iso.symm_hom]
    monoidal
  have hplace : (twoIso X).hom ≫ placeNat X (β_ X X).hom 2 0 =
      (β_ X X).hom ≫ (twoIso X).hom := by
    rw [show (twoIso X).hom = X ◁ (ρ_ X).inv from rfl]
    dsimp only [tensorPow, placeNat, onFirstTwo]
    monoidal
  have hu : (lastIso X i).hom ▷ X ≫ (lastIso X (i + 1)).hom = (α_ (tensorPow X i) X X).hom ≫
      tensorPow X i ◁ (twoIso X).hom ≫ (powSplit X hn).hom := by
    simp only [lastIso, Iso.trans_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc, hs, ← hone, MonoidalCategory.tensorHom_def]
    monoidal
  rw [← cancel_epi ((lastIso X i).hom ▷ X), ← cancel_mono (lastIso X (i + 1)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hom_inv_whiskerRight_assoc]
  rw [reassoc_of% hu, hu, genNat_eq_placeNat, h2,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hplace, MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id_assoc]

/-- The closure of one strand of a symmetriser. -/
theorem ribbonPartialTrace_symPow_succ (i : ℕ) :
    ribbonPartialTrace θ X ((lastIso X i).hom ≫ symPow X q (i + 1) ≫ (lastIso X i).inv) =
      stepTrace q a i • symPow X q i := by
  have hqq : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hX.q_pow_ne_one 2 (by omega))
  have hq := hX.q_ne_zero
  have ha := hX.a_ne_zero
  rcases i with _ | i
  · rw [show symPow X q 1 = (1 : End (tensorPow X 1)) from sym_one 0,
      show symPow X q 0 = (1 : End (tensorPow X 0)) from rfl, End.one_def, Category.id_comp,
      Iso.hom_inv_id, ribbonPartialTrace_id hX.loop, End.one_def]
    congr 1
    simp [stepTrace]
  · have hrec : symPow X q (i + 1 + 1) = (sqGeom q (i + 1 + 1))⁻¹ • End.asHom
          (symAt X q (i + 1 + 1) 0 (i + 1)) +
        ((sqGeom q (i + 1 + 1))⁻¹ * (q * sqGeom q (i + 1))) •
          (symAt X q (i + 1 + 1) 0 (i + 1) ≫ genNat X (i + 1 + 1) i ≫
            symAt X q (i + 1 + 1) 0 (i + 1)) := by
      have h := sym_add_two hX.sq_pow_ne_one hX.q_ne_zero (isBraidSeq_strandUnit X (i + 1 + 1))
        (hX.strandUnit_sub (i + 1 + 1)) (s := 0) (n := i) (by omega)
      simp only [Nat.zero_add, End.mul_def, val_strandUnit] at h
      exact h
    set u := lastIso X (i + 1)
    have e : u.hom ≫ symAt X q (i + 1 + 1) 0 (i + 1) ≫ u.inv = symPow X q (i + 1) ▷ X :=
      lastIso_symAt (i + 1)
    have e' : u.hom ≫ (symAt X q (i + 1 + 1) 0 (i + 1) ≫ genNat X (i + 1 + 1) i ≫
        symAt X q (i + 1 + 1) 0 (i + 1)) ≫ u.inv = symPow X q (i + 1) ▷ X ≫
          ((lastIso X i).inv ▷ X ≫ ((α_ _ X X).hom ≫ tensorPow X i ◁ (β_ X X).hom ≫
            (α_ _ X X).inv) ≫ (lastIso X i).hom ▷ X) ≫ symPow X q (i + 1) ▷ X := by
      rw [← e]
      simp only [Category.assoc]
      rw [← reassoc_of% (lastIso_genNat (X := X) i)]
      erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    rw [hrec]
    simp only [End.asHom, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, ribbonPartialTrace_add, ribbonPartialTrace_smul]
    rw [e, e', ribbonPartialTrace_comp_left, ribbonPartialTrace_comp_right,
      ribbonPartialTrace_comp_left, ribbonPartialTrace_comp_right,
      ribbonPartialTrace_whiskerLeft, ribbonPartialTrace_braiding, hX.twist,
      ← Category.comp_id (symPow X q (i + 1) ▷ X), ribbonPartialTrace_comp_left,
      ribbonPartialTrace_id hX.loop]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id, Iso.inv_hom_id,
      hX.symPow_idem, smul_smul, ← add_smul]
    congr 1
    have hg1 : sqGeom q (i + 1) = ((q ^ (i + 1)) ^ 2 - 1) / (q ^ 2 - 1) := by
      rw [eq_div_iff hqq, ← pow_mul, mul_comm (i + 1) 2, pow_mul]
      exact geom_sum_mul (q ^ 2) (i + 1)
    have hg2 : sqGeom q (i + 1 + 1) = ((q * q ^ (i + 1)) ^ 2 - 1) / (q ^ 2 - 1) := by
      rw [eq_div_iff hqq, ← pow_succ', ← pow_mul, mul_comm (i + 1 + 1) 2, pow_mul]
      exact geom_sum_mul (q ^ 2) (i + 1 + 1)
    have hne : (q * q ^ (i + 1)) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (by
      rw [← pow_succ', ← pow_mul]
      exact hX.q_pow_ne_one _ (by omega))
    rw [hg1, hg2, stepTrace, pow_succ' q (i + 1)]
    have hx : q ^ (i + 1) ≠ 0 := pow_ne_zero _ hq
    generalize q ^ (i + 1) = x at hne hx
    field_simp
    ring

variable (q a) in
/-- The factor by which the closure of `k` strands multiplies the symmetriser. -/
def symTrace (i k : ℕ) : K := ∏ l ∈ Finset.range k, stepTrace q a (i + l)

/-- The closure of the last strands of a symmetriser. -/
theorem ribbonPartialTrace_symPow {i k n : ℕ} (h : i + k = n) :
    ribbonPartialTrace θ (tensorPow X k)
        ((powSplit X h).hom ≫ symPow X q n ≫ (powSplit X h).inv) =
      symTrace q a i k • symPow X q i := by
  induction k generalizing i with
  | zero =>
    obtain rfl : n = i := by omega
    have hone : TensorCat.ribbonDim θ (𝟙_ C) = (1 : K) • 𝟙 (𝟙_ C) := by
      rw [one_smul]; exact TensorCat.ribbonDim_unit θ hX.isRibbon.1.app_unit
    have he : (powSplit X h).hom ≫ symPow X q n ≫ (powSplit X h).inv =
        symPow X q n ▷ tensorPow X 0 ≫ 𝟙 (tensorPow X n ⊗ tensorPow X 0) := by
      rw [← cancel_mono (powSplit X h).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [powSplit_zero_right_hom]
      exact (MonoidalCategory.rightUnitor_naturality _).symm
    rw [he, symTrace, Finset.range_zero, Finset.prod_empty, one_smul, ribbonPartialTrace_comp_left,
      ribbonPartialTrace_id (X := tensorPow X 0) hone, one_smul, Category.comp_id]
  | succ k ih =>
    have h' : i + 1 + k = n := by omega
    have hs := powSplit_assoc X (rfl : i + 1 = i + 1) h' (Nat.add_comm 1 k) h
    rw [powSplit_succ_hom X (Nat.zero_add k), powSplit_zero_hom] at hs
    have hu : (lastIso X i).hom ▷ tensorPow X k ≫ (powSplit X h').hom =
        (α_ (tensorPow X i) X (tensorPow X k)).hom ≫ (powSplit X h).hom := by
      simp only [lastIso, Iso.trans_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
      rw [hs]
      dsimp only [oneIso, tensorPow, Iso.symm_hom]
      monoidal
    have hu' : (powSplit X h).inv ≫ (α_ (tensorPow X i) X (tensorPow X k)).inv =
        (powSplit X h').inv ≫ (lastIso X i).inv ▷ tensorPow X k := by
      have e : (α_ (tensorPow X i) X (tensorPow X k)) ≪≫ powSplit X h =
          whiskerRightIso (lastIso X i) (tensorPow X k) ≪≫ powSplit X h' := Iso.ext hu.symm
      exact congrArg Iso.inv e
    show ribbonPartialTrace θ (X ⊗ tensorPow X k) _ = _
    refine (ribbonPartialTrace_tensor hX.isRibbon.1 (X := X) (Y := tensorPow X k) _).trans ?_
    have hconj : ∀ {A B D E F G : C} (a : A ⟶ B) (b : B ⟶ D) (e : D ⟶ E) (c : E ⟶ F) (d : F ⟶ G),
        a ≫ (b ≫ e ≫ c) ≫ d = (a ≫ b) ≫ e ≫ c ≫ d := by intros; simp
    have key := (hconj (α_ (tensorPow X i) X (tensorPow X k)).hom (powSplit X h).hom
      (symPow X q n) (powSplit X h).inv (α_ (tensorPow X i) X (tensorPow X k)).inv).trans
      ((congrArg₂ (fun f g => f ≫ symPow X q n ≫ g) hu.symm hu').trans
        (show _ = (lastIso X i).hom ▷ tensorPow X k ≫
          ((powSplit X h').hom ≫ symPow X q n ≫ (powSplit X h').inv) ≫
            (lastIso X i).inv ▷ tensorPow X k by simp only [Category.assoc]))
    refine (congrArg (fun f => ribbonPartialTrace θ X (ribbonPartialTrace θ (tensorPow X k) f))
      key).trans ?_
    rw [ribbonPartialTrace_comp_left, ribbonPartialTrace_comp_right, ih h', Linear.smul_comp,
      Linear.comp_smul, ribbonPartialTrace_smul, ribbonPartialTrace_symPow_succ hX, smul_smul]
    congr 1
    simp only [symTrace, Finset.prod_range_succ' _ k, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

end Hecke

end QuiverSeries.RibbonSkein
