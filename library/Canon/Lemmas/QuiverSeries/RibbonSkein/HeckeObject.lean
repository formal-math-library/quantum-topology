import Canon.Lemmas.QuiverSeries.RibbonSkein.SymPower
import Canon.Lemmas.QuiverSeries.RibbonSkein.TensorSplit
import Canon.Lemmas.Pivotal.Ribbon
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Symmetric powers of an object with Hecke crossings

An object `X` of a linear ribbon category has Hecke crossings when its crossing minus the inverse
crossing is `q - q⁻¹`, its twist is `a` and its loop is `(a - a⁻¹) / (q - q⁻¹)`. Its symmetric
powers are the retracts of its tensor powers cut out by the symmetrising idempotents. The file
gives their splittings and mergings and their twists.
-/

open CategoryTheory MonoidalCategory BraidRep

namespace QuiverSeries.RibbonSkein

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] {K : Type w} [Field K] [Linear K C] [MonoidalLinear K C]

/-- The object `X` has Hecke crossings with parameter `q`, twist `a` and the loop of these. -/
structure IsHeckeObject [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C) (q a : K) : Prop where
  /-- the twist is a ribbon structure -/
  isRibbon : TensorCat.IsRibbon θ
  /-- the parameter of the crossings is no root of unity -/
  q_pow_ne_one : ∀ n, 0 < n → q ^ n ≠ 1
  /-- the parameter of the crossings is invertible -/
  q_ne_zero : q ≠ 0
  /-- the parameter of the curl is invertible -/
  a_ne_zero : a ≠ 0
  /-- the Hecke relation -/
  skein : (β_ X X).hom - (β_ X X).inv = (q - q⁻¹) • 𝟙 (X ⊗ X)
  /-- the curl -/
  twist : θ.hom.app X = a • 𝟙 X
  /-- the loop -/
  loop : TensorCat.ribbonDim θ X = ((a - a⁻¹) / (q - q⁻¹)) • 𝟙 (𝟙_ C)

section Embed

variable (X : C) {a b n : ℕ} (h : a + b = n)

/-- Endomorphisms of the first block, as endomorphisms of the whole. -/
def leftHom : End (tensorPow X a) →ₐ[K] End (tensorPow X n) :=
  AlgHom.ofLinearMap
    { toFun := fun f => (powSplit X h).inv ≫ (End.asHom f ▷ tensorPow X b) ≫ (powSplit X h).hom
      map_add' := fun f g => by
        show _ ≫ (End.asHom f + End.asHom g) ▷ _ ≫ _ = _
        simp [End.asHom]
      map_smul' := fun c f => by
        show _ ≫ (c • End.asHom f) ▷ _ ≫ _ = _
        simp [End.asHom] }
    (by simp [End.one_def, End.asHom])
    (fun f g => by simp [End.mul_def, End.asHom])

/-- Endomorphisms of the second block, as endomorphisms of the whole. -/
def rightHom : End (tensorPow X b) →ₐ[K] End (tensorPow X n) :=
  AlgHom.ofLinearMap
    { toFun := fun f => (powSplit X h).inv ≫ (tensorPow X a ◁ End.asHom f) ≫ (powSplit X h).hom
      map_add' := fun f g => by
        show _ ≫ _ ◁ (End.asHom f + End.asHom g) ≫ _ = _
        simp [End.asHom]
      map_smul' := fun c f => by
        show _ ≫ _ ◁ (c • End.asHom f) ≫ _ = _
        simp [End.asHom] }
    (by simp [End.one_def, End.asHom])
    (fun f g => by simp [End.mul_def, End.asHom])

end Embed

variable (X : C) (q : K)

/-- The symmetrising idempotent of the strands from `r` to `r + m` of `X^{⊗n}`. -/
def symAt (n r m : ℕ) : End (tensorPow X n) := sym (strandUnit X n) q r m

/-- The symmetrising idempotent of `X^{⊗n}`. -/
def symPow (n : ℕ) : End (tensorPow X n) := symAt X q n 0 n

/-- The idempotent of the first block is that of the first strands. -/
theorem powSplit_inv_symPow_left {a b n : ℕ} (h : a + b = n) :
    (powSplit X h).inv ≫ symPow X q a ▷ tensorPow X b ≫ (powSplit X h).hom =
      symAt X q n 0 a := by
  refine map_sym (leftHom (K := K) X h) fun i hi => ?_
  show (powSplit X h).inv ≫ (strandUnit X a (0 + i) : End (tensorPow X a)) ▷ tensorPow X b ≫
    (powSplit X h).hom = _
  rw [val_strandUnit, val_strandUnit, genNat_eq_placeNat, genNat_eq_placeNat, Nat.zero_add,
    whiskerRight_placeNat_powSplit X h _ hi, Iso.inv_hom_id_assoc]

/-- The idempotent of the second block is that of the last strands. -/
theorem powSplit_inv_symPow_right {a b n : ℕ} (h : a + b = n) :
    (powSplit X h).inv ≫ tensorPow X a ◁ symPow X q b ≫ (powSplit X h).hom =
      symAt X q n a b := by
  refine map_sym (rightHom (K := K) X h) fun i hi => ?_
  show (powSplit X h).inv ≫ tensorPow X a ◁ (strandUnit X b (0 + i) : End (tensorPow X b)) ≫
    (powSplit X h).hom = _
  rw [val_strandUnit, val_strandUnit, genNat_eq_placeNat, genNat_eq_placeNat, Nat.zero_add,
    whiskerLeft_placeNat_powSplit X h, Iso.inv_hom_id_assoc]

/-- A retract of `X^{⊗n}` cut out by the symmetrising idempotent. -/
structure SymPowerData (n : ℕ) where
  /-- the object -/
  obj : C
  /-- the inclusion -/
  incl : obj ⟶ tensorPow X n
  /-- the projection -/
  proj : tensorPow X n ⟶ obj
  /-- the object is a retract -/
  incl_proj : incl ≫ proj = 𝟙 obj
  /-- the idempotent of the retract is the symmetriser -/
  proj_incl : proj ≫ incl = symPow X q n

variable {X q}

omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The inclusion is fixed by the symmetriser. -/
@[reassoc]
theorem SymPowerData.incl_symPow {n : ℕ} (V : SymPowerData X q n) :
    V.incl ≫ symPow X q n = V.incl := by
  rw [← V.proj_incl, ← Category.assoc, V.incl_proj, Category.id_comp]

omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The projection is fixed by the symmetriser. -/
@[reassoc]
theorem SymPowerData.symPow_proj {n : ℕ} (V : SymPowerData X q n) :
    symPow X q n ≫ V.proj = V.proj := by
  rw [← V.proj_incl, Category.assoc, V.incl_proj, Category.comp_id]

/-- The splitting of a symmetric power in two smaller ones. -/
def splitMap {a b n : ℕ} (h : a + b = n) (V : SymPowerData X q n) (A : SymPowerData X q a)
    (B : SymPowerData X q b) : V.obj ⟶ A.obj ⊗ B.obj :=
  V.incl ≫ (powSplit X h).inv ≫ (A.proj ⊗ₘ B.proj)

/-- The merging of two symmetric powers. -/
def mergeMap {a b n : ℕ} (h : a + b = n) (V : SymPowerData X q n) (A : SymPowerData X q a)
    (B : SymPowerData X q b) : A.obj ⊗ B.obj ⟶ V.obj :=
  (A.incl ⊗ₘ B.incl) ≫ (powSplit X h).hom ≫ V.proj

section Hecke

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {a : K} (hX : IsHeckeObject θ X q a)
include hX

omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The square of the parameter is no root of unity. -/
theorem IsHeckeObject.sq_pow_ne_one (n : ℕ) (hn : 0 < n) : (q ^ 2) ^ n ≠ 1 := by
  rw [← pow_mul]
  exact hX.q_pow_ne_one _ (by omega)

/-- The generators satisfy the Hecke relation. -/
theorem IsHeckeObject.strandUnit_sub (n i : ℕ) (hi : i + 1 < n) :
    (strandUnit X n i : End (tensorPow X n)) - (((strandUnit X n i)⁻¹ : (End (tensorPow X n))ˣ) :
      End (tensorPow X n)) = (q - q⁻¹) • 1 := by
  rw [val_strandUnit, val_strandUnit_inv, genNat_eq_placeNat]
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases i with _ | i
    · show onFirstTwo X (tensorPow X m) (β_ X X).hom - onFirstTwo X (tensorPow X m) (β_ X X).inv = _
      rw [onFirstTwo, onFirstTwo, ← Preadditive.comp_sub, ← Preadditive.sub_comp]
      have hsub : (β_ X X).hom ▷ tensorPow X m - (β_ X X).inv ▷ tensorPow X m =
          ((β_ X X).hom - (β_ X X).inv) ▷ tensorPow X m :=
        ((tensorRight (tensorPow X m)).map_sub).symm
      rw [hsub, hX.skein]
      simp [End.one_def]
      rfl
    · show X ◁ placeNat X (β_ X X).hom (m + 1) i - X ◁ placeNat X (β_ X X).inv (m + 1) i = _
      have hsub : X ◁ placeNat X (β_ X X).hom (m + 1) i - X ◁ placeNat X (β_ X X).inv (m + 1) i =
          X ◁ (placeNat X (β_ X X).hom (m + 1) i - placeNat X (β_ X X).inv (m + 1) i) :=
        ((tensorLeft X).map_sub).symm
      rw [hsub, ih i (by omega)]
      show X ◁ ((q - q⁻¹) • 𝟙 (tensorPow X (m + 1))) = (q - q⁻¹) • 𝟙 (X ⊗ tensorPow X (m + 1))
      rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]

/-- The symmetriser absorbs the generators before it. -/
theorem IsHeckeObject.absorbsRight_symPow (n : ℕ) :
    AbsorbsRight (strandUnit X n) q (symPow X q n) 0 n := by
  simpa [symPow, symAt] using absorbsRight_sym hX.sq_pow_ne_one hX.q_ne_zero
    (isBraidSeq_strandUnit X n) (hX.strandUnit_sub n) (s := 0) (n := n) (by omega)

/-- The symmetriser is idempotent. -/
theorem IsHeckeObject.symPow_idem (n : ℕ) : symPow X q n ≫ symPow X q n = symPow X q n :=
  (hX.absorbsRight_symPow n).mul_sym hX.sq_pow_ne_one le_rfl (by omega)

/-- In an idempotent complete category the symmetric powers exist. -/
theorem IsHeckeObject.nonempty_symPowerData [IsIdempotentComplete C] (n : ℕ) :
    Nonempty (SymPowerData X q n) := by
  obtain ⟨Y, i, p, h1, h2⟩ :=
    IsIdempotentComplete.idempotents_split (tensorPow X n) (symPow X q n) (hX.symPow_idem n)
  exact ⟨⟨Y, i, p, h1, h2⟩⟩

/-- The inclusion absorbs the symmetriser of a part of the strands. -/
@[reassoc]
theorem IsHeckeObject.incl_sym {n r m : ℕ} (V : SymPowerData X q n) (hm : r + m ≤ n) :
    V.incl ≫ symAt X q n r m = V.incl := by
  have h := sym_mul_sym_left hX.sq_pow_ne_one hX.q_ne_zero (isBraidSeq_strandUnit X n)
    (hX.strandUnit_sub n) (s := 0) (n := n) (r := r) (m := m) (by omega) (Nat.zero_le r)
    (by omega)
  calc V.incl ≫ symAt X q n r m
      = (V.incl ≫ symPow X q n) ≫ symAt X q n r m := by rw [V.incl_symPow]
    _ = V.incl ≫ symPow X q n := by rw [Category.assoc]; exact congrArg (V.incl ≫ ·) h
    _ = V.incl := V.incl_symPow

/-- A splitting followed by a merging is the identity. -/
@[reassoc]
theorem IsHeckeObject.splitMap_mergeMap {k l n : ℕ} (h : k + l = n) (V : SymPowerData X q n)
    (A : SymPowerData X q k) (B : SymPowerData X q l) :
    splitMap h V A B ≫ mergeMap h V A B = 𝟙 V.obj := by
  have hmid : (powSplit X h).inv ≫ ((A.proj ≫ A.incl) ⊗ₘ (B.proj ≫ B.incl)) ≫
      (powSplit X h).hom = symAt X q n 0 k ≫ symAt X q n k l := by
    rw [A.proj_incl, B.proj_incl, ← powSplit_inv_symPow_left X q h,
      ← powSplit_inv_symPow_right X q h, tensorHom_def]
    simp
  simp only [splitMap, mergeMap, Category.assoc, tensorHom_comp_tensorHom_assoc]
  rw [reassoc_of% hmid, hX.incl_sym_assoc V (by omega), hX.incl_sym_assoc V (by omega),
    V.incl_proj]

/-- The twist of a tensor power on the symmetric part. -/
theorem IsHeckeObject.twist_symPow (n : ℕ) :
    θ.hom.app (tensorPow X n) ≫ symPow X q n = (a ^ n * q ^ (n * (n - 1))) • symPow X q n := by
  induction n with
  | zero =>
    rw [show θ.hom.app (tensorPow X 0) = θ.hom.app (𝟙_ C) from rfl,
      TensorCat.IsTwist.app_unit hX.isRibbon.1]
    show 𝟙 (tensorPow X 0) ≫ (symPow X q 0 : tensorPow X 0 ⟶ tensorPow X 0) = _
    rw [Category.id_comp, Nat.zero_mul, pow_zero, pow_zero, one_mul]
    exact (one_smul K _).symm
  | succ n ih =>
    have hone : θ.hom.app (tensorPow X 1) = a • 𝟙 (tensorPow X 1) := by
      have h := θ.hom.naturality (ρ_ X).inv
      simp only [Functor.id_obj, Functor.id_map, hX.twist, Linear.smul_comp, Category.id_comp] at h
      show θ.hom.app (X ⊗ 𝟙_ C) = a • 𝟙 (X ⊗ 𝟙_ C)
      rw [← cancel_epi (ρ_ X).inv, Linear.comp_smul, Category.comp_id]
      exact h
    have h : 1 + n = n + 1 := add_comm 1 n
    have hnat := θ.hom.naturality (powSplit X h).hom
    simp only [Functor.id_obj, Functor.id_map] at hnat
    rw [← cancel_epi (powSplit X h).hom, ← Category.assoc, hnat, hX.isRibbon.1]
    have hB : ∀ c d : ℕ, c + d ≤ n + 1 → (blockCross (strandUnit X (n + 1)) 0 c d :
        End (tensorPow X (n + 1))) ≫ symPow X q (n + 1) = q ^ (c * d) • symPow X q (n + 1) :=
      fun c d hcd => (hX.absorbsRight_symPow (n + 1)).mul_blockCross le_rfl (by omega)
    have hsub : symAt X q (n + 1) 1 n ≫ symPow X q (n + 1) = symPow X q (n + 1) :=
      sym_mul_sym_right hX.sq_pow_ne_one hX.q_ne_zero (isBraidSeq_strandUnit X (n + 1))
        (hX.strandUnit_sub (n + 1)) (by omega) (Nat.zero_le 1) (by omega)
    have htail : tensorPow X 1 ◁ θ.hom.app (tensorPow X n) ≫ (powSplit X h).hom ≫
        symPow X q (n + 1) = (a ^ n * q ^ (n * (n - 1))) • ((powSplit X h).hom ≫
          symPow X q (n + 1)) := by
      conv_lhs => rw [← hsub, ← powSplit_inv_symPow_right X q h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih]
      refine (congrArg (· ≫ _) (MonoidalLinear.whiskerLeft_smul _ _ _)).trans
        ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ ?_))
      rw [← powSplit_inv_symPow_right X q h] at hsub
      have := congrArg ((powSplit X h).hom ≫ ·) hsub
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at this
      exact this
    have hb1 := isBlockBraiding X 1 n (n + 1) h rfl
    have hb2 := isBlockBraiding X n 1 (n + 1) rfl h
    simp only [tensorHom_def, hone, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.assoc, htail, smul_smul,
      Functor.id_obj]
    rw [reassoc_of% hb2, reassoc_of% hb1, hB n 1 le_rfl, Linear.comp_smul, hB 1 n (by omega)]
    simp only [Linear.comp_smul, smul_smul]
    refine Eq.trans (congrArg (· • _) ?_) (Linear.comp_smul _ _ _ _ _ _).symm
    rcases n with _ | n <;> simp [pow_succ]
    ring

/-- The twist of a symmetric power. -/
theorem IsHeckeObject.twist_obj {n : ℕ} (V : SymPowerData X q n) :
    θ.hom.app V.obj = (a ^ n * q ^ (n * (n - 1))) • 𝟙 V.obj := by
  have hnat := θ.hom.naturality V.incl
  simp only [Functor.id_obj, Functor.id_map] at hnat
  calc θ.hom.app V.obj = θ.hom.app V.obj ≫ V.incl ≫ symPow X q n ≫ V.proj := by
        rw [V.symPow_proj, V.incl_proj]
        exact (Category.comp_id _).symm
    _ = V.incl ≫ (θ.hom.app (tensorPow X n) ≫ symPow X q n) ≫ V.proj := by
        rw [← reassoc_of% hnat, Category.assoc]
    _ = _ := by
        rw [hX.twist_symPow, Linear.smul_comp, Linear.comp_smul, V.symPow_proj, V.incl_proj]

/-- The twist of the dual of a symmetric power. -/
theorem IsHeckeObject.twist_dual {n : ℕ} (V : SymPowerData X q n) :
    θ.hom.app (V.objᘁ : C) = (a ^ n * q ^ (n * (n - 1))) • 𝟙 (V.objᘁ : C) := by
  rw [← hX.isRibbon.2 V.obj]
  simp [hX.twist_obj, rightAdjointMate]

end Hecke

end QuiverSeries.RibbonSkein
