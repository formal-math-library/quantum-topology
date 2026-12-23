import Canon.Lemmas.QuiverSeries.RibbonSkein.PartialTrace
import Canon.Lemmas.QuiverSeries.RibbonSkein.Rotation

/-!
# Webs of two symmetric powers

For a symmetric power `V` of degree `j` the endomorphisms `posWeb V i` and `negWeb V i` of
`V ⊗ V` are the two cables in which the `i` strands that face each other cross. The file gives
their expansions in each other, their products with the crossing of the cables, their closure and
their quarter turn.
-/

open CategoryTheory MonoidalCategory BraidedCategory BraidRep Finset

namespace QuiverSeries.RibbonSkein

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inner action of a composite in four factors. -/
theorem innerPart_comp {A P R Q A' P' R' Q' : C} {a : A ⟶ A'} {a' : A' ⟶ A} {b : Q ⟶ Q'}
    {b' : Q' ⟶ Q} (ha : a ≫ a' = 𝟙 A) (hb : b ≫ b' = 𝟙 Q) (p : P ⟶ P') (r : R ⟶ R')
    (g : P' ⊗ R' ⟶ R' ⊗ P') (r' : R' ⟶ R) (p' : P' ⟶ P) :
    ((a ⊗ₘ p) ⊗ₘ (r ⊗ₘ b)) ≫ innerPart A' P' R' Q' g ≫ ((a' ⊗ₘ r') ⊗ₘ (p' ⊗ₘ b')) =
      innerPart A P R Q ((p ⊗ₘ r) ≫ g ≫ (r' ⊗ₘ p')) := by
  have e : ∀ (A P R Q : C) (f : P ⊗ R ⟶ R ⊗ P), innerPart A P R Q f =
      (α_ A P (R ⊗ Q)).hom ≫ (𝟙 A ⊗ₘ (α_ P R Q).inv) ≫ (𝟙 A ⊗ₘ (f ⊗ₘ 𝟙 Q)) ≫
        (𝟙 A ⊗ₘ (α_ R P Q).hom) ≫ (α_ A R (P ⊗ Q)).inv := by
    intros
    simp only [innerPart, id_tensorHom, tensorHom_id]
    monoidal
  rw [e, e]
  simp only [Category.assoc]
  rw [associator_naturality_assoc, ← associator_inv_naturality]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  rw [associator_inv_naturality_assoc, ← associator_naturality]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, ha, hb]

variable [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] {K : Type w} [Field K]
  [Linear K C] [MonoidalLinear K C] {X : C} {q : K} {j : ℕ}

/-- An endomorphism of two powers, seen on two symmetric powers. -/
def cableMor (V : SymPowerData X q j) :
    End (tensorPow X (j + j)) →ₗ[K] (V.obj ⊗ V.obj ⟶ V.obj ⊗ V.obj) where
  toFun x := (V.incl ⊗ₘ V.incl) ≫ (powSplit X (rfl : j + j = j + j)).hom ≫ End.asHom x ≫
    (powSplit X (rfl : j + j = j + j)).inv ≫ (V.proj ⊗ₘ V.proj)
  map_add' x y := by
    show _ ≫ _ ≫ (End.asHom x + End.asHom y) ≫ _ = _
    simp [End.asHom]
  map_smul' c x := by
    show _ ≫ _ ≫ (c • End.asHom x) ≫ _ = _
    simp [End.asHom]

/-- Two cables with the `i` facing strands crossed positively. -/
def posWeb (V : SymPowerData X q j) (i : ℕ) : V.obj ⊗ V.obj ⟶ V.obj ⊗ V.obj :=
  cableMor V (blockCross (strandUnit X (j + j)) (j - i) i i : End (tensorPow X (j + j)))

/-- Two cables with the `i` facing strands crossed negatively. -/
def negWeb (V : SymPowerData X q j) (i : ℕ) : V.obj ⊗ V.obj ⟶ V.obj ⊗ V.obj :=
  cableMor V
    (blockCross (fun l => (strandUnit X (j + j) l)⁻¹) (j - i) i i : End (tensorPow X (j + j)))

/-- Two split cables with a morphism of the facing parts. -/
def crossWeb {k i : ℕ} (h : k + i = j) (V : SymPowerData X q j) (A : SymPowerData X q k)
    (B : SymPowerData X q i) (f : B.obj ⊗ B.obj ⟶ B.obj ⊗ B.obj) :
    V.obj ⊗ V.obj ⟶ V.obj ⊗ V.obj :=
  (splitMap h V A B ⊗ₘ splitMap ((add_comm i k).trans h) V B A) ≫
    innerPart A.obj B.obj B.obj A.obj f ≫
      (mergeMap h V A B ⊗ₘ mergeMap ((add_comm i k).trans h) V B A)

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {a : K} (hX : IsHeckeObject θ X q a)
include hX

/-- The projection absorbs the symmetriser of a part of the strands. -/
@[reassoc]
theorem IsHeckeObject.sym_proj {n r m : ℕ} (V : SymPowerData X q n) (hm : r + m ≤ n) :
    symAt X q n r m ≫ V.proj = V.proj := by
  have h : symAt X q n r m ≫ symPow X q n = symPow X q n :=
    sym_mul_sym_right hX.sq_pow_ne_one hX.q_ne_zero (isBraidSeq_strandUnit X n)
      (hX.strandUnit_sub n) (s := 0) (n := n) (by omega) (Nat.zero_le r) (by omega)
  calc symAt X q n r m ≫ V.proj = (symAt X q n r m ≫ symPow X q n) ≫ V.proj := by
        rw [Category.assoc, V.symPow_proj]
    _ = V.proj := by rw [h, V.symPow_proj]

/-- A splitting, included in the tensor power. -/
theorem IsHeckeObject.splitMap_incl {k l n : ℕ} (h : k + l = n) (V : SymPowerData X q n)
    (A : SymPowerData X q k) (B : SymPowerData X q l) :
    splitMap h V A B ≫ (A.incl ⊗ₘ B.incl) = V.incl ≫ (powSplit X h).inv := by
  have hmid : (powSplit X h).inv ≫ ((A.proj ≫ A.incl) ⊗ₘ (B.proj ≫ B.incl)) ≫
      (powSplit X h).hom = symAt X q n 0 k ≫ symAt X q n k l := by
    rw [A.proj_incl, B.proj_incl, ← powSplit_inv_symPow_left X q h,
      ← powSplit_inv_symPow_right X q h, tensorHom_def]
    simp
  rw [← cancel_mono (powSplit X h).hom]
  simp only [splitMap, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [hmid, hX.incl_sym_assoc V (by omega), hX.incl_sym V (by omega)]

/-- A merging, projected from the tensor power. -/
theorem IsHeckeObject.proj_mergeMap {k l n : ℕ} (h : k + l = n) (V : SymPowerData X q n)
    (A : SymPowerData X q k) (B : SymPowerData X q l) :
    (A.proj ⊗ₘ B.proj) ≫ mergeMap h V A B = (powSplit X h).hom ≫ V.proj := by
  have hmid : (powSplit X h).inv ≫ ((A.proj ≫ A.incl) ⊗ₘ (B.proj ≫ B.incl)) ≫
      (powSplit X h).hom = symAt X q n 0 k ≫ symAt X q n k l := by
    rw [A.proj_incl, B.proj_incl, ← powSplit_inv_symPow_left X q h,
      ← powSplit_inv_symPow_right X q h, tensorHom_def]
    simp
  rw [← cancel_epi (powSplit X h).inv]
  simp only [mergeMap, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hmid, hX.sym_proj V (by omega), hX.sym_proj V (by omega)]

omit hX [Preadditive C] [MonoidalPreadditive C] [MonoidalLinear K C] [RightRigidCategory C]
  [Linear K C] in
/-- The powers of the facing parts, inside two split powers. -/
theorem innerPart_powSplit {k i : ℕ} (h : k + i = j) :
    innerPart (tensorPow X k) (tensorPow X i) (tensorPow X i) (tensorPow X k)
          (β_ (tensorPow X i) (tensorPow X i)).hom ≫
        ((powSplit X h).hom ⊗ₘ (powSplit X ((add_comm i k).trans h)).hom) ≫
          (powSplit X (rfl : j + j = j + j)).hom =
      ((powSplit X h).hom ⊗ₘ (powSplit X ((add_comm i k).trans h)).hom) ≫
          (powSplit X (rfl : j + j = j + j)).hom ≫
        (blockCross (strandUnit X (j + j)) k i i : End (tensorPow X (j + j))) := by
  have h' : i + k = j := (add_comm i k).trans h
  have e₁ := powSplit_assoc X h (rfl : j + j = j + j) (rfl : i + j = i + j)
    (show k + (i + j) = j + j by omega)
  have e₂ := powSplit_assoc X (rfl : i + i = i + i) (show i + i + k = i + j by omega) h'
    (rfl : i + j = i + j)
  set Q := ((powSplit X h).hom ⊗ₘ (powSplit X h').hom) ≫ (powSplit X (rfl : j + j = j + j)).hom
  have hQ : Q = (α_ _ _ _).hom ≫ tensorPow X k ◁ ((α_ _ _ _).inv ≫
      (powSplit X (rfl : i + i = i + i)).hom ▷ tensorPow X k ≫
        (powSplit X (show i + i + k = i + j by omega)).hom) ≫
          (powSplit X (show k + (i + j) = j + j by omega)).hom := by
    rw [e₂, Iso.inv_hom_id_assoc]
    simp only [Q, MonoidalCategory.tensorHom_def', Category.assoc]
    rw [e₁]
    monoidal
  have hb : tensorPow X k ◁ ((powSplit X (rfl : i + i = i + i)).hom ▷ tensorPow X k ≫
      (powSplit X (show i + i + k = i + j by omega)).hom) ≫
        (powSplit X (show k + (i + j) = j + j by omega)).hom ≫
          (blockCross (strandUnit X (j + j)) k i i : End (tensorPow X (j + j))) =
      tensorPow X k ◁ ((β_ (tensorPow X i) (tensorPow X i)).hom ▷ tensorPow X k ≫
        (powSplit X (rfl : i + i = i + i)).hom ▷ tensorPow X k ≫
          (powSplit X (show i + i + k = i + j by omega)).hom) ≫
            (powSplit X (show k + (i + j) = j + j by omega)).hom := by
    have hw := whiskerLeft_blockCross_powSplit X (show k + (i + j) = j + j by omega)
      (s := 0) (c := i) (d := i)
    rw [Nat.add_zero] at hw
    rw [← hw, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      ← whiskerRight_blockCross_powSplit X _ (show 0 + i + i ≤ i + i by omega),
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      isBlockBraiding X i i (i + i) rfl rfl]
  rw [← Category.assoc _ _ (End.asHom _)]
  show innerPart _ _ _ _ _ ≫ Q = Q ≫ _
  rw [hQ, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hb]
  dsimp only [innerPart]
  monoidal

omit hX [MonoidalPreadditive C] [MonoidalLinear K C] [RightRigidCategory C] [Linear K C]
  [Preadditive C] in
/-- The inverse crossing of the facing parts. -/
theorem innerPart_powSplit_inv {k i : ℕ} (h : k + i = j) :
    innerPart (tensorPow X k) (tensorPow X i) (tensorPow X i) (tensorPow X k)
          (β_ (tensorPow X i) (tensorPow X i)).inv ≫
        ((powSplit X h).hom ⊗ₘ (powSplit X ((add_comm i k).trans h)).hom) ≫
          (powSplit X (rfl : j + j = j + j)).hom =
      ((powSplit X h).hom ⊗ₘ (powSplit X ((add_comm i k).trans h)).hom) ≫
          (powSplit X (rfl : j + j = j + j)).hom ≫
        (blockCross (fun l => (strandUnit X (j + j) l)⁻¹) k i i : End (tensorPow X (j + j))) := by
  have hu := congrArg Units.val (mul_eq_one_comm.1 (blockCross_mul_blockCross_inv
    (isBraidSeq_strandUnit X (j + j)) k i i (by omega)))
  rw [Units.val_mul, Units.val_one, End.mul_def, End.one_def] at hu
  have hh := congrArg (fun f => innerPart (tensorPow X k) (tensorPow X i) (tensorPow X i)
    (tensorPow X k) (β_ (tensorPow X i) (tensorPow X i)).inv ≫ f ≫
      (blockCross (fun l => (strandUnit X (j + j) l)⁻¹) k i i : End (tensorPow X (j + j))))
    (innerPart_powSplit h)
  have hcancel : innerPart (tensorPow X k) (tensorPow X i) (tensorPow X i) (tensorPow X k)
      (β_ (tensorPow X i) (tensorPow X i)).inv ≫ innerPart (tensorPow X k) (tensorPow X i)
      (tensorPow X i) (tensorPow X k) (β_ (tensorPow X i) (tensorPow X i)).hom = 𝟙 _ := by
    dsimp only [innerPart]
    calc _ = 𝟙 _ ⊗≫ tensorPow X k ◁ ((β_ (tensorPow X i) (tensorPow X i)).inv ≫
          (β_ (tensorPow X i) (tensorPow X i)).hom) ▷ tensorPow X k ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  simp only [Category.assoc] at hh
  rw [reassoc_of% hcancel] at hh
  rw [hh, hu, Category.comp_id]

/-- Two cables with facing strands crossed, positively. -/
theorem IsHeckeObject.crossWeb_braiding {k i : ℕ} (h : k + i = j) (V : SymPowerData X q j)
    (A : SymPowerData X q k) (B : SymPowerData X q i) :
    crossWeb h V A B (β_ B.obj B.obj).hom = posWeb V i := by
  have h' : i + k = j := (add_comm i k).trans h
  have hf : (β_ B.obj B.obj).hom = (B.incl ⊗ₘ B.incl) ≫
      (β_ (tensorPow X i) (tensorPow X i)).hom ≫ (B.proj ⊗ₘ B.proj) := by
    rw [← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc, B.incl_proj,
      id_tensorHom_id, Category.id_comp]
  rw [crossWeb, hf, ← innerPart_comp A.incl_proj A.incl_proj, posWeb,
    show j - i = k by omega]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
    hX.splitMap_incl, hX.proj_mergeMap]
  show _ = (V.incl ⊗ₘ V.incl) ≫ _
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ← Category.comp_id
    ((powSplit X h).hom ⊗ₘ (powSplit X h').hom),
    ← Iso.hom_inv_id (powSplit X (rfl : j + j = j + j))]
  simp only [Category.assoc]
  rw [reassoc_of% (innerPart_powSplit h)]
  simp [tensorHom_comp_tensorHom_assoc, End.asHom]

/-- Two cables with facing strands crossed, negatively. -/
theorem IsHeckeObject.crossWeb_braiding_inv {k i : ℕ} (h : k + i = j) (V : SymPowerData X q j)
    (A : SymPowerData X q k) (B : SymPowerData X q i) :
    crossWeb h V A B (β_ B.obj B.obj).inv = negWeb V i := by
  have h' : i + k = j := (add_comm i k).trans h
  have hf : (β_ B.obj B.obj).inv = (B.incl ⊗ₘ B.incl) ≫
      (β_ (tensorPow X i) (tensorPow X i)).inv ≫ (B.proj ⊗ₘ B.proj) := by
    rw [← BraidedCategory.braiding_inv_naturality, tensorHom_comp_tensorHom_assoc, B.incl_proj,
      id_tensorHom_id, Category.id_comp]
  rw [crossWeb, hf, ← innerPart_comp A.incl_proj A.incl_proj, negWeb,
    show j - i = k by omega]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
    hX.splitMap_incl, hX.proj_mergeMap]
  show _ = (V.incl ⊗ₘ V.incl) ≫ _
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ← Category.comp_id
    ((powSplit X h).hom ⊗ₘ (powSplit X h').hom),
    ← Iso.hom_inv_id (powSplit X (rfl : j + j = j + j))]
  simp only [Category.assoc]
  rw [reassoc_of% (innerPart_powSplit_inv h)]
  simp [tensorHom_comp_tensorHom_assoc, End.asHom]

omit hX [RightRigidCategory C] in
/-- The symmetrisers of the two cables. -/
theorem cableMor_idem (V : SymPowerData X q j) (x : End (tensorPow X (j + j))) :
    cableMor V (symAt X q (j + j) 0 j * symAt X q (j + j) j j * x *
      (symAt X q (j + j) 0 j * symAt X q (j + j) j j)) = cableMor V x := by
  have h : ∀ {U : C} (f : U ⟶ tensorPow X j), f ≫ symPow X q j = f →
      ((f ⊗ₘ f) ≫ (powSplit X (rfl : j + j = j + j)).hom) ≫ symAt X q (j + j) j j ≫
        symAt X q (j + j) 0 j = (f ⊗ₘ f) ≫ (powSplit X (rfl : j + j = j + j)).hom := by
    intro U f hf
    rw [← powSplit_inv_symPow_left X q (rfl : j + j = j + j),
      ← powSplit_inv_symPow_right X q (rfl : j + j = j + j)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc, hf]
  have h' : ∀ {U : C} (f : tensorPow X j ⟶ U), symPow X q j ≫ f = f →
      symAt X q (j + j) j j ≫ symAt X q (j + j) 0 j ≫
        (powSplit X (rfl : j + j = j + j)).inv ≫ (f ⊗ₘ f) =
          (powSplit X (rfl : j + j = j + j)).inv ≫ (f ⊗ₘ f) := by
    intro U f hf
    rw [← powSplit_inv_symPow_left X q (rfl : j + j = j + j),
      ← powSplit_inv_symPow_right X q (rfl : j + j = j + j)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_def'_assoc, tensorHom_comp_tensorHom, hf]
  show (V.incl ⊗ₘ V.incl) ≫ _ = (V.incl ⊗ₘ V.incl) ≫ _
  simp only [End.mul_def, End.asHom, Category.assoc]
  rw [h' V.proj V.symPow_proj, reassoc_of% (h V.incl V.incl_symPow)]

omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] hX in
/-- The symmetrisers of the two cables commute with what they do not touch. -/
theorem commute_symAt {N r m i : ℕ} (hN : r + m ≤ N) (hi : i + 1 < N)
    (h : i + 2 ≤ r ∨ r + m ≤ i) :
    Commute (symAt X q N r m) (strandUnit X N i : End (tensorPow X N)) :=
  (commute_sym fun l hl hl' =>
    ((isBraidSeq_strandUnit X N).commute (by omega) hi (by omega)).units_val).symm

/-- The two symmetrisers absorb the generators inside either cable. -/
theorem IsHeckeObject.absorbsRight_cables {s t : ℕ} (h : t ≤ j ∨ j ≤ s ∧ t ≤ j + j) :
    AbsorbsRight (strandUnit X (j + j)) q (symAt X q (j + j) 0 j * symAt X q (j + j) j j) s t := by
  intro i hi hi'
  rcases h with h | h
  · rw [mul_assoc, (commute_symAt (q := q) (by omega) (by omega) (by omega)).eq, ← mul_assoc,
      symAt, absorbsRight_sym hX.sq_pow_ne_one hX.q_ne_zero (isBraidSeq_strandUnit X (j + j))
        (hX.strandUnit_sub (j + j)) (by omega) i (by omega) (by omega), smul_mul_assoc]
  · rw [mul_assoc, symAt, symAt, absorbsRight_sym hX.sq_pow_ne_one hX.q_ne_zero
      (isBraidSeq_strandUnit X (j + j)) (hX.strandUnit_sub (j + j)) (by omega) i (by omega)
      (by omega), mul_smul_comm]

/-- The two symmetrisers absorb the generators inside either cable. -/
theorem IsHeckeObject.absorbsLeft_cables {s t : ℕ} (h : t ≤ j ∨ j ≤ s ∧ t ≤ j + j) :
    AbsorbsLeft (strandUnit X (j + j)) q (symAt X q (j + j) 0 j * symAt X q (j + j) j j) s t := by
  intro i hi hi'
  rcases h with h | h
  · rw [← mul_assoc, symAt, absorbsLeft_sym hX.q_ne_zero (isBraidSeq_strandUnit X (j + j))
      (hX.strandUnit_sub (j + j)) (s := 0) (by omega) i (by omega) (by omega), smul_mul_assoc]
  · rw [← mul_assoc, ← (commute_symAt (q := q) (by omega) (by omega) (by omega)).eq, mul_assoc,
      symAt, symAt, absorbsLeft_sym hX.q_ne_zero (isBraidSeq_strandUnit X (j + j))
        (hX.strandUnit_sub (j + j)) (s := j) (by omega) i (by omega) (by omega), mul_smul_comm]

/-- **The positive web in negative webs.** -/
theorem IsHeckeObject.posWeb_eq_sum (V : SymPowerData X q j) {i : ℕ} (hi : i ≤ j) :
    posWeb V i = ∑ u ∈ range (i + 1), crossCoeff q i i u • negWeb V (i - u) := by
  rw [posWeb, ← cableMor_idem V, mul_blockCross_mul_eq_sum hX.sq_pow_ne_one hX.q_ne_zero
    (isBraidSeq_strandUnit X (j + j)) (hX.strandUnit_sub (j + j)) (j - i) i i (by omega) _
    (hX.absorbsRight_cables (by omega)) (hX.absorbsRight_cables (by omega))
    (hX.absorbsLeft_cables (by omega)) (hX.absorbsLeft_cables (by omega)), map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Finset.mem_range.1 hu
  rw [map_smul, cableMor_idem, negWeb, show j - i + u = j - (i - u) by omega]

/-- **The negative web in positive webs.** -/
theorem IsHeckeObject.negWeb_eq_sum (V : SymPowerData X q j) {i : ℕ} (hi : i ≤ j) :
    negWeb V i = ∑ u ∈ range (i + 1), crossCoeff q⁻¹ i i u • posWeb V (i - u) := by
  have hp : ∀ n, 0 < n → (q⁻¹ ^ 2) ^ n ≠ 1 := fun n hn h => hX.sq_pow_ne_one n hn (by
    rw [inv_pow, inv_pow] at h
    exact inv_eq_one.1 h)
  have hz : ∀ l, l + 1 < j + j → (((strandUnit X (j + j) l)⁻¹ : (End (tensorPow X (j + j)))ˣ) :
      End (tensorPow X (j + j))) - (((strandUnit X (j + j) l)⁻¹)⁻¹ :
        (End (tensorPow X (j + j)))ˣ) = (q⁻¹ - q⁻¹⁻¹) • (1 : End (tensorPow X (j + j))) :=
    fun l hl => by
      rw [inv_inv, inv_inv, ← neg_sub, hX.strandUnit_sub _ _ hl, ← neg_smul, neg_sub]
  rw [negWeb, ← cableMor_idem V, mul_blockCross_mul_eq_sum hp (inv_ne_zero hX.q_ne_zero)
    (isBraidSeq_strandUnit X (j + j)).inv hz (j - i) i i (by omega) _
    ((hX.absorbsRight_cables (by omega)).inv hX.q_ne_zero)
    ((hX.absorbsRight_cables (by omega)).inv hX.q_ne_zero)
    ((hX.absorbsLeft_cables (by omega)).inv hX.q_ne_zero)
    ((hX.absorbsLeft_cables (by omega)).inv hX.q_ne_zero), map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Finset.mem_range.1 hu
  rw [map_smul, cableMor_idem, posWeb, show j - i + u = j - (i - u) by omega]
  simp only [inv_inv]

/-- The crossing of the cables after a negative web. -/
theorem IsHeckeObject.negWeb_comp_braiding (V : SymPowerData X q j) {i : ℕ} (hi : i ≤ j) :
    negWeb V i ≫ (β_ V.obj V.obj).hom = q ^ (2 * ((j - i) * i)) • posWeb V (j - i) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  have hb : (β_ (tensorPow X (i + k)) (tensorPow X (i + k))).hom ≫
      (powSplit X (rfl : i + k + (i + k) = i + k + (i + k))).hom = _ :=
    isBlockBraiding X (i + k) (i + k) (i + k + (i + k)) rfl rfl
  have hnat : ∀ x : End (tensorPow X (i + k + (i + k))), cableMor V x ≫ (β_ V.obj V.obj).hom =
      cableMor V ((blockCross (strandUnit X (i + k + (i + k))) 0 (i + k) (i + k) :
        End (tensorPow X (i + k + (i + k)))) * x) := by
    intro x
    show ((V.incl ⊗ₘ V.incl) ≫ _) ≫ _ = (V.incl ⊗ₘ V.incl) ≫ _
    simp only [End.mul_def, End.asHom, Category.assoc]
    rw [BraidedCategory.braiding_naturality]
    congr 3
    rw [← cancel_epi (powSplit X (rfl : i + k + (i + k) = i + k + (i + k))).hom]
    erw [Iso.hom_inv_id_assoc]
    rw [← reassoc_of% hb, Iso.hom_inv_id_assoc]
  have hm : blockCross (strandUnit X (i + k + (i + k))) 0 (i + k) (i + k) *
      blockCross (fun l => (strandUnit X (i + k + (i + k)) l)⁻¹) k i i =
      blockCross (strandUnit X (i + k + (i + k))) i k k *
        blockCross (strandUnit X (i + k + (i + k))) (i + k) i k *
          blockCross (strandUnit X (i + k + (i + k))) 0 k i := by
    have h := blockCross_middle (isBraidSeq_strandUnit X (i + k + (i + k))) 0 i k (by omega)
    rw [show k + i = i + k by omega, Nat.zero_add, Nat.zero_add] at h
    rw [h, mul_assoc, blockCross_mul_blockCross_inv (isBraidSeq_strandUnit X _) k i i (by omega),
      mul_one]
  rw [negWeb, hnat, show i + k - i = k by omega, ← Units.val_mul, hm, ← cableMor_idem V,
    posWeb, show i + k - k = i by omega, Units.val_mul, Units.val_mul]
  set E := symAt X q (i + k + (i + k)) 0 (i + k) * symAt X q (i + k + (i + k)) (i + k) (i + k)
  set T := strandUnit X (i + k + (i + k))
  have hE : ∀ s t, (t ≤ i + k ∨ i + k ≤ s ∧ t ≤ i + k + (i + k)) → AbsorbsLeft T q E s t :=
    fun s t h => hX.absorbsLeft_cables h
  set A₁ : End (tensorPow X (i + k + (i + k))) := ↑(blockCross T i k k)
  set A₂ : End (tensorPow X (i + k + (i + k))) := ↑(blockCross T (i + k) i k) with hA₂
  set A₃ : End (tensorPow X (i + k + (i + k))) := ↑(blockCross T 0 k i) with hA₃
  calc cableMor V (E * (A₁ * A₂ * A₃) * E)
      = cableMor V (E * A₁ * (A₂ * (A₃ * E))) := by simp only [mul_assoc]
    _ = q ^ (2 * (k * i)) • cableMor V (E * A₁ * E) := by
        rw [hA₂, hA₃, (hE 0 (i + k) (by omega)).blockCross_mul le_rfl (by omega), mul_smul_comm,
          (hE (i + k) (i + k + (i + k)) (by omega)).blockCross_mul le_rfl (by omega), smul_smul,
          mul_smul_comm, map_smul, ← pow_add, mul_comm i k, two_mul]
    _ = _ := by rw [cableMor_idem]

/-- The inverse crossing of the cables after a positive web. -/
theorem IsHeckeObject.posWeb_comp_braiding_inv (V : SymPowerData X q j) {i : ℕ} (hi : i ≤ j) :
    posWeb V i ≫ (β_ V.obj V.obj).inv = (q ^ (2 * ((j - i) * i)))⁻¹ • negWeb V (j - i) := by
  have h := hX.negWeb_comp_braiding V (show j - i ≤ j by omega)
  rw [show j - (j - i) = i by omega, mul_comm i (j - i)] at h
  rw [← cancel_mono (β_ V.obj V.obj).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Linear.smul_comp, h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hX.q_ne_zero), one_smul]

end QuiverSeries.RibbonSkein
