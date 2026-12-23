import Canon.Other.Proofs.Lemmas.Category.FusionBases.Basic

/-!
# The 6j-symbols of a choice of bases of the fusion spaces

The associator in bases of the fusion spaces gives invertible matrices satisfying the unit and
pentagon equations, so it gives a term of `FusionSymbols`.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.FusionBases

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {L : Type w} {fusion : L → L → Finset L} {unit : L} (B : FusionBases k C fusion unit)

omit [MonoidalPreadditive C] in
theorem proj_unit_left (hl : ∀ x, fusion unit x = {x}) (z : L) :
    B.proj unit z z = B.unitIso.hom ▷ B.obj z ≫ (λ_ (B.obj z)).hom := by
  have h := B.total unit z
  rw [hl, Finset.sum_singleton] at h
  rw [← Category.comp_id (B.proj unit z z), ← B.incl_unit_left z, ← Category.assoc, h,
    Category.id_comp]

omit [MonoidalPreadditive C] in
theorem proj_unit_right (hr : ∀ x, fusion x unit = {x}) (x : L) :
    B.proj x unit x = B.obj x ◁ B.unitIso.hom ≫ (ρ_ (B.obj x)).hom := by
  have h := B.total x unit
  rw [hr, Finset.sum_singleton] at h
  rw [← Category.comp_id (B.proj x unit x), ← B.incl_unit_right x, ← Category.assoc, h,
    Category.id_comp]

omit [MonoidalPreadditive C] in
theorem symbol_unit (hl : ∀ x, fusion unit x = {x}) (x z w : L) (hw : w ∈ fusion x z) :
    B.symbol x unit z w x z = 1 := by
  refine B.isSplittingFamily.eq_of_smul_id_eq (i := w) ?_
  rw [← B.inclLeft_projRight (by simp [hl]) hw, one_smul, inclLeft, projRight,
    B.proj_unit_left hl z, whiskerLeft_comp, Category.assoc, Category.assoc,
    ← associator_naturality_middle_assoc, MonoidalCategory.triangle_assoc]
  simp only [← comp_whiskerRight_assoc, B.incl_unit_right, id_whiskerRight, Category.id_comp,
    B.incl_proj x z w hw]

/-- The projection of `(x ⊗ y) ⊗ z` to `w` through the summand `p` of `x ⊗ y`. -/
def projLeft (x y z w p : L) : (B.obj x ⊗ B.obj y) ⊗ B.obj z ⟶ B.obj w :=
  B.proj x y p ▷ B.obj z ≫ B.proj p z w

theorem total_left (x y z : L) :
    ∑ p ∈ fusion x y, ∑ w ∈ fusion p z, B.projLeft x y z w p ≫ B.inclLeft x y z w p = 𝟙 _ := by
  calc _ = ∑ p ∈ fusion x y, B.proj x y p ▷ B.obj z ≫
        (∑ w ∈ fusion p z, B.proj p z w ≫ B.incl p z w) ≫ B.incl x y p ▷ B.obj z := by
        simp [projLeft, inclLeft, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 _ := by
        simp [B.total, ← comp_whiskerRight, ← sum_whiskerRight]

open scoped Classical in
theorem inclLeft_projLeft {x y z w p p' : L} (hp : p ∈ fusion x y) (hw : w ∈ fusion p z) :
    B.inclLeft x y z w p ≫ B.projLeft x y z w p' = (if p = p' then (1 : k) else 0) • 𝟙 _ := by
  rw [inclLeft, projLeft, Category.assoc, ← comp_whiskerRight_assoc]
  split_ifs with h
  · subst h
    simp [B.incl_proj x y p hp, B.incl_proj p z w hw]
  · simp [B.incl_proj_of_ne x y h]

open scoped Classical in
theorem inclRight_projRight_ite {x y z w q q' : L} (hq : q ∈ fusion y z) (hw : w ∈ fusion x q) :
    B.inclRight x y z w q ≫ B.projRight x y z w q' = (if q = q' then (1 : k) else 0) • 𝟙 _ := by
  split_ifs with h
  · subst h
    simp [B.inclRight_projRight hq hw]
  · simp [B.inclRight_projRight_of_ne x y z w h]

/-- The entries of the inverse associator. -/
noncomputable def symbolInv (x y z w q p : L) : k :=
  B.isSplittingFamily.coeff (B.inclRight x y z w q ≫ (α_ _ _ _).inv ≫ B.projLeft x y z w p)

theorem inclRight_associator_inv (x y z w q : L) :
    B.inclRight x y z w q ≫ (α_ _ _ _).inv =
      ∑ p ∈ fusion x y, B.symbolInv x y z w q p • B.inclLeft x y z w p := by
  classical
  conv_lhs => rw [← Category.comp_id (B.inclRight x y z w q ≫ _), ← B.total_left x y z]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Preadditive.comp_sum]
  by_cases hw : w ∈ fusion p z
  · rw [Finset.sum_eq_single w]
    · rw [symbolInv, ← Category.assoc, Category.assoc (B.inclRight x y z w q)]
      conv_lhs =>
        rw [← B.isSplittingFamily.coeff_smul_id
          (B.inclRight x y z w q ≫ (α_ _ _ _).inv ≫ B.projLeft x y z w p)]
      rw [Linear.smul_comp, Category.id_comp]
    · intro w' _ hne
      rw [← Category.assoc, B.isSplittingFamily.eq_zero w w' hne.symm
        ((B.inclRight x y z w q ≫ (α_ _ _ _).inv) ≫ B.projLeft x y z w' p), zero_comp]
    · exact fun h => absurd hw h
  · rw [B.inclLeft_eq_zero fun h => hw h.2, smul_zero]
    refine Finset.sum_eq_zero fun w' hw' => ?_
    rw [← Category.assoc, B.isSplittingFamily.eq_zero w w' (fun e => hw (by rwa [e]))
      ((B.inclRight x y z w q ≫ (α_ _ _ _).inv) ≫ B.projLeft x y z w' p), zero_comp]

open scoped Classical in
theorem sum_symbol_mul_symbolInv {x y z w p p' : L} (hp : p ∈ fusion x y) (hw : w ∈ fusion p z) :
    ∑ q ∈ fusion y z, B.symbol x y z w p q * B.symbolInv x y z w q p' =
      if p = p' then 1 else 0 := by
  refine B.isSplittingFamily.eq_of_smul_id_eq (i := w) ?_
  rw [← B.inclLeft_projLeft hp hw, Finset.sum_smul]
  calc _ = (∑ q ∈ fusion y z, B.symbol x y z w p q • B.inclRight x y z w q) ≫
        (α_ _ _ _).inv ≫ B.projLeft x y z w p' := by
        simp [Preadditive.sum_comp, mul_smul, symbolInv, IsSplittingFamily.coeff_smul_id]
    _ = _ := by rw [← B.inclLeft_associator, Category.assoc, Iso.hom_inv_id_assoc]

open scoped Classical in
theorem sum_symbolInv_mul_symbol {x y z w q q' : L} (hq : q ∈ fusion y z) (hw : w ∈ fusion x q)
    (hq' : q' ∈ fusion y z) (hw' : w ∈ fusion x q') :
    ∑ p ∈ fusion x y, B.symbolInv x y z w q p * B.symbol x y z w p q' =
      if q = q' then 1 else 0 := by
  refine B.isSplittingFamily.eq_of_smul_id_eq (i := w) ?_
  rw [← B.inclRight_projRight_ite hq hw, Finset.sum_smul]
  calc _ = (∑ p ∈ fusion x y, B.symbolInv x y z w q p • B.inclLeft x y z w p) ≫
        (α_ _ _ _).hom ≫ B.projRight x y z w q' := by
        simp [Preadditive.sum_comp, mul_smul, B.inclLeft_projRight hq' hw']
    _ = _ := by rw [← B.inclRight_associator_inv, Category.assoc, Iso.inv_hom_id_assoc]

theorem inclLeft_associator_assoc (x y z w p : L) {W : C}
    (g : B.obj x ⊗ B.obj y ⊗ B.obj z ⟶ W) :
    B.inclLeft x y z w p ≫ (α_ _ _ _).hom ≫ g =
      ∑ q ∈ fusion y z, B.symbol x y z w p q • (B.inclRight x y z w q ≫ g) := by
  rw [← Category.assoc, B.inclLeft_associator, Preadditive.sum_comp]
  simp only [Linear.smul_comp]

/-- The inclusion of `w` into `x ⊗ (y ⊗ (z ⊗ u))` through `t` in `z ⊗ u` and `s` in `y ⊗ t`. -/
def inclFour (x y z u w t s : L) : B.obj w ⟶ B.obj x ⊗ B.obj y ⊗ B.obj z ⊗ B.obj u :=
  B.incl x s w ≫ B.obj x ◁ (B.incl y t s ≫ B.obj y ◁ B.incl z u t)

theorem inclLeft_associator_four (x y z u w p r : L) :
    B.incl r u w ≫ (B.inclLeft x y z r p) ▷ B.obj u ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom =
      ∑ t ∈ fusion z u, ∑ s ∈ fusion y t,
        (B.symbol p z u w r t * B.symbol x y t w p s) • B.inclFour x y z u w t s := by
  have h : B.incl r u w ≫ (B.inclLeft x y z r p) ▷ B.obj u ≫ (α_ _ _ _).hom =
      B.inclLeft p z u w r ≫ (α_ _ _ _).hom ≫ B.incl x y p ▷ (B.obj z ⊗ B.obj u) := by
    rw [inclLeft, inclLeft, comp_whiskerRight, Category.assoc, Category.assoc,
      associator_naturality_left]
  rw [reassoc_of% h, B.inclLeft_associator_assoc]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h' : B.inclRight p z u w t ≫ B.incl x y p ▷ (B.obj z ⊗ B.obj u) ≫ (α_ _ _ _).hom =
      B.inclLeft x y t w p ≫ (α_ _ _ _).hom ≫ B.obj x ◁ B.obj y ◁ B.incl z u t := by
    rw [inclRight, inclLeft, Category.assoc, Category.assoc, whisker_exchange_assoc,
      associator_naturality_right]
  rw [h', B.inclLeft_associator_assoc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [smul_smul, inclRight, inclFour]

variable [MonoidalLinear k C]

theorem inclLeft_associator_four' (x y z u w p r : L) :
    B.incl r u w ≫ (B.inclLeft x y z r p) ▷ B.obj u ≫ (α_ _ _ _).hom ▷ B.obj u ≫
        (α_ _ _ _).hom ≫ B.obj x ◁ (α_ _ _ _).hom =
      ∑ q ∈ fusion y z, ∑ s ∈ fusion q u, ∑ t ∈ fusion z u,
        (B.symbol x y z r p q * B.symbol x q u w r s * B.symbol y z u s q t) •
          B.inclFour x y z u w t s := by
  rw [← comp_whiskerRight_assoc, B.inclLeft_associator, sum_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : B.incl r u w ≫ B.inclRight x y z r q ▷ B.obj u ≫ (α_ _ _ _).hom =
      B.inclLeft x q u w r ≫ (α_ _ _ _).hom ≫ B.obj x ◁ B.incl y z q ▷ B.obj u := by
    simp [inclRight, inclLeft]
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, reassoc_of% h,
    B.inclLeft_associator_assoc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h' : B.inclRight x q u w s ≫ B.obj x ◁ B.incl y z q ▷ B.obj u ≫
      B.obj x ◁ (α_ _ _ _).hom =
      B.incl x s w ≫ B.obj x ◁ (B.inclLeft y z u s q ≫ (α_ _ _ _).hom) := by
    simp [inclRight, inclLeft]
  rw [h', B.inclLeft_associator, whiskerLeft_sum, Preadditive.comp_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [smul_smul, inclRight, inclFour, mul_assoc]

theorem pentagon (x y z u w p r t s : L) :
    B.symbol p z u w r t * B.symbol x y t w p s =
      ∑ q ∈ fusion y z,
        B.symbol x y z r p q * B.symbol x q u w r s * B.symbol y z u s q t := by
  classical
  by_cases hts : t ∈ fusion z u ∧ s ∈ fusion y t ∧ w ∈ fusion x s
  swap
  · rw [Finset.sum_eq_zero]
    · by_cases ht : t ∈ fusion z u
      · rw [B.symbol_eq_zero x y t w p s (fun h => hts ⟨ht, h.2.2.1, h.2.2.2⟩), mul_zero]
      · rw [B.symbol_eq_zero p z u w r t (fun h => ht h.2.2.1), zero_mul]
    · intro q _
      by_cases hs : w ∈ fusion x s
      · rw [B.symbol_eq_zero y z u s q t (fun h => hts ⟨h.2.2.1, h.2.2.2, hs⟩), mul_zero]
      · rw [B.symbol_eq_zero x q u w r s (fun h => hs h.2.2.2), mul_zero, zero_mul]
  obtain ⟨ht, hs, hw⟩ := hts
  let P : B.obj x ⊗ B.obj y ⊗ B.obj z ⊗ B.obj u ⟶ B.obj w :=
    B.obj x ◁ (B.obj y ◁ B.proj z u t ≫ B.proj y t s) ≫ B.proj x s w
  have key : ∀ t' s', B.inclFour x y z u w t' s' ≫ P =
      (if t' = t ∧ s' = s then (1 : k) else 0) • 𝟙 _ := fun t' s' => by
    simp only [inclFour, P, Category.assoc, ← whiskerLeft_comp_assoc]
    by_cases h₁ : t' = t
    · subst h₁
      simp only [true_and, B.incl_proj z u t' ht, whiskerLeft_id,
        Category.id_comp]
      split_ifs with h₂
      · subst h₂
        simp [B.incl_proj y t' s' hs, B.incl_proj x s' w hw]
      · simp [B.incl_proj_of_ne y t' h₂]
    · simp [B.incl_proj_of_ne z u h₁, h₁]
  have h := congrArg (· ≫ P)
    ((B.inclLeft_associator_four x y z u w p r).symm.trans
      ((congrArg (fun g => B.incl r u w ≫ B.inclLeft x y z r p ▷ B.obj u ≫ g)
        (MonoidalCategory.pentagon (B.obj x) (B.obj y) (B.obj z) (B.obj u)).symm).trans
        (B.inclLeft_associator_four' x y z u w p r)))
  simp only [Preadditive.sum_comp, Linear.smul_comp, key, smul_smul, ← Finset.sum_smul] at h
  have h := B.isSplittingFamily.eq_of_smul_id_eq h
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq', if_true, ht] at h
  rw [Finset.sum_eq_single_of_mem t ht (fun t' _ hne => by simp [hne]), Finset.sum_eq_single_of_mem
    s hs (fun s' _ hne => by simp [hne]), if_pos rfl, if_pos rfl] at h
  rw [h]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hsq
  · rfl
  · rw [B.symbol_eq_zero y z u s q t (fun e => hsq e.2.1), mul_zero]

/-- The 6j-symbols of the bases. -/
@[simps]
noncomputable def fusionSymbols (hl : ∀ x, fusion unit x = {x}) (hr : ∀ x, fusion x unit = {x}) :
    FusionSymbols k L where
  unit := unit
  fusion := fusion
  unit_fusion := hl
  fusion_unit := hr
  F := B.symbol
  F_eq_zero := B.symbol_eq_zero
  F_unit := B.symbol_unit hl
  exists_inverse x y z w :=
    ⟨B.symbolInv x y z w,
      fun p p' hp hw _ _ => by convert B.sum_symbol_mul_symbolInv (p' := p') hp hw,
      fun q q' hq hw hq' hw' => by convert B.sum_symbolInv_mul_symbol hq hw hq' hw'⟩
  pentagon := B.pentagon

end Canon.FusionBases
