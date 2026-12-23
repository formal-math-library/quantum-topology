/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.RowCoordinates
import Canon.Lemmas.OblomkovRozansky.WeightedCechClassMap

/-!
# The columns of the two covers of the row space in chart coordinates

In the coordinates of a chart of rank `n + 1` a column is a family of Čech cochains of the members
of the row space with values in the complex of the partial derivatives, the weight at the first
entry of the torus gives the sum of the exponents in the homogeneous coordinates, and the map of a
class multiplies its numerators with the coordinates of rank `n + 1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.IsRowModel.sections`: the cochains of a column.

## Main results

* `OblomkovRozansky.Markov.IsRowModel.differential_sections`: the leading differential.
* `OblomkovRozansky.Markov.IsRowModel.sum_eq_of_weight`: the degree.
* `OblomkovRozansky.Markov.IsRowClass.smul_sections_classMap`: the map of a class.
-/

noncomputable section

open Finset MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial
open LocalizedCech LocalizedCech.WeightedModule

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- At no member a cochain that vanishes there has no coefficient. -/
theorem fibreCoefficient_empty {A : Type*} [CommRing A] {σ : Type*} [LinearOrder σ]
    {τ : Type*} [LinearOrder τ] {β : Type*} [LinearOrder β] (g : β → MvPolynomial σ A)
    {N : Finset β → Type*} [∀ J, AddCommGroup (N J)] [∀ J, Module (MvPolynomial σ A) (N J)]
    (φ : ∀ J, (Finset τ → MvPolynomial τ (MvPolynomial σ A)) →ₗ[MvPolynomial σ A] N J)
    [∀ J, IsLocalizedModule (Submonoid.powers (∏ b ∈ J, g b)) (φ J)] (e : σ ↪o β)
    (hge : ∀ i, ∃ u : A, IsUnit u ∧ g (e i) = C u * X i) {x : ∀ J, N J} (hx : x ∅ = 0) :
    fibreCoefficient g φ e hge x ∅ = 0 := by
  have hx' : ∀ J, J = ∅ → x J = 0 := fun J h => h ▸ hx
  have h := smul_pow_fibreEvaluation g φ e hge (x := x) (J := ∅) (k := 0) (p := 0)
    (by rw [pow_zero, one_smul, map_zero, hx' _ (Finset.map_empty _)])
  rw [pow_zero, one_smul, Pi.zero_apply, coeff_zero, map_zero] at h
  rw [fibreCoefficient, h, map_zero]

/-- The members of the row space come after those of rank `n + 1`. -/
theorem lt_fibreEmbedding (A₁ : Finset (ChartIndex (n + 1))) :
    ∀ i ∈ A₁.map (baseEmbedding n).toEmbedding, ∀ W, i < fibreEmbedding n W := by
  intro i hi W
  obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hi
  exact Sum.Lex.inl_lt_inr _ _

theorem fibreEmbedding_notMem_base (A₁ : Finset (ChartIndex (n + 1))) (W : ChartIndex (n + 2)) :
    fibreEmbedding n W ∉ A₁.map (baseEmbedding n).toEmbedding := fun h =>
  (lt_fibreEmbedding A₁ _ h W).ne rfl

/-- The column of a set of charts of rank `n + 1`. -/
abbrev rowColumn (A₁ : Finset (ChartIndex (n + 1))) : Set (Finset (JointIndex n)) :=
  column (baseEmbedding n) (fibreSet n) A₁

variable {A₁ : Finset (ChartIndex (n + 1))} {A : Type} [CommRing A]
  [Algebra (restrictedRing (n + 1)) A] [IsLocalization.Away (baseProduct A₁) A]
  {w₀ : ChartIndex (n + 1)} (hw₀ : w₀ ∈ A₁)

variable (A) in
/-- The members over the chart. -/
abbrev columnFn (b : ChartIndex (n + 2)) : ColumnRing A w₀ :=
  columnScalar A hw₀ (X (fibreEmbedding n b))

variable {N : Finset (ChartIndex (n + 2)) → Type} [∀ K, AddCommGroup (N K)]
  [∀ K, Module (ColumnRing A w₀) (N K)]
  (φ : ∀ K, ColumnSpace A w₀ →ₗ[ColumnRing A w₀] N K)
  [∀ K, IsLocalizedModule (Submonoid.powers (∏ b ∈ K, columnFn A hw₀ b)) (φ K)]

variable {χ : JointIndex n → ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ}
  {δ : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ} {M : WeightedModule χ δ} {κ : Type}
  {split : M.carrier ≃+
    (κ →₀ (Finset (Fin (n + 1)) → MvPolynomial (RowIndex n) (restrictedRing (n + 1))))}
  {L : M.LevelSplit} (hM : IsRowModel L split)

/-- The cochains of a column in coordinates. -/
def IsRowModel.sections (z : M.Cochain) (c : κ) : ∀ K, N K :=
  (hM.isCoordinates (A := A) hw₀).columnCoord (fibreEmbedding n) φ
    (fibreEmbedding_notMem_base A₁) z c

/-- The leading differential in coordinates. -/
abbrev chartDifferential :=
  LocalizedCech.differential (columnFn A hw₀) φ
    (FibreKoszul.translationDifferential (ColumnRing A w₀) (Fin (n + 1)))

theorem IsRowModel.sections_sub (z z' : M.Cochain) (c : κ) :
    hM.sections hw₀ φ (z - z') c = hM.sections hw₀ φ z c - hM.sections hw₀ φ z' c := by
  funext K
  simp [sections, IsCoordinates.columnCoord_apply, map_sub]

include hw₀ in
omit [IsLocalization.Away (baseProduct A₁) A] in
theorem map_nonempty : (A₁.map (baseEmbedding n).toEmbedding).Nonempty :=
  Finset.Nonempty.map ⟨w₀, hw₀⟩

/-- At no member of the row space there is nothing. -/
theorem IsRowModel.sections_empty {z : M.Cochain} (hz : ∀ J ∉ rowColumn A₁, z J = 0) (c : κ) :
    hM.sections hw₀ φ z c ∅ = 0 := by
  rw [sections, IsCoordinates.columnCoord_apply, hz _ fun h => h.1.2.1 ?_, map_zero, Pi.zero_apply]
  rw [columnSet, Finset.map_empty, Finset.union_empty]
  exact Finset.map_subset_map.2 (Finset.subset_univ _)

/-- **The leading differential of a column.** -/
theorem IsRowModel.differential_sections (z : M.Cochain) (c : κ) {K : Finset (ChartIndex (n + 2))}
    (hK : K.Nonempty) :
    hM.sections hw₀ φ (L.leadingOn (fibreSet n) (rowColumn A₁) z) c K =
      (-1 : ColumnRing A w₀) ^ (A₁.map (baseEmbedding n).toEmbedding).card •
        chartDifferential hw₀ φ (hM.sections hw₀ φ z c) K :=
  (hM.isCoordinates (A := A) hw₀).columnCoord_leadingOn (fibreEmbedding n) φ
    (fibreEmbedding_notMem_base A₁) (Finset.map_subset_map.2 (Finset.subset_univ _))
    (map_nonempty hw₀) (lt_fibreEmbedding univ) L (hM.columnPoint_d₀ hw₀) z c hK

/-- The leading cycles are cycles. -/
theorem IsRowModel.sections_cycle {z : M.Cochain}
    (h0 : L.leadingOn (fibreSet n) (rowColumn A₁) z = 0) (c : κ) :
    ∀ K ∈ cover (univ : Finset (ChartIndex (n + 2))),
      chartDifferential hw₀ φ (hM.sections hw₀ φ z c) K = 0 := fun K hK => by
  have h := hM.differential_sections hw₀ φ z c hK.1
  rw [h0, show hM.sections hw₀ φ (0 : M.Cochain) c K = 0 by
    simp [sections, IsCoordinates.columnCoord_apply]] at h
  exact (isUnit_one.neg.pow _).smul_eq_zero.1 h.symm

/-- A cochain with boundaries as coordinates is a leading boundary. -/
theorem IsRowModel.exists_eq_leadingOn {z : M.Cochain} (hz : ∀ J ∉ rowColumn A₁, z J = 0)
    (hy : ∀ c, ∃ y : ∀ K, N K, (∀ K ∉ cover (univ : Finset (ChartIndex (n + 2))), y K = 0) ∧
      ∀ K ∈ cover (univ : Finset (ChartIndex (n + 2))),
        chartDifferential hw₀ φ y K = hM.sections hw₀ φ z c K) :
    ∃ y' : M.Cochain, (∀ J ∉ rowColumn A₁, y' J = 0) ∧
      z = L.leadingOn (fibreSet n) (rowColumn A₁) y' := by
  classical
  choose y hy₀ hy using hy
  obtain ⟨S, hS⟩ := (hM.isCoordinates (A := A) hw₀).exists_columnCoord_eq_zero (fibreEmbedding n) φ
    (fibreEmbedding_notMem_base A₁) z
  set s := (A₁.map (baseEmbedding n).toEmbedding).card
  obtain ⟨x, hx, hxy⟩ := (hM.isCoordinates (A := A) hw₀).exists_columnCoord_eq (fibreEmbedding n)
    φ (fibreEmbedding_notMem_base A₁)
    (Finset.map_subset_map.2 (Finset.subset_univ _)) (map_nonempty hw₀) (lt_fibreEmbedding univ)
    S (fun c => if c ∈ S then (-1 : ColumnRing A w₀) ^ s • y c else 0) fun c hc => if_neg hc
  refine ⟨x, hx, sub_eq_zero.1 ((hM.isCoordinates (A := A) hw₀).eq_zero_of_columnCoord
    (fibreEmbedding n) φ (fibreEmbedding_notMem_base A₁)
    (Finset.map_subset_map.2 (Finset.subset_univ _)) (map_nonempty hw₀) (lt_fibreEmbedding univ)
    (fun J hJ => ?_) fun c K hK => ?_)⟩
  · rw [Pi.sub_apply, hz J hJ, L.leadingOn_apply_of_notMem _ _ hJ, sub_zero]
  · show hM.sections hw₀ φ (z - _) c K = 0
    have e : hM.sections hw₀ φ x c =
        if c ∈ S then (-1 : ColumnRing A w₀) ^ s • y c else 0 := funext fun K => by
      rcases K.eq_empty_or_nonempty with rfl | hK
      · rw [hM.sections_empty hw₀ φ hx]
        split_ifs
        · rw [Pi.smul_apply, hy₀ c ∅ fun h => not_nonempty_empty h.1, smul_zero]
        · rfl
      · exact hxy c K hK
    rw [hM.sections_sub hw₀ φ, Pi.sub_apply, hM.differential_sections hw₀ φ x c hK, e]
    by_cases hc : c ∈ S
    · rw [if_pos hc, map_smul, Pi.smul_apply, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
        one_smul, hy c K ⟨hK, subset_univ _⟩, sub_self]
    · rw [if_neg hc, map_zero, show hM.sections hw₀ φ z c = 0 from hS c hc, Pi.zero_apply,
        smul_zero, sub_zero]

/-! ### The degree -/

theorem weight_fibre (hM : IsRowModel L split) (A₁ : Finset (ChartIndex (n + 1)))
    (K : Finset (ChartIndex (n + 2))) (t : ℂˣ) :
    weightProd χ (columnSet (A₁.map (baseEmbedding n).toEmbedding) (fibreEmbedding n) K)
      (entryTorus n t, 1) = t⁻¹ ^ K.card := by
  rw [weightProd, MonoidHom.finsetProd_apply, Finset.prod_union (Finset.disjoint_left.2
    fun a ha hb => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
      exact fibreEmbedding_notMem_base A₁ b ha), Finset.prod_map, Finset.prod_map]
  rw [Finset.prod_eq_one (s := A₁) fun w _ => ?_, one_mul, Finset.prod_congr rfl fun W _ => ?_,
    Finset.prod_const]
  · exact hM.fibre_entry W t
  · exact hM.base_entry w t

theorem eq_of_forall_zpow {a b : ℤ} (h : ∀ t : ℂˣ, t ^ a = t ^ b) : a = b := by
  have h₂ := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (h (Units.mk0 2 two_ne_zero))
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat] at h₂
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h₂

variable [ord : LinearOrder (FreeWord (ofLex w₀.1))]
  (e : @OrderEmbedding (FreeWord (ofLex w₀.1)) (ChartIndex (n + 2)) ord.toLE _)
  (he : ∀ p, e p = freeMember p)

include he in
theorem columnFn_freeMember (p : FreeWord (ofLex w₀.1)) :
    ∃ u : A, IsUnit u ∧ columnFn A hw₀ (e p) = C u * X p := by
  rw [he]
  exact exists_columnScalar_freeMember hw₀ p

/-- **The degree**: a column of weight `(t ^ m)⁻¹` at the first entry has exponents of sum `m`. -/
theorem IsRowModel.sum_eq_of_weight {z : M.Cochain}
    {wt : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ} (hz : z ∈ M.supported (rowColumn A₁) wt) {m : ℤ}
    (hwt : ∀ t : ℂˣ, wt (entryTorus n t, 1) = (t ^ m)⁻¹) (c : κ)
    (K : Finset (FreeWord (ofLex w₀.1))) (f : FreeWord (ofLex w₀.1) →₀ ℤ)
    (hf : fibreCoefficient (columnFn A hw₀) φ e
      (columnFn_freeMember hw₀ e he) (hM.sections hw₀ φ z c) K f ≠ 0) : ∑ i, f i = m := by
  classical
  set K' := K.map e.toEmbedding
  set J := columnSet (A₁.map (baseEmbedding n).toEmbedding) (fibreEmbedding n) K'
  obtain ⟨k, v, hv, hvz⟩ := hz.2 J
  have hne : K.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hf (by
    subst h
    rw [fibreCoefficient_empty _ _ e _ (hM.sections_empty hw₀ φ hz.1 c)]
    rfl)
  -- enough factors for the degree to be nonnegative
  set l := k + m.natAbs with hl
  have hvl := M.smul_pow_mem_weightSpace J m.natAbs hv
  have hzl : indexProd J ^ l • z J = M.toLocal J (indexProd J ^ m.natAbs • v) := by
    rw [hl, pow_add, mul_comm, mul_smul, hvz, map_smul]
  set v' := indexProd J ^ m.natAbs • v
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = m + l * K'.card := by
    refine ⟨(m + l * K'.card).toNat, Int.toNat_of_nonneg ?_⟩
    have : 1 ≤ K'.card := Finset.card_pos.2 hne.map
    have h₁ : (l : ℤ) * 1 ≤ l * K'.card := by gcongr; exact_mod_cast this
    omega
  -- the numerator is homogeneous
  have hhom : (split v' c ∅).IsHomogeneous d := fun i hi => by
    rw [Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    refine Int.ofNat.inj (eq_of_forall_zpow fun t => inv_injective ?_)
    have hw : weightProd χ J (entryTorus n t, 1) = t⁻¹ ^ K'.card := weight_fibre hM A₁ K' t
    have h := hM.degree _ v' hvl c i hi t
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, hwt, hM.differential_entry, one_pow,
      mul_one, hw, inv_pow, ← mul_inv, ← pow_mul, mul_assoc, ← pow_add] at h
    simp only [Int.ofNat_eq_natCast, hd]
    rw [zpow_natCast, ← h, zpow_add, ← Nat.cast_mul, zpow_natCast, hl, Nat.add_mul, mul_comm k,
      mul_comm m.natAbs]
  -- the numerator in coordinates
  obtain ⟨u, hu, hprod⟩ : ∃ u : A, IsUnit u ∧
      columnScalar A hw₀ (indexProd J) = C u * ∏ b ∈ K', columnFn A hw₀ b := by
    refine ⟨baseMap A (baseProduct A₁), IsLocalization.Away.algebraMap_isUnit _, ?_⟩
    rw [indexProd_columnSet (fibreEmbedding n) (fibreEmbedding_notMem_base A₁),
      columnScalar_indexProd]
  have hsec := (hM.isCoordinates (A := A) hw₀).smul_pow_coord (fibreEmbedding n)
    φ (fibreEmbedding_notMem_base A₁) hzl
  have hsec' : (∏ b ∈ K', columnFn A hw₀ b) ^ l • hM.sections hw₀ φ z c K' =
      φ K'
        ((C ((↑hu.unit⁻¹ : A) ^ l) : ColumnRing A w₀) • columnPoint A hw₀ split v' c) := by
    rw [map_smul, ← congrFun hsec c, Pi.smul_apply, smul_smul, hprod, mul_pow, ← mul_assoc,
      ← map_pow C, ← map_mul, ← mul_pow, hu.val_inv_mul, one_pow, map_one, one_mul]
    rfl
  refine sum_eq_of_fibreCoefficient_ne_zero (columnFn_freeMember hw₀ e he) (d := d) (k := l)
    (by rw [hd, Finset.card_map]) hsec' ?_ hf
  rw [Pi.smul_apply, coeff_smul, smul_eq_mul]
  rw [columnPoint_apply]
  exact (isHomogeneous_chartCoordinates hw₀ hhom).C_mul _

/-! ### The map of a class -/

variable {χ₁ : ChartIndex (n + 1) → ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ}
  {δ₁ : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ} {Q : WeightedModule χ₁ δ₁}
  {splitBase : Q.carrier ≃+ (κ →₀ restrictedRing (n + 1))}
  {g : Q.carrier →ₗ[MvPolynomial (ChartIndex (n + 1)) ℂ] (M.comapIndex (baseEmbedding n)).carrier}
  {h : Finset (JointIndex n) → Module.End (MvPolynomial (JointIndex n) ℂ) M.carrier}
  {num : Finset (ChartIndex (n + 2)) → MvPolynomial (RowIndex n) (restrictedRing (n + 1))}

omit ord in
/-- **The map of a class in coordinates.** -/
theorem IsRowClass.smul_sections_classMap (hcls : IsRowClass split splitBase g h num)
    {a : Q.Cochain} {k : ℕ} {v : Q.carrier} (hv : indexProd A₁ ^ k • a A₁ = Q.toLocal A₁ v)
    (c : κ) {K : Finset (ChartIndex (n + 2))} (hK : K.Nonempty) :
    (C (baseMap A (baseProduct A₁) ^ k) * ∏ b ∈ K, columnFn A hw₀ b) •
        hM.sections hw₀ φ
          (M.projOn (rowColumn A₁) (M.classMap (baseEmbedding n) g h (fibreSet n) a)) c K =
      φ K fun R => if R = ∅ then
        chartCoordinates A hw₀ (num K) * C (C (baseMap A (splitBase v c))) else 0 := by
  set J := columnSet (A₁.map (baseEmbedding n).toEmbedding) (fibreEmbedding n) K
  have hmem : J ∈ rowColumn A₁ :=
    (mem_columnSets_iff (fibreEmbedding n) (Finset.map_subset_map.2 (Finset.subset_univ _))
      (map_nonempty hw₀) (lt_fibreEmbedding univ)).2 ⟨K, hK, rfl⟩
  have hbase : basePart (baseEmbedding n) J = A₁ := Finset.map_injective _
    ((map_basePart (baseEmbedding n) J).trans hmem.2)
  have hfib : J ∩ fibreSet n = K.map (fibreEmbedding n).toEmbedding := by
    ext i
    simp only [J, columnSet, fibreSet, Finset.mem_inter, Finset.mem_union, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w, -, rfl⟩ | hi, ⟨W, hW⟩⟩
      · exact absurd (congrArg ofLex hW) (by simp [fibreEmbedding, baseEmbedding])
      · exact hi
    · rintro ⟨W, hW, rfl⟩
      exact ⟨Or.inr ⟨W, hW, rfl⟩, W, rfl⟩
  have hA : A₁.map (baseEmbedding n).toEmbedding ⊆ J := Finset.subset_union_left
  have hs := M.smul_classTerm (baseEmbedding n) g h hA (K := K.map (fibreEmbedding n).toEmbedding)
    (show _ ⊆ J from Finset.subset_union_right) hv
  rw [← M.classTerm_congr (baseEmbedding n) g h a (K := J ∩ fibreSet n)
    Finset.inter_subset_left _ hbase hfib, ← classMap_apply] at hs
  have hcoord := congrArg (fun x => (hM.isCoordinates (A := A) hw₀).coord (fibreEmbedding n)
    φ (fibreEmbedding_notMem_base A₁) K x c) hs
  rw [IsCoordinates.coord_smul, IsCoordinates.coord_toLocal, Pi.smul_apply, map_mul, map_pow,
    columnScalar_indexProd, ← map_pow C, indexProd, Finset.prod_map, map_prod] at hcoord
  rw [IsRowModel.sections, IsCoordinates.columnCoord_apply, LinearMap.restrictScalars_apply,
    proj_apply_of_mem hmem]
  simp only [baseProduct, columnFn, map_prod, RelEmbedding.coe_toEmbedding] at hcoord ⊢
  refine hcoord.trans (congrArg _ (funext fun R => ?_))
  rw [columnPoint_apply, hcls.split_class, hcls.split_map, mul_ite, mul_zero]
  split_ifs
  · rw [map_mul, chartCoordinates_C]
  · exact map_zero _

end OblomkovRozansky.Markov
