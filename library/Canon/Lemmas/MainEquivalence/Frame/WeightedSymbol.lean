import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GenericConnection
import Canon.Lemmas.MainEquivalence.Frame.WeightedFiltration
import Canon.Lemmas.MainEquivalence.Frame.KoszulSymbol.Final
import Mathlib.Data.Int.Interval

/-!
# Symbols for orders and weights

A good filtration by weight spaces gives another filtration, by the sums of orders and weights,
with the same graded module. The operators of weighted coordinates lower it, and act on the graded
module through their symbols.
-/

noncomputable section

open Module MvPolynomial

namespace DifferentialFrame

namespace Filtration

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M : Type*} [AddCommGroup M] [Module D M] (G : Φ.Filtration M)

theorem coeff_smul_mem (f : R) {j : ℕ} {m : M} (hm : m ∈ G.level j) :
    Φ.coeff f • m ∈ G.level j := by
  have := G.smul_mem' (a := 0) (Φ.coeff_mem_orderLT f) hm
  rwa [zero_add] at this

theorem op_smul_mem (i : Fin n) {j : ℕ} {m : M} (hm : m ∈ G.level j) :
    Φ.op i • m ∈ G.level (j + 1) := by
  have := G.smul_mem' (a := 1) (Φ.op_mem_orderLT i) hm
  rwa [add_comm] at this

theorem C_smul_cls (f : R) (j : ℕ) (x : G.level (j + 1)) :
    (C f : MvPolynomial (Fin n) R) • G.cls j x =
      G.cls j ⟨Φ.coeff f • x, G.coeff_smul_mem f x.2⟩ := by
  rw [G.smul_cls (isHomogeneous_C _ f)]
  exact G.cls_congr (zero_add j) (congrArg (· • (x : M)) (Φ.nf_C f))

theorem X_smul_cls (i : Fin n) (j : ℕ) (x : G.level (j + 1)) :
    (X i : MvPolynomial (Fin n) R) • G.cls j x =
      G.cls (j + 1) ⟨Φ.op i • x, G.op_smul_mem i x.2⟩ := by
  rw [G.smul_cls (isHomogeneous_X R i)]
  exact G.cls_congr (add_comm 1 j) (congrArg (· • (x : M)) (Φ.nf_X i))

theorem part_ext {y z : G.Gr} (h : ∀ j, G.part j y = G.part j z) : y = z :=
  sub_eq_zero.1 (G.eq_zero_of_part_eq_zero fun j => by rw [map_sub, h, sub_self])

theorem part_X_smul_zero (i : Fin n) (y : G.Gr) :
    G.part 0 ((X i : MvPolynomial (Fin n) R) • y) = 0 := by
  induction y using G.gr_induction with
  | zero => simp
  | add p q hp hq => simp only [smul_add, map_add, hp, hq, add_zero]
  | cls j x => rw [X_smul_cls, part_cls, if_neg (Nat.succ_ne_zero j)]

theorem part_X_smul_succ (i : Fin n) (j : ℕ) (y : G.Gr) :
    G.part (j + 1) ((X i : MvPolynomial (Fin n) R) • y) =
      (X i : MvPolynomial (Fin n) R) • G.part j y := by
  induction y using G.gr_induction with
  | zero => simp
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]
  | cls l x =>
    rw [X_smul_cls, part_cls, part_cls]
    by_cases h : l = j
    · rw [if_pos (congrArg Nat.succ h), if_pos h, X_smul_cls]
    · rw [if_neg fun h' => h (Nat.succ_injective h'), if_neg h, smul_zero]

end Filtration

namespace WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A}
  {M : Type*} [AddCommGroup M] [Module D M] {G : Φ.Filtration M} {π : Set ℤ → M →+ M}

/-- The elements whose orders and weights have sums of at most `m`. -/
def degreeLE (G : Φ.Filtration M) (π : Set ℤ → M →+ M) (m : ℤ) : AddSubgroup M :=
  ⨅ p : ℕ, (G.level p).comap (π (Set.Ioi (m - p)))

theorem mem_degreeLE {m : ℤ} {v : M} :
    v ∈ degreeLE G π m ↔ ∀ p : ℕ, π (Set.Ioi (m - p)) v ∈ G.level p := by
  simp [degreeLE, AddSubgroup.mem_iInf]

namespace IsWeightProjection

variable (h : W.IsWeightProjection G π)
include h

theorem empty (v : M) : π ∅ v = 0 := by
  have := h.union ∅ ∅ v disjoint_bot_left
  rwa [Set.union_self, right_eq_add] at this

theorem exists_eq_zero (v : M) : ∃ b : ℕ, ∀ S, Disjoint S (Set.Icc (-b : ℤ) b) → π S v = 0 := by
  obtain ⟨b, hb⟩ := h.exists_eq v
  refine ⟨b, fun S hS => ?_⟩
  rw [← hb _ subset_rfl, h.inter, hS.inter_eq, h.empty]

theorem mem_level {m : ℤ} {v : M} (hv : v ∈ degreeLE G π m) (p : ℕ) :
    π {m - p} v ∈ G.level (p + 1) := by
  have h1 : ({m - p} : Set ℤ) = {m - p} ∩ Set.Ioi (m - (p + 1 : ℕ)) := by
    rw [eq_comm, Set.inter_eq_left, Set.singleton_subset_iff, Set.mem_Ioi]
    push_cast
    omega
  rw [h1, ← h.inter]
  exact h.mem (mem_degreeLE.1 hv _)

theorem exists_symbol {m : ℤ} {v : M} (hv : v ∈ degreeLE G π m) :
    ∃ y, ∀ p : ℕ, G.part p y = G.cls p ⟨π {m - p} v, h.mem_level hv p⟩ := by
  obtain ⟨b, hb⟩ := h.exists_eq_zero v
  refine ⟨∑ p ∈ Finset.range (m + b + 1).toNat, G.cls p ⟨π {m - p} v, h.mem_level hv p⟩,
    fun p => ?_⟩
  simp only [map_sum, G.part_cls]
  rw [Finset.sum_ite_eq']
  split_ifs with hp
  · rfl
  · have h1 : π {m - p} v = 0 := hb _ (by
      rw [Set.disjoint_singleton_left, Set.mem_Icc]
      rw [Finset.mem_range] at hp
      omega)
    exact ((G.cls_eq_zero_iff _).2 (by
      change π {m - p} v ∈ _
      rw [h1]
      exact zero_mem _)).symm

/-- The projections of the graded module to sums of degrees. -/
def gr (S : Set ℤ) : G.Gr →+ G.Gr :=
  DirectSum.toAddMonoid fun p : ℕ => QuotientAddGroup.lift _
    ((G.cls p).comp (AddMonoidHom.mk' (fun x : G.level (p + 1) =>
      (⟨π {j | (p : ℤ) + j ∈ S} x, h.mem x.2⟩ : G.level (p + 1)))
        fun x y => Subtype.ext (map_add _ (x : M) y)))
    fun _ hx => (G.cls_eq_zero_iff _).2 (h.mem (AddSubgroup.mem_addSubgroupOf.1 hx))

theorem gr_cls (S : Set ℤ) (p : ℕ) (x : G.level (p + 1)) :
    h.gr S (G.cls p x) = G.cls p ⟨π {j | (p : ℤ) + j ∈ S} x, h.mem x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

theorem gr_inter (S T : Set ℤ) (y : G.Gr) : h.gr S (h.gr T y) = h.gr (S ∩ T) y := by
  induction y using G.gr_induction with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | cls p x =>
    simp only [gr_cls]
    exact G.cls_congr rfl (h.inter _ _ _)

theorem gr_union {S T : Set ℤ} (hST : Disjoint S T) (y : G.Gr) :
    h.gr (S ∪ T) y = h.gr S y + h.gr T y := by
  induction y using G.gr_induction with
  | zero => simp only [map_zero, add_zero]
  | add y z hy hz => simp only [map_add, hy, hz]; abel
  | cls p x =>
    simp only [gr_cls, ← map_add]
    exact G.cls_congr rfl (h.union _ _ _ (hST.preimage _))

theorem exists_gr_eq (y : G.Gr) : ∃ b : ℕ, ∀ S, Set.Icc (-b : ℤ) b ⊆ S → h.gr S y = y := by
  induction y using G.gr_induction with
  | zero => exact ⟨0, fun S _ => map_zero _⟩
  | add y z hy hz =>
    obtain ⟨b, hb⟩ := hy
    obtain ⟨c, hc⟩ := hz
    refine ⟨max b c, fun S hS => ?_⟩
    rw [map_add, hb S (subset_trans (Set.Icc_subset_Icc (by simp) (by simp)) hS),
      hc S (subset_trans (Set.Icc_subset_Icc (by simp) (by simp)) hS)]
  | cls p x =>
    obtain ⟨b, hb⟩ := h.exists_eq x
    refine ⟨b + p, fun S hS => ?_⟩
    rw [gr_cls]
    refine G.cls_congr rfl (hb _ fun j hj => hS ?_)
    rw [Set.mem_Icc] at hj ⊢
    push_cast
    omega

theorem gr_coord (i : Fin n) (S : Set ℤ) (y : G.Gr) :
    h.gr S ((C (W.coord i) : MvPolynomial (Fin n) R) • y) =
      (C (W.coord i) : MvPolynomial (Fin n) R) • h.gr {m | m + W.weight i ∈ S} y := by
  induction y using G.gr_induction with
  | zero => simp only [map_zero, smul_zero]
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]
  | cls p x =>
    rw [G.C_smul_cls, gr_cls, gr_cls, G.C_smul_cls]
    refine G.cls_congr rfl ((h.coord _ _ _).trans ?_)
    simp only [Set.mem_ofPred_eq, add_assoc]

theorem gr_X (i : Fin n) (S : Set ℤ) (y : G.Gr) :
    h.gr S ((X i : MvPolynomial (Fin n) R) • y) =
      (X i : MvPolynomial (Fin n) R) • h.gr {m | m + 1 - W.weight i ∈ S} y := by
  induction y using G.gr_induction with
  | zero => simp only [map_zero, smul_zero]
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]
  | cls p x =>
    rw [G.X_smul_cls, gr_cls, gr_cls, G.X_smul_cls]
    refine G.cls_congr rfl ((h.op _ _ _).trans ?_)
    have h1 (j : ℤ) : ((p + 1 : ℕ) : ℤ) + (j - W.weight i) = p + j + 1 - W.weight i := by
      push_cast
      ring
    simp only [Set.mem_ofPred_eq, h1]

theorem gr_algebraMap (a : A) (S : Set ℤ) (y : G.Gr) :
    h.gr S ((C (algebraMap A R a) : MvPolynomial (Fin n) R) • y) =
      (C (algebraMap A R a) : MvPolynomial (Fin n) R) • h.gr S y := by
  induction y using G.gr_induction with
  | zero => simp only [map_zero, smul_zero]
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]
  | cls p x =>
    rw [G.C_smul_cls, gr_cls, gr_cls, G.C_smul_cls]
    refine G.cls_congr rfl ?_
    change π _ (Φ.coeff _ • (x : M)) = Φ.coeff _ • π _ x
    rw [W.coeff_algebraMap, h.smul]

theorem part_gr (p : ℕ) (S : Set ℤ) (y : G.Gr) : G.part p (h.gr S y) = h.gr S (G.part p y) := by
  induction y using G.gr_induction with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | cls q x =>
    rw [gr_cls, G.part_cls, G.part_cls]
    split_ifs
    · rw [gr_cls]
    · rw [map_zero]

/-- The elements of degree `m` of the graded module. -/
def piece (m : ℤ) : AddSubgroup G.Gr := (h.gr {m}).eqLocus (.id G.Gr)

theorem mem_piece {m : ℤ} {y : G.Gr} : y ∈ h.piece m ↔ h.gr {m} y = y := Iff.rfl

theorem gr_mem_piece (m : ℤ) (y : G.Gr) : h.gr {m} y ∈ h.piece m := by
  rw [mem_piece, gr_inter, Set.inter_self]

theorem gr_empty (y : G.Gr) : h.gr ∅ y = 0 := by
  have := h.gr_union (disjoint_bot_left (a := (∅ : Set ℤ))) y
  rwa [Set.bot_eq_empty, Set.union_self, right_eq_add] at this

theorem gr_finset (s : Finset ℤ) (y : G.Gr) : h.gr s y = ∑ m ∈ s, h.gr {m} y := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, gr_empty, Finset.sum_empty]
  | insert m s hm ih =>
    rw [Finset.coe_insert, Set.insert_eq, h.gr_union (by simpa using hm), ih, Finset.sum_insert hm]

open Classical in
theorem gr_of_mem {m : ℤ} {y : G.Gr} (hy : y ∈ h.piece m) (S : Set ℤ) :
    h.gr S y = if m ∈ S then y else 0 := by
  rw [mem_piece] at hy
  split_ifs with hm
  · conv_lhs => rw [← hy]
    rw [gr_inter, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hm), hy]
  · rw [← hy, gr_inter, Set.inter_singleton_eq_empty.2 hm, gr_empty]

theorem isInternal_piece : DirectSum.IsInternal h.piece := by
  have h1 (m : ℤ) (f : DirectSum ℤ fun m => h.piece m) :
      h.gr {m} (DirectSum.coeAddMonoidHom h.piece f) = f m := by
    induction f using DirectSum.induction_on with
    | zero => simp only [map_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    | of l y =>
      rw [DirectSum.coeAddMonoidHom_of, DirectSum.coe_of_apply, h.gr_of_mem y.2]
      simp only [Set.mem_singleton_iff]
      split_ifs <;> rfl
    | add f g hf hg => simp only [map_add, DirectSum.add_apply, AddMemClass.coe_add, hf, hg]
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => DFinsupp.ext fun m => Subtype.ext ?_,
    fun y => ?_⟩
  · rw [← h1, hf, map_zero]
    rfl
  · obtain ⟨b, hb⟩ := h.exists_gr_eq y
    refine ⟨∑ m ∈ Finset.Icc (-b : ℤ) b, DirectSum.of (fun m => h.piece m) m
      ⟨h.gr {m} y, h.gr_mem_piece m y⟩, ?_⟩
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    rw [← gr_finset, Finset.coe_Icc, hb _ subset_rfl]

/-- The symbol in degree `m`. -/
theorem exists_symbolMap : ∃ σ : ℤ → M → G.Gr, ∀ m, ∀ v ∈ degreeLE G π m, ∀ p : ℕ,
    ∃ hv : π {m - p} v ∈ G.level (p + 1), G.part p (σ m v) = G.cls p ⟨_, hv⟩ := by
  classical
  choose σ hσ using fun (m : ℤ) (v : degreeLE G π m) => h.exists_symbol v.2
  refine ⟨fun m v => if hv : v ∈ degreeLE G π m then σ m ⟨v, hv⟩ else 0, fun m v hv p =>
    ⟨h.mem_level hv p, ?_⟩⟩
  simp only [dif_pos hv]
  exact hσ m ⟨v, hv⟩ p

theorem monotone_degreeLE : Monotone (degreeLE G π) := by
  intro l m hlm v hv
  rw [mem_degreeLE] at hv ⊢
  intro p
  have h1 : Set.Ioi (m - p : ℤ) = Set.Ioi (m - p : ℤ) ∩ Set.Ioi (l - p : ℤ) :=
    (Set.inter_eq_left.2 (Set.Ioi_subset_Ioi (by omega))).symm
  rw [h1, ← h.inter]
  exact h.mem (hv p)

theorem exists_mem_degreeLE (v : M) : ∃ m, v ∈ degreeLE G π m := by
  obtain ⟨b, hb⟩ := h.exists_eq_zero v
  obtain ⟨q, hq⟩ := G.exhaustive v
  refine ⟨b + q, mem_degreeLE.2 fun p => ?_⟩
  obtain hpq | hpq := le_total q p
  · exact h.mem (G.mono' hpq hq)
  · rw [hb _ ?_]
    · exact zero_mem _
    · rw [Set.disjoint_left]
      intro j hj hj'
      rw [Set.mem_Ioi] at hj
      rw [Set.mem_Icc] at hj'
      omega

variable (W) in
omit h in
/-- The operators lower the degree by these numbers. -/
def _root_.DifferentialFrame.WeightedCoordinates.drop (i : Fin n) : ℕ :=
  if 0 < W.weight i then (W.weight i - 1).toNat else (-W.weight i).toNat

theorem operator_smul_mem {m : ℤ} {i : Fin n} {v : M} (hv : v ∈ degreeLE G π (m + W.drop i)) :
    W.operator i • v ∈ degreeLE G π m := by
  rw [mem_degreeLE] at hv ⊢
  intro p
  by_cases hi : 0 < W.weight i
  · have h1 : (W.drop i : ℤ) = W.weight i - 1 := by
      rw [drop, if_pos hi]
      omega
    rw [W.operator_of_pos hi, sub_smul, map_sub, h.op, h.smul]
    refine sub_mem ?_ ?_
    · have h2 : {j | j - W.weight i ∈ Set.Ioi (m - p : ℤ)} = Set.Ioi (m - p + W.weight i) := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
        omega
      rw [h2]
      rcases p with _ | p
      · have h3 := hv 0
        rw [G.level_zero, AddSubgroup.mem_bot] at h3 ⊢
        have h4 : Set.Ioi (m - (0 : ℕ) + W.weight i) = Set.Ioi (m - (0 : ℕ) + W.weight i) ∩
            Set.Ioi (m + W.drop i - (0 : ℕ)) :=
          (Set.inter_eq_left.2 (Set.Ioi_subset_Ioi (by omega))).symm
        rw [h4, ← h.inter, h3, map_zero, smul_zero]
      · have h3 := hv p
        refine G.op_smul_mem i ?_
        rwa [show m - (p + 1 : ℕ) + W.weight i = m + W.drop i - p by push_cast; omega]
    · by_cases hc : W.weight i = 1
      · rw [← W.coeff_algebraMap]
        refine G.coeff_smul_mem _ ?_
        have h3 := hv p
        rwa [h1, hc, sub_self, add_zero] at h3
      · rw [W.value_eq_zero i hc, map_zero, zero_smul]
        exact zero_mem _
  · have h1 : (W.drop i : ℤ) = -W.weight i := by
      rw [drop, if_neg hi]
      omega
    rw [W.operator_of_nonpos hi, h.coord]
    refine G.coeff_smul_mem _ ?_
    have h2 : {j | j + W.weight i ∈ Set.Ioi (m - p : ℤ)} = Set.Ioi (m + W.drop i - p) := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      omega
    rw [h2]
    exact hv p

theorem algebraMap_smul_mem (a : A) {m : ℤ} {v : M} (hv : v ∈ degreeLE G π m) :
    algebraMap A D a • v ∈ degreeLE G π m := by
  rw [mem_degreeLE] at hv ⊢
  intro p
  rw [h.smul, ← W.coeff_algebraMap]
  exact G.coeff_smul_mem _ (hv p)

variable {σ : ℤ → M → G.Gr}
  (hσ : ∀ m, ∀ v ∈ degreeLE G π m, ∀ p : ℕ,
    ∃ hv : π {m - p} v ∈ G.level (p + 1), G.part p (σ m v) = G.cls p ⟨_, hv⟩)
include hσ

theorem symbol_algebraMap_smul (a : A) {m : ℤ} {v : M} (hv : v ∈ degreeLE G π m) :
    σ m (algebraMap A D a • v) = algebraMap A (MvPolynomial (Fin n) R) a • σ m v := by
  refine G.part_ext fun p => ?_
  obtain ⟨h1, h2⟩ := hσ m _ (h.algebraMap_smul_mem a hv) p
  obtain ⟨h3, h4⟩ := hσ m v hv p
  rw [h2]
  refine Eq.trans ?_ (G.part_C_smul (algebraMap A R a) p _).symm
  rw [h4, G.C_smul_cls]
  exact G.cls_congr rfl ((h.smul a _ v).trans (congrArg (· • _) (W.coeff_algebraMap a).symm))

theorem symbol_mem_piece {m : ℤ} {v : M} (hv : v ∈ degreeLE G π m) : σ m v ∈ h.piece m := by
  rw [mem_piece]
  refine G.part_ext fun p => ?_
  obtain ⟨h1, h2⟩ := hσ m v hv p
  rw [part_gr, h2, gr_cls]
  refine G.cls_congr rfl ((h.inter _ _ _).trans ?_)
  congr 2
  ext j
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  omega

omit h in
theorem symbol_add {m : ℤ} {v w : M} (hv : v ∈ degreeLE G π m) (hw : w ∈ degreeLE G π m) :
    σ m (v + w) = σ m v + σ m w := by
  refine G.part_ext fun p => ?_
  obtain ⟨h1, h2⟩ := hσ m v hv p
  obtain ⟨h3, h4⟩ := hσ m w hw p
  obtain ⟨h5, h6⟩ := hσ m _ (add_mem hv hw) p
  rw [map_add, h2, h4, h6, ← map_add]
  exact G.cls_congr rfl (map_add _ _ _)

theorem exists_symbol_eq (m : ℤ) (y : G.Gr) : ∃ v ∈ degreeLE G π m, σ m v = h.gr {m} y := by
  induction y using G.gr_induction with
  | zero =>
    refine ⟨0, zero_mem _, ?_⟩
    have := symbol_add hσ (zero_mem (degreeLE G π m)) (zero_mem _)
    rwa [add_zero, right_eq_add, ← map_zero (h.gr {m})] at this
  | add y z hy hz =>
    obtain ⟨v, hv, hvy⟩ := hy
    obtain ⟨w, hw, hwz⟩ := hz
    exact ⟨v + w, add_mem hv hw, by rw [symbol_add hσ hv hw, hvy, hwz, map_add]⟩
  | cls q x =>
    have h1 : {j : ℤ | (q : ℤ) + j ∈ ({m} : Set ℤ)} = {m - q} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      omega
    have h2 : π {m - q} (x : M) ∈ degreeLE G π m := by
      refine mem_degreeLE.2 fun p => ?_
      rw [h.inter]
      obtain hpq | hpq := Nat.lt_or_ge q p
      · exact h.mem (G.mono' hpq x.2)
      · rw [Set.inter_singleton_eq_empty.2 (by rw [Set.mem_Ioi]; omega), h.empty]
        exact zero_mem _
    refine ⟨_, h2, G.part_ext fun p => ?_⟩
    obtain ⟨h3, h4⟩ := hσ m _ h2 p
    rw [h4, gr_cls, G.part_cls]
    split_ifs with hpq
    · subst hpq
      refine G.cls_congr rfl ?_
      rw [h1]
      exact (h.inter _ _ _).trans (by rw [Set.inter_self])
    · rw [G.cls_eq_zero_iff]
      change π _ (π _ (x : M)) ∈ _
      rw [h.inter, Set.singleton_inter_eq_empty.2, h.empty]
      · exact zero_mem _
      · rw [Set.mem_singleton_iff]
        omega

theorem symbol_operator_smul {m : ℤ} {i : Fin n} {v : M}
    (hv : v ∈ degreeLE G π (m + W.drop i)) :
    σ m (W.operator i • v) = W.symbol i • σ (m + W.drop i) v := by
  refine G.part_ext fun p => ?_
  obtain ⟨h1, h2⟩ := hσ m _ (h.operator_smul_mem hv) p
  rw [h2]
  by_cases hi : 0 < W.weight i
  · have h3 : (W.drop i : ℤ) = W.weight i - 1 := by
      rw [drop, if_pos hi]
      omega
    have hc (q : ℕ) : algebraMap A D (W.value i) • π {m - q} v =
        Φ.coeff (algebraMap A R (W.value i)) • π {m + W.drop i - q} v := by
      rw [W.coeff_algebraMap]
      by_cases hc : W.weight i = 1
      · rw [h3, hc, sub_self, add_zero]
      · rw [W.value_eq_zero i hc, map_zero, zero_smul, zero_smul]
    rw [WeightedCoordinates.symbol, if_pos hi, sub_smul, map_sub, G.part_C_smul]
    obtain ⟨h4, h5⟩ := hσ _ v hv p
    rw [h5, G.C_smul_cls]
    rcases p with _ | p
    · rw [G.part_X_smul_zero, zero_sub, ← map_neg]
      refine G.cls_congr rfl ?_
      change π _ (W.operator i • v) = -(_ • π _ v)
      rw [W.operator_of_pos hi, sub_smul, map_sub, h.op, h.smul, hc, sub_eq_neg_self]
      have h6 : {j | j - W.weight i ∈ ({m - (0 : ℕ)} : Set ℤ)} =
          {m + W.weight i} ∩ Set.Ioi (m + W.drop i - (0 : ℕ)) := by
        ext j
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioi]
        omega
      have h7 := mem_degreeLE.1 hv 0
      rw [G.level_zero, AddSubgroup.mem_bot] at h7
      rw [h6, ← h.inter, h7, map_zero, smul_zero]
    · obtain ⟨h6, h7⟩ := hσ _ v hv p
      rw [G.part_X_smul_succ, h7, G.X_smul_cls, ← map_sub]
      refine G.cls_congr rfl ?_
      change π _ (W.operator i • v) = _ • π _ v - _ • π _ v
      rw [W.operator_of_pos hi, sub_smul, map_sub, h.op, h.smul, hc]
      congr 4
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      push_cast
      omega
  · have h3 : (W.drop i : ℤ) = -W.weight i := by
      rw [drop, if_neg hi]
      omega
    obtain ⟨h4, h5⟩ := hσ _ v hv p
    rw [WeightedCoordinates.symbol, if_neg hi, G.part_C_smul, h5, G.C_smul_cls]
    refine G.cls_congr rfl ?_
    change π _ (W.operator i • v) = _ • π _ v
    rw [W.operator_of_nonpos hi, h.coord]
    congr 3
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega

/-- The operators, their symbols and the filtration by sums of orders and weights. -/
theorem isSymbol : Koszul.IsSymbol (fun i (v : M) => W.operator i • v) W.drop W.symbol
    (degreeLE G π) h.piece σ where
  monotone := h.monotone_degreeLE
  exists_mem := h.exists_mem_degreeLE
  apply_mem := h.operator_smul_mem
  isInternal := h.isInternal_piece
  symbol_mem := h.symbol_mem_piece hσ
  exists_symbol_eq {m y} hy := by
    obtain ⟨v, hv, hvy⟩ := h.exists_symbol_eq hσ m y
    exact ⟨v, hv, hvy.trans (h.mem_piece.1 hy)⟩
  symbol_add := symbol_add hσ
  symbol_eq_zero_iff {m v} hv := by
    have h1 (p : ℕ) : Set.Ioi (m - 1 - p : ℤ) = {(m - p : ℤ)} ∪ Set.Ioi (m - p : ℤ) := by
      ext j
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      omega
    rw [mem_degreeLE]
    constructor
    · intro h0 p
      obtain ⟨h2, h3⟩ := hσ m v hv p
      rw [h0, map_zero, eq_comm, G.cls_eq_zero_iff] at h3
      rw [h1, h.union _ _ _ (by simp)]
      exact add_mem h3 (mem_degreeLE.1 hv p)
    · intro h0
      refine G.eq_zero_of_part_eq_zero fun p => ?_
      obtain ⟨h2, h3⟩ := hσ m v hv p
      rw [h3, G.cls_eq_zero_iff]
      have h4 := h.mem (S := {(m - p : ℤ)}) (h0 p)
      rwa [h.inter, h1, Set.inter_eq_left.2 Set.subset_union_left] at h4
  symbol_apply := h.symbol_operator_smul hσ

end IsWeightProjection

end WeightedCoordinates

end DifferentialFrame

end
