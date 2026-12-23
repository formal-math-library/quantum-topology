/-
The products over Jordan blocks with one variable more.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.BlockProd
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.HookShift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Products over Jordan blocks with one variable more

Let `x` be a family of independent vectors adapted to a nilpotent operator `b`: the vectors of
height above `k` span `ker b ⊓ range (b ^ k)`.  Then the blocks have the sizes of the heights, and
on the quotient by some of the vectors these blocks are one shorter.  So with one variable more
the product of the elementary functions is a sum over sets of these vectors, of quotients, and by
duality the product of the complete functions is a sum over sets of covectors, of subspaces.

## Main results

* `SkeinStructure.PlaneCurve.blockProd_mapQ_span`, `blockProd_restrict_coannihilator`.
* `SkeinStructure.PlaneCurve.shiftHom_blockProd_elementary`.
* `SkeinStructure.PlaneCurve.C_blockProd_complete`.
-/

open Set Module
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {A : Type*} [CommMonoid A] {κ : Type*} [Fintype κ]

/-- A nilpotent operator has all its blocks at zero. -/
theorem blockProd_of_isNilpotent (g : ℕ → A) {b : End ℂ V} (hb : IsNilpotent b) :
    blockProd g b = ∏ k ∈ Finset.Icc 1 (finrank ℂ V),
      g k ^ (blocksAtLeast b 0 k - blocksAtLeast b 0 (k + 1)) := by
  refine finprod_eq_single _ 0 fun c hc => Finset.prod_eq_one fun k hk => ?_
  rw [blocksAtLeast_eq_zero_of_not_hasEigenvalue b
    (fun h => hc (h.isNilpotent_of_isNilpotent hb).eq_zero)
    (Finset.mem_Icc.1 hk).1, Nat.zero_sub, pow_zero]

/-- The product over the blocks from the heights of a family of indices. -/
theorem blockProd_eq_prod_of_blocksAtLeast {g : ℕ → A} (hg : g 0 = 1) {b : End ℂ V}
    (hb : IsNilpotent b) (ℓ : κ → ℕ)
    (h : ∀ k, blocksAtLeast b 0 (k + 1) = (Finset.univ.filter fun i => k < ℓ i).card) :
    blockProd g b = ∏ i, g (ℓ i) := by
  classical
  have hle : ∀ i, ℓ i ≤ finrank ℂ V := fun i => by
    by_contra hc
    have h0 := h (finrank ℂ V)
    rw [blocksAtLeast_eq_zero_of_finrank_lt b 0 (Nat.lt_succ_self _)] at h0
    exact Finset.notMem_empty i
      (Finset.card_eq_zero.1 h0.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 hc⟩)
  have hfib : ∀ k ∈ Finset.Icc 1 (finrank ℂ V),
      blocksAtLeast b 0 k - blocksAtLeast b 0 (k + 1) =
        ((Finset.univ.filter fun i => ℓ i ≠ 0).filter fun i => ℓ i = k).card := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.1 hk).1; omega⟩
    rw [h, h, ← Finset.card_sdiff_of_subset fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega]
    congr 1
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [blockProd_of_isNilpotent g hb, Finset.prod_congr rfl fun k hk => by rw [hfib k hk],
    ← Finset.prod_filter_of_ne (s := Finset.univ) (p := fun i => ℓ i ≠ 0) fun i _ hi h0 =>
      hi (h0 ▸ hg),
    ← Finset.prod_fiberwise_of_maps_to
      (t := Finset.Icc 1 (finrank ℂ V)) (g := ℓ) fun i hi => by
        have := (Finset.mem_filter.1 hi).2
        have := hle i
        simp only [Finset.mem_Icc]
        omega]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact (Finset.prod_const (g k)).symm.trans
    (Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2])

omit [Fintype κ] in
/-- The vectors of some indices meet those of others in the vectors of the common indices. -/
theorem span_image_inf {W : Type*} [AddCommGroup W] [Module ℂ W] {x : κ → W}
    (hx : LinearIndependent ℂ x) (s t : Set κ) :
    Submodule.span ℂ (x '' s) ⊓ Submodule.span ℂ (x '' t) = Submodule.span ℂ (x '' (s ∩ t)) := by
  rw [Finsupp.span_image_eq_map_linearCombination, Finsupp.span_image_eq_map_linearCombination,
    Finsupp.span_image_eq_map_linearCombination, ← Submodule.map_inf _ hx, Finsupp.supported_inter]

omit [Fintype κ] in
/-- Independent vectors of a set of indices span a space of that dimension. -/
theorem finrank_span_image {W : Type*} [AddCommGroup W] [Module ℂ W] {x : κ → W}
    (hx : LinearIndependent ℂ x) (s : Finset κ) :
    finrank ℂ (Submodule.span ℂ (x '' (s : Set κ))) = s.card := by
  rw [Set.image_eq_range, finrank_span_eq_card (b := fun i : (s : Set κ) => x i)
    (hx.comp _ Subtype.val_injective)]
  simp

/-- A product with one step down in some places. -/
theorem prod_mul_prod_sdiff_eq [DecidableEq κ] {R : Type*} [CommMonoid R] (c : R) (F : ℕ → R)
    (ℓ : κ → ℕ) (S : Finset κ) :
    (∏ i ∈ S, c * F (ℓ i - 1)) * ∏ i ∈ Finset.univ \ S, F (ℓ i) =
      c ^ S.card * ∏ i, F (if i ∈ S then ℓ i - 1 else ℓ i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc,
    ← Finset.prod_mul_prod_compl S (fun i => F (if i ∈ S then ℓ i - 1 else ℓ i)),
    ← Finset.compl_eq_univ_sdiff]
  congr 2
  · exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi]
  · exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_compl.1 hi)]

variable {b : End ℂ V} (hb : IsNilpotent b) {x : κ → V} (hx : LinearIndependent ℂ x) (ℓ : κ → ℕ)
  (had : ∀ k, LinearMap.ker b ⊓ LinearMap.range (b ^ k) =
    Submodule.span ℂ (x '' {i | k < ℓ i}))

include hx had in
/-- The blocks of size above `k` are the vectors of height above `k`. -/
theorem blocksAtLeast_of_adapted (k : ℕ) :
    blocksAtLeast b 0 (k + 1) = (Finset.univ.filter fun i => k < ℓ i).card := by
  rw [blocksAtLeast_succ, zero_smul, sub_zero, had, ← finrank_span_image hx,
    Finset.coe_filter_univ]

omit [FiniteDimensional ℂ V] [Fintype κ] in
include had in
/-- The vectors of positive height are killed. -/
theorem apply_eq_zero_of_adapted (i : κ) (hi : 0 < ℓ i) : b (x i) = 0 :=
  LinearMap.mem_ker.1 ((had 0).ge.trans inf_le_left (Submodule.subset_span ⟨i, hi, rfl⟩))

include hb hx had in
/-- The product over the blocks is the product over the heights. -/
theorem blockProd_of_adapted {g : ℕ → A} (hg : g 0 = 1) : blockProd g b = ∏ i, g (ℓ i) :=
  blockProd_eq_prod_of_blocksAtLeast hg hb ℓ (blocksAtLeast_of_adapted hx ℓ had)

variable (hpos : ∀ i, 0 < ℓ i)

omit [FiniteDimensional ℂ V] [Fintype κ] in
include had hpos in
/-- Some of the vectors span a stable subspace. -/
theorem span_image_le_comap (S : Finset κ) :
    Submodule.span ℂ (x '' (S : Set κ)) ≤ (Submodule.span ℂ (x '' (S : Set κ))).comap b := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, -, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, apply_eq_zero_of_adapted ℓ had i (hpos i)]
  exact zero_mem _

variable [DecidableEq κ]

include hb hx had hpos in
/-- **The quotient by some of the vectors has those blocks one shorter.** -/
theorem blockProd_mapQ_span {g : ℕ → A} (hg : g 0 = 1) (S : Finset κ) :
    blockProd g (Submodule.mapQ _ _ b (span_image_le_comap ℓ had hpos S)) =
      ∏ i, g (if i ∈ S then ℓ i - 1 else ℓ i) := by
  classical
  set K := Submodule.span ℂ (x '' (S : Set κ)) with hK
  have hKle : K ≤ K.comap b := span_image_le_comap ℓ had hpos S
  have hKker : K ≤ LinearMap.ker b := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, -, rfl⟩
    exact LinearMap.mem_ker.2 (apply_eq_zero_of_adapted ℓ had i (hpos i))
  have hKcard : finrank ℂ K = S.card := finrank_span_image hx S
  set bq := Submodule.mapQ K K b hKle with hbq
  have hdim : ∀ k, finrank ℂ (LinearMap.ker (bq ^ k)) + S.card =
      finrank ℂ (LinearMap.ker (b ^ k)) + (S.filter fun i => k < ℓ i).card := by
    intro k
    have hc : K ≤ K.comap (b ^ k) := K.le_comap_pow_of_le_comap hKle k
    have hker : LinearMap.ker (bq ^ k) = (K.comap (b ^ k)).map K.mkQ := by
      rw [hbq, ← Submodule.mapQ_pow K hKle k hc, Submodule.mapQ, Submodule.ker_liftQ,
        LinearMap.ker_comp, Submodule.ker_mkQ]
    have h1 := (K.mkQ.domRestrict (K.comap (b ^ k))).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, ← hker, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe hc).finrank_eq, hKcard] at h1
    have h2 := ((b ^ k).domRestrict (K.comap (b ^ k))).finrank_range_add_finrank_ker
    have hle : LinearMap.ker (b ^ k) ≤ K.comap (b ^ k) := fun v hv => by
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 hv]
      exact zero_mem _
    have hr : (K.comap (b ^ k)).map (b ^ k) =
        Submodule.span ℂ (x '' ↑(S.filter fun i => k < ℓ i)) := by
      rw [Submodule.map_comap_eq, ← inf_eq_right.2 hKker, inf_comm (LinearMap.range (b ^ k)),
        inf_comm (LinearMap.ker b) K, inf_assoc, had, hK, span_image_inf hx]
      congr 2
      ext i
      simp
    rw [LinearMap.range_domRestrict, hr, finrank_span_image hx, LinearMap.ker_domRestrict,
      (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h2
    omega
  have hbq' : IsNilpotent bq := by
    obtain ⟨m, hm⟩ := hb
    refine ⟨m, ?_⟩
    rw [hbq, ← Submodule.mapQ_pow K hKle m]
    ext v
    simp [hm]
  refine blockProd_eq_prod_of_blocksAtLeast hg hbq' _ fun k => ?_
  have hmono : finrank ℂ (LinearMap.ker (b ^ k)) ≤ finrank ℂ (LinearMap.ker (b ^ (k + 1))) :=
    Submodule.finrank_mono fun v hv => by
      rw [LinearMap.mem_ker, pow_succ', End.mul_apply, LinearMap.mem_ker.1 hv, map_zero]
  have hblock := blocksAtLeast_of_adapted hx ℓ had k
  have hb0 : b - (0 : ℂ) • (1 : End ℂ V) = b := by simp
  have hq0 : bq - (0 : ℂ) • (1 : End ℂ (V ⧸ K)) = bq := by simp
  rw [blocksAtLeast, hb0, Nat.add_sub_cancel] at hblock
  rw [blocksAtLeast, hq0, Nat.add_sub_cancel]
  have hsplit : (Finset.univ.filter fun i => k < if i ∈ S then ℓ i - 1 else ℓ i).card +
      (S.filter fun i => k < ℓ i).card =
      (Finset.univ.filter fun i => k < ℓ i).card + (S.filter fun i => k + 1 < ℓ i).card := by
    have he : ∀ f : κ → ℕ, ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := fun f =>
      (Finset.sum_ite_mem_eq S f).symm
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      he, he fun i => if k + 1 < ℓ i then 1 else 0, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  have h1 := hdim k
  have h2 := hdim (k + 1)
  omega

include hb hx had hpos in
/-- **The product of the elementary functions with one variable more.** -/
theorem shiftHom_blockProd_elementary :
    shiftHom (blockProd elementary b) = ∑ S : Finset κ, Polynomial.X ^ S.card *
      Polynomial.C (blockProd elementary
        (Submodule.mapQ _ _ b (span_image_le_comap ℓ had hpos S))) := by
  classical
  have h : ∀ i, shiftHom (elementary (ℓ i)) = Polynomial.X * Polynomial.C (elementary (ℓ i - 1)) +
      Polynomial.C (elementary (ℓ i)) := fun i => by
    obtain ⟨m, hm⟩ : ∃ m, ℓ i = m + 1 := ⟨ℓ i - 1, by have := hpos i; omega⟩
    rw [hm, shiftHom_elementary_succ, Nat.add_sub_cancel, add_comm]
  rw [blockProd_of_adapted hb hx ℓ had elementary_zero, map_prod,
    Finset.prod_congr rfl fun i _ => h i, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [blockProd_mapQ_span hb hx ℓ had hpos elementary_zero S, map_prod]
  exact prod_mul_prod_sdiff_eq Polynomial.X (fun k => Polynomial.C (elementary k)) ℓ S

omit [FiniteDimensional ℂ V] in
/-- A power of the transpose is the transpose of the power. -/
theorem dualMap_pow (a : End ℂ V) (k : ℕ) :
    (a.dualMap : End ℂ (Dual ℂ V)) ^ k = (a ^ k).dualMap := by
  induction k with
  | zero => exact LinearMap.dualMap_id.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ']
    exact LinearMap.dualMap_comp_dualMap _ _

omit [FiniteDimensional ℂ V] in
/-- The transpose of a nilpotent operator is nilpotent. -/
theorem isNilpotent_dualMap {a : End ℂ V} (ha : IsNilpotent a) :
    IsNilpotent (a.dualMap : End ℂ (Dual ℂ V)) := by
  obtain ⟨m, hm⟩ := ha
  refine ⟨m, ?_⟩
  rw [dualMap_pow, hm]
  ext φ v
  simp

/-- The transpose has the same blocks. -/
theorem blockProd_dualMap (g : ℕ → A) (a : End ℂ V) :
    blockProd g (a.dualMap : End ℂ (Dual ℂ V)) = blockProd g a := by
  have hker : ∀ (c : ℂ) (k : ℕ),
      finrank ℂ (LinearMap.ker (((a.dualMap : End ℂ (Dual ℂ V)) - c • 1) ^ k)) =
        finrank ℂ (LinearMap.ker ((a - c • 1) ^ k)) := fun c k => by
    have hsub : (a.dualMap : End ℂ (Dual ℂ V)) - c • 1 = (a - c • (1 : End ℂ V)).dualMap := by
      ext φ v
      simp
    rw [hsub, dualMap_pow]
    have h1 := ((a - c • (1 : End ℂ V)) ^ k).finrank_range_add_finrank_ker
    have h2 := (((a - c • (1 : End ℂ V)) ^ k).dualMap).finrank_range_add_finrank_ker
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h2
    omega
  simp only [blockProd, blocksAtLeast, hker, Subspace.dual_finrank_eq]

section Covectors

variable {y : κ → Dual ℂ V} (hy : LinearIndependent ℂ y)
  (hay : ∀ k, LinearMap.ker b.dualMap ⊓ LinearMap.range ((b.dualMap : End ℂ (Dual ℂ V)) ^ k) =
    Submodule.span ℂ (y '' {i | k < ℓ i}))

omit [FiniteDimensional ℂ V] [Fintype κ] [DecidableEq κ] in
include hay hpos in
/-- The common zeros of some of the covectors form a stable subspace. -/
theorem coannihilator_le_comap (T : Finset κ) :
    (Submodule.span ℂ (y '' (T : Set κ))).dualCoannihilator ≤
      (Submodule.span ℂ (y '' (T : Set κ))).dualCoannihilator.comap b := by
  intro v hv
  rw [Submodule.mem_comap, Submodule.mem_dualCoannihilator]
  intro φ hφ
  exact ((Submodule.mem_dualCoannihilator _).1 hv) _ (span_image_le_comap ℓ hay hpos T hφ)

include hb hy hay hpos in
/-- **On the common zeros of some of the covectors those blocks are one shorter.** -/
theorem blockProd_restrict_coannihilator {g : ℕ → A} (hg : g 0 = 1) (T : Finset κ) :
    blockProd g (b.restrict (coannihilator_le_comap ℓ hpos hay T)) =
      ∏ i, g (if i ∈ T then ℓ i - 1 else ℓ i) := by
  set K := Submodule.span ℂ (y '' (T : Set κ)) with hK
  set M := K.dualCoannihilator with hM
  have hb' := isNilpotent_dualMap hb
  have hker : LinearMap.ker M.subtype.dualMap = K := by
    rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, Submodule.range_subtype, hM,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  let e : (Dual ℂ V ⧸ K) ≃ₗ[ℂ] Dual ℂ M := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      (LinearMap.dualMap_surjective_of_injective M.injective_subtype))
  rw [← blockProd_mapQ_span hb' hy ℓ hay hpos hg T, ← blockProd_dualMap,
    blockProd_of_linearEquiv g e (a' := (b.restrict (coannihilator_le_comap ℓ hpos hay T)).dualMap)]
  intro q
  obtain ⟨φ, rfl⟩ := K.mkQ_surjective q
  ext v
  rfl

include hb hy hay hpos in
/-- **The product of the complete functions with one variable more.** -/
theorem C_blockProd_complete :
    Polynomial.C (blockProd (fun k => complete ℤ (k : ℤ)) b) =
      ∑ T : Finset κ, (-Polynomial.X) ^ T.card * shiftHom (blockProd (fun k => complete ℤ (k : ℤ))
        (b.restrict (coannihilator_le_comap ℓ hpos hay T))) := by
  classical
  have hb' := isNilpotent_dualMap hb
  have hg : (fun k : ℕ => complete ℤ (k : ℤ)) 0 = 1 := complete_zero
  have h : ∀ i, Polynomial.C (complete ℤ (ℓ i : ℤ)) =
      -Polynomial.X * shiftHom (complete ℤ ((ℓ i - 1 : ℕ) : ℤ)) +
        shiftHom (complete ℤ (ℓ i : ℤ)) := fun i => by
    obtain ⟨m, hm⟩ : ∃ m, ℓ i = m + 1 := ⟨ℓ i - 1, by have := hpos i; omega⟩
    rw [hm, Nat.add_sub_cancel, shiftHom_complete_succ]
    ring
  rw [← blockProd_dualMap (fun k => complete ℤ (k : ℤ)) b, blockProd_of_adapted hb' hy ℓ hay hg,
    map_prod,
    Finset.prod_congr rfl fun i _ => h i, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [blockProd_restrict_coannihilator hb ℓ hpos hy hay hg T, map_prod]
  exact prod_mul_prod_sdiff_eq (-Polynomial.X) (fun k => shiftHom (complete ℤ (k : ℤ))) ℓ T

end Covectors

end SkeinStructure.PlaneCurve

end
