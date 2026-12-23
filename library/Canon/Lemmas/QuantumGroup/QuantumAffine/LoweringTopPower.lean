/-
A power of a lowering mode sends the highest vector of the lowering words into the radical.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringTopSeries
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringQuotient
import Canon.Lemmas.QuantumAffine.RankOne.Deformation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Powers of a lowering mode on the highest vector

The words of one colour `i` are compared with a rank-one module for the same points: the pairs
obtained from the two highest vectors by the same lowering modes of `i` are stable under the
Cartan modes of `i`, and the raising modes shorten them.  More lowering modes than there are
points vanish on the rank-one side, so they give a vector in the radical.

## Main statements

* `LoweringWord.pow_lower_nil_mem_radical`.
-/

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module _root_.QuantumAffine.RankOne

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {wt : I → ℤ} {η : I → ℤ → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {e : Basis (List (I × ℤ)) ℂ V}
variable {i : I} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℂ}
variable (M : RankOneModule (qPow C q i : ℂ) x)

variable (e) in
/-- The pairs obtained from the two highest vectors by `n` equal lowering modes of `i`. -/
noncomputable def pairLayer : ℕ → Submodule ℂ (V × (Finset ι → ℂ))
  | 0 => Submodule.span ℂ {(e [], M.top)}
  | n + 1 => ⨆ l : ℤ, (pairLayer n).map ((lower e i l).prodMap (M.lower l))

/-- The modes of `φ^s` of the rank-one module. -/
noncomputable def rankOnePhi (s : ℤˣ) : ℕ → Module.End ℂ (Finset ι → ℂ) :=
  if s = 1 then M.plus else M.minus

/-- The series of the rank-one module at the highest vector are those of the points. -/
theorem plusSeries_empty (v : ℂˣ) (y : ι → ℂ) :
    plusSeries y (v : ℂ) ∅ = pointSeries v y 1 ∧ minusSeries y (v : ℂ) ∅ = pointSeries v y (-1) := by
  refine ⟨?_, ?_⟩
  · rw [plusSeries, pointSeries, weightValue, ratioSeries, Finset.prod_congr rfl
      fun r _ => if_neg (Finset.notMem_empty r), Finset.prod_const, Finset.card_univ]
    refine congrArg₂ (· * ·) ?_ ?_
    · simp
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [geometricSeries, zeroPoint, if_neg (Finset.notMem_empty r)]
      simp [zpow_neg]
  · rw [minusSeries, pointSeries, weightValue, ratioSeries, Finset.prod_congr rfl
      fun r _ => if_neg (Finset.notMem_empty r), Finset.prod_const, Finset.card_univ]
    refine congrArg₂ (· * ·) ?_ ?_
    · simp
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [geometricSeries, zeroPoint, if_neg (Finset.notMem_empty r)]
      simp [mul_comm]

/-- The recursion of the `φ`'s on the words. -/
theorem natCast_smul_cartan (s : ℤˣ) (j : I) (m : ℕ) :
    (m : ℂ) • cartan C q wt η e s j ((s : ℤ) * m) = ∑ t ∈ Finset.range m,
      (((s : ℤ) : ℂ) * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) * (t + 1 : ℕ)) •
        (imag C q η e j ((s : ℤ) * (t + 1 : ℕ)) *
          cartan C q wt η e s j ((s : ℤ) * (m - 1 - t : ℕ))) := by
  have hsn : ∀ n : ℕ, (s : ℤ) * ((s : ℤ) * n) = n := fun n => by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have hG : ∀ a b, Commute (PowerSeries.coeff a (imagSeries C q η e s j))
      (PowerSeries.coeff b (imagSeries C q η e s j)) := fun a b => by
    simp only [imagSeries, PowerSeries.coeff_mk]
    split_ifs
    exacts [Commute.zero_left _, Commute.zero_left _, Commute.zero_right _,
      ((imag_comm j j _ _).smul_left _).smul_right _]
  have hc : ∀ n : ℕ, cartan C q wt η e s j ((s : ℤ) * n) =
      kOp C q wt e s j * QuantumLoop.expCoeff ℂ (imagSeries C q η e s j) n := fun n => by
    rw [cartan, if_pos (by rw [hsn]; exact Int.natCast_nonneg n), hsn, Int.toNat_natCast]
  rw [hc, ← mul_smul_comm, QuantumLoop.natCast_smul_expCoeff (by simp [imagSeries]) hG,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hc, imagSeries, PowerSeries.coeff_mk, if_neg t.succ_ne_zero, ← mul_assoc (imag C q η e j _),
    ← (kOp_imag_comm s j j _).eq]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  ring

/-- The recursion of the `φ`'s on the rank-one module. -/
theorem natCast_smul_rankOnePhi (s : ℤˣ) (m : ℕ) :
    (m : ℂ) • rankOnePhi M s m = ∑ t ∈ Finset.range m,
      (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * (t + 1 : ℕ)) •
        (M.imag ((s : ℤ) * (t + 1 : ℕ)) * rankOnePhi M s (m - 1 - t)) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa [rankOnePhi, Units.val_inv_eq_inv_val] using M.relations.natCast_smul_plus m
  · simpa [rankOnePhi, Units.val_inv_eq_inv_val, neg_mul, neg_sub] using
      M.relations.natCast_smul_minus m

variable {M}

/-- Lowering raises the layer. -/
theorem prodMap_lower_mem (l : ℤ) {n : ℕ} {z : V × (Finset ι → ℂ)} (hz : z ∈ pairLayer e M n) :
    (lower e i l).prodMap (M.lower l) z ∈ pairLayer e M (n + 1) :=
  le_iSup (fun l => (pairLayer e M n).map ((lower e i l).prodMap (M.lower l))) l
    (Submodule.mem_map_of_mem hz)

/-- A pair of operators that passes the lowering modes keeps the layers. -/
theorem pairLayer_le_comap_succ {f : Module.End ℂ (V × (Finset ι → ℂ))} {n : ℕ}
    {N : Submodule ℂ (V × (Finset ι → ℂ))}
    (h : ∀ l, ∀ z ∈ pairLayer e M n, f ((lower e i l).prodMap (M.lower l) z) ∈ N) :
    pairLayer e M (n + 1) ≤ N.comap f :=
  iSup_le fun l => by
    rintro _ ⟨z, hz, rfl⟩
    exact h l z hz

/-- The first entries of a layer have no component at the empty word, beyond the layer zero. -/
theorem coord_nil_fst_eq_zero {n : ℕ} {z : V × (Finset ι → ℂ)} (hz : z ∈ pairLayer e M (n + 1)) :
    e.coord [] z.1 = 0 :=
  (iSup_le fun l => by
      rintro _ ⟨y, _, rfl⟩
      exact coord_nil_lower i l y.1 :
    pairLayer e M (n + 1) ≤ LinearMap.ker ((e.coord []).comp (LinearMap.fst ℂ V _))) hz

/-- The zero modes act on a layer by a scalar. -/
theorem exists_zero_mode_apply (hwt : wt i = Fintype.card ι) (n : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ pairLayer e M n,
      (kOp C q wt e 1 i).prodMap (M.plus 0) z = c • z := by
  induction n with
  | zero =>
    refine ⟨(qPow C q i : ℂ) ^ (Fintype.card ι : ℤ), zpow_ne_zero _ (Units.ne_zero _),
      fun z hz => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smul, smul_comm]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [hwt]
    · rw [LinearMap.prodMap_apply, M.plus_top, (plusSeries_empty (qPow C q i) x).1]
      simp [pointSeries, map_prod, -zpow_natCast]
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨((qPow C q i : ℂ) ^ 2)⁻¹ * c, mul_ne_zero (inv_ne_zero (pow_ne_zero _
      (Units.ne_zero _))) hc, fun z hz => ?_⟩
    refine sub_eq_zero.1 ((LinearMap.mem_ker
      (f := (kOp C q wt e 1 i).prodMap (M.plus 0) - (((qPow C q i : ℂ) ^ 2)⁻¹ * c) • 1)).1
        (pairLayer_le_comap_succ (N := ⊥) ?_ hz))
    intro l y hy
    have h1 := congrArg Prod.fst (h y hy)
    have h2 := congrArg Prod.snd (h y hy)
    simp only [LinearMap.prodMap_apply, Prod.smul_fst, Prod.smul_snd] at h1 h2
    rw [Submodule.mem_bot]
    refine Prod.ext ?_ ?_
    · have := LinearMap.congr_fun (kOp_mul_lower (C := C) (q := q) (wt := wt) (e := e) 1 i i l) y.1
      simp only [Module.End.mul_apply, LinearMap.smul_apply, h1, map_smul, C.cartan_diag] at this
      simp [this, smul_smul]
    · have := LinearMap.congr_fun (M.relations.plus_zero_lowering l) y.2
      simp only [Module.End.mul_apply, LinearMap.smul_apply, h2, map_smul] at this
      simp [this, smul_smul]

/-- The zero modes of either sign preserve a layer. -/
theorem zero_mode_mem (hwt : wt i = Fintype.card ι) (s : ℤˣ) {n : ℕ} {z : V × (Finset ι → ℂ)}
    (hz : z ∈ pairLayer e M n) :
    (kOp C q wt e s i).prodMap (rankOnePhi M s 0) z ∈ pairLayer e M n := by
  obtain ⟨c, hc, h⟩ := exists_zero_mode_apply (M := M) (e := e) hwt n
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [rankOnePhi, if_pos rfl, h z hz]
    exact Submodule.smul_mem _ c hz
  · have h' := congrArg ((kOp C q wt e (-1) i).prodMap (M.minus 0)) (h z hz)
    rw [map_smul, ← Module.End.mul_apply] at h'
    have hone : (kOp C q wt e (-1) i).prodMap (M.minus 0) * (kOp C q wt e 1 i).prodMap (M.plus 0) =
        (1 : Module.End ℂ (V × (Finset ι → ℂ))) := by
      refine LinearMap.ext fun y => Prod.ext ?_ ?_
      · simpa using LinearMap.congr_fun
          (kOp_mul_kOp_neg (C := C) (q := q) (wt := wt) (e := e) (-1) i) y.1
      · simpa using LinearMap.congr_fun M.relations.minus_zero_mul_plus_zero y.2
    rw [hone, Module.End.one_apply] at h'
    rw [rankOnePhi, if_neg (by decide)]
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    rwa [← h']

/-- The `h`'s preserve the layers. -/
theorem imag_pair_mem (hv : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    (hη : η i = pointImag (qPow C q i) x) (hwt : wt i = Fintype.card ι) :
    ∀ (n : ℕ) (r : ℤ), r ≠ 0 → ∀ z ∈ pairLayer e M n,
      (imag C q η e i r).prodMap (M.imag r) z ∈ pairLayer e M n := by
  intro n
  induction n with
  | zero =>
    have hz0 : (e [], M.top) ∈ pairLayer e M 0 := Submodule.mem_span_singleton_self _
    suffices key : ∀ (s : ℤˣ) (m : ℕ), m ≠ 0 →
        (imag C q η e i ((s : ℤ) * m)).prodMap (M.imag ((s : ℤ) * m)) (e [], M.top) ∈
          pairLayer e M 0 by
      intro r hr z hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_smul]
      refine Submodule.smul_mem _ a ?_
      rcases Int.natAbs_eq r with h | h
      · have := key 1 r.natAbs (by omega)
        rwa [Units.val_one, one_mul, ← h] at this
      · have := key (-1) r.natAbs (by omega)
        rwa [Units.val_neg, Units.val_one, neg_one_mul, ← h] at this
    intro s m
    have hE : ∀ t : ℕ, (cartan C q wt η e s i ((s : ℤ) * t)).prodMap (rankOnePhi M s t)
        (e [], M.top) = PowerSeries.coeff t (pointSeries (qPow C q i) x s) • (e [], M.top) :=
      fun t => by
        refine Prod.ext (cartan_point_nil hη hwt s t) ?_
        obtain ⟨hp, hm⟩ := plusSeries_empty (qPow C q i) x
        rcases Int.units_eq_one_or s with rfl | rfl
        · simp [rankOnePhi, M.plus_top, hp]
        · simp [rankOnePhi, M.minus_top, hm]
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have h1 := LinearMap.congr_fun (natCast_smul_cartan (C := C) (q := q) (wt := wt) (η := η)
        (e := e) s i (m + 1)) (e [])
      have h2 := LinearMap.congr_fun (natCast_smul_rankOnePhi M s (m + 1)) M.top
      have h12 : ((m + 1 : ℕ) : ℂ) • (cartan C q wt η e s i ((s : ℤ) * (m + 1 : ℕ))).prodMap
            (rankOnePhi M s (m + 1)) (e [], M.top) = ∑ t ∈ Finset.range (m + 1),
          (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * (t + 1 : ℕ)) •
            (imag C q η e i ((s : ℤ) * (t + 1 : ℕ))).prodMap (M.imag ((s : ℤ) * (t + 1 : ℕ)))
              ((cartan C q wt η e s i ((s : ℤ) * (m + 1 - 1 - t : ℕ))).prodMap
                (rankOnePhi M s (m + 1 - 1 - t)) (e [], M.top)) := by
        refine Prod.ext ?_ ?_
        · simpa [Prod.fst_sum] using h1
        · simpa [Prod.snd_sum] using h2
      rw [hE, Finset.sum_range_succ] at h12
      simp only [hE, map_smul] at h12
      have hlast : (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * (m + 1 : ℕ)) *
          PowerSeries.coeff (m + 1 - 1 - m) (pointSeries (qPow C q i) x s) ≠ 0 := by
        rw [show m + 1 - 1 - m = 0 by omega]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) hv)
          (Nat.cast_ne_zero.2 m.succ_ne_zero)) ?_
        simp [pointSeries, map_prod, zpow_ne_zero]
      refine (Submodule.smul_mem_iff _ hlast).1 ?_
      rw [mul_smul, eq_sub_of_add_eq' h12.symm]
      refine sub_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz0)) (sum_mem fun t ht => ?_)
      rw [Finset.mem_range] at ht
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ih (t + 1) (by omega) t.succ_ne_zero))
  | succ n ih =>
    intro r hr z hz
    refine (pairLayer_le_comap_succ (N := pairLayer e M (n + 1)) ?_) hz
    intro l y hy
    have hcoef : ((((qPow C q i : ℂ)) ^ 2) ^ r - (((qPow C q i : ℂ) ^ 2)⁻¹) ^ r) /
        (((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) * r) = imagCoeff C q i i r := by
      have hq := sub_inv_mul_qInt (qPow C q i) (r * 2)
      simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val] at hq hv
      rw [imagCoeff, C.cartan_diag, inv_zpow, ← zpow_ofNat (qPow C q i : ℂ) 2, ← zpow_mul,
        ← zpow_neg, div_eq_iff (mul_ne_zero hv (Int.cast_ne_zero.2 hr))]
      rw [show (2 : ℤ) * r = r * 2 by ring, ← hq]
      field_simp
    have h1 := LinearMap.congr_fun (imag_mul_lower (C := C) (q := q) (η := η) (e := e) i i r l) y.1
    have h2 := LinearMap.congr_fun (M.relations.imag_lowering r l hr) y.2
    rw [hcoef] at h2
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, neg_smul,
      LinearMap.neg_apply] at h1 h2
    have h : (imag C q η e i r).prodMap (M.imag r) ((lower e i l).prodMap (M.lower l) y) =
        (lower e i l).prodMap (M.lower l) ((imag C q η e i r).prodMap (M.imag r) y) -
          imagCoeff C q i i r • (lower e i (l + r)).prodMap (M.lower (l + r)) y := by
      refine Prod.ext (by simpa using h1) ?_
      simp only [LinearMap.prodMap_apply, Prod.snd_sub, Prod.smul_snd]
      linear_combination (norm := module) h2
    rw [h]
    exact sub_mem (prodMap_lower_mem l (ih r hr y hy))
      (Submodule.smul_mem _ _ (prodMap_lower_mem _ hy))

/-- The `φ`'s preserve the layers. -/
theorem cartan_pair_mem (hv : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    (hη : η i = pointImag (qPow C q i) x) (hwt : wt i = Fintype.card ι) (s : ℤˣ) (m : ℕ) {n : ℕ}
    {z : V × (Finset ι → ℂ)} (hz : z ∈ pairLayer e M n) :
    (cartan C q wt η e s i ((s : ℤ) * m)).prodMap (rankOnePhi M s m) z ∈ pairLayer e M n := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simpa [cartan_zero] using zero_mode_mem hwt s hz
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m.succ_ne_zero :
      ((m + 1 : ℕ) : ℂ) ≠ 0)).1 ?_
    have h1 := LinearMap.congr_fun (natCast_smul_cartan (C := C) (q := q) (wt := wt) (η := η)
      (e := e) s i (m + 1)) z.1
    have h2 := LinearMap.congr_fun (natCast_smul_rankOnePhi M s (m + 1)) z.2
    have h12 : ((m + 1 : ℕ) : ℂ) • (cartan C q wt η e s i ((s : ℤ) * (m + 1 : ℕ))).prodMap
          (rankOnePhi M s (m + 1)) z = ∑ t ∈ Finset.range (m + 1),
        (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * (t + 1 : ℕ)) •
          (imag C q η e i ((s : ℤ) * (t + 1 : ℕ))).prodMap (M.imag ((s : ℤ) * (t + 1 : ℕ)))
            ((cartan C q wt η e s i ((s : ℤ) * (m + 1 - 1 - t : ℕ))).prodMap
              (rankOnePhi M s (m + 1 - 1 - t)) z) := by
      refine Prod.ext ?_ ?_
      · simpa [Prod.fst_sum] using h1
      · simpa [Prod.snd_sum] using h2
    rw [h12]
    refine sum_mem fun t ht => Submodule.smul_mem _ _ (imag_pair_mem hv hη hwt _ _
      (mul_ne_zero s.ne_zero (by omega)) _ (ih _ ?_))
    rw [Finset.mem_range] at ht
    omega

variable [DecidableEq I]

/-- The raising modes shorten the layers. -/
theorem raise_pair_mem (hv : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    (hη : η i = pointImag (qPow C q i) x) (hwt : wt i = Fintype.card ι) (a : ℤ) :
    ∀ (n : ℕ), ∀ z ∈ pairLayer e M n, (raise C q wt η e i a).prodMap (M.raise a) z ∈
      if n = 0 then (⊥ : Submodule ℂ (V × (Finset ι → ℂ))) else pairLayer e M (n - 1) := by
  intro n
  induction n with
  | zero =>
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [if_pos rfl, map_smul, LinearMap.prodMap_apply, raise_basis_nil, M.raise_top]
    exact Submodule.smul_mem _ c (zero_mem _)
  | succ n ih =>
    intro z hz
    rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel]
    refine (pairLayer_le_comap_succ (N := pairLayer e M n) ?_) hz
    intro l y hy
    have h1 := LinearMap.congr_fun (raise_mul_lower (C := C) (q := q) (wt := wt) (η := η) (e := e)
      i i a l) y.1
    have h2 := LinearMap.congr_fun (M.relations.commutator a l) y.2
    rw [← Units.val_inv_eq_inv_val] at h2
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, if_true,
      LinearMap.smul_apply] at h1 h2
    have h : (raise C q wt η e i a).prodMap (M.raise a) ((lower e i l).prodMap (M.lower l) y) =
        (lower e i l).prodMap (M.lower l) ((raise C q wt η e i a).prodMap (M.raise a) y) +
          ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((cartan C q wt η e 1 i (a + l)).prodMap
              (if 0 ≤ a + l then M.plus (a + l).toNat else 0) y -
            (cartan C q wt η e (-1) i (a + l)).prodMap
              (if a + l ≤ 0 then M.minus (-(a + l)).toNat else 0) y) := by
      refine Prod.ext ?_ ?_
      · simpa [psi] using h1
      · simp only [LinearMap.prodMap_apply, Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
        linear_combination (norm := module) h2
    rw [h]
    refine add_mem ?_ (Submodule.smul_mem _ _ (sub_mem ?_ ?_))
    · rcases n with _ | n
      · have h0 := ih y hy
        rw [if_pos rfl, Submodule.mem_bot] at h0
        rw [h0, map_zero]
        exact zero_mem _
      · have h0 := ih y hy
        rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel] at h0
        exact prodMap_lower_mem l h0
    · split_ifs with hb
      · have := cartan_pair_mem hv hη hwt 1 (a + l).toNat hy
        rwa [Units.val_one, one_mul, Int.toNat_of_nonneg hb, rankOnePhi, if_pos rfl] at this
      · simp [cartan, hb]
    · split_ifs with hb
      · have := cartan_pair_mem hv hη hwt (-1) (-(a + l)).toNat hy
        rwa [Units.val_neg, Units.val_one, neg_one_mul, Int.toNat_of_nonneg (by omega), neg_neg,
          rankOnePhi, if_neg (by decide)] at this
      · rw [cartan, if_neg (by rw [Units.val_neg, Units.val_one]; omega)]
        simp

/-- Raising modes of other colours kill the first entries. -/
theorem raise_fst_eq_zero {p : I} (hp : p ≠ i) (a : ℤ) :
    ∀ (n : ℕ), ∀ z ∈ pairLayer e M n, raise C q wt η e p a z.1 = 0 := by
  intro n
  induction n with
  | zero =>
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    simp
  | succ n ih =>
    intro z hz
    refine (Submodule.mem_bot ℂ).1 ((iSup_le fun l => ?_ : pairLayer e M (n + 1) ≤
      (⊥ : Submodule ℂ V).comap ((raise C q wt η e p a).comp (LinearMap.fst ℂ V _))) hz)
    rintro _ ⟨y, hy, rfl⟩
    have h := LinearMap.congr_fun (raise_mul_lower (C := C) (q := q) (wt := wt) (η := η) (e := e)
      p i a l) y.1
    simp only [Module.End.mul_apply, ih y hy, map_zero, if_neg hp, add_zero] at h
    simpa using h

/-- **More lowering modes than points send the highest vector into the radical.** -/
theorem pow_lower_nil_mem_radical (hv : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    (hη : η i = pointImag (qPow C q i) x) (hwt : wt i = Fintype.card ι) (hx : ∀ j, x j ≠ 0)
    {N : ℕ} (hN : Fintype.card ι < N) :
    (lower e i 0 ^ N) (e []) ∈ radical C q wt η e := by
  obtain ⟨M⟩ := exists_rankOneModule (q := (qPow C q i : ℂ)) (Units.ne_zero _)
    (by rwa [Units.val_inv_eq_inv_val] at hv) x hx
  have key : ∀ (s : List (I × ℤ)) (n : ℕ) (z : V × (Finset ι → ℂ)), z ∈ pairLayer e M n →
      z.2 = 0 → e.coord [] (QuantumLoop.raisingString (raise C q wt η e) s z.1) = 0 := by
    intro s
    induction s using List.reverseRecOn with
    | nil =>
      intro n z hz h2
      rcases n with _ | n
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [Prod.smul_snd, smul_eq_zero] at h2
        simp [QuantumLoop.raisingString, h2.resolve_right M.top_ne_zero]
      · simpa [QuantumLoop.raisingString] using coord_nil_fst_eq_zero hz
    | append_singleton s a ih =>
      intro n z hz h2
      rw [QuantumLoop.raisingString, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Module.End.mul_apply]
      by_cases hp : a.1 = i
      · have h := raise_pair_mem hv hη hwt a.2 n z hz
        rcases n with _ | n
        · rw [if_pos rfl, Submodule.mem_bot, LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
          rw [hp, h.1, map_zero, map_zero]
        · rw [if_neg n.succ_ne_zero, Nat.add_sub_cancel] at h
          rw [hp]
          exact ih n _ h (by simp [h2])
      · rw [raise_fst_eq_zero hp a.2 n z hz, map_zero, map_zero]
  have hpow : ∀ k : ℕ, ((lower e i 0 ^ k) (e []), (M.lower 0 ^ k) M.top) ∈ pairLayer e M k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
      exact Submodule.mem_span_singleton_self _
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      have h := prodMap_lower_mem (e := e) (M := M) 0 ih
      rwa [LinearMap.prodMap_apply] at h
  refine mem_radical.2 fun s => key s N _ (hpow N) ?_
  have h := M.lower_prod_eq_zero (List.replicate N 0) (by rwa [List.length_replicate])
  rw [List.map_replicate, List.prod_replicate] at h
  simp [h]

end LoweringWord

end QuantumAffine

end QuantumGroup
