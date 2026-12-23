import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Cell
import Canon.Lemmas.SatakeTheory.Completion.Complete
import Canon.Lemmas.SatakeTheory.Completion.PowerSeries

/-!
# Strict sums of series in a commutative dg algebra

Series in the powers of a function `T` on a commutative dg algebra have strict sums when every
sequence `b` of elements of one degree is `b m = c m - T c (m + 1)` for exactly one sequence `c`.
This holds for the variable of an algebra of power series and passes to further power series and
to extensions by an odd cell.  A function that differs from `T` by a boundary then has sums of
series in homology.

## Main definitions and results

* `SatakeTheory.SumsStrictly A T`: series in the powers of `T` have strict sums.
* `SatakeTheory.sumsStrictly_seriesVar`, `SatakeTheory.SumsStrictly.series`,
  `SatakeTheory.SumsStrictly.oddCell`: the variable, and the two extensions.
* `SatakeTheory.SumsStrictly.sumsCycles`: sums in homology.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- Series in the powers of `T` have unique sums in the algebra itself. -/
structure SumsStrictly (A : CommDGAlgCat.{u} k) (T : zeroCycles A) : Prop where
  exists_sum {n : ℤ} (b : ℕ → A.obj.carrier) (hb : ∀ m, b m ∈ A.obj.deg n) :
    ∃ c : ℕ → A.obj.carrier, (∀ m, c m ∈ A.obj.deg n) ∧ ∀ m, c m = b m + T.1 * c (m + 1)
  eq_zero (c : ℕ → A.obj.carrier) (hc : ∀ m, c m = T.1 * c (m + 1)) (m : ℕ) : c m = 0

variable {R : CommDGAlgCat.{u} k}

variable (R) in
/-- Power series have strict sums for the variable. -/
theorem sumsStrictly_seriesVar : SumsStrictly (seriesAlgebra R) (seriesVar R) where
  exists_sum {n} b hb := by
    choose c hc hcl using fun m : ℕ => exists_series (R := R) (n := n)
      (fun l => ∑ i ∈ Finset.range (l + 1), seriesEntry R (l - i) (b (m + i)))
      fun l => sum_mem fun i _ => mem_deg_seriesAlgebra.1 (hb (m + i)) (l - i)
    refine ⟨c, hc, fun m => seriesEntry_ext fun l => ?_⟩
    rw [map_add, hcl]
    rcases l with _ | l
    · rw [seriesEntry_zero_var_mul, Finset.sum_range_one, add_zero, add_zero]
    · rw [seriesEntry_succ_var_mul, hcl, Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
      rw [Nat.add_sub_add_right, add_assoc, add_comm 1 i]
  eq_zero c hc m := by
    refine seriesEntry_ext fun l => ?_
    rw [map_zero]
    induction l generalizing m with
    | zero => rw [hc, seriesEntry_zero_var_mul]
    | succ l ih => rw [hc, seriesEntry_succ_var_mul, ih]

namespace SumsStrictly

variable {T : zeroCycles R}

/-- Strict sums pass to power series. -/
theorem series (h : SumsStrictly R T) :
    SumsStrictly (seriesAlgebra R) (zeroCyclesMap (seriesIncl R) T) where
  exists_sum {n} b hb := by
    choose c hc hcl using fun l : ℕ => h.exists_sum (fun m => seriesEntry R l (b m)) fun m =>
      mem_deg_seriesAlgebra.1 (hb m) l
    choose s hs hsl using fun m : ℕ => exists_series (R := R) (n := n) (fun l => c l m)
      fun l => hc l m
    refine ⟨s, hs, fun m => seriesEntry_ext fun l => ?_⟩
    refine (hsl m l).trans ((hcl l m).trans ?_)
    rw [map_add, ← hsl]
    exact congrArg _ (seriesEntry_incl_mul l T.1 _).symm
  eq_zero c hc m := seriesEntry_ext fun l => by
    rw [map_zero]
    refine h.eq_zero (fun m => seriesEntry R l (c m)) (fun m => ?_) m
    exact (congrArg (seriesEntry R l) (hc m)).trans (seriesEntry_incl_mul l T.1 _)

/-- Strict sums pass to extensions by an odd cell. -/
theorem oddCell {A : CommDGAlgCat.{u} k} {φ : R ⟶ A} {f : R.obj.carrier} {e : A.obj.carrier}
    (hφ : IsOddCell φ.hom f e) (h : SumsStrictly R T) : SumsStrictly A (zeroCyclesMap φ T) := by
  have h₁ (c : A.obj.carrier) : hφ.fst ((zeroCyclesMap φ T).1 * c) = T.1 * hφ.fst c :=
    (hφ.fst_mul _ c).trans (congrArg (· * _) (hφ.fst_map T.1))
  have h₂ (c : A.obj.carrier) : hφ.snd ((zeroCyclesMap φ T).1 * c) = T.1 * hφ.snd c := by
    refine (hφ.snd_mul _ c).trans ?_
    rw [show hφ.snd (zeroCyclesMap φ T).1 = 0 from hφ.snd_map T.1,
      show hφ.fst (zeroCyclesMap φ T).1 = T.1 from hφ.fst_map T.1, zero_mul, zero_add,
      Twist.twist_apply T.2.1, Int.negOnePow_zero, Units.val_one, one_smul]
  refine ⟨fun {n} b hb => ?_, fun c hc m => hφ.ext ?_ ?_⟩
  · obtain ⟨p, hp, hpm⟩ := h.exists_sum (fun m => hφ.fst (b m)) fun m => hφ.fst_mem (hb m)
    obtain ⟨q, hq, hqm⟩ := h.exists_sum (fun m => hφ.snd (b m)) fun m => hφ.snd_mem (hb m)
    refine ⟨fun m => φ.hom.toAlgHom (p m) + e * φ.hom.toAlgHom (q m), fun m => add_mem
      (φ.hom.map_mem (hp m)) ?_, fun m => hφ.ext ?_ ?_⟩
    · have := SetLike.mul_mem_graded hφ.gen_mem (φ.hom.map_mem (hq m))
      rwa [add_sub_cancel] at this
    · exact (hφ.fst_apply _ _).trans ((hpm m).trans ((map_add hφ.fst _ _).trans
        (congrArg (_ + ·) ((h₁ _).trans (congrArg (T.1 * ·) (hφ.fst_apply _ _))))).symm)
    · exact (hφ.snd_apply _ _).trans ((hqm m).trans ((map_add hφ.snd _ _).trans
        (congrArg (_ + ·) ((h₂ _).trans (congrArg (T.1 * ·) (hφ.snd_apply _ _))))).symm)
  · rw [map_zero]
    exact h.eq_zero (fun m => hφ.fst (c m)) (fun m => (congrArg hφ.fst (hc m)).trans (h₁ _)) m
  · rw [map_zero]
    exact h.eq_zero (fun m => hφ.snd (c m)) (fun m => (congrArg hφ.snd (hc m)).trans (h₂ _)) m

/-- A function that differs by a boundary from one with strict sums has sums in homology. -/
theorem sumsCycles (h : SumsStrictly R T) {a : zeroCycles R} {e : R.obj.carrier}
    (he : e ∈ R.obj.deg 1) (hd : R.obj.d e = T.1 - a.1) (n : ℤ) : SumsCycles R a n := by
  have hT (x : R.obj.carrier) : R.obj.d (T.1 * x) = T.1 * R.obj.d x := by
    rw [R.obj.d_mul x T.2.1, T.2.2, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
  have key {x : R.obj.carrier} (hx : x ∈ homogeneousCycles R n) :
      T.1 * x - x * a.1 = R.obj.d (e * x) := by
    rw [R.obj.d_mul x he, hd, hx.2, mul_zero, smul_zero, add_zero, sub_mul,
      deg_zero_comm R a.2.1]
  have hmem {x : R.obj.carrier} (hx : x ∈ R.obj.deg n) : e * x ∈ R.obj.deg (n + 1) := by
    rw [add_comm]
    exact SetLike.mul_mem_graded he hx
  refine ⟨fun b => ?_, fun c hc m => ?_⟩
  · obtain ⟨c, hc, hcm⟩ := h.exists_sum (fun m => (b m).1) fun m => (b m).2.1
    have hdc : ∀ m, R.obj.d (c m) = 0 := h.eq_zero _ fun m => by
      rw [← hT, hcm m, map_add, (b m).2.2, zero_add]
    refine ⟨fun m => ⟨c m, hc m, hdc m⟩, fun m => ⟨e * c (m + 1), hmem (hc _), ?_⟩⟩
    show R.obj.d (e * c (m + 1)) = c m - ((b m).1 + c (m + 1) * a.1)
    rw [← key ⟨hc (m + 1), hdc (m + 1)⟩, hcm m]
    abel
  · choose z hz hdz using hc
    obtain ⟨w, hw, hwm⟩ := h.exists_sum (fun m => z m - e * (c (m + 1)).1) fun m =>
      sub_mem (hz m) (hmem (c (m + 1)).2.1)
    refine ⟨w m, hw m, ?_⟩
    refine (sub_eq_zero.1 (h.eq_zero (fun m => (c m).1 - R.obj.d (w m)) (fun m => ?_) m)).symm
    rw [mul_sub, ← hT, hwm m, map_add, map_sub, hdz, ← key (c (m + 1)).2]
    abel

end SumsStrictly

end SatakeTheory

end
