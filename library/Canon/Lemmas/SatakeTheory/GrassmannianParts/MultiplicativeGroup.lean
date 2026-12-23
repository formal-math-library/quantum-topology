import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.Lemmas.LanglandsStatement.Satake.LevelZeroCell
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The loops of the multiplicative group and their lattices

Every loop of the multiplicative group is a power of `t` times an arc. So in the realisation by
the standard character a loop of level `N` has the lattice of a power `t^m` with `|m| ≤ N`, and
different powers have different lattices.

## Main results

* `SatakeTheory.exists_eq_gmLoop_mul_arc`: a loop is a power of `t` times an arc.
* `SatakeTheory.exists_loopClosedPoint_eq`: its point is that of a power of `t`.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

variable (k : Type u) [Field k]

/-- The antipode inverts a character of the multiplicative group. -/
theorem antipode_laurentT (n : ℤ) :
    HopfAlgebra.antipode k (LaurentPolynomial.T n : LaurentPolynomial k) =
      LaurentPolynomial.T (-n) := by
  simp [LaurentPolynomial.T, AddMonoidAlgebra.antipode_single,
    -LaurentPolynomial.single_eq_C_mul_T]

/-- The realisation of the multiplicative group by its standard character. -/
def gmRealisation : MatrixRealisation k (LaurentPolynomial k) :=
  ⟨1, fun _ => 1, fun _ _ _ => LaurentPolynomial.T 1,
    fun _ => ⟨fun i j => by
        simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T],
      fun i j => by
        simp [LaurentPolynomial.T, Subsingleton.elim i j, -LaurentPolynomial.single_eq_C_mul_T]⟩,
    eq_top_iff.2 fun f _ => by
      induction f using LaurentPolynomial.induction_on' with
      | add p q hp hq => exact Subalgebra.add_mem _ (hp trivial) (hq trivial)
      | C_mul_T n a =>
        refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) ?_
        rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
        · rw [← mul_one (m : ℤ), ← LaurentPolynomial.T_pow]
          exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
        · rw [← mul_neg_one (m : ℤ), ← LaurentPolynomial.T_pow]
          exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _⟩

/-- The loop `t^m` of the multiplicative group. -/
def gmLoop (m : ℤ) : LoopGroup k (LaurentPolynomial k) k :=
  AffineGrassmannian.tPow k (LaurentPolynomial k)
    (AddMonoidAlgebra.mapDomainBialgHom k (m • AddMonoidHom.id ℤ))

/-- The loop `t^m` sends the character `n` to `t^(m n)`. -/
theorem gmLoop_T (m n : ℤ) :
    (gmLoop k m).val.ofConv (LaurentPolynomial.T n) = HahnSeries.single (m * n) (1 : k) := by
  simp [gmLoop, AffineGrassmannian.tPow, HopfAlgebra.Points.ofAlgHom, HopfAlgebra.universalPoint,
    HopfAlgebra.pointsMap, LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
    -LaurentPolynomial.single_eq_C_mul_T]
  rw [Algebra.smul_def]
  simp

/-- The loop `t^m` has every level from `|m|` on. -/
theorem isBounded_gmLoop {N : ℕ} {m : ℤ} (h : |m| ≤ N) :
    (gmRealisation k).IsBounded N (gmLoop k m) := fun _ _ _ n hn => by
  have := abs_le.1 h
  change ((gmLoop k m).val.ofConv (LaurentPolynomial.T 1)).coeff n = 0 ∧
    ((gmLoop k m).val.ofConv (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff n = 0
  rw [antipode_laurentT, gmLoop_T, gmLoop_T, HahnSeries.coeff_single_of_ne (by omega),
    HahnSeries.coeff_single_of_ne (by omega)]
  exact ⟨rfl, rfl⟩

/-- The window of `t^m` reaches the slot of degree `m` and nothing below it. -/
theorem window_gmLoop_ne {N : ℕ} {m m' : ℤ} (hm : |m| ≤ N) (hm' : m' ≤ N) (h : m < m') :
    (gmRealisation k).window N (gmLoop k m) (0 : Fin 1) ≠
      (gmRealisation k).window N (gmLoop k m') (0 : Fin 1) := fun he => by
  have := abs_le.1 hm
  let p : (gmRealisation k).Slots (0 : Fin 1) N :=
    ⟨((0 : Fin 1), ⟨(m + N).toNat, by omega⟩)⟩
  have hz : ∀ v ∈ (gmRealisation k).window N (gmLoop k m') (0 : Fin 1), v p = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨b, i⟩, rfl⟩ := hv
      change ((gmLoop k m').val.ofConv (LaurentPolynomial.T 1)).coeff _ = 0
      rw [gmLoop_T, HahnSeries.coeff_single_of_ne]
      have : (((p.down.2.1 : ℕ) : ℤ)) = m + N := Int.toNat_of_nonneg (by omega)
      omega
    | zero => rfl
    | add v w _ _ hv hw => simp [hv, hw]
    | smul c v _ hv => simp [hv]
  have h1 := hz (fun q => ((gmRealisation k).matrix (gmLoop k m) (0 : Fin 1) q.down.1
      (0 : Fin 1)).coeff ((q.down.2.1 : ℤ) - N - ((0 : ℕ) : ℤ))) (by
    rw [← he]
    exact Submodule.subset_span ⟨((0 : Fin 1), 0), rfl⟩)
  change ((gmLoop k m).val.ofConv (LaurentPolynomial.T 1)).coeff
    ((((m + N).toNat : ℕ) : ℤ) - N - ((0 : ℕ) : ℤ)) = 0 at h1
  rw [gmLoop_T, Int.toNat_of_nonneg (by omega)] at h1
  simp at h1

/-- Different powers of `t` of level `N` have different points. -/
theorem injOn_loopClosedPoint_gmLoop (N : ℕ) :
    Set.InjOn (fun m : ℤ => (gmRealisation k).loopClosedPoint N (gmLoop k m))
      (Set.Icc (-N : ℤ) N) := fun m hm m' hm' h => by
  have hw := (gmRealisation k).loopClosedPoint_eq_iff_window_eq.1 h (0 : Fin 1)
  rcases lt_trichotomy m m' with hlt | he | hlt
  · exact absurd hw (window_gmLoop_ne k (abs_le.2 hm) hm'.2 hlt)
  · exact he
  · exact absurd hw.symm (window_gmLoop_ne k (abs_le.2 hm') hm.2 hlt)

variable {k}

/-- The value of a loop of the multiplicative group at the inverse coordinate. -/
theorem loop_T_neg_one (g : LoopGroup k (LaurentPolynomial k) k) :
    g.val.ofConv (LaurentPolynomial.T (-1)) = (g.val.ofConv (LaurentPolynomial.T 1))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]

/-- The value of a loop of the multiplicative group at the coordinate is not zero. -/
theorem loop_T_one_ne_zero (g : LoopGroup k (LaurentPolynomial k) k) :
    g.val.ofConv (LaurentPolynomial.T 1) ≠ 0 := fun h => by
  have h1 : g.val.ofConv (LaurentPolynomial.T (-1)) * g.val.ofConv (LaurentPolynomial.T 1) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- Loops of the multiplicative group multiply as their values at the coordinate. -/
theorem loop_mul_T_one (g h : LoopGroup k (LaurentPolynomial k) k) :
    (g * h).val.ofConv (LaurentPolynomial.T 1) =
      g.val.ofConv (LaurentPolynomial.T 1) * h.val.ofConv (LaurentPolynomial.T 1) :=
  (congrFun (congrFun ((gmRealisation k).matrix_mul (0 : Fin 1) g h) (0 : Fin 1))
    (0 : Fin 1)).trans (Matrix.mul_apply.trans (Fintype.sum_unique (ι := Fin 1) _))

/-- A Laurent series divided by a power of `t` of at most its order has no terms of negative
degree. -/
theorem coeff_single_mul_eq_zero {u : LaurentSeries k} {m n : ℤ} (hm : m ≤ u.order) (hn : n < 0) :
    (HahnSeries.single (-m) (1 : k) * u).coeff n = 0 := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := u) (a := n + m) (b := -m)
  rw [add_neg_cancel_right] at h
  rw [h, one_mul]
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- The order of the inverse of a Laurent series. -/
theorem order_inv {u : LaurentSeries k} (hu : u ≠ 0) : u⁻¹.order = -u.order := by
  have h := HahnSeries.order_mul hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, HahnSeries.order_one] at h
  omega

/-- **Every loop of the multiplicative group is a power of `t` times an arc**, the exponent being
the order of its value at the coordinate. -/
theorem exists_eq_gmLoop_mul_arc (g : LoopGroup k (LaurentPolynomial k) k) :
    ∃ η : ArcGroup k (LaurentPolynomial k) k,
      g = gmLoop k (g.val.ofConv (LaurentPolynomial.T 1)).order *
        ArcGroup.toLoopGroup k (LaurentPolynomial k) k η := by
  set u := g.val.ofConv (LaurentPolynomial.T 1) with hu
  have hu0 : u ≠ 0 := loop_T_one_ne_zero g
  set x := (gmLoop k u.order)⁻¹ * g with hx
  have hgx : g = gmLoop k u.order * x := by rw [hx, mul_inv_cancel_left]
  have hs : HahnSeries.single (-u.order) (1 : k) * HahnSeries.single u.order (1 : k) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul]
    rfl
  have hux : u = HahnSeries.single u.order (1 : k) * x.val.ofConv (LaurentPolynomial.T 1) := by
    conv_lhs => rw [hu, hgx, loop_mul_T_one, gmLoop_T, mul_one]
  have hxu : x.val.ofConv (LaurentPolynomial.T 1) =
      HahnSeries.single (-u.order) (1 : k) * u := by
    rw [← one_mul (x.val.ofConv _), ← hs, mul_assoc, ← hux]
  have hxi : (HahnSeries.single (-u.order) (1 : k) * u)⁻¹ =
      HahnSeries.single (-(-u.order)) (1 : k) * u⁻¹ := by
    rw [mul_inv, neg_neg, ← eq_inv_of_mul_eq_one_right hs]
  have hb : (gmRealisation k).IsBounded 0 x := fun _ _ _ n hn => by
    change (x.val.ofConv (LaurentPolynomial.T 1)).coeff n = 0 ∧
      (x.val.ofConv (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff n = 0
    have hn : n < 0 := by simpa using hn
    rw [antipode_laurentT, loop_T_neg_one, hxu, hxi]
    exact ⟨coeff_single_mul_eq_zero le_rfl hn, coeff_single_mul_eq_zero (order_inv hu0).ge hn⟩
  obtain ⟨η, hη⟩ := (gmRealisation k).mem_range_of_isBounded_zero hb
  exact ⟨η, hgx.trans (congrArg _ hη.symm)⟩

/-- A loop of level `N` has order at most `N` in absolute value. -/
theorem abs_order_le_of_isBounded {N : ℕ} {g : LoopGroup k (LaurentPolynomial k) k}
    (hg : (gmRealisation k).IsBounded N g) :
    |(g.val.ofConv (LaurentPolynomial.T 1)).order| ≤ N := by
  have hu0 := loop_T_one_ne_zero g
  have hle : ∀ u : LaurentSeries k, u ≠ 0 → (∀ n : ℤ, n < -N → u.coeff n = 0) →
      -(N : ℤ) ≤ u.order :=
    fun _ hu h => not_lt.1 fun hlt => hu (HahnSeries.coeff_order_eq_zero.1 (h _ hlt))
  have h1 := hle _ hu0 fun n hn => (hg (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) n hn).1
  have h2 := hle _ (inv_ne_zero hu0) fun n hn => by
    have h := (hg (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) n hn).2
    change (g.val.ofConv (HopfAlgebra.antipode k (LaurentPolynomial.T 1))).coeff n = 0 at h
    rwa [antipode_laurentT, loop_T_neg_one] at h
  rw [order_inv hu0] at h2
  exact abs_le.2 ⟨h1, by omega⟩

/-- **The lattice of a loop of level `N` of the multiplicative group is that of a power `t^m` with
`|m| ≤ N`.** -/
theorem exists_loopClosedPoint_eq {N : ℕ} {g : LoopGroup k (LaurentPolynomial k) k}
    (hg : (gmRealisation k).IsBounded N g) (M : ℕ) (hM : N ≤ M) : ∃ m : ℤ, |m| ≤ N ∧
      (gmRealisation k).loopClosedPoint M g = (gmRealisation k).loopClosedPoint M (gmLoop k m) := by
  have hle := abs_order_le_of_isBounded hg
  refine ⟨_, hle, ?_⟩
  obtain ⟨η, hη⟩ := exists_eq_gmLoop_mul_arc g
  refine (gmRealisation k).loopClosedPoint_eq_iff_window_eq.2 fun j => ?_
  conv_lhs => rw [hη]
  exact (gmRealisation k).window_mul_arc M j (((gmRealisation k).isBounded_iff M).1
    (isBounded_gmLoop k (hle.trans (by exact_mod_cast hM))) j).1 η

end SatakeTheory

end
