import Canon.Lemmas.LanglandsStatement.Satake.ArcWindow
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChangeJet
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJetMatrix

/-!
# Jets and windows of loops

The matrix of the jet of a map of formal discs and an arc carries the window of a loop without terms
below degree `-N` to that of the arc times the image of the loop.

## Main results

* `LanglandsStatement.MatrixRealisation.coeff_jet_act`: the action on vectors of Laurent series.
* `LanglandsStatement.MatrixRealisation.window_arc_mul_loops`: the action on windows.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel.DiscChange

variable {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k} (c : DiscChange R S)

/-- The powers of the variable go to those of its image. -/
theorem laurent_single_one (m : ℤ) : c.laurent (HahnSeries.single m 1) =
    HahnSeries.single m 1 * LaurentSeries.ofPowerSeriesAlgHom k S (c.factor ^ m).val := by
  let φ : Multiplicative ℤ →* (S : Type u)⸨X⸩ :=
    { toFun m := c.laurent (HahnSeries.single m.toAdd 1)
      map_one' := by simp
      map_mul' a b := by rw [← map_mul, HahnSeries.single_mul_single, one_mul, toAdd_mul] }
  let ψ : Multiplicative ℤ →* (S : Type u)⸨X⸩ :=
    { toFun m := HahnSeries.single m.toAdd 1 *
        LaurentSeries.ofPowerSeriesAlgHom k S (c.factor ^ m.toAdd).val
      map_one' := by simp
      map_mul' a b := by
        rw [mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul, ← map_mul, ← Units.val_mul,
          ← zpow_add, toAdd_mul] }
  have h : φ = ψ := MonoidHom.ext_mint <| by
    have h := c.laurent_ofPowerSeries PowerSeries.X
    rw [c.disc_X, map_mul] at h
    simpa [φ, ψ, LaurentSeries.ofPowerSeriesAlgHom] using h
  exact DFunLike.congr_fun h (Multiplicative.ofAdd m)

end SatakeTheory.OneLabel.DiscChange

namespace LanglandsStatement.MatrixRealisation

open SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (j : Fin ρ.count)

theorem coeff_single_mul_ofPowerSeries {R : Type u} [CommRing R] [Algebra k R] (f : R⟦X⟧) (n : ℕ) :
    (HahnSeries.single (-(N : ℤ)) 1 * LaurentSeries.ofPowerSeriesAlgHom k R f).coeff
      ((n : ℤ) - N) = PowerSeries.coeff n f := by
  rw [sub_eq_add_neg, HahnSeries.coeff_single_mul_add, one_mul]
  exact HahnSeries.ofPowerSeries_apply_coeff f n

/-- A Laurent series without terms below degree `-N` is a power series times `T ^ (-N)`. -/
theorem eq_single_mul_ofPowerSeries {R : Type u} [CommRing R] [Algebra k R] {y : R⸨X⸩}
    (hy : ∀ e < -(N : ℤ), y.coeff e = 0) : y = HahnSeries.single (-(N : ℤ)) 1 *
      LaurentSeries.ofPowerSeriesAlgHom k R (PowerSeries.mk fun n => y.coeff ((n : ℤ) - N)) := by
  ext e
  rcases lt_or_ge e (-(N : ℤ)) with he | he
  · rw [hy e he, mul_comm]
    exact (LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _
      (fun d hd => HahnSeries.coeff_single_of_ne hd.ne) he).symm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e + N by omega)
    obtain rfl : e = (n : ℤ) - N := by omega
    rw [coeff_single_mul_ofPowerSeries, PowerSeries.coeff_mk]

variable {R S : CommAlgCat.{u} k} (c : DiscChange R S)

/-- **The action of a jet on vectors of Laurent series.** -/
theorem coeff_jet_act (a : ArcGroup k H S) {y : Fin (ρ.size j) → (R : Type u)⸨X⸩}
    (hy : ∀ b, ∀ e < -(N : ℤ), (y b).coeff e = 0) (q : ρ.Slots j N) :
    (∑ b, LaurentSeries.ofPowerSeriesAlgHom k S (a.val.ofConv (ρ.coeff j q.down.1 b)) *
        c.laurent (y b)).coeff ((q.down.2.1 : ℤ) - N) =
      Matrix.vecMul (fun p => c.base.hom ((y p.down.1).coeff ((p.down.2.1 : ℤ) - N)))
        (ρ.discJetMatrix N j (c.jet (2 * N) a)) q := by
  let z : Fin (ρ.size j) → (R : Type u)⟦X⟧ := fun b =>
    PowerSeries.mk fun n => (y b).coeff ((n : ℤ) - N)
  have hz (b) : LaurentSeries.ofPowerSeriesAlgHom k S (a.val.ofConv (ρ.coeff j q.down.1 b)) *
      c.laurent (y b) = HahnSeries.single (-(N : ℤ)) 1 * LaurentSeries.ofPowerSeriesAlgHom k S
        (c.disc (z b) * (c.factor ^ (-(N : ℤ))).val * a.val.ofConv (ρ.coeff j q.down.1 b)) := by
    rw [eq_single_mul_ofPowerSeries (k := k) N (hy b), map_mul, c.laurent_single_one,
      c.laurent_ofPowerSeries, map_mul, map_mul]
    ring
  rw [Finset.sum_congr rfl fun b _ => hz b, ← Finset.mul_sum, ← map_sum,
    coeff_single_mul_ofPowerSeries, ← TruncatedDisc.coeff_ofSeries q.down.2.2, map_sum, map_sum]
  rw [Matrix.vecMul, dotProduct, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have ht (t : Fin (2 * N)) : TruncatedDisc.coeff t.1 (TruncatedDisc.map c.base.hom
      (TruncatedDisc.ofSeries (z b) : TruncatedDisc R (2 * N))) =
        c.base.hom ((y b).coeff ((t.1 : ℤ) - N)) := by
    rw [TruncatedDisc.coeff_map _ t.2, TruncatedDisc.coeff_ofSeries t.2, PowerSeries.coeff_mk]
  have hu : TruncatedDisc.ofSeries (c.factor ^ (-(N : ℤ))).val =
      ((c.jet (2 * N) a).factor ^ (-(N : ℤ))).val :=
    congrArg Units.val (map_zpow (Units.map
      (TruncatedDisc.ofSeries : _ →ₐ[S] TruncatedDisc S (2 * N)).toMonoidHom) c.factor _)
  rw [map_mul TruncatedDisc.ofSeries, map_mul TruncatedDisc.ofSeries, c.ofSeries_disc, hu,
    TruncatedDisc.rescale_eq_sum, mul_assoc, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, ht, ← mul_assoc]
  rfl

section Window

variable {K : Type u} [Field K] [Algebra k K] {j}

/-- The window of the image of a vector of power series under a loop. -/
def windowVector (g : LoopGroup k H K) (v : Fin (ρ.size j) → K⟦X⟧) (p : ρ.Slots j N) : K :=
  (∑ b, LaurentSeries.ofPowerSeriesAlgHom k K (v b) *
    ρ.matrix g j p.down.1 b).coeff ((p.down.2.1 : ℤ) - N)

variable {ρ N} {g : LoopGroup k H K} (hg : ρ.HasNoPolesBelow N j g)

include hg

theorem windowVector_eq_sum (v : Fin (ρ.size j) → K⟦X⟧) : ρ.windowVector N g v =
    ∑ b, ∑ n ∈ Finset.range (2 * N), PowerSeries.coeff n (v b) • fun p : ρ.Slots j N =>
      (ρ.matrix g j p.down.1 b).coeff ((p.down.2.1 : ℤ) - N - n) := by
  funext p
  simp only [windowVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun b _ => LaurentSeries.coeff_ofPowerSeries_mul_eq_sum _ (hg _ b)
    (by have := p.down.2.2; push_cast; omega)

theorem window_eq_span_windowVector :
    ρ.window N g j = Submodule.span K (Set.range (ρ.windowVector N g)) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨b, i⟩, rfl⟩
    refine ⟨Pi.single b (PowerSeries.X ^ i), funext fun p => ?_⟩
    have hX : LaurentSeries.ofPowerSeriesAlgHom k K (PowerSeries.X ^ i) =
        HahnSeries.single (i : ℤ) 1 := HahnSeries.ofPowerSeries_X_pow i
    rw [windowVector, Finset.sum_eq_single b (fun c _ hc => by
        rw [Pi.single_eq_of_ne hc, map_zero, zero_mul])
      (fun h => (h (Finset.mem_univ b)).elim), Pi.single_eq_same, hX, HahnSeries.coeff_single_mul,
      one_mul]
  · rintro _ ⟨v, rfl⟩
    rw [windowVector_eq_sum hg]
    exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, n), rfl⟩)

end Window

section Loops

variable {K : Type u} [Field K] [Algebra k K] {j} {ρ N}
  (c : DiscChange (CommAlgCat.of k K) (CommAlgCat.of k K))

theorem HasNoPolesBelow.loops {x : LoopGroup k H K} (hx : ρ.HasNoPolesBelow N j x) :
    ρ.HasNoPolesBelow N j (c.loops H x) := by
  intro a b e he
  change (c.laurent (ρ.matrix x j a b)).coeff e = 0
  rw [eq_single_mul_ofPowerSeries (k := k) N (hx a b), map_mul, c.laurent_single_one,
    c.laurent_ofPowerSeries, mul_assoc, ← map_mul, mul_comm]
  exact LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _
    (fun d hd => HahnSeries.coeff_single_of_ne hd.ne) he

/-- **The action of a jet on windows of loops.** -/
theorem window_arc_mul_loops (hc : c.base = 𝟙 _) {x : LoopGroup k H K}
    (hx : ρ.HasNoPolesBelow N j x) (a : ArcGroup k H K) :
    ρ.window N (ArcGroup.toLoopGroup k H K a * c.loops H x) j =
      (ρ.window N x j).map (ρ.discJetMatrix N j (c.jet (2 * N) a)).vecMulLinear := by
  have hx' := (hx.loops c).arc_mul a
  rw [window_eq_span_windowVector hx', window_eq_span_windowVector hx, Submodule.map_span]
  congr 1
  have key (v : Fin (ρ.size j) → K⟦X⟧) :
      ρ.windowVector N (ArcGroup.toLoopGroup k H K a * c.loops H x) (fun b => c.disc (v b)) =
        Matrix.vecMul (ρ.windowVector N x v) (ρ.discJetMatrix N j (c.jet (2 * N) a)) := by
    have h := ρ.coeff_jet_act N j c a
      (y := fun l => ∑ b, LaurentSeries.ofPowerSeriesAlgHom k K (v b) * ρ.matrix x j l b)
      (fun l e he => by
        rw [HahnSeries.coeff_sum]
        exact Finset.sum_eq_zero fun b _ =>
          LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _ (hx l b) he)
    rw [hc] at h
    refine funext fun q => (congrArg (HahnSeries.coeff · _) ?_).trans (h q)
    simp only [map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [matrix_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [c.laurent_ofPowerSeries, mul_left_comm]
    rfl
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hv (b) : ∃ f : K⟦X⟧, ∀ n < 2 * N,
        PowerSeries.coeff n (c.disc f) = PowerSeries.coeff n (v b) := by
      obtain ⟨t, ht⟩ := (TruncatedDisc.rescale_bijective (c.jet (2 * N) a).factor).2
        (TruncatedDisc.ofSeries (v b))
      obtain ⟨f, rfl⟩ := TruncatedDisc.ofSeries_surjective t
      refine ⟨f, fun n hn => ?_⟩
      rw [← TruncatedDisc.coeff_ofSeries hn, ← TruncatedDisc.coeff_ofSeries hn, ← ht,
        c.ofSeries_disc, hc]
      exact congrArg (fun t => TruncatedDisc.coeff n (TruncatedDisc.rescale _ t))
        (TruncatedDisc.map_id _)
    choose w hw using hv
    refine ⟨_, ⟨w, rfl⟩, (key w).symm.trans ?_⟩
    rw [windowVector_eq_sum hx', windowVector_eq_sum hx']
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n hn => by
      rw [hw b n (Finset.mem_range.1 hn)]
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, key v⟩

end Loops

end LanglandsStatement.MatrixRealisation

end
