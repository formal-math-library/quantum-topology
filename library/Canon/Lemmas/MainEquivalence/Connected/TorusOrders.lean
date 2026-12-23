/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Connected.CurveExpansions
import Canon.Lemmas.MainEquivalence.Connected.LoopApproximation

/-!
# The type of a loop

A loop in a group with a big cell is a product of root elements, a translation and an arc. The
translation is its type, and types that differ by sums of coroots are equivalent. Over an affine
curve there is a torus point over the function field with given types at finitely many points, up
to `n`-th multiples.

## Main results

* `HopfAlgebra.CellDatum.exists_eq_mul_tpow_mul`
* `HopfAlgebra.CellDatum.exists_tor_eq_tpow_mul`
-/

noncomputable section

open IsDedekindDomain LaurentSeries
open AlgebraicGeometry (LoopGroup ArcGroup)
open Multiplicative (ofAdd)
open scoped PowerSeries

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- Translations by sums of coroots are products of root elements. -/
theorem tpow_mem_elementary {y : Y} (hy : y ∈ Submodule.span ℤ (Set.range D.P.coroot)) :
    D.tpow (ofAdd y) ∈ D.elementary (LaurentSeries k) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [D.tpow_coroot]
    exact D.cotor_mem_elementary i _
  | zero => simp
  | add y y' _ _ h h' =>
    rw [ofAdd_add, map_mul]
    exact mul_mem h h'
  | smul m y _ h =>
    rw [ofAdd_zsmul, map_zpow]
    exact zpow_mem h m

/-- **Every loop is a product of root elements, a translation and an arc.** -/
theorem exists_eq_mul_tpow_mul [Infinite k] [Module.Finite ℤ X] (g : LoopGroup k H k) :
    ∃ e ∈ D.elementary (LaurentSeries k), ∃ (y : Y) (a : ArcGroup k H k),
      g = e * D.tpow (ofAdd y) * ArcGroup.toLoopGroup k H k a := by
  obtain ⟨e, he, t, rfl⟩ := D.exists_eq_mul_tor g
  obtain ⟨y, hy⟩ := D.exists_tpow_mul t
  obtain ⟨a, ha⟩ := D.torusArcs_le_range hy
  exact ⟨e, he, y, a, by rw [ha, mul_assoc, mul_inv_cancel_left]⟩

/-- The cocharacter `y` at a series of order `m` is the translation `m y`, up to an arc. -/
theorem exists_tor_cocharacterPoint_eq (y : Y) {x : (LaurentSeries k)ˣ} {m : ℤ} {u : k⟦X⟧ˣ}
    (hx : x = unitT k ^ m * Units.map (ofPowerSeriesAlgHom k k : k⟦X⟧ →* LaurentSeries k) u) :
    ∃ c ∈ D.torusArcs, D.tor (cocharacterPoint (D.P.toLinearMap.flip y) x) =
      D.tpow (ofAdd (m • y)) * c := by
  refine ⟨D.tor (cocharacterPoint (D.P.toLinearMap.flip y)
    (Units.map (ofPowerSeriesAlgHom k k : k⟦X⟧ →* LaurentSeries k) u)), ⟨_, fun z ↦ ?_, rfl⟩, ?_⟩
  · exact mem_degreeGE_zero_iff.2 ⟨((u ^ D.P.toLinearMap.flip y z.toAdd : k⟦X⟧ˣ) : k⟦X⟧), by
      simp [cocharacterPoint, ← map_zpow]⟩
  · show _ = D.tor _ * D.tor _
    rw [tor, tor, tor, ← torusPoint_mul, hx]
    congr 1
    ext z
    simp [cocharacterPoint, mul_zpow, zpow_mul]

/-- The type of a product of torus loops. -/
theorem exists_tor_prod_eq {κ : Type*} {s : Finset κ} {t : κ → Multiplicative X →* LaurentSeries k}
    {y : κ → Y} (h : ∀ v ∈ s, ∃ c ∈ D.torusArcs, D.tor (t v) = D.tpow (ofAdd (y v)) * c) :
    ∃ c ∈ D.torusArcs, D.tor (∏ v ∈ s, t v) = D.tpow (ofAdd (∑ v ∈ s, y v)) * c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp [tor, torusPoint_one]⟩
  | insert v s hv ih =>
    obtain ⟨c, hc, h₁⟩ := h v (Finset.mem_insert_self v s)
    obtain ⟨c', hc', h₂⟩ := ih fun w hw ↦ h w (Finset.mem_insert_of_mem hw)
    refine ⟨c * c', mul_mem hc hc', ?_⟩
    rw [Finset.prod_insert hv, Finset.sum_insert hv, ofAdd_add, map_mul,
      show D.tor (t v * ∏ w ∈ s, t w) = D.tor (t v) * D.tor (∏ w ∈ s, t w) from torusPoint_mul ..,
      h₁, h₂]
    have h₃ := D.tpow_torusArcs (∑ w ∈ s, y w) hc
    rw [mul_inv_eq_iff_eq_mul] at h₃
    rw [mul_assoc, mul_assoc, ← mul_assoc c, ← h₃, mul_assoc]

/-- **Torus points with given types**: over the function field of an affine curve there is a torus
point whose expansions have given types at finitely many points and the type zero elsewhere, up to
`n`-th multiples. -/
theorem exists_tor_eq_tpow_mul [IsAlgClosed k] {A K : Type u} [CommRing A] [IsDedekindDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra A K] [Algebra k K]
    [IsFractionRing A K] {φ : HeightOneSpectrum A → (A →ₐ[k] k⟦X⟧)}
    (hφ : ∀ v (n : ℕ) a, PowerSeries.X ^ n ∣ φ v a ↔ a ∈ v.asIdeal ^ n)
    {ψ : HeightOneSpectrum A → (K →ₐ[k] LaurentSeries k)}
    (hψ : ∀ v a, ψ v (algebraMap A K a) = ofPowerSeriesAlgHom k k (φ v a)) {n : ℕ}
    (hn : (n : k) ≠ 0) {y : HeightOneSpectrum A → Y} (hy : {v | y v ≠ 0}.Finite) :
    ∃ t : Multiplicative X →* K, ∀ w, ∃ y' : Y, ∃ c ∈ D.torusArcs,
      D.tor ((ψ w : K →* LaurentSeries k).comp t) = D.tpow (ofAdd (y w + n • y')) * c := by
  classical
  choose z hz0 hz using fun v ↦ MainEquivalence.exists_map_eq_pow_mul hφ hn v
  choose l u hlu using hz
  let x (v) : Kˣ := Units.mk0 (algebraMap A K (z v)) fun h ↦
    hz0 v (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  refine ⟨∏ v ∈ hy.toFinset, cocharacterPoint (D.P.toLinearMap.flip (y v)) (x v), fun w ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := D.exists_tor_prod_eq (s := hy.toFinset)
    (t := fun v ↦ (ψ w : K →* LaurentSeries k).comp
      (cocharacterPoint (D.P.toLinearMap.flip (y v)) (x v)))
    (y := fun v ↦ ((if w = v then 1 else 0) + n * l v w : ℤ) • y v) fun v _ ↦ by
      have hx : Units.map (ψ w : K →* LaurentSeries k) (x v) =
          unitT k ^ ((if w = v then 1 else 0) + n * l v w : ℤ) *
            Units.map (ofPowerSeriesAlgHom k k : k⟦X⟧ →* LaurentSeries k) (u v w) := by
        have h₁ : ((if w = v then 1 else 0) + n * l v w : ℤ) =
          (((if w = v then 1 else 0) + n * l v w : ℕ) : ℤ) := by push_cast; rfl
        refine Units.ext ((hψ w (z v)).trans ?_)
        rw [Units.val_mul, h₁, zpow_natCast, Units.val_pow_eq_pow_val, hlu, map_mul, map_pow]
        exact congrArg₂ (· * ·) (congrArg (· ^ _) HahnSeries.ofPowerSeries_X) rfl
      obtain ⟨c, hc, h⟩ := D.exists_tor_cocharacterPoint_eq (y v) hx
      exact ⟨c, hc, Eq.trans (congrArg D.tor (MonoidHom.ext fun a ↦ by
        simp [cocharacterPoint, ← map_zpow])) h⟩
  refine ⟨∑ v ∈ hy.toFinset, (l v w : ℤ) • y v, c, hc, Eq.trans (congrArg D.tor ?_)
    (h.trans (congrArg (fun a ↦ D.tpow (ofAdd a) * c) ?_))⟩
  · exact MonoidHom.ext fun a ↦ by simp
  · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, natCast_zsmul]
    congr 1
    split_ifs with h₁
    · rfl
    · simpa [eq_comm] using h₁

end HopfAlgebra.CellDatum

end
