/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.SectorModel.Model
import Canon.Lemmas.VonNeumann.TracialAF.Compactness
import Canon.Lemmas.VonNeumann.TracialAF.Model

/-!
# The expectation of the algebraic model preserves the trace

Let `ι : N₀ → R₀` be star-algebras with increasing levels, `τ` a faithful positive trace of `R₀`
and `e : R₀ → N₀` an additive map of `N₀`-bimodules that restricts to the identity of `N₀`.
Suppose that `R₀` is spanned over `N₀` by a finite family `q`, on which `N₀` acts from the left
through matrices, `ι b * q k = ∑ j, q j * ι (lam b j k)`, and that the unit is
`∑ j, q j * ι (u j)`. Suppose moreover the stability estimate: a row `ξ` over a level of `N₀` with
`∑ j, ξ j * lam b j k = b * ξ k` on that level is as close to the multiples of a fixed row `w`
with `∑ j, w j * u j = 1`, up to a constant, as it is to any such row over a later level. Then
`e` preserves the trace: `τ (ι (e x) * ι b) = τ (x * ι b)`.

This is the uniqueness of the conditional expectation of an irreducible inclusion, in the form
needed for the algebraic model of the subfactor of a fusion category: the expectation of a
pre-model `Subfactor.SectorPreModel` is given by a formula, and the statement that it preserves
the trace, a field of `Subfactor.SectorModel`, follows from the stability estimate for the pair
of the algebra object and the unit object.

## Main results

* `Subfactor.TraceExpectation.trace_eq_of_tracialData`: the statement above, when `R₀` is
  identified with the algebra of tracial data and the stability estimate is measured by the norms
  of the vectors of its Hilbert space.
* `Subfactor.trace_expectation_of_sector_stability`: the statement above for a monoidal functor
  `Φ` to the sectors of `N₀`, with the stability estimate in the form of the field `stab` of
  `Subfactor.SectorCore` for the pair `(a, 𝟙)`, where every morphism `a ⟶ 𝟙` is a multiple of a
  retraction `ε₀` of the unit of the algebra `a`.

## The proof

In the representation of the trace, project the defects `ι (e (q j)) - q j` onto the vectors of
the `n`-th level of `N₀`: the projections are the vectors of a row `h n` over that level. As `e`
is a map of bimodules and `τ` a trace, `h n` intertwines on the level, and `∑ j, h n j * u j = 0`
because `e 1 = 1`. The projections converge, so by stability `h n` is close to `z • w`, where
`z = ∑ j, (z • w j - h n j) * u j` is small: the projections tend to zero, the defects are
orthogonal to `N₀`, and `e` preserves the trace because `q` spans.
-/

universe v v'

open Filter Topology Matrix
open scoped InnerProductSpace

namespace Subfactor

namespace TraceExpectation

variable {N₀ : Type v} {R₀ : Type v'} [Ring N₀] [StarRing N₀] [Algebra ℂ N₀] [StarModule ℂ N₀]
  [Ring R₀] [StarRing R₀] [Algebra ℂ R₀] {ι : N₀ →⋆ₐ[ℂ] R₀} {τ : R₀ →ₗ[ℂ] ℂ} {e : R₀ → N₀}
  {J : Type*} [Fintype J] {lam : N₀ → Matrix J J N₀} {q : J → R₀}

/-- A row over a star-subalgebra `L` of `N₀` that has the same inner products against `L` as the
defects `ι (e (q j)) - q j` of the expectation intertwines the matrices of the left action with
the multiplication of `L`. -/
theorem sum_mul_eq_mul_of_orthogonal (hι : Function.Injective ι)
    (τ_comm : ∀ x y, τ (x * y) = τ (y * x)) (τ_faithful : ∀ x, τ (star x * x) = 0 → x = 0)
    (he_add : ∀ x y, e (x + y) = e x + e y) (he_right : ∀ x b, e (x * ι b) = e x * b)
    (he_left : ∀ b x, e (ι b * x) = b * e x)
    (hleft : ∀ b k, ι b * q k = ∑ j, q j * ι (lam b j k))
    (L : StarSubalgebra ℂ N₀) (hlam : ∀ x ∈ L, ∀ j k, lam x j k ∈ L)
    {h : J → N₀} (hL : ∀ j, h j ∈ L)
    (horth : ∀ y ∈ L, ∀ j, τ (ι y * ι (h j)) = τ (ι y * (ι (e (q j)) - q j)))
    {b : N₀} (hb : b ∈ L) (k : J) : ∑ j, h j * lam b j k = b * h k := by
  have hsum : ∀ f : J → R₀, e (∑ j, f j) = ∑ j, e (f j) := fun f =>
    map_sum (AddMonoidHom.mk' e he_add) f Finset.univ
  have hmem : ∑ j, h j * lam b j k - b * h k ∈ L :=
    sub_mem (sum_mem fun j _ => mul_mem (hL j) (hlam b hb j k)) (mul_mem hb (hL k))
  have key : ∀ y ∈ L, τ (ι y * ι (∑ j, h j * lam b j k - b * h k)) = 0 := by
    intro y hy
    have h1 : ∀ j, τ (ι y * ι (h j * lam b j k)) =
        τ (ι y * ((ι (e (q j)) - q j) * ι (lam b j k))) := by
      intro j
      have h0 := horth (lam b j k * y) (mul_mem (hlam b hb j k) hy) j
      calc τ (ι y * ι (h j * lam b j k)) = τ (ι (lam b j k * y) * ι (h j)) := by
            rw [map_mul ι (h j), ← mul_assoc, τ_comm, ← mul_assoc, ← map_mul ι]
        _ = τ (ι (lam b j k * y) * (ι (e (q j)) - q j)) := h0
        _ = τ (ι y * ((ι (e (q j)) - q j) * ι (lam b j k))) := by
            rw [map_mul ι, mul_assoc, τ_comm, mul_assoc]
    have h3 : ι b * (ι (e (q k)) - q k) = ∑ j, (ι (e (q j)) - q j) * ι (lam b j k) := by
      rw [mul_sub, ← map_mul ι, ← he_left, hleft, hsum, map_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_right, map_mul ι, sub_mul]
    have h2 : τ (ι y * ι (b * h k)) = τ (ι y * ∑ j, (ι (e (q j)) - q j) * ι (lam b j k)) := by
      have h0 := horth (y * b) (mul_mem hy hb) k
      calc τ (ι y * ι (b * h k)) = τ (ι (y * b) * ι (h k)) := by
            rw [map_mul ι, map_mul ι, mul_assoc]
        _ = τ (ι (y * b) * (ι (e (q k)) - q k)) := h0
        _ = τ (ι y * ∑ j, (ι (e (q j)) - q j) * ι (lam b j k)) := by
            rw [map_mul ι, mul_assoc, h3]
    rw [map_sub ι, mul_sub, map_sub τ, map_sum ι, Finset.mul_sum, map_sum τ, h2, Finset.mul_sum,
      map_sum τ, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => h1 j
  have h0 : ι (∑ j, h j * lam b j k - b * h k) = 0 := by
    apply τ_faithful
    rw [← map_star]
    exact key _ (star_mem hmem)
  exact sub_eq_zero.1 (hι (by rw [h0, map_zero]))

/-- A row over a star-subalgebra `L` of `N₀` that has the same inner products against `L` as the
defects `ι (e (q j)) - q j` of the expectation annihilates the coordinates of the unit. -/
theorem sum_mul_eq_zero_of_orthogonal (hι : Function.Injective ι)
    (τ_comm : ∀ x y, τ (x * y) = τ (y * x)) (τ_faithful : ∀ x, τ (star x * x) = 0 → x = 0)
    (he_add : ∀ x y, e (x + y) = e x + e y) (he_right : ∀ x b, e (x * ι b) = e x * b)
    (he_one : e 1 = 1) (L : StarSubalgebra ℂ N₀) {h : J → N₀} (hL : ∀ j, h j ∈ L)
    (horth : ∀ y ∈ L, ∀ j, τ (ι y * ι (h j)) = τ (ι y * (ι (e (q j)) - q j)))
    {u : J → N₀} (hu : ∀ j, u j ∈ L) (hunit : ∑ j, q j * ι (u j) = 1) :
    ∑ j, h j * u j = 0 := by
  have hsum : ∀ f : J → R₀, e (∑ j, f j) = ∑ j, e (f j) := fun f =>
    map_sum (AddMonoidHom.mk' e he_add) f Finset.univ
  have hmem : ∑ j, h j * u j ∈ L := sum_mem fun j _ => mul_mem (hL j) (hu j)
  have hzero : ∑ j, (ι (e (q j)) - q j) * ι (u j) = 0 := by
    have h1 : ∑ j, (ι (e (q j)) - q j) * ι (u j) =
        ι (e (∑ j, q j * ι (u j))) - ∑ j, q j * ι (u j) := by
      rw [hsum, map_sum ι, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_right, map_mul ι, sub_mul]
    rw [h1, hunit, he_one, map_one, sub_self]
  have key : ∀ y ∈ L, τ (ι y * ι (∑ j, h j * u j)) = 0 := by
    intro y hy
    have h1 : ∀ j, τ (ι y * ι (h j * u j)) = τ (ι y * ((ι (e (q j)) - q j) * ι (u j))) := by
      intro j
      have h0 := horth (u j * y) (mul_mem (hu j) hy) j
      calc τ (ι y * ι (h j * u j)) = τ (ι (u j * y) * ι (h j)) := by
            rw [map_mul ι (h j), ← mul_assoc, τ_comm, ← mul_assoc, ← map_mul ι]
        _ = τ (ι (u j * y) * (ι (e (q j)) - q j)) := h0
        _ = τ (ι y * ((ι (e (q j)) - q j) * ι (u j))) := by
            rw [map_mul ι, mul_assoc, τ_comm, mul_assoc]
    rw [map_sum ι, Finset.mul_sum, map_sum τ, Finset.sum_congr rfl fun j _ => h1 j, ← map_sum τ,
      ← Finset.mul_sum, hzero, mul_zero, map_zero]
  have h0 : ι (∑ j, h j * u j) = 0 := by
    apply τ_faithful
    rw [← map_star]
    exact key _ (star_mem hmem)
  exact hι (by rw [h0, map_zero])

omit [StarModule ℂ N₀] in
/-- If the defects `ι (e (q j)) - q j` of the expectation are orthogonal to the small algebra and
the family `q` spans the large algebra over the small one, the expectation preserves the
trace. -/
theorem trace_eq_of_orthogonal (τ_comm : ∀ x y, τ (x * y) = τ (y * x))
    (he_add : ∀ x y, e (x + y) = e x + e y) (he_right : ∀ x b, e (x * ι b) = e x * b)
    (hspan : ∀ x, ∃ c : J → N₀, x = ∑ j, q j * ι (c j))
    (horth : ∀ y j, τ (ι y * (ι (e (q j)) - q j)) = 0) (x : R₀) (b : N₀) :
    τ (ι (e x) * ι b) = τ (x * ι b) := by
  have hsum : ∀ f : J → R₀, e (∑ j, f j) = ∑ j, e (f j) := fun f =>
    map_sum (AddMonoidHom.mk' e he_add) f Finset.univ
  obtain ⟨c, rfl⟩ := hspan x
  rw [← sub_eq_zero, ← map_sub τ, ← sub_mul, hsum, map_sum ι,
    ← Finset.sum_sub_distrib, Finset.sum_mul, map_sum τ]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [he_right, map_mul ι, ← sub_mul, mul_assoc, ← map_mul ι, τ_comm]
  exact horth _ j

/-- **The expectation preserves the trace, in a representation.** Let `ι : N₀ → R₀` be an
injective homomorphism of star-algebras with increasing levels `Nl n`, `Rl n`, those of `N₀`
exhausting and those of `R₀` finite-dimensional, `τ` a faithful trace of `R₀`, which `π`
identifies with the algebra of tracial data `T`, and `e : R₀ → N₀` an additive map of
`N₀`-bimodules with `e (ι b) = b`. Let `q` be a finite family spanning `R₀` as a right module
over `N₀`, with `ι b * q k = ∑ j, q j * ι (lam b j k)` for matrices `lam b` over `N₀` that respect
the levels, and `1 = ∑ j, q j * ι (u j)`. Let `w` be a row with `∑ j, w j * u j = 1`, and suppose
the stability estimate: for a row `ξ` over the level `n` with `∑ j, ξ j * lam b j k = b * ξ k`
for `b` in that level and a row `ζ` over the level `n + m₀` with the same property there, some
multiple `z • w` is at most `C` times as far from `ξ` as `ζ` is, the squared distance of two rows
being the sum of the squared norms of the vectors of their differences in the Hilbert space of
`T`. Then `e` preserves the trace: `τ (ι (e x) * ι b) = τ (x * ι b)`. -/
theorem trace_eq_of_tracialData {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (T : TracialData K) [StarModule ℂ R₀] (π : R₀ ≃⋆ₐ[ℂ] T.alg)
    (hπ : ∀ a, T.tr (π a) = τ a) (hι : Function.Injective ι)
    (Nl : ℕ → StarSubalgebra ℂ N₀) (Rl : ℕ → StarSubalgebra ℂ R₀) (hNl : Monotone Nl)
    (hNex : ∀ x, ∃ n, x ∈ Nl n) (hRfin : ∀ n, FiniteDimensional ℂ (Rl n))
    (hιl : ∀ n, ∀ x ∈ Nl n, ι x ∈ Rl n) (τ_comm : ∀ x y, τ (x * y) = τ (y * x))
    (τ_faithful : ∀ x, τ (star x * x) = 0 → x = 0)
    (he : ∀ b, e (ι b) = b) (he_add : ∀ x y, e (x + y) = e x + e y)
    (he_right : ∀ x b, e (x * ι b) = e x * b) (he_left : ∀ b x, e (ι b * x) = b * e x)
    (hlam : ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ Nl n, ∀ j k, lam x j k ∈ Nl n)
    (hspan : ∀ x, ∃ c : J → N₀, x = ∑ j, q j * ι (c j))
    (hleft : ∀ b k, ι b * q k = ∑ j, q j * ι (lam b j k))
    (u : J → N₀) (hunit : ∑ j, q j * ι (u j) = 1) (w : J → N₀) (hw : ∑ j, w j * u j = 1)
    (hstab : ∃ (C : ℝ) (m₀ n₀ : ℕ), ∀ n ≥ n₀, ∀ ξ : J → N₀, (∀ j, ξ j ∈ Nl n) →
      (∀ b ∈ Nl n, ∀ k, ∑ j, ξ j * lam b j k = b * ξ k) →
      ∀ ζ : J → N₀, (∀ j, ζ j ∈ Nl (n + m₀)) →
      (∀ b ∈ Nl (n + m₀), ∀ k, ∑ j, ζ j * lam b j k = b * ζ k) →
      ∃ z : ℂ, ∑ j, ‖T.vec (π (ι (ξ j - z • w j)))‖ ^ 2 ≤
        C * ∑ j, ‖T.vec (π (ι (ξ j - ζ j)))‖ ^ 2)
    (x : R₀) (b : N₀) : τ (ι (e x) * ι b) = τ (x * ι b) := by
  classical
  have he_one : e 1 = 1 := by rw [← map_one ι, he]
  -- the vectors of the elements of the two algebras
  let πR : R₀ →ₗ[ℂ] T.Space := T.vecLinear ∘ₗ (π : R₀ →⋆ₐ[ℂ] T.alg).toAlgHom.toLinearMap
  let vv : N₀ →ₗ[ℂ] T.Space := πR ∘ₗ ι.toAlgHom.toLinearMap
  have hπR : ∀ a, πR a = T.vec (π a) := fun a => rfl
  have hvv : ∀ y, vv y = T.vec (π (ι y)) := fun y => rfl
  have hinner : ∀ (y : N₀) (a : R₀), ⟪vv y, T.vec (π a)⟫_ℂ = τ (ι (star y) * a) := by
    intro y a
    rw [hvv, T.inner_vec, ← map_star π, ← map_star ι, ← map_mul π, hπ]
  have hmul : ∀ a c : N₀, ‖vv (a * c)‖ ≤ ‖T.rep (π (ι c))‖ * ‖vv a‖ := by
    intro a c
    have h1 := T.norm_mul_apply_Ω_le (T.rep_mem_vnAlg (π (ι a))) (T.rep_mem_vnAlg (π (ι c)))
    rwa [← T.rep_mul, T.rep_Ω, T.rep_Ω, ← map_mul π, ← map_mul ι] at h1
  have hone : ‖vv 1‖ = 1 := by
    rw [hvv, map_one ι, map_one π]
    exact T.norm_Ω
  -- the subspaces of the levels
  let V : ℕ → Submodule ℂ T.Space := fun n => (Nl n).toSubalgebra.toSubmodule.map vv
  have hVmono : Monotone V := fun m n hmn => Submodule.map_mono fun x hx => hNl hmn hx
  have hVfin : ∀ n, FiniteDimensional ℂ (V n) := by
    intro n
    have hle : V n ≤ (Rl n).toSubalgebra.toSubmodule.map πR := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨ι y, hιl n y hy, rfl⟩
    have : FiniteDimensional ℂ (Rl n).toSubalgebra.toSubmodule := hRfin n
    exact Submodule.finiteDimensional_of_le hle
  -- the defects of the expectation and their projections on the levels
  let d : J → R₀ := fun j => ι (e (q j)) - q j
  have hex : ∀ n j, ∃ h ∈ Nl n, vv h = (V n).starProjection (T.vec (π (d j))) := by
    intro n j
    have := hVfin n
    obtain ⟨h, hh, hh'⟩ :=
      Submodule.mem_map.1 (Submodule.starProjection_apply_mem (V n) (T.vec (π (d j))))
    exact ⟨h, hh, hh'⟩
  choose h hhN hh using hex
  have horth : ∀ n, ∀ y ∈ Nl n, ∀ j, τ (ι y * ι (h n j)) = τ (ι y * d j) := by
    intro n y hy j
    have := hVfin n
    have hsy : star y ∈ Nl n := star_mem hy
    have h0 := Submodule.starProjection_inner_eq_zero (K := V n) (T.vec (π (d j))) (vv (star y))
      ⟨star y, hsy, rfl⟩
    rw [← hh n j] at h0
    have h1 : ⟪vv (star y), T.vec (π (d j)) - vv (h n j)⟫_ℂ = 0 := inner_eq_zero_symm.1 h0
    rw [inner_sub_right, sub_eq_zero, hinner, hvv (h n j), hinner, star_star] at h1
    exact h1.symm
  obtain ⟨n₁, hn₁⟩ := hlam
  obtain ⟨C, m₀, n₂, hstab⟩ := hstab
  obtain ⟨n₃, hn₃⟩ : ∃ n₃, ∀ j, u j ∈ Nl n₃ := by
    choose f hf using fun j => hNex (u j)
    exact ⟨Finset.univ.sup f, fun j => hNl (Finset.le_sup (Finset.mem_univ j)) (hf j)⟩
  -- the projections converge
  have hlim : ∀ j, Tendsto (fun n => vv (h n j)) atTop
      (𝓝 ((⨆ n, V n).topologicalClosure.starProjection (T.vec (π (d j))))) := by
    intro j
    have := hVfin
    exact (Submodule.starProjection_tendsto_closure_iSup V hVmono (T.vec (π (d j)))).congr
      fun n => (hh n j).symm
  have hdiff : Tendsto (fun n => Real.sqrt (C * ∑ j, ‖vv (h n j) - vv (h (n + m₀) j)‖ ^ 2)) atTop
      (𝓝 0) := by
    have h1 : ∀ j, Tendsto (fun n => ‖vv (h n j) - vv (h (n + m₀) j)‖ ^ 2) atTop (𝓝 0) := by
      intro j
      have h2 := (((hlim j).sub ((hlim j).comp (tendsto_add_atTop_nat m₀))).norm).pow 2
      simpa using h2
    have h3 := (tendsto_finsetSum Finset.univ fun j _ => h1 j).const_mul C
    have h4 : Tendsto (fun n => Real.sqrt (C * ∑ j, ‖vv (h n j) - vv (h (n + m₀) j)‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (C * ∑ _j : J, (0 : ℝ)))) := (Real.continuous_sqrt.tendsto _).comp h3
    simpa using h4
  -- the stability estimate bounds the projections
  set M : ℝ := ∑ j, ‖T.rep (π (ι (u j)))‖ with hM
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hev : ∀ j, ∀ᶠ n in atTop, ‖vv (h n j)‖ ≤
      (1 + M * ‖vv (w j)‖) * Real.sqrt (C * ∑ j, ‖vv (h n j) - vv (h (n + m₀) j)‖ ^ 2) := by
    intro j₀
    filter_upwards [eventually_ge_atTop (max n₁ (max n₂ n₃))] with n hn
    have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hint : ∀ m, n₁ ≤ m → ∀ b ∈ Nl m, ∀ k, ∑ j, h m j * lam b j k = b * h m k :=
      fun m hm b hb k => sum_mul_eq_mul_of_orthogonal hι τ_comm τ_faithful he_add he_right he_left
        hleft (Nl m) (hn₁ m hm) (hhN m) (horth m) hb k
    obtain ⟨z, hz⟩ := hstab n hn2 (h n) (hhN n) (hint n hn1) (h (n + m₀)) (hhN (n + m₀))
      (hint (n + m₀) (le_trans hn1 (Nat.le_add_right n m₀)))
    have hz' : ∑ j, ‖vv (h n j - z • w j)‖ ^ 2 ≤
        C * ∑ j, ‖vv (h n j - h (n + m₀) j)‖ ^ 2 := hz
    simp only [map_sub] at hz'
    set s : ℝ := Real.sqrt (C * ∑ j, ‖vv (h n j) - vv (h (n + m₀) j)‖ ^ 2) with hs
    have hs0 : 0 ≤ C * ∑ j, ‖vv (h n j) - vv (h (n + m₀) j)‖ ^ 2 :=
      le_trans (Finset.sum_nonneg fun j _ => sq_nonneg _) hz'
    have hle : ∀ j, ‖vv (h n j) - vv (z • w j)‖ ≤ s := by
      intro j
      rw [hs, Real.le_sqrt (norm_nonneg _) hs0]
      exact le_trans (Finset.single_le_sum (f := fun j => ‖vv (h n j) - vv (z • w j)‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)) hz'
    have hzero : ∑ j, h n j * u j = 0 :=
      sum_mul_eq_zero_of_orthogonal hι τ_comm τ_faithful he_add he_right he_one (Nl n) (hhN n)
        (horth n) (fun j => hNl hn3 (hn₃ j)) hunit
    have hz1 : z • (1 : N₀) = ∑ j, (z • w j - h n j) * u j := by
      simp only [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero, smul_mul_assoc]
      rw [← Finset.smul_sum, hw]
    have hzM : ‖z‖ ≤ M * s := by
      have h1 : ‖z‖ = ‖vv (z • (1 : N₀))‖ := by rw [map_smul, norm_smul, hone, mul_one]
      rw [h1, hz1, map_sum, hM, Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      refine le_trans (hmul _ _) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [map_sub, norm_sub_rev]
      exact hle j
    calc ‖vv (h n j₀)‖ = ‖(vv (h n j₀) - vv (z • w j₀)) + vv (z • w j₀)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖vv (h n j₀) - vv (z • w j₀)‖ + ‖vv (z • w j₀)‖ := norm_add_le _ _
      _ ≤ s + M * s * ‖vv (w j₀)‖ := by
          refine add_le_add (hle j₀) ?_
          rw [map_smul, norm_smul]
          exact mul_le_mul_of_nonneg_right hzM (norm_nonneg _)
      _ = (1 + M * ‖vv (w j₀)‖) * s := by ring
  -- hence the defects are orthogonal to the small algebra
  have hzero : ∀ j, (⨆ n, V n).topologicalClosure.starProjection (T.vec (π (d j))) = 0 := by
    intro j
    have h1 : Tendsto (fun n => ‖vv (h n j)‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (hev j) ?_
      have h2 := hdiff.const_mul (1 + M * ‖vv (w j)‖)
      rwa [mul_zero] at h2
    exact norm_eq_zero.1 (tendsto_nhds_unique (hlim j).norm h1)
  have horth' : ∀ y j, τ (ι y * (ι (e (q j)) - q j)) = 0 := by
    intro y j
    obtain ⟨n, hn⟩ := hNex (star y)
    have h1 : T.vec (π (d j)) ∈ ((⨆ n, V n).topologicalClosure)ᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff _).1 (hzero j)
    have h2 : vv (star y) ∈ (⨆ n, V n).topologicalClosure :=
      Submodule.le_topologicalClosure _ (le_iSup V n (Submodule.mem_map_of_mem hn))
    have h3 := (Submodule.mem_orthogonal _ _).1 h1 _ h2
    rwa [hinner, star_star] at h3
  exact trace_eq_of_orthogonal τ_comm he_add he_right hspan horth' x b

end TraceExpectation

section Sector

open CategoryTheory MonoidalCategory TraceExpectation

universe v₁ u₁

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a]

/-- **The expectation of the model preserves the trace.** Let `ι : N₀ → R₀` be an injective
homomorphism of star-algebras with increasing exhausting levels `Nl n`, `Rl n`, those of `R₀`
finite-dimensional, `τ` a faithful positive unital trace of `R₀`, which is generated by partial
isometries, and `e : R₀ → N₀` an additive map of `N₀`-bimodules with `e (ι b) = b`. Let `Φ` be a
linear monoidal functor from a category `D` with an algebra object `a` to the sectors of `N₀`,
the sector of `a` respecting the levels, and `q` a family indexed as the sector of `a` that spans
`R₀` as a right module over `N₀`, on which `N₀` acts from the left through that sector,
`ι b * q k = ∑ j, q j * ι ((Φ.obj a).toFun b j k)`, and in which the coordinates of the unit of
`R₀` are the matrix of the unit of `a`. Suppose that every morphism `a ⟶ 𝟙` is a multiple of a
retraction `ε₀` of the unit of `a`, and the stability estimate of `Subfactor.SectorCore` for the
pair `(a, 𝟙)`: a matrix over the level `n` that intertwines the sectors of `𝟙` and `a` on that
level is as close to the matrices of the morphisms `a ⟶ 𝟙`, up to a constant, as it is to any
such matrix over the level `n + m₀`. Then `e` preserves the trace:
`τ (ι (e x) * ι b) = τ (x * ι b)`. -/
theorem trace_expectation_of_sector_stability {N₀ : Type v} {R₀ : Type v'} [Ring N₀] [StarRing N₀]
    [Algebra ℂ N₀] [StarModule ℂ N₀] [Ring R₀] [StarRing R₀] [Algebra ℂ R₀] [StarModule ℂ R₀]
    (ι : N₀ →⋆ₐ[ℂ] R₀) (hι : Function.Injective ι)
    (Nl : ℕ → StarSubalgebra ℂ N₀) (Rl : ℕ → StarSubalgebra ℂ R₀) (hNl : Monotone Nl)
    (hRl : Monotone Rl) (hNex : ∀ x, ∃ n, x ∈ Nl n) (hRex : ∀ x, ∃ n, x ∈ Rl n)
    (hRfin : ∀ n, FiniteDimensional ℂ (Rl n)) (hιl : ∀ n, ∀ x ∈ Nl n, ι x ∈ Rl n)
    (τ : R₀ →ₗ[ℂ] ℂ) (τ_one : τ 1 = 1) (τ_comm : ∀ x y, τ (x * y) = τ (y * x))
    (τ_star : ∀ x, τ (star x) = starRingEnd ℂ (τ x))
    (τ_nonneg : ∀ x, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0)
    (τ_faithful : ∀ x, τ (star x * x) = 0 → x = 0)
    (gens : Set R₀) (adjoin_gens : Algebra.adjoin ℂ gens = ⊤)
    (gens_idem : ∀ x ∈ gens, star x * x * (star x * x) = star x * x)
    (e : R₀ → N₀) (he : ∀ b, e (ι b) = b) (he_add : ∀ x y, e (x + y) = e x + e y)
    (he_right : ∀ x b, e (x * ι b) = e x * b) (he_left : ∀ b x, e (ι b * x) = b * e x)
    (Φ : D ⥤ Sect ℂ N₀) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
    (Φ_level : ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ Nl n, ∀ j k, (Φ.obj a).toFun x j k ∈ Nl n)
    (q : (Φ.obj a).J → R₀) (hspan : ∀ x, ∃ c : (Φ.obj a).J → N₀, x = ∑ j, q j * ι (c j))
    (left : ∀ b k, ι b * q k = ∑ j, q j * ι ((Φ.obj a).toFun b j k))
    (unit : ∑ j, q j *
      ι ((Functor.LaxMonoidal.ε Φ ≫ Φ.map (MonObj.one : 𝟙_ D ⟶ a)).mat j ()) = 1)
    (ε₀ : a ⟶ 𝟙_ D) (hε₀ : (MonObj.one : 𝟙_ D ⟶ a) ≫ ε₀ = 𝟙 (𝟙_ D))
    (hspan₀ : ∀ g : a ⟶ 𝟙_ D, ∃ z : ℂ, g = z • ε₀)
    (stab : ∃ (C : ℝ) (m₀ n₀ : ℕ), ∀ n ≥ n₀,
      ∀ ξ : Matrix (Φ.obj (𝟙_ D)).J (Φ.obj a).J N₀, (∀ j k, ξ j k ∈ Nl n) →
        (Φ.obj (𝟙_ D)).toFun 1 * ξ * (Φ.obj a).toFun 1 = ξ →
        (∀ b ∈ Nl n, (Φ.obj (𝟙_ D)).toFun b * ξ = ξ * (Φ.obj a).toFun b) →
      ∀ ζ : Matrix (Φ.obj (𝟙_ D)).J (Φ.obj a).J N₀, (∀ j k, ζ j k ∈ Nl (n + m₀)) →
        (Φ.obj (𝟙_ D)).toFun 1 * ζ * (Φ.obj a).toFun 1 = ζ →
        (∀ b ∈ Nl (n + m₀), (Φ.obj (𝟙_ D)).toFun b * ζ = ζ * (Φ.obj a).toFun b) →
      ∃ g : a ⟶ 𝟙_ D, matNormSq τ ι (ξ - (Φ.map g).mat) ≤ C * matNormSq τ ι (ξ - ζ))
    (x : R₀) (b : N₀) : τ (ι (e x) * ι b) = τ (x * ι b) := by
  classical
  obtain ⟨K, _, _, _, T, π, hπ, -⟩ := TracialData.exists_of_af.{v', 0} Rl hRl hRfin hRex τ
    τ_one τ_comm τ_star (fun a => Complex.nonneg_iff.2 ⟨(τ_nonneg a).1, (τ_nonneg a).2.symm⟩)
    τ_faithful gens adjoin_gens gens_idem
  let vv : N₀ →ₗ[ℂ] T.Space :=
    T.vecLinear ∘ₗ ((π : R₀ →⋆ₐ[ℂ] T.alg).toAlgHom.toLinearMap ∘ₗ ι.toAlgHom.toLinearMap)
  have hvv : ∀ y, vv y = T.vec (π (ι y)) := fun y => rfl
  have hnorm : ∀ y : N₀, (τ (ι (star y * y))).re = ‖vv y‖ ^ 2 := by
    intro y
    rw [hvv, T.norm_vec_sq, ← map_star π, ← map_star ι, ← map_mul π, ← map_mul ι, hπ]
  have hmulL : ∀ c y : N₀, ‖vv (c * y)‖ ≤ ‖T.rep (π (ι c))‖ * ‖vv y‖ := by
    intro c y
    rw [hvv, map_mul ι, map_mul π, ← T.rep_vec]
    exact (T.rep (π (ι c))).le_opNorm _
  have hmat : ∀ M : Matrix (Φ.obj (𝟙_ D)).J (Φ.obj a).J N₀,
      matNormSq τ ι M = ∑ i, ∑ k, ‖vv (M i k)‖ ^ 2 := by
    intro M
    simp only [matNormSq, hnorm]
  -- the unit isomorphism of the functor
  have hsumU : ∀ f : (𝟙_ (Sect ℂ N₀)).J → N₀, ∑ t, f t = f () := fun f =>
    Fintype.sum_eq_single () fun x hx => absurd rfl hx
  set E : Matrix (Φ.obj (𝟙_ D)).J (𝟙_ (Sect ℂ N₀)).J N₀ := (Functor.LaxMonoidal.ε Φ).mat with hE
  set E' : Matrix (𝟙_ (Sect ℂ N₀)).J (Φ.obj (𝟙_ D)).J N₀ := (Functor.OplaxMonoidal.η Φ).mat
    with hE'
  set F : Matrix (Φ.obj (𝟙_ D)).J (Φ.obj a).J N₀ := (Φ.map ε₀).mat with hF
  have hE'E : ∑ i, E' () i * E i () = 1 := by
    have h1 := congrFun (congrFun (congrArg Sect.Hom.mat (Functor.Monoidal.ε_η Φ)) ()) ()
    rw [Sect.comp_mat, Matrix.mul_apply] at h1
    exact h1
  have hEcomm : ∀ c i, ∑ i', (Φ.obj (𝟙_ D)).toFun c i i' * E i' () = E i () * c := by
    intro c i
    have h1 := congrFun (congrFun ((Functor.LaxMonoidal.ε Φ).comm c) i) ()
    rw [Matrix.mul_apply, Matrix.mul_apply, hsumU] at h1
    exact h1.symm
  refine trace_eq_of_tracialData T π hπ hι Nl Rl hNl hNex hRfin hιl τ_comm τ_faithful he he_add
    he_right he_left (lam := fun y => (Φ.obj a).toFun y) Φ_level hspan left
    (fun j => (Functor.LaxMonoidal.ε Φ ≫ Φ.map (MonObj.one : 𝟙_ D ⟶ a)).mat j ()) unit
    (fun k => (Φ.map ε₀ ≫ Functor.OplaxMonoidal.η Φ).mat () k) ?_ ?_ x b
  · have h1 : (Functor.LaxMonoidal.ε Φ ≫ Φ.map (MonObj.one : 𝟙_ D ⟶ a)) ≫
        (Φ.map ε₀ ≫ Functor.OplaxMonoidal.η Φ) = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc (Φ.map _), ← Φ.map_comp, hε₀, Φ.map_id,
        Category.id_comp, Functor.Monoidal.ε_η]
    have h2 := congrFun (congrFun (congrArg Sect.Hom.mat h1) ()) ()
    rw [Sect.comp_mat, Matrix.mul_apply] at h2
    exact h2
  · obtain ⟨C, m₀, n₀, hst⟩ := stab
    obtain ⟨nE, hnE⟩ : ∃ nE, ∀ i, E i () ∈ Nl nE := by
      choose f hf using fun i => hNex (E i ())
      exact ⟨Finset.univ.sup f, fun i => hNl (Finset.le_sup (Finset.mem_univ i)) (hf i)⟩
    set A : ℝ := ∑ i, ‖T.rep (π (ι (E i ())))‖ ^ 2 with hA
    set A' : ℝ := ∑ i, ‖T.rep (π (ι (E' () i)))‖ ^ 2 with hA'
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hA'0 : 0 ≤ A' := Finset.sum_nonneg fun i _ => sq_nonneg _
    -- a row that intertwines on a level gives a matrix that does
    have hcond : ∀ m, nE ≤ m → ∀ ξ : (Φ.obj a).J → N₀, (∀ j, ξ j ∈ Nl m) →
        (∀ c ∈ Nl m, ∀ k, ∑ j, ξ j * (Φ.obj a).toFun c j k = c * ξ k) →
        (∀ i k, (Matrix.of fun i k => E i () * ξ k : Matrix _ _ N₀) i k ∈ Nl m) ∧
        (Φ.obj (𝟙_ D)).toFun 1 * (Matrix.of fun i k => E i () * ξ k) * (Φ.obj a).toFun 1 =
          (Matrix.of fun i k => E i () * ξ k) ∧
        ∀ c ∈ Nl m, (Φ.obj (𝟙_ D)).toFun c * (Matrix.of fun i k => E i () * ξ k) =
          (Matrix.of fun i k => E i () * ξ k) * (Φ.obj a).toFun c := by
      intro m hm ξ hξ hξ'
      have hleftm : ∀ c, (Φ.obj (𝟙_ D)).toFun c * (Matrix.of fun i k => E i () * ξ k) =
          Matrix.of fun i k => E i () * c * ξ k := by
        intro c
        ext i k
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul, hEcomm]
      have hrightm : ∀ c ∈ Nl m, (Matrix.of fun i k => E i () * ξ k : Matrix _ _ N₀) *
          (Φ.obj a).toFun c = Matrix.of fun i k => E i () * c * ξ k := by
        intro c hc
        ext i k
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hξ' c hc]
      refine ⟨fun i k => mul_mem (hNl hm (hnE i)) (hξ k), ?_, fun c hc => ?_⟩
      · have h1 := hrightm 1 (one_mem _)
        simp only [mul_one] at h1
        rw [hleftm]
        simp only [mul_one]
        exact h1
      · rw [hleftm, hrightm c hc]
    refine ⟨A' * (max C 0 * A), m₀, max n₀ nE, fun n hn ξ hξ hξ' ζ hζ hζ' => ?_⟩
    have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have hnE' : nE ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨c1, c2, c3⟩ := hcond n hnE' ξ hξ hξ'
    obtain ⟨d1, d2, d3⟩ := hcond (n + m₀) (le_trans hnE' (Nat.le_add_right n m₀)) ζ hζ hζ'
    obtain ⟨g, hg⟩ := hst n hn0 _ c1 c2 c3 _ d1 d2 d3
    obtain ⟨z, rfl⟩ := hspan₀ g
    refine ⟨z, ?_⟩
    rw [Functor.map_smul, Sect.smul_mat, hmat, hmat] at hg
    change ∑ k, ‖vv (ξ k - z • (Φ.map ε₀ ≫ Functor.OplaxMonoidal.η Φ).mat () k)‖ ^ 2 ≤
      A' * (max C 0 * A) * ∑ k, ‖vv (ξ k - ζ k)‖ ^ 2
    -- the row is recovered from the matrix
    have hrow : ∀ k, ξ k - z • (Φ.map ε₀ ≫ Functor.OplaxMonoidal.η Φ).mat () k =
        ∑ i, E' () i * (E i () * ξ k - z • F i k) := by
      intro k
      have hw : (Φ.map ε₀ ≫ Functor.OplaxMonoidal.η Φ).mat () k = ∑ i, E' () i * F i k := by
        rw [Sect.comp_mat, Matrix.mul_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, hE'E, one_mul,
        mul_smul_comm, ← Finset.smul_sum, hw]
    have h1 : ∀ k, ‖vv (ξ k - z • (Φ.map ε₀ ≫ Functor.OplaxMonoidal.η Φ).mat () k)‖ ^ 2 ≤
        A' * ∑ i, ‖vv (E i () * ξ k - z • F i k)‖ ^ 2 := by
      intro k
      rw [hrow k, map_sum]
      have h2 : ‖∑ i, vv (E' () i * (E i () * ξ k - z • F i k))‖ ≤
          ∑ i, ‖T.rep (π (ι (E' () i)))‖ * ‖vv (E i () * ξ k - z • F i k)‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => hmulL _ _)
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have h3 : ∑ i, ∑ k, ‖vv (E i () * ξ k - E i () * ζ k)‖ ^ 2 ≤
        A * ∑ k, ‖vv (ξ k - ζ k)‖ ^ 2 := by
      rw [hA, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmulL _ _) 2
    calc ∑ k, ‖vv (ξ k - z • (Φ.map ε₀ ≫ Functor.OplaxMonoidal.η Φ).mat () k)‖ ^ 2
        ≤ ∑ k, A' * ∑ i, ‖vv (E i () * ξ k - z • F i k)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = A' * ∑ i, ∑ k, ‖vv (E i () * ξ k - z • F i k)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ A' * (C * ∑ i, ∑ k, ‖vv (E i () * ξ k - E i () * ζ k)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hg hA'0
      _ ≤ A' * (max C 0 * ∑ i, ∑ k, ‖vv (E i () * ξ k - E i () * ζ k)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)) hA'0
      _ ≤ A' * (max C 0 * (A * ∑ k, ‖vv (ξ k - ζ k)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (le_max_right _ _)) hA'0
      _ = A' * (max C 0 * A) * ∑ k, ‖vv (ξ k - ζ k)‖ ^ 2 := by ring

end Sector

end Subfactor
