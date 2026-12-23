/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TangencyPencil

/-!
# Tangencies with the wall of a family pushed in a wall chart

A family `(C, A)` of germs of tangles is pushed in a wall chart by the displacement
`Skein.KRel.tangencyDisp χ μ` with the coefficients `β u • a` at the time `u`
(`Skein.KRel.IsTangencyPush`).  Over the disc where `χ = 1` the coordinates of the pushed cores
are explicit in the coordinates `(x, y, h)` of the cores of `(C, A)`:
`x + β (w₀ + w₁ y + w₂ h)`, `y + β b h`, `h + β c y`, `a = ((w₀, w₁, w₂), (b, c))`.

## Main results

* `Skein.KRel.IsTangencyPush.apply_of_mem_coreRegion`: the coordinates of the pushed cores.
* `Skein.KRel.IsTangencyPush.isTangentAt_of_fst_eq`: the tangencies of the pushed cores with the
  wall depend only on the coefficients `(w₀, w₁, w₂)`.
* `Skein.KRel.IsTangencyPush.nondegenerate_of_isTangentAt`: for generic `(w₀, w₁, w₂)` all the
  tangencies of the pushed family are nondegenerate tangencies over the inner disc, at times
  strictly between `0` and `1`.
* `Skein.KRel.IsTangencyPush.deriv_of_mem_coreRegion`: the derivatives along the pushed cores of
  the coordinate along the wall and of the height.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

open Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W X : Set S} {n m : ℕ}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {C K K' : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A L L' : ℝ → Fin m → ℝ × ℝ → S × ℝ}
  {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {μ β : ℝ → ℝ} {a a' : (ℝ × ℝ × ℝ) × ℝ × ℝ}

/-- The cores of `(K, L)` are the cores of `(C, A)` pushed in the wall chart `ψ`: at the time
`u` a point `ψ q` of a core is moved to `ψ (q + tangencyDisp χ μ (β u • a, q))`, and the points
of the cores outside the wall chart are not moved. -/
structure IsTangencyPush (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ β : ℝ → ℝ) (a : (ℝ × ℝ × ℝ) × ℝ × ℝ)
    (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (K : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℝ → Fin m → ℝ × ℝ → S × ℝ) : Prop where
  /-- The points of the cores in the wall chart are pushed. -/
  apply_chart : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ q,
    core (C u) (A u) k s = ψ q → core (K u) (L u) k s = ψ (q + tangencyDisp χ μ (β u • a, q))
  /-- The points of the cores outside the wall chart are not moved. -/
  apply_of_notMem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
    core (C u) (A u) k s ∉ range ψ → core (K u) (L u) k s = core (C u) (A u) k s

/-- **The coordinates of the pushed cores over the inner disc.**  Where `χ = 1` and `μ = 1`,
the pushed point of a core lies over the domain of the base chart and has the coordinates
`x + β (w₀ + w₁ y + w₂ h)`, `y + β b h`, `h + β c y`, in the coordinates `(x, y, h)` of the
point of the core of `(C, A)`. -/
theorem IsTangencyPush.apply_of_mem_coreRegion (hK : IsTangencyPush ψ χ μ β a C A K L)
    (hψ : IsWallChart o W e ψ)
    (hχ1 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 5 / 4 → χ v = 1)
    (hμ1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      μ (core (C u) (A u) k s).2 = 1)
    {k : Fin n ⊕ Fin m} {p : ℝ × ℝ} (hp : p ∈ coreRegion e C A k (5 / 4)) :
    (core (K p.1) (L p.1) k p.2).1 ∈ e.source ∧
      e (core (K p.1) (L p.1) k p.2).1 0 = coreCoord ψ C A k p 0 + β p.1 * (a.1.1 +
        a.1.2.1 * coreCoord ψ C A k p 1 + a.1.2.2 * coreCoord ψ C A k p 2) ∧
      e (core (K p.1) (L p.1) k p.2).1 1 =
        coreCoord ψ C A k p 1 + β p.1 * (a.2.1 * coreCoord ψ C A k p 2) ∧
      (core (K p.1) (L p.1) k p.2).2 =
        coreCoord ψ C A k p 2 + β p.1 * (a.2.2 * coreCoord ψ C A k p 1) := by
  obtain ⟨hu, hs, hsrc, hr⟩ := hp
  have hF := hψ.isFibreChart
  have hrange : core (C p.1) (A p.1) k p.2 ∈ range ψ := hψ.mem_range_iff.2 hsrc
  have hq : core (C p.1) (A p.1) k p.2 = ψ (coreCoord ψ C A k p) :=
    (hF.apply_fibreInv hrange).symm
  have hχ : χ (shadowL (coreCoord ψ C A k p)) = 1 := by
    refine hχ1 _ ?_
    rw [coreCoord, ← hF.chart_proj_fibreInv hrange]
    exact hr
  have hμ : μ (coreCoord ψ C A k p 2) = 1 := by
    rw [coreCoord, hψ.fibreInv_apply_two hsrc]
    exact hμ1 _ (Ioo_subset_Icc_self hu) k _ (interior_subset hs)
  obtain ⟨h1, h2, h3, h4⟩ := hψ.chart_apply
    (coreCoord ψ C A k p + tangencyDisp χ μ (β p.1 • a, coreCoord ψ C A k p))
  rw [hK.apply_chart p.1 (Ioo_subset_Icc_self hu) k p.2 (interior_subset hs) _ hq]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h2, PiLp.add_apply, tangencyDisp_apply_zero, hχ, hμ]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [h3, PiLp.add_apply, tangencyDisp_apply_one, hχ, hμ]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [h4, PiLp.add_apply, tangencyDisp_apply_two, hχ, hμ]
    simp only [Prod.smul_snd, smul_eq_mul]
    ring

/-- A point of a pushed core over the domain of the base chart comes from a point of the core
of the given family over this domain. -/
theorem IsTangencyPush.mem_source (hK : IsTangencyPush ψ χ μ β a C A K L)
    (hψ : IsWallChart o W e ψ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core (K u) (L u) k s).1 ∈ e.source) :
    (core (C u) (A u) k s).1 ∈ e.source := by
  by_contra hC
  rw [hK.apply_of_notMem u hu k s hs fun hr => hC (hψ.mem_range_iff.1 hr)] at hsrc
  exact hC hsrc

/-- **Tangency depends only on the push across the wall.**  Two pushes of a family of germs of
tangles with the same coefficients `(w₀, w₁, w₂)` have the same tangencies with the wall. -/
theorem IsTangencyPush.isTangentAt_of_fst_eq (hK : IsTangencyPush ψ χ μ β a C A K L)
    (hK' : IsTangencyPush ψ χ μ β a' C A K' L') (ha : a.1 = a'.1) (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : Fin n ⊕ Fin m}
    {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) (ht : IsTangentAt e K L u k s) :
    IsTangentAt e K' L' u k s := by
  have hF := hψ.isFibreChart
  have hsrc := hK.mem_source hψ hu hs ht.1
  have hint := hψ.mem_interior_coreDom (hG.isTangleGerm hu) hs hsrc
  have hc : ContinuousAt (fun s' => (core (C u) (A u) k s').1) s :=
    (continuous_fst.comp_continuousOn ((hG.isTangleGerm hu).continuousOn_core k)).continuousAt
      (mem_interior_iff_mem_nhds.1 hint)
  have hev : (fun s' => e (core (K u) (L u) k s').1 0) =ᶠ[𝓝 s]
      fun s' => e (core (K' u) (L' u) k s').1 0 := by
    filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds hsrc),
      mem_interior_iff_mem_nhds.1 hint] with s' hs' hdom
    have hq := (hF.apply_fibreInv (hψ.mem_range_iff.2 hs')).symm
    have hsm : (β u • a).1 = (β u • a').1 := by rw [Prod.smul_fst, Prod.smul_fst, ha]
    rw [hK.apply_chart u hu k s' hdom _ hq, hK'.apply_chart u hu k s' hdom _ hq,
      (hψ.chart_apply _).2.1, (hψ.chart_apply _).2.1, PiLp.add_apply, PiLp.add_apply,
      tangencyDisp_apply_zero, tangencyDisp_apply_zero, hsm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hK'.apply_chart u hu k s hs _ (hF.apply_fibreInv (hψ.mem_range_iff.2 hsrc)).symm]
    exact (hψ.chart_apply _).1
  · have h2 : e (core (K u) (L u) k s).1 0 = e (core (K' u) (L' u) k s).1 0 := hev.self_of_nhds
    rw [← h2]
    exact ht.2.1
  · rw [← hev.deriv_eq]
    exact ht.2.2

/-- **The tangencies of a generic push.**  Let `(K, L)` be a push of the family `(C, A)`, with
the same ends, transverse to the wall; let it have no tangency with the wall outside the open
disc of radius `5/4`, and let the coefficients `(w₀, w₁, w₂)` be generic for the pencils of the
coordinates of the cores.  Then every tangency of `(K, L)` with the wall lies over the open disc
of radius `5/4`, at a time strictly between `0` and `1`, is nondegenerate, crosses the wall with
nonzero speed, and the derivatives along the core of `(C, A)` of the coordinate along the wall
and of the height do not both vanish there. -/
theorem IsTangencyPush.nondegenerate_of_isTangentAt (hK : IsTangencyPush ψ χ μ β a C A K L)
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (h0 : IsCoreTransverse o W (C 0) (A 0)) (h1 : IsCoreTransverse o W (C 1) (A 1))
    (hK0 : K 0 = C 0) (hL0 : L 0 = A 0) (hK1 : K 1 = C 1) (hL1 : L 1 = A 1)
    (hχ1 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 5 / 4 → χ v = 1)
    (hμ1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      μ (core (C u) (A u) k s).2 = 1)
    (hstat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core (C u) (A u) k s).1 ∈ e.source → 5 / 4 ≤ ‖e (core (C u) (A u) k s).1‖ →
      ¬IsTangentAt e K L u k s)
    (hgen : ∀ k, ∀ p ∈ coreRegion e C A k (5 / 4),
      coreCoord ψ C A k p 0 + β p.1 * (a.1.1 + a.1.2.1 * coreCoord ψ C A k p 1 +
        a.1.2.2 * coreCoord ψ C A k p 2) = 0 →
      deriv (fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (a.1.1 +
        a.1.2.1 * coreCoord ψ C A k (p.1, s) 1 + a.1.2.2 * coreCoord ψ C A k (p.1, s) 2))
          p.2 = 0 →
      (deriv (fun s => coreCoord ψ C A k (p.1, s) 1) p.2 ≠ 0 ∨
        deriv (fun s => coreCoord ψ C A k (p.1, s) 2) p.2 ≠ 0) →
      deriv (fun u => coreCoord ψ C A k (u, p.2) 0 + β u * (a.1.1 +
          a.1.2.1 * coreCoord ψ C A k (u, p.2) 1 + a.1.2.2 * coreCoord ψ C A k (u, p.2) 2))
            p.1 ≠ 0 ∧
        deriv (deriv fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (a.1.1 +
          a.1.2.1 * coreCoord ψ C A k (p.1, s) 1 + a.1.2.2 * coreCoord ψ C A k (p.1, s) 2))
            p.2 ≠ 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (ht : IsTangentAt e K L u k s) :
    (u, s) ∈ coreRegion e C A k (5 / 4) ∧
      deriv (deriv fun s' => e (core (K u) (L u) k s').1 0) s ≠ 0 ∧
      deriv (fun u' => e (core (K u') (L u') k s).1 0) u ≠ 0 ∧
      (deriv (fun s' => coreCoord ψ C A k (u, s') 1) s ≠ 0 ∨
        deriv (fun s' => coreCoord ψ C A k (u, s') 2) s ≠ 0) := by
  have hsrc := hK.mem_source hψ hu hs ht.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨ht1, ht2, ht3⟩ := ht
    rw [hK0, hL0] at ht1 ht2 ht3
    exact h0 e ψ hψ k s hs ht1 ht2 ht3
  have hu1 : u ≠ 1 := by
    rintro rfl
    obtain ⟨ht1, ht2, ht3⟩ := ht
    rw [hK1, hL1] at ht1 ht2 ht3
    exact h1 e ψ hψ k s hs ht1 ht2 ht3
  have hnorm : ‖e (core (C u) (A u) k s).1‖ < 5 / 4 := by
    by_contra h
    exact hstat u hu k s hs hsrc (not_lt.1 h) ht
  have hp : ((u, s) : ℝ × ℝ) ∈ coreRegion e C A k (5 / 4) :=
    ⟨⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩,
      hψ.mem_interior_coreDom (hG.isTangleGerm hu) hs hsrc, hsrc, hnorm⟩
  exact ⟨hp, hψ.nondegenerate_of_mem_coreRegion hG
    (fun p hp => (hK.apply_of_mem_coreRegion hψ hχ1 hμ1 hp).2.1) (hgen k) hp ht⟩

/-- **The slopes of the pushed cores over the inner disc.**  The derivatives along a pushed
core of the coordinate along the wall and of the height are `y' + β b h'` and `h' + β c y'`, in
the coordinates `(x, y, h)` of the core of `(C, A)`. -/
theorem IsTangencyPush.deriv_of_mem_coreRegion (hK : IsTangencyPush ψ χ μ β a C A K L)
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (hχ1 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 5 / 4 → χ v = 1)
    (hμ1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      μ (core (C u) (A u) k s).2 = 1)
    {k : Fin n ⊕ Fin m} {p : ℝ × ℝ} (hp : p ∈ coreRegion e C A k (5 / 4)) :
    deriv (fun s => e (core (K p.1) (L p.1) k s).1 1) p.2 =
        deriv (fun s => coreCoord ψ C A k (p.1, s) 1) p.2 +
          β p.1 * (a.2.1 * deriv (fun s => coreCoord ψ C A k (p.1, s) 2) p.2) ∧
      deriv (fun s => (core (K p.1) (L p.1) k s).2) p.2 =
        deriv (fun s => coreCoord ψ C A k (p.1, s) 2) p.2 +
          β p.1 * (a.2.2 * deriv (fun s => coreCoord ψ C A k (p.1, s) 1) p.2) := by
  have hopen := hψ.isOpen_coreRegion hG k (5 / 4)
  have hcont : Continuous fun s : ℝ => ((p.1, s) : ℝ × ℝ) := by fun_prop
  have hev : ∀ᶠ s in 𝓝 p.2, ((p.1, s) : ℝ × ℝ) ∈ coreRegion e C A k (5 / 4) :=
    hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hp)
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun s => coreCoord ψ C A k (p.1, s) i) p.2 :=
    fun i => by
      have h : DifferentiableAt ℝ (fun q : ℝ × ℝ => coreCoord ψ C A k q i) (p.1, p.2) :=
        ((hψ.contDiffOn_coreCoord hG k (5 / 4) i).contDiffAt (hopen.mem_nhds hp)).differentiableAt
          (by simp)
      exact h.comp p.2 (by fun_prop)
  constructor
  · have h1 : (fun s => e (core (K p.1) (L p.1) k s).1 1) =ᶠ[𝓝 p.2] fun s =>
        coreCoord ψ C A k (p.1, s) 1 + β p.1 * (a.2.1 * coreCoord ψ C A k (p.1, s) 2) := by
      filter_upwards [hev] with s hs using (hK.apply_of_mem_coreRegion hψ hχ1 hμ1 hs).2.2.1
    rw [h1.deriv_eq]
    exact ((hd 1).hasDerivAt.add (((hd 2).hasDerivAt.const_mul a.2.1).const_mul (β p.1))).deriv
  · have h2 : (fun s => (core (K p.1) (L p.1) k s).2) =ᶠ[𝓝 p.2] fun s =>
        coreCoord ψ C A k (p.1, s) 2 + β p.1 * (a.2.2 * coreCoord ψ C A k (p.1, s) 1) := by
      filter_upwards [hev] with s hs using (hK.apply_of_mem_coreRegion hψ hχ1 hμ1 hs).2.2.2
    rw [h2.deriv_eq]
    exact ((hd 2).hasDerivAt.add (((hd 1).hasDerivAt.const_mul a.2.2).const_mul (β p.1))).deriv

/-- For finitely many pairs `(α i, γ i)` of real numbers, not both zero, there are arbitrarily
small numbers `c` with `α i + c * γ i ≠ 0` for all `i`. -/
theorem exists_abs_lt_forall_add_mul_ne_zero {ι : Type*} (T : Finset ι) {α γ : ι → ℝ}
    (h : ∀ i ∈ T, α i ≠ 0 ∨ γ i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, |c| < δ ∧ ∀ i ∈ T, α i + c * γ i ≠ 0 := by
  classical
  obtain ⟨c, hc, hcT⟩ := (Ioo_infinite hδ).exists_notMem_finset (T.image fun i => -α i / γ i)
  refine ⟨c, abs_lt.2 ⟨by linarith [hc.1], hc.2⟩, fun i hi h0 => ?_⟩
  rcases eq_or_ne (γ i) 0 with hγ | hγ
  · rcases h i hi with hα | hγ'
    · exact hα (by simpa [hγ] using h0)
    · exact hγ' hγ
  · refine hcT (Finset.mem_image.2 ⟨i, hi, ?_⟩)
    field_simp
    linarith

end Skein.KRel
