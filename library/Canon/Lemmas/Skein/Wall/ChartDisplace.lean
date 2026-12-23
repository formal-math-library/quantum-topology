/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.WallChartChange

/-!
# Displacing a band of a germ of a tangle in a wall chart

Let `ψ` be a fibre chart and `g` a map into the manifold.  Read in the chart, the point `g z` is
displaced by the vector `Δ z`; where `Δ` vanishes the point is not moved, so that the chart is
used only on the support of `Δ`.  Applied to one band of a germ of a tangle, with a displacement
which vanishes along the core, this gives a germ of a tangle with the same cores, as soon as the
displaced band is immersed along the core.  All local modifications of the framing of a germ over
a wall chart are of this form.

## Main definitions

* `Skein.KRel.chartDisplace ψ Δ g`: the map `g` displaced by `Δ` in the chart `ψ`.
* `Skein.KRel.displaceBand ψ D k₀ c a`: the band maps of the germ `(c, a)` with the band of the
  component `k₀` displaced by `D`.

## Main results

* `Skein.KRel.contMDiffWithinAt_chartDisplace`, `Skein.KRel.contMDiffOn_chartDisplace`: the
  displaced map is smooth.
* `Skein.KRel.injective_mfderiv_chartDisplace`: it is immersed where the displaced map read in
  the chart is.
* `Skein.KRel.IsTangleGerm.displaceBand`: the germ with one band displaced is a germ of a tangle;
  `Skein.KRel.sameCores_displaceBand`: it has the same cores.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

section Def

variable {M P : Type*} {ψ : EuclideanSpace ℝ (Fin 3) → M} {Δ : P → EuclideanSpace ℝ (Fin 3)}
  {g : P → M}

open Classical in
/-- The map `g` displaced by `Δ` in the chart `ψ`: read in the chart, the point `g z` is moved
by the vector `Δ z`; where `Δ` vanishes the point is not moved (so the definition does not refer
to the chart there). -/
def chartDisplace (ψ : EuclideanSpace ℝ (Fin 3) → M) (Δ : P → EuclideanSpace ℝ (Fin 3))
    (g : P → M) (z : P) : M :=
  if Δ z = 0 then g z else ψ (Fibred.fibreInv ψ (g z) + Δ z)

/-- Where the displacement vanishes the displaced map is the given map. -/
theorem chartDisplace_of_eq_zero {z : P} (h : Δ z = 0) : chartDisplace ψ Δ g z = g z := by
  simp [chartDisplace, h]

/-- The displaced map at a point depends only on the values of the displacement and of the map at
the point. -/
theorem chartDisplace_congr {z z₁ : P} (hΔ : Δ z = Δ z₁) (hg : g z = g z₁) :
    chartDisplace ψ Δ g z = chartDisplace ψ Δ g z₁ := by
  simp only [chartDisplace, hΔ, hg]

end Def

section Chart

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Δ : P → EuclideanSpace ℝ (Fin 3)}
  {g : P → M}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- At the points which the given map sends into the chart, the displaced map is given by the
chart. -/
theorem chartDisplace_of_mem_range (hψ : IsFibreChart o p e ψ) {z : P} (hz : g z ∈ range ψ) :
    chartDisplace ψ Δ g z = ψ (fibreInv ψ (g z) + Δ z) := by
  by_cases h : Δ z = 0
  · rw [chartDisplace_of_eq_zero h, h, add_zero, hψ.apply_fibreInv hz]
  · simp [chartDisplace, h]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The displaced map read in the chart. -/
theorem fibreInv_chartDisplace (hψ : IsFibreChart o p e ψ) {z : P} (hz : g z ∈ range ψ) :
    fibreInv ψ (chartDisplace ψ Δ g z) = fibreInv ψ (g z) + Δ z := by
  rw [chartDisplace_of_mem_range hψ hz, hψ.fibreInv_apply]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The displaced map sends into the chart the points which the given map sends into the
chart. -/
theorem chartDisplace_mem_range (hψ : IsFibreChart o p e ψ) {z : P} (hz : g z ∈ range ψ) :
    chartDisplace ψ Δ g z ∈ range ψ := by
  rw [chartDisplace_of_mem_range hψ hz]
  exact mem_range_self _

omit [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] [NormedSpace ℝ P] in
/-- Near a point outside the support of the displacement, the displaced map is the given map. -/
theorem chartDisplace_eventuallyEq_of_notMem {z : P} (hz : z ∉ tsupport Δ) :
    chartDisplace ψ Δ g =ᶠ[𝓝 z] g := by
  filter_upwards [(isClosed_tsupport Δ).isOpen_compl.mem_nhds hz] with w hw
  exact chartDisplace_of_eq_zero (image_eq_zero_of_notMem_tsupport hw)

/-- **The displaced map is smooth** within a set at a point at which the given map is, if the
given map sends the point into the chart or the point is outside the support of the
displacement. -/
theorem contMDiffWithinAt_chartDisplace (hψ : IsFibreChart o p e ψ) {U : Set P} {z : P}
    (hg : ContMDiffWithinAt 𝓘(ℝ, P) I ∞ g U z) (hΔ : ContDiff ℝ ∞ Δ)
    (hz : z ∈ tsupport Δ → g z ∈ range ψ) :
    ContMDiffWithinAt 𝓘(ℝ, P) I ∞ (chartDisplace ψ Δ g) U z := by
  by_cases hzs : z ∈ tsupport Δ
  · have hr := hz hzs
    have hX : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun w => fibreInv ψ (g w) + Δ w) U z :=
      ((hψ.contMDiffAt_fibreInv hr).comp_contMDiffWithinAt z hg).add
        hΔ.contMDiff.contMDiffAt.contMDiffWithinAt
    have h3 : ContMDiffWithinAt 𝓘(ℝ, P) I ∞ (fun w => ψ (fibreInv ψ (g w) + Δ w)) U z :=
      hψ.contMDiff.contMDiffAt.comp_contMDiffWithinAt z hX
    refine h3.congr_of_eventuallyEq ?_ (chartDisplace_of_mem_range hψ hr)
    filter_upwards [hg.continuousWithinAt.preimage_mem_nhdsWithin
      (hψ.isOpen_range.mem_nhds hr)] with w hw
    exact chartDisplace_of_mem_range hψ hw
  · exact hg.congr_of_eventuallyEq
      ((chartDisplace_eventuallyEq_of_notMem hzs).filter_mono nhdsWithin_le_nhds)
      (chartDisplace_of_eq_zero (image_eq_zero_of_notMem_tsupport hzs))

/-- **The displaced map is smooth** on a set on which the given map is smooth and whose points
in the support of the displacement are sent into the chart. -/
theorem contMDiffOn_chartDisplace (hψ : IsFibreChart o p e ψ) {U : Set P}
    (hg : ContMDiffOn 𝓘(ℝ, P) I ∞ g U) (hΔ : ContDiff ℝ ∞ Δ)
    (hR : ∀ z ∈ tsupport Δ, z ∈ U → g z ∈ range ψ) :
    ContMDiffOn 𝓘(ℝ, P) I ∞ (chartDisplace ψ Δ g) U := fun z hz =>
  contMDiffWithinAt_chartDisplace hψ (hg z hz) hΔ fun hzs => hR z hzs hz

/-- **The displaced band is immersed** at a point which the given band sends into the chart, if
the displaced band read in the chart is immersed there. -/
theorem injective_mfderiv_chartDisplace (hψ : IsFibreChart o p e ψ) {g : ℝ × ℝ → M}
    {D : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hD : ContDiff ℝ ∞ D) {x : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g x) (hx : g x ∈ range ψ)
    (hinj : Injective (fderiv ℝ (fun y => fibreInv ψ (g y) + D y) x)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (chartDisplace ψ D g) x) := by
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (chartDisplace ψ D g) x :=
    (contMDiffWithinAt_chartDisplace hψ hg.contMDiffWithinAt hD fun _ => hx).contMDiffAt
      Filter.univ_mem
  rw [hψ.injective_mfderiv_iff hsm (chartDisplace_mem_range hψ hx)]
  have hev : (fun y => fibreInv ψ (chartDisplace ψ D g y)) =ᶠ[𝓝 x]
      fun y => fibreInv ψ (g y) + D y := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hx)] with y hy
    exact fibreInv_chartDisplace hψ hy
  rw [hev.fderiv_eq]
  exact hinj

end Chart

/-! ### One band of a germ of a tangle displaced -/

section Germ

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {D : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {k₀ : Fin n ⊕ Fin m}

/-- The band maps of the germ `(c, a)` with the band of the component `k₀` displaced by `D` in
the chart `ψ`. -/
def displaceBand (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (D : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (k₀ : Fin n ⊕ Fin m) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin n ⊕ Fin m) : ℝ × ℝ → S × ℝ :=
  if k = k₀ then chartDisplace ψ D (Sum.elim c a k) else Sum.elim c a k

omit [TopologicalSpace S] in
/-- The displaced band. -/
theorem displaceBand_self (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (D : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k₀ : Fin n ⊕ Fin m) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) :
    displaceBand ψ D k₀ c a k₀ = chartDisplace ψ D (Sum.elim c a k₀) :=
  if_pos rfl

omit [TopologicalSpace S] in
/-- The other bands are not changed. -/
theorem displaceBand_of_ne (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (D : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) {k k₀ : Fin n ⊕ Fin m} (h : k ≠ k₀) :
    displaceBand ψ D k₀ c a k = Sum.elim c a k :=
  if_neg h

omit [TopologicalSpace S] in
/-- The band maps of the germ made of the displaced bands. -/
theorem elim_displaceBand (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (D : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k₀ : Fin n ⊕ Fin m) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m) :
    Sum.elim (fun i => displaceBand ψ D k₀ c a (Sum.inl i))
      (fun j => displaceBand ψ D k₀ c a (Sum.inr j)) k = displaceBand ψ D k₀ c a k := by
  cases k <;> rfl

omit [TopologicalSpace S] in
/-- A point of a band at which the displacement vanishes is not moved. -/
theorem displaceBand_of_eq_zero (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (k₀ : Fin n ⊕ Fin m)
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m) {q : ℝ × ℝ}
    (h : D q = 0) : displaceBand ψ D k₀ c a k q = Sum.elim c a k q := by
  unfold displaceBand
  split_ifs
  · exact chartDisplace_of_eq_zero h
  · rfl

omit [TopologicalSpace S] in
/-- **The cores are not moved** by a displacement which vanishes along the cores. -/
theorem sameCores_displaceBand (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (k₀ : Fin n ⊕ Fin m)
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (hcore : ∀ s, D (s, 0) = 0) :
    SameCores (fun i => displaceBand ψ D k₀ c a (Sum.inl i)) c
      (fun j => displaceBand ψ D k₀ c a (Sum.inr j)) a := by
  intro k s _
  rw [core_eq_elim, core_eq_elim, elim_displaceBand]
  exact displaceBand_of_eq_zero ψ k₀ c a k (hcore s)

/-- **A germ of a tangle with one band displaced in a wall chart is a germ of a tangle.**  Let
the displacement `D` be smooth, vanish along the core, have period `1` along the core if the
component `k₀` is closed; let the band of `k₀` send the support of `D` into the chart, at
parameters which are not ends; and let the displaced band, read in the chart, be immersed along
the core. -/
theorem IsTangleGerm.displaceBand (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    (hD : ContDiff ℝ ∞ D) (hcore : ∀ s, D (s, 0) = 0)
    (hper : k₀.isLeft → ∀ s t, D (s + 1, t) = D (s, t))
    (hsupp : ∀ q ∈ tsupport D, q.1 ∈ coreDom (n := n) (m := m) k₀ →
      q.1 ∈ interior (coreDom (n := n) (m := m) k₀) ∧ (Sum.elim c a k₀ q).1 ∈ e.source)
    (himm : ∀ s, (s, (0 : ℝ)) ∈ tsupport D → s ∈ coreDom (n := n) (m := m) k₀ →
      Injective (fderiv ℝ (fun q => fibreInv ψ (Sum.elim c a k₀ q) + D q) (s, 0))) :
    IsTangleGerm I X (fun i => displaceBand ψ D k₀ c a (Sum.inl i))
      (fun j => displaceBand ψ D k₀ c a (Sum.inr j)) := by
  have hF := hψ.isFibreChart
  -- the cores are not moved
  have hc0 : ∀ k s, KRel.displaceBand ψ D k₀ c a k (s, 0) = Sum.elim c a k (s, 0) := fun k s =>
    displaceBand_of_eq_zero ψ k₀ c a k (hcore s)
  -- the ends are not moved
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s,
      KRel.displaceBand ψ D k₀ c a (Sum.inr j) (t, s) = a j (t, s) := by
    intro j t ht s
    by_cases hk : Sum.inr j = k₀
    · refine displaceBand_of_eq_zero ψ k₀ c a _ ?_
      by_contra hne
      have hts : ((t, s) : ℝ × ℝ) ∈ tsupport D := subset_tsupport D hne
      have htI : t ∈ coreDom (n := n) (m := m) k₀ := by
        rw [← hk, coreDom_inr]
        rcases ht with rfl | rfl
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
      have h1 := (hsupp _ hts htI).1
      rw [← hk, coreDom_inr, interior_Icc] at h1
      rcases ht with rfl | rfl
      · exact lt_irrefl _ h1.1
      · exact lt_irrefl _ h1.2
    · rw [displaceBand_of_ne ψ D c a hk]
      rfl
  refine ⟨⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩,
    fun j => ?_, fun j t ht => ?_, fun j j' t ht t' ht' h => ?_, fun i s j t ht => ?_,
    fun j t ht s => ?_, fun j t ht s => ?_, fun j t ht => ?_, fun j j' t ht t' ht' => ?_⟩ <;>
    beta_reduce at *
  · -- smoothness of the closed bands
    by_cases hk : Sum.inl i = k₀
    · rw [← hk, displaceBand_self]
      refine contMDiffOn_univ.1 (contMDiffOn_chartDisplace hF (hg.closed.1 i).contMDiffOn hD
        fun z hz _ => hψ.mem_range_iff.2 ?_)
      have := (hsupp z hz (by rw [← hk]; exact mem_univ _)).2
      rwa [← hk] at this
    · rw [displaceBand_of_ne ψ D c a hk]
      exact hg.closed.1 i
  · -- period
    by_cases hk : Sum.inl i = k₀
    · rw [← hk, displaceBand_self]
      exact chartDisplace_congr (hper (by rw [← hk]; rfl) s t) (hg.closed.2.1 i s t)
    · rw [displaceBand_of_ne ψ D c a hk]
      exact hg.closed.2.1 i s t
  · -- the closed bands are immersed along the cores
    by_cases hk : Sum.inl i = k₀
    · rw [← hk, displaceBand_self]
      by_cases hs : ((s, 0) : ℝ × ℝ) ∈ tsupport D
      · have h1 := (hsupp _ hs (by rw [← hk]; exact mem_univ _)).2
        have h2 := himm s hs (by rw [← hk]; exact mem_univ _)
        rw [← hk] at h1 h2
        exact injective_mfderiv_chartDisplace hF hD (hg.closed.1 i).contMDiffAt
          (hψ.mem_range_iff.2 h1) h2
      · rw [(chartDisplace_eventuallyEq_of_notMem hs).mfderiv_eq]
        exact hg.closed.2.2.1 i s
    · rw [displaceBand_of_ne ψ D c a hk]
      exact hg.closed.2.2.1 i s
  · rw [hc0, hc0] at h
    exact hg.closed.2.2.2.1 i j s s' h
  · rw [hc0]
    exact hg.closed.2.2.2.2 i s
  · -- smoothness of the arcs
    by_cases hk : Sum.inr j = k₀
    · rw [← hk, displaceBand_self]
      refine contMDiffOn_chartDisplace hF (hg.contMDiffOn j) hD
        fun z hz hzU => hψ.mem_range_iff.2 ?_
      have := (hsupp z hz (by rw [← hk, coreDom_inr]; exact hzU.1)).2
      rwa [← hk] at this
    · rw [displaceBand_of_ne ψ D c a hk]
      exact hg.contMDiffOn j
  · -- the arcs are immersed along the cores
    by_cases hk : Sum.inr j = k₀
    · rw [← hk, displaceBand_self]
      by_cases hs : ((t, 0) : ℝ × ℝ) ∈ tsupport D
      · have h0 := hsupp _ hs (by rw [← hk, coreDom_inr]; exact ht)
        have h2 := himm t hs (by rw [← hk, coreDom_inr]; exact ht)
        rw [← hk] at h0 h2
        rw [coreDom_inr, interior_Icc] at h0
        have hnhds : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
          prod_mem_nhds (Icc_mem_nhds h0.1.1 h0.1.2) Filter.univ_mem
        rw [mfderivWithin_of_mem_nhds hnhds]
        exact injective_mfderiv_chartDisplace hF hD ((hg.contMDiffOn j).contMDiffAt hnhds)
          (hψ.mem_range_iff.2 h0.2) h2
      · rw [((chartDisplace_eventuallyEq_of_notMem hs).filter_mono
          nhdsWithin_le_nhds).mfderivWithin_eq
          (chartDisplace_of_eq_zero (image_eq_zero_of_notMem_tsupport hs))]
        exact hg.injective_mfderivWithin j t ht
    · rw [displaceBand_of_ne ψ D c a hk]
      exact hg.injective_mfderivWithin j t ht
  · rw [hc0, hc0] at h
    exact hg.arc_injective j j' t ht t' ht' h
  · rw [hc0, hc0]
    exact hg.closed_ne_arc i s j t ht
  · -- the boundary
    by_cases hz : D (t, s) = 0
    · rw [displaceBand_of_eq_zero ψ k₀ c a _ hz]
      exact hg.mem_boundary_iff j t ht s
    · by_cases hk : Sum.inr j = k₀
      · have hts : ((t, s) : ℝ × ℝ) ∈ tsupport D := subset_tsupport D hz
        have h1 := (hsupp _ hts (by rw [← hk, coreDom_inr]; exact ht)).1
        rw [← hk, coreDom_inr, interior_Icc] at h1
        have h2 : KRel.displaceBand ψ D k₀ c a (Sum.inr j) (t, s) ∈ range ψ := by
          rw [← hk, displaceBand_self, chartDisplace, if_neg hz]
          exact mem_range_self _
        obtain ⟨y, hy⟩ := h2
        refine iff_of_false (fun hb => ?_) (fun h => ?_)
        · rw [← hy] at hb
          exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (hF.isInteriorPoint y) hb
        · rcases h with rfl | rfl
          · exact lt_irrefl _ h1.1
          · exact lt_irrefl _ h1.2
      · rw [displaceBand_of_ne ψ D c a hk]
        exact hg.mem_boundary_iff j t ht s
  · rw [hend j t ht s, hend j t ht 0]
    exact hg.end_vertical j t ht s
  · have hfun : (fun s => (KRel.displaceBand ψ D k₀ c a (Sum.inr j) (t, s)).2) =
        fun s => (a j (t, s)).2 := funext fun s => by rw [hend j t ht s]
    rw [hfun]
    exact hg.end_upward j t ht
  · rw [hc0, hc0]
    exact hg.end_height j j' t ht t' ht'

end Germ

end Skein.KRel
