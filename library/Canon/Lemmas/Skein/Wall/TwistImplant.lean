/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.AffineGerm

/-!
# Implanting germs given in a wall chart

Along a window of one core, over a wall chart `ψ`, the band of a germ of a tangle is replaced by
`ψ ∘ M`, for a map `M` of the plane into `ℝ³` which coincides with the given band, read in the
chart, off an inner window.  Unlike the modifications of the framing
(`Skein.KRel.IsTangleGerm.displaceBand`), the core moves: it has to stay embedded and away from
the other cores, which is ensured by a set of the chart free of other points of the cores.

## Main results

* `Skein.KRel.exists_periodic_one_of_window`: a family of maps of the line, with parameters,
  which vanish outside a window shorter than `1` is made periodic.
* `Skein.KRel.IsTangleGerm.displaceBand_of_sameParam`: a germ of a tangle with one band
  displaced in a wall chart, the cores staying embedded and disjoint, is a germ of a tangle;
  `Skein.KRel.IsTangleGerm.isTangleGermFamily_displaceBand`: the same for a smooth family of
  displacements.
* `Skein.KRel.exists_implant_germ_family_of_subset`, `Skein.KRel.exists_implant_germ_family`: a
  smooth family of germs given in the chart is implanted along a window.
* `Skein.KRel.exists_implant_family`, `Skein.KRel.exists_implant_germ`: a family, respectively
  one germ, implanted into a standard vertical band with a free box around it.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Periods, with parameters -/

/-- A function which vanishes at distance at least `r` from `s₀` takes the same value at
the translate of `s` by the integer nearest to `s - s₀` and at its translate by any integer `z`
for which the translate lies at distance less than `1 - r` from `s₀`. -/
theorem apply_sub_round_eq {V : Type*} [Zero V] {f : ℝ → V} {s₀ r : ℝ}
    (h0 : ∀ s, r ≤ |s - s₀| → f s = 0) {s : ℝ} {z : ℤ} (hs : |s - z - s₀| < 1 - r) :
    f (s - round (s - s₀)) = f (s - z) := by
  have hk := abs_sub_round (s - s₀)
  generalize round (s - s₀) = k at hk ⊢
  rcases eq_or_ne k z with h | h
  · rw [h]
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - z| := by
      have : (1 : ℤ) ≤ |k - z| := Int.one_le_abs (sub_ne_zero.2 h)
      exact_mod_cast this
    have e : (s - z - s₀) - (s - s₀ - k) = (k : ℝ) - z := by ring
    have h3 := abs_sub (s - z - s₀) (s - s₀ - k)
    rw [e] at h3
    have e' : s - k - s₀ = s - s₀ - k := by ring
    rw [h0 (s - k) (by rw [e']; linarith), h0 (s - z) (by linarith)]

/-- A jointly smooth family of maps of the line, with parameters in a normed space, which vanish
outside a window shorter than `1`, is made periodic of period `1`: the new family is at every
point an integer translate of the given one, the translate by `z` wherever it lies at distance
less than `1 - r` from the centre of the window. -/
theorem exists_periodic_one_of_window {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B₀ : P → ℝ → V}
    (hB : ContDiff ℝ ∞ fun p : P × ℝ => B₀ p.1 p.2) {s₀ r : ℝ} (hr : r < 1 / 2)
    (h0 : ∀ p s, r ≤ |s - s₀| → B₀ p s = 0) :
    ∃ B : P → ℝ → V, (ContDiff ℝ ∞ fun p : P × ℝ => B p.1 p.2) ∧
      (∀ p s, B p (s + 1) = B p s) ∧ (∀ s, ∃ z : ℤ, ∀ p, B p s = B₀ p (s - z)) ∧
      ∀ p s, ∀ z : ℤ, |s - z - s₀| < 1 - r → B p s = B₀ p (s - z) := by
  refine ⟨fun p s => B₀ p (s - round (s - s₀)), ?_, fun p s => ?_,
    fun s => ⟨round (s - s₀), fun p => rfl⟩, fun p s z hz => apply_sub_round_eq (h0 p) hz⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨p₁, s₁⟩
    have hsm : ContDiff ℝ ∞ fun p : P × ℝ => B₀ p.1 (p.2 - round (s₁ - s₀)) :=
      hB.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : P × ℝ | |p.2 - round (s₁ - s₀) - s₀| < 1 - r} :=
      isOpen_lt (by fun_prop) continuous_const
    have hmem : ((p₁, s₁) : P × ℝ) ∈ {p : P × ℝ | |p.2 - round (s₁ - s₀) - s₀| < 1 - r} := by
      have h := abs_sub_round (s₁ - s₀)
      have e : s₁ - round (s₁ - s₀) - s₀ = s₁ - s₀ - round (s₁ - s₀) := by ring
      show |s₁ - round (s₁ - s₀) - s₀| < 1 - r
      rw [e]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact apply_sub_round_eq (h0 p.1) hp
  · show B₀ p (s + 1 - round (s + 1 - s₀)) = B₀ p (s - round (s - s₀))
    have e : s + 1 - s₀ = s - s₀ + 1 := by ring
    rw [e, round_add_one]
    congr 1
    push_cast
    ring


/-! ### Displacements which move the core -/

section Displace

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **A germ of a tangle with one band displaced in a wall chart, the core moving.**  Let the
displacement `D` be smooth, of period `1` along the core if the component `k₀` is closed; let
the band of `k₀` send the support of `D` into the chart, at parameters which are not ends; let
the displaced band, read in the chart, be immersed along its core; and let the cores of the
displaced bands be embedded and pairwise disjoint.  Then the displaced bands are a germ of a
tangle. -/
theorem IsTangleGerm.displaceBand_of_sameParam {D : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a) (hD : ContDiff ℝ ∞ D)
    (hper : k₀.isLeft → ∀ s t, D (s + 1, t) = D (s, t))
    (hsupp : ∀ q ∈ tsupport D, q.1 ∈ coreDom (n := n) (m := m) k₀ →
      q.1 ∈ interior (coreDom (n := n) (m := m) k₀) ∧ (Sum.elim c a k₀ q).1 ∈ e.source)
    (himm : ∀ s, (s, (0 : ℝ)) ∈ tsupport D → s ∈ coreDom (n := n) (m := m) k₀ →
      Injective (fderiv ℝ (fun q => fibreInv ψ (Sum.elim c a k₀ q) + D q) (s, 0)))
    (hinj : ∀ k s k' s', s ∈ coreDom (n := n) (m := m) k → s' ∈ coreDom (n := n) (m := m) k' →
      KRel.displaceBand ψ D k₀ c a k (s, 0) = KRel.displaceBand ψ D k₀ c a k' (s', 0) →
      SameParam k k' s s') :
    IsTangleGerm I X (fun i => KRel.displaceBand ψ D k₀ c a (Sum.inl i))
      (fun j => KRel.displaceBand ψ D k₀ c a (Sum.inr j)) := by
  have hF := hψ.isFibreChart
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
  have hmem01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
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
  · -- the closed cores are embedded
    obtain ⟨hij, h | ⟨-, z, hz⟩⟩ := hinj (Sum.inl i) s (Sum.inl j) s' (mem_univ _) (mem_univ _) h
    · exact ⟨Sum.inl.inj hij, 0, by simpa using h.symm⟩
    · exact ⟨Sum.inl.inj hij, z, hz⟩
  · -- the closed cores are in the interior
    by_cases hz : D (s, 0) = 0
    · rw [displaceBand_of_eq_zero ψ k₀ c a _ hz]
      exact hg.closed.2.2.2.2 i s
    · by_cases hk : Sum.inl i = k₀
      · rw [← hk, displaceBand_self, chartDisplace, if_neg hz]
        exact hF.isInteriorPoint _
      · rw [displaceBand_of_ne ψ D c a hk]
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
  · -- the cores of the arcs are embedded
    obtain ⟨hjj, h | ⟨hl, -⟩⟩ := hinj (Sum.inr j) t (Sum.inr j') t' ht ht' h
    · exact ⟨Sum.inr.inj hjj, h⟩
    · exact absurd hl (by simp)
  · -- no closed core meets the core of an arc
    intro h
    exact Sum.inl_ne_inr (hinj (Sum.inl i) s (Sum.inr j) t (mem_univ _) ht h).1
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
  · rw [hend j t ht 0, hend j' t' ht' 0]
    exact hg.end_height j j' t ht t' ht'


/-- **A family of germs of tangles with one band displaced in a wall chart.**  Let the
displacements `D u` of the band of the component `k₀` of a germ of a tangle be jointly smooth,
of period `1` along the core if the component is closed, and vanish off a closed set `K` of the
strip which the band sends into the chart, at parameters which are not ends; for the times of
`[0, 1]` let the displaced band, read in the chart, be immersed along its core, and let the
cores of the displaced bands be embedded and pairwise disjoint.  Then the displaced bands form a
smooth family of germs of tangles. -/
theorem IsTangleGerm.isTangleGermFamily_displaceBand
    {D : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) (hD : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => D z.1 z.2)
    (hper : k₀.isLeft → ∀ u s t, D u (s + 1, t) = D u (s, t))
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) (hDK : ∀ u q, q ∉ K → D u q = 0)
    (hsupp : ∀ q ∈ K, q.1 ∈ coreDom (n := n) (m := m) k₀ →
      q.1 ∈ interior (coreDom (n := n) (m := m) k₀) ∧ (Sum.elim c a k₀ q).1 ∈ e.source)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, (s, (0 : ℝ)) ∈ tsupport (D u) →
      s ∈ coreDom (n := n) (m := m) k₀ →
      Injective (fderiv ℝ (fun q => fibreInv ψ (Sum.elim c a k₀ q) + D u q) (s, 0)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k s k' s', s ∈ coreDom (n := n) (m := m) k →
      s' ∈ coreDom (n := n) (m := m) k' →
      KRel.displaceBand ψ (D u) k₀ c a k (s, 0) = KRel.displaceBand ψ (D u) k₀ c a k' (s', 0) →
      SameParam k k' s s') :
    IsTangleGermFamily I X (fun u i => KRel.displaceBand ψ (D u) k₀ c a (Sum.inl i))
      (fun u j => KRel.displaceBand ψ (D u) k₀ c a (Sum.inr j)) := by
  have hF := hψ.isFibreChart
  have hsub : ∀ u, tsupport (D u) ⊆ K := fun u =>
    closure_minimal (fun q hq => by_contra fun hn => hq (hDK u q hn)) hK
  have hsub' : tsupport (fun z : ℝ × ℝ × ℝ => D z.1 z.2) ⊆ Prod.snd ⁻¹' K :=
    closure_minimal (fun z hz => by_contra fun hn => hz (hDK z.1 z.2 hn))
      (hK.preimage continuous_snd)
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × ℝ × ℝ => z.2 :=
    contMDiff_iff_contDiff.2 contDiff_snd
  refine ⟨fun i => ?_, fun j => ?_, fun u hu => ?_⟩
  · by_cases hk : Sum.inl i = k₀
    · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
          (chartDisplace ψ (fun z : ℝ × ℝ × ℝ => D z.1 z.2) fun z : ℝ × ℝ × ℝ => c i z.2) univ :=
        contMDiffOn_chartDisplace hF ((hg.closed.1 i).comp hφ).contMDiffOn hD fun z hz _ =>
          hψ.mem_range_iff.2 (by
            have := (hsupp z.2 (hsub' hz) (by rw [← hk]; exact mem_univ _)).2
            rwa [← hk] at this)
      refine (contMDiffOn_univ.1 h1).congr fun z => ?_
      show KRel.displaceBand ψ (D z.1) k₀ c a (Sum.inl i) z.2 = _
      rw [← hk, displaceBand_self]
      rfl
    · refine ((hg.closed.1 i).comp hφ).congr fun z => ?_
      show KRel.displaceBand ψ (D z.1) k₀ c a (Sum.inl i) z.2 = _
      rw [displaceBand_of_ne ψ (D z.1) c a hk]
      rfl
  · have hmaps : MapsTo (fun z : ℝ × ℝ × ℝ => z.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))
        (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz => hz.2
    by_cases hk : Sum.inr j = k₀
    · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
          (chartDisplace ψ (fun z : ℝ × ℝ × ℝ => D z.1 z.2) fun z : ℝ × ℝ × ℝ => a j z.2)
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
        contMDiffOn_chartDisplace hF ((hg.contMDiffOn j).comp hφ.contMDiffOn hmaps) hD
          fun z hz hzU => hψ.mem_range_iff.2 (by
            have := (hsupp z.2 (hsub' hz) (by rw [← hk, coreDom_inr]; exact hzU.2.1)).2
            rwa [← hk] at this)
      refine h1.congr fun z _ => ?_
      show KRel.displaceBand ψ (D z.1) k₀ c a (Sum.inr j) z.2 = _
      rw [← hk, displaceBand_self]
      rfl
    · refine ((hg.contMDiffOn j).comp hφ.contMDiffOn hmaps).congr fun z _ => ?_
      show KRel.displaceBand ψ (D z.1) k₀ c a (Sum.inr j) z.2 = _
      rw [displaceBand_of_ne ψ (D z.1) c a hk]
      rfl
  · have hDu : ContDiff ℝ ∞ (D u) :=
      hD.comp (contDiff_const.prodMk contDiff_id)
    exact hg.displaceBand_of_sameParam hψ hDu (fun hl => hper hl u)
      (fun q hq => hsupp q (hsub u hq)) (himm u hu) (hinj u hu)

end Displace


/-! ### Implanting a germ given in a wall chart -/

section Implant

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- The standard vertical band over the first axis of `ℝ³`, at the height `z₀`, is smooth. -/
theorem contDiff_standardBand (z₀ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[p.1, 0, z₀ + p.2] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_fst
  · exact contDiff_const
  · exact contDiff_const.add contDiff_snd

/-- **A family of germs given in a wall chart is implanted into a germ of a tangle.**  Let the
band of the component `k₀` of the germ `(c, a)` be `ψ ∘ M₀` along a window: at the parameter
`s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, and for `|t| ≤ τ`; and let `Q` be a set of the chart which contains
no other point of the cores.  Let `M u` be a jointly smooth family of maps of the plane into
`ℝ³` which, for the times of a set `T` containing `[0, 1]`, coincide with `M₀` off the inner
window `(y₁, y₂)` and which, for the times of `[0, 1]`, are immersions along the first axis
whose cores are injective on the window and stay in `Q`.  Then there is a smooth family of
germs of tangles which at the times of `T` are `ψ ∘ M u` on the window, for `|t| ≤ τ / 3`, and
`(c, a)` off the inner window; at the times at which `M u` is `M₀`, it is the germ `(c, a)`. -/
theorem exists_implant_germ_family_of_subset (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {M₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hM₀ : ContDiff ℝ ∞ M₀)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ → Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (M₀ (x, t)))
    {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    {M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2) {T : Set ℝ} (hT : Icc (0 : ℝ) 1 ⊆ T)
    (hMstd : ∀ u ∈ T, ∀ x t, x ∉ Ioo y₁ y₂ → M u (x, t) = M₀ (x, t))
    (hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ (M u) (x, 0)))
    (hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc x₁ x₂))
    (hMbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, M u (x, 0) ∈ Q) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧
      (∀ u ∈ T, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) ∧
      (∀ u ∈ T, ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim (C u) (A u) k₀ (s₀ + ℓ * x, t) = ψ (M u (x, t))) ∧
      ∀ u, (∀ x t, M u (x, t) = M₀ (x, t)) → C u = c ∧ A u = a := by
  have hF := hψ.isFibreChart
  obtain ⟨hy₁, hy₁₂, hy₂⟩ := hy
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  -- the centre of the inner window, its radius, and the radius of a larger window
  set cx : ℝ := (y₁ + y₂) / 2 with hcx
  set ρ : ℝ := min (y₁ - x₁) (x₂ - y₂) / 2 with hρdef
  have hρ : 0 < ρ := by
    have := lt_min (sub_pos.2 hy₁) (sub_pos.2 hy₂)
    rw [hρdef]
    linarith
  have hρ1 : ρ < y₁ - x₁ := by
    have := min_le_left (y₁ - x₁) (x₂ - y₂)
    have h2 := lt_min (sub_pos.2 hy₁) (sub_pos.2 hy₂)
    rw [hρdef]
    linarith
  have hρ2 : ρ < x₂ - y₂ := by
    have := min_le_right (y₁ - x₁) (x₂ - y₂)
    have h2 := lt_min (sub_pos.2 hy₁) (sub_pos.2 hy₂)
    rw [hρdef]
    linarith
  set sc : ℝ := s₀ + ℓ * cx with hsc
  set r : ℝ := ℓ * ((y₂ - y₁) / 2) with hr
  set r' : ℝ := ℓ * ((y₂ - y₁) / 2 + ρ) with hr'
  have e1 : sc - r = s₀ + y₁ * ℓ := by rw [hsc, hr, hcx]; ring
  have e2 : sc + r = s₀ + y₂ * ℓ := by rw [hsc, hr, hcx]; ring
  have e1' : sc - r' = s₀ + (y₁ - ρ) * ℓ := by rw [hsc, hr', hcx]; ring
  have e2' : sc + r' = s₀ + (y₂ + ρ) * ℓ := by rw [hsc, hr', hcx]; ring
  have hr2 : r' < 1 / 2 := by
    have h1 : ℓ * ((y₂ - y₁) + 2 * ρ) < ℓ * (x₂ - x₁) := mul_lt_mul_of_pos_left (by linarith) hℓ
    rw [hr']
    linarith
  have hxs : ∀ σ : ℝ, σ = s₀ + ℓ * ((σ - s₀) / ℓ) := fun σ => by
    field_simp
    ring
  have hIoo : ∀ σ : ℝ, (σ - s₀) / ℓ ∈ Ioo y₁ y₂ → |σ - sc| < r := fun σ hσ => by
    rw [mem_Ioo, lt_div_iff₀ hℓ, div_lt_iff₀ hℓ] at hσ
    rw [abs_lt]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hIcc : ∀ σ : ℝ, |σ - sc| ≤ r → (σ - s₀) / ℓ ∈ Icc y₁ y₂ := fun σ hσ => by
    rw [abs_le] at hσ
    rw [mem_Icc, le_div_iff₀ hℓ, div_le_iff₀ hℓ]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hIcc' : ∀ σ : ℝ, |σ - sc| ≤ r' → (σ - s₀) / ℓ ∈ Icc x₁ x₂ := fun σ hσ => by
    rw [abs_le] at hσ
    have h1 : x₁ * ℓ < (y₁ - ρ) * ℓ := mul_lt_mul_of_pos_right (by linarith) hℓ
    have h2 : (y₂ + ρ) * ℓ < x₂ * ℓ := mul_lt_mul_of_pos_right (by linarith) hℓ
    rw [mem_Icc, le_div_iff₀ hℓ, div_le_iff₀ hℓ]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hyx : Icc y₁ y₂ ⊆ Icc x₁ x₂ := Icc_subset_Icc hy₁.le hy₂.le
  have hW : ∀ x ∈ Icc x₁ x₂, s₀ + ℓ * x ∈ Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) := fun x hx =>
    ⟨by have := mul_le_mul_of_nonneg_left hx.1 hℓ.le; linarith,
      by have := mul_le_mul_of_nonneg_left hx.2 hℓ.le; linarith⟩
  have hfar : ∀ x ∈ Icc x₁ x₂, |s₀ + ℓ * x - sc| < 1 - r' := fun x hx => by
    have h1 := mul_le_mul_of_nonneg_left hx.1 hℓ.le
    have h2 := mul_le_mul_of_nonneg_left hx.2 hℓ.le
    have h3 : ℓ * (y₂ + ρ) < ℓ * x₂ := mul_lt_mul_of_pos_left (by linarith) hℓ
    have h4 : ℓ * x₁ < ℓ * (y₁ - ρ) := mul_lt_mul_of_pos_left (by linarith) hℓ
    rw [abs_lt, hsc, hr', hcx]
    constructor <;> linarith
  -- integer translates of the parameters of the window
  have hbz : ∀ (s : ℝ) (z : ℤ), (k₀.isLeft ∨ z = 0) → ∀ t,
      Sum.elim c a k₀ (s, t) = Sum.elim c a k₀ (s - z, t) := by
    rintro s z (hl | rfl) t
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hl
      have h1 := apply_add_int_of_periodic (hg.closed.2.1 i) z (s - z) t
      rw [sub_add_cancel] at h1
      exact h1
    · simp
  have hz0 : ∀ (s : ℝ) (z : ℤ), s ∈ coreDom (n := n) (m := m) k₀ →
      s - z ∈ Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) →
      s ∈ interior (coreDom (n := n) (m := m) k₀) ∧ (k₀.isLeft ∨ z = 0) := by
    intro s z hs hz
    have hmem := hwin hz
    rcases k₀ with i | j
    · exact ⟨by rw [coreDom_inl, interior_univ]; exact mem_univ _, Or.inl rfl⟩
    · rw [coreDom_inr, interior_Icc] at hmem
      rw [coreDom_inr] at hs
      have hz0 : z = 0 := by
        have h1 : (z : ℝ) < 1 := by linarith [hmem.1, hs.2]
        have h2 : (-1 : ℝ) < z := by linarith [hmem.2, hs.1]
        have h1' : z < 1 := by exact_mod_cast h1
        have h2' : -1 < z := by exact_mod_cast h2
        omega
      subst hz0
      rw [Int.cast_zero, sub_zero] at hmem
      exact ⟨by rw [coreDom_inr, interior_Icc]; exact hmem, Or.inr rfl⟩
  -- the cut-offs along and across the band
  let lam : ContDiffBump cx := ⟨(y₂ - y₁) / 2, (y₂ - y₁) / 2 + ρ, by linarith, by linarith⟩
  have hlam1 : ∀ x ∈ Icc y₁ y₂, lam x = 1 := fun x hx =>
    lam.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      show -((y₂ - y₁) / 2) ≤ x - cx ∧ x - cx ≤ (y₂ - y₁) / 2
      exact ⟨by linarith [hx.1, hcx], by linarith [hx.2, hcx]⟩)
  have hlam0 : ∀ σ : ℝ, r' ≤ |σ - sc| → lam ((σ - s₀) / ℓ) = 0 := fun σ hσ =>
    lam.zero_of_le_dist (by
      have e : (σ - s₀) / ℓ - cx = (σ - sc) / ℓ := by
        rw [hsc]
        field_simp
        ring
      rw [Real.dist_eq, e, abs_div, abs_of_pos hℓ, le_div_iff₀ hℓ]
      show ((y₂ - y₁) / 2 + ρ) * ℓ ≤ |σ - sc|
      rw [hr'] at hσ
      linarith)
  have hτ3 : 0 < τ / 3 := by positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨τ / 3, 2 * (τ / 3), hτ3, by linarith⟩
  have hχ1 : ∀ t : ℝ, |t| ≤ τ / 3 → χ t = 1 := fun t ht =>
    χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using ht)
  have hχ0 : ∀ t : ℝ, 2 * (τ / 3) ≤ |t| → χ t = 0 := fun t ht =>
    χ.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  -- the displacement over the window, made periodic
  set B₀ : ℝ × ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun p s =>
    (lam ((s - s₀) / ℓ) * χ p.2) •
      (M p.1 ((s - s₀) / ℓ, p.2) - M₀ ((s - s₀) / ℓ, p.2)) with hB₀
  have hB₀sm : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => B₀ p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.1.1, ((p.2 - s₀) / ℓ, p.1.2)) := by
      fun_prop
    have h2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => ((p.2 - s₀) / ℓ, p.1.2) := by fun_prop
    have h3 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.2 - s₀) / ℓ := by fun_prop
    exact ((lam.contDiff.comp h3).mul (χ.contDiff.comp (contDiff_snd.comp contDiff_fst))).smul
      ((hM.comp h1).sub (hM₀.comp h2))
  have hB₀0 : ∀ p s, r' ≤ |s - sc| → B₀ p s = 0 := fun p s hs => by
    simp only [hB₀]
    rw [hlam0 s hs, zero_mul, zero_smul]
  have hB₀T : ∀ u ∈ T, ∀ t s, B₀ (u, t) s =
      χ t • (M u ((s - s₀) / ℓ, t) - M₀ ((s - s₀) / ℓ, t)) := by
    intro u hu t s
    simp only [hB₀]
    by_cases hx : (s - s₀) / ℓ ∈ Ioo y₁ y₂
    · rw [hlam1 _ (Ioo_subset_Icc_self hx), one_mul]
    · rw [hMstd u hu _ t hx, sub_self, smul_zero, smul_zero]
  obtain ⟨B, hBsm, hBper, hBz, hBeq⟩ := exists_periodic_one_of_window hB₀sm hr2 hB₀0
  set D : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun u q => B (u, q.2) q.1 with hD
  have hDsm : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => D z.1 z.2 := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => ((z.1, z.2.2), z.2.1) := by fun_prop
    exact hBsm.comp h1
  have hDper : ∀ u s t, D u (s + 1, t) = D u (s, t) := fun u s t => hBper (u, t) s
  -- where the displacements do not vanish
  have hDne' : ∀ u s t, D u (s, t) ≠ 0 → ∃ z : ℤ, |s - z - sc| < r' ∧ |t| < 2 * (τ / 3) := by
    intro u s t hne
    obtain ⟨z, hz⟩ := hBz s
    refine ⟨z, ?_⟩
    by_contra hn
    refine hne ?_
    show B (u, t) s = 0
    rw [hz (u, t)]
    by_cases h1 : |s - z - sc| < r'
    · have h2 : 2 * (τ / 3) ≤ |t| := not_lt.1 fun h => hn ⟨h1, h⟩
      simp only [hB₀]
      rw [hχ0 t h2, mul_zero, zero_smul]
    · exact hB₀0 _ _ (not_lt.1 h1)
  have hDne : ∀ u ∈ T, ∀ s t, D u (s, t) ≠ 0 →
      ∃ z : ℤ, |s - z - sc| < r ∧ |t| < 2 * (τ / 3) := by
    intro u hu s t hne
    obtain ⟨z, hz⟩ := hBz s
    refine ⟨z, ?_⟩
    by_contra hn
    refine hne ?_
    show B (u, t) s = 0
    rw [hz (u, t), hB₀T u hu]
    by_cases h1 : (s - z - s₀) / ℓ ∈ Ioo y₁ y₂
    · have h2 : 2 * (τ / 3) ≤ |t| := not_lt.1 fun h => hn ⟨hIoo _ h1, h⟩
      rw [hχ0 t h2, zero_smul]
    · rw [hMstd u hu _ t h1, sub_self, smul_zero]
  -- the displaced band over the window
  have hDwin : ∀ u ∈ T, ∀ x ∈ Icc x₁ x₂, ∀ t,
      D u (s₀ + ℓ * x, t) = χ t • (M u (x, t) - M₀ (x, t)) := by
    intro u hu x hx t
    have h := hBeq (u, t) (s₀ + ℓ * x) 0 (by simpa using hfar x hx)
    have e : (s₀ + ℓ * x - ((0 : ℤ) : ℝ) - s₀) / ℓ = x := by
      field_simp
      simp
    show B (u, t) (s₀ + ℓ * x) = _
    rw [h, hB₀T u hu, e]
  have hNwin : ∀ u ∈ T, ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      displaceBand ψ (D u) k₀ c a k₀ (s₀ + ℓ * x, t) =
        ψ (M₀ (x, t) + χ t • (M u (x, t) - M₀ (x, t))) := by
    intro u hu x hx t ht
    rw [displaceBand_self, chartDisplace_of_mem_range hF
      (by rw [hstd x hx t ht]; exact mem_range_self _), hstd x hx t ht, hF.fibreInv_apply,
      hDwin u hu x hx t]
  have hshift : ∀ u (s : ℝ) (z : ℤ), (k₀.isLeft ∨ z = 0) → ∀ t,
      displaceBand ψ (D u) k₀ c a k₀ (s, t) = displaceBand ψ (D u) k₀ c a k₀ (s - z, t) := by
    intro u s z hz t
    rw [displaceBand_self]
    refine chartDisplace_congr ?_ (hbz s z hz t)
    have h1 := apply_add_int_of_periodic (hDper u) z (s - z) t
    rw [sub_add_cancel] at h1
    exact h1
  -- the closed set off which the displacements vanish
  set K : Set (ℝ × ℝ) := {q | (∃ z : ℤ, |q.1 - z - sc| ≤ r') ∧ |q.2| ≤ 2 * (τ / 3)} with hKdef
  have hK : IsClosed K := by
    rw [hKdef, ofPred_and]
    exact ((isClosed_setOf_exists_int_abs_sub_le sc r').preimage continuous_fst).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hDK : ∀ u q, q ∉ K → D u q = 0 := by
    intro u q hq
    by_contra hne
    obtain ⟨z, h1, h2⟩ := hDne' u q.1 q.2 hne
    exact hq ⟨⟨z, h1.le⟩, h2.le⟩
  -- the parameters of the window
  have hKwin' : ∀ (s : ℝ) (z : ℤ), |s - z - sc| ≤ r' →
      (s - z - s₀) / ℓ ∈ Icc x₁ x₂ ∧ s - z = s₀ + ℓ * ((s - z - s₀) / ℓ) ∧
        s - z ∈ Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) := by
    intro s z hz
    have h1 := hIcc' _ hz
    have h2 := hW _ h1
    rw [← hxs] at h2
    exact ⟨h1, hxs _, h2⟩
  have hKwin : ∀ (s : ℝ) (z : ℤ), |s - z - sc| ≤ r →
      (s - z - s₀) / ℓ ∈ Icc y₁ y₂ ∧ s - z = s₀ + ℓ * ((s - z - s₀) / ℓ) ∧
        s - z ∈ Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) := by
    intro s z hz
    have h1 := hIcc _ hz
    have h2 := hW _ (hyx h1)
    rw [← hxs] at h2
    exact ⟨h1, hxs _, h2⟩
  have hsupp : ∀ q ∈ K, q.1 ∈ coreDom (n := n) (m := m) k₀ →
      q.1 ∈ interior (coreDom (n := n) (m := m) k₀) ∧ (Sum.elim c a k₀ q).1 ∈ e.source := by
    rintro ⟨s, t⟩ ⟨⟨z, hz⟩, ht⟩ hs
    obtain ⟨h1, h2, h3⟩ := hKwin' s z hz
    obtain ⟨h4, h5⟩ := hz0 s z hs h3
    refine ⟨h4, ?_⟩
    rw [hbz s z h5 t, h2, hstd _ h1 t (by dsimp only at ht; linarith)]
    exact hF.proj_mem_source _
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, (s, (0 : ℝ)) ∈ tsupport (D u) →
      s ∈ coreDom (n := n) (m := m) k₀ →
      Injective (fderiv ℝ (fun q => fibreInv ψ (Sum.elim c a k₀ q) + D u q) (s, 0)) := by
    intro u hu s hsD hs
    have huT := hT hu
    -- the support lies over the translates of the inner window
    have hcl : IsClosed {q : ℝ × ℝ | ∃ z : ℤ, |q.1 - z - sc| ≤ r} :=
      (isClosed_setOf_exists_int_abs_sub_le sc r).preimage continuous_fst
    obtain ⟨z, hz⟩ : ∃ z : ℤ, |s - z - sc| ≤ r :=
      closure_minimal (s := Function.support (D u)) (fun q hq => by
        obtain ⟨z, h1, -⟩ := hDne u huT q.1 q.2 hq
        exact ⟨z, h1.le⟩) hcl hsD
    obtain ⟨h1, h2, h3⟩ := hKwin s z hz
    obtain ⟨-, h5⟩ := hz0 s z hs h3
    -- near the point the displaced band read in the chart is the implanted map
    set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => M u ((q.1 - z - s₀) / ℓ, q.2) with hG
    have hev : (fun q => fibreInv ψ (Sum.elim c a k₀ q) + D u q) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] G := by
      have hopen : IsOpen {q : ℝ × ℝ | (q.1 - z - s₀) / ℓ ∈ Ioo x₁ x₂ ∧ |q.2| < τ / 3} := by
        rw [ofPred_and]
        exact (isOpen_Ioo.preimage (by fun_prop)).inter
          (isOpen_lt (by fun_prop) continuous_const)
      have hmem : ((s, 0) : ℝ × ℝ) ∈
          {q : ℝ × ℝ | (q.1 - z - s₀) / ℓ ∈ Ioo x₁ x₂ ∧ |q.2| < τ / 3} :=
        ⟨⟨lt_of_lt_of_le hy₁ h1.1, lt_of_le_of_lt h1.2 hy₂⟩, by simpa using hτ3⟩
      filter_upwards [hopen.mem_nhds hmem] with q hq
      have hqx : (q.1 - z - s₀) / ℓ ∈ Icc x₁ x₂ := Ioo_subset_Icc_self hq.1
      have hq2 : q.1 - z = s₀ + ℓ * ((q.1 - z - s₀) / ℓ) := hxs _
      have hDq : D u q = χ q.2 • (M u ((q.1 - z - s₀) / ℓ, q.2) -
          M₀ ((q.1 - z - s₀) / ℓ, q.2)) := by
        have h6 := apply_add_int_of_periodic (hDper u) z (q.1 - z) q.2
        rw [sub_add_cancel] at h6
        have h7 := hDwin u huT _ hqx q.2
        rw [← hq2] at h7
        exact h6.trans h7
      have hbq : Sum.elim c a k₀ q = ψ (M₀ ((q.1 - z - s₀) / ℓ, q.2)) := by
        have h8 := hbz q.1 z h5 q.2
        have h9 := hstd _ hqx q.2 (by linarith [hq.2])
        rw [← hq2] at h9
        exact h8.trans h9
      show fibreInv ψ (Sum.elim c a k₀ q) + D u q = M u ((q.1 - z - s₀) / ℓ, q.2)
      rw [hDq, hbq, hF.fibreInv_apply, hχ1 q.2 hq.2.le, one_smul, add_sub_cancel]
    rw [hev.fderiv_eq]
    -- the implanted map is the given map after an affine change of the parameter
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ℓ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
    have hA : HasFDerivAt (fun q : ℝ × ℝ => ((q.1 - z - s₀) / ℓ, q.2)) L (s, 0) := by
      have h6 : HasFDerivAt (fun q : ℝ × ℝ => (ℓ⁻¹ * (q.1 - (z + s₀)), q.2)) L (s, 0) :=
        ((hasFDerivAt_fst.sub_const _).const_mul ℓ⁻¹).prodMk hasFDerivAt_snd
      refine h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      show ((q.1 - z - s₀) / ℓ, q.2) = (ℓ⁻¹ * (q.1 - (z + s₀)), q.2)
      rw [div_eq_inv_mul, sub_sub]
    have hMu : ContDiff ℝ ∞ (M u) := hM.comp (contDiff_const.prodMk contDiff_id)
    have hMd : HasFDerivAt (M u) (fderiv ℝ (M u) ((s - z - s₀) / ℓ, 0))
        ((s - z - s₀) / ℓ, 0) := (hMu.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hGd : HasFDerivAt G ((fderiv ℝ (M u) ((s - z - s₀) / ℓ, 0)).comp L) (s, 0) :=
      HasFDerivAt.comp (g := M u) (f := fun q : ℝ × ℝ => ((q.1 - z - s₀) / ℓ, q.2)) (s, 0)
        hMd hA
    rw [hGd.fderiv, ContinuousLinearMap.coe_comp]
    refine (hMimm u hu _ h1).comp fun v w hvw => ?_
    have h7 : ℓ⁻¹ * v.1 = ℓ⁻¹ * w.1 := congrArg Prod.fst hvw
    have h8 : (L v).2 = (L w).2 := congrArg Prod.snd hvw
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hℓ0) h7) h8
  -- the cores
  have hcoreW : ∀ u ∈ T, ∀ s ∈ coreDom (n := n) (m := m) k₀, ∀ z : ℤ, ∀ x ∈ Icc x₁ x₂,
      s - z = s₀ + ℓ * x → displaceBand ψ (D u) k₀ c a k₀ (s, 0) = ψ (M u (x, 0)) := by
    intro u hu s hs z x hx hzx
    obtain ⟨-, h5⟩ := hz0 s z hs (by rw [hzx]; exact hW x hx)
    rw [hshift u s z h5 0, hzx, hNwin u hu x hx 0 (by simpa using hτ.le),
      hχ1 0 (by simpa using hτ3.le), one_smul, add_sub_cancel]
  have hcoreN : ∀ u ∈ T, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      ¬(k = k₀ ∧ ∃ z : ℤ, ∃ x ∈ Icc x₁ x₂, s - z = s₀ + ℓ * x) →
      displaceBand ψ (D u) k₀ c a k (s, 0) = core c a k s := by
    intro u hu k s hs hn
    rw [core_eq_elim]
    by_cases hk : k = k₀
    · refine displaceBand_of_eq_zero ψ k₀ c a k ?_
      by_contra hne
      obtain ⟨z, hz, -⟩ := hDne u hu s 0 hne
      obtain ⟨h1, h2, -⟩ := hKwin s z hz.le
      exact hn ⟨hk, z, _, hyx h1, h2⟩
    · rw [displaceBand_of_ne ψ (D u) c a hk]
  have hfree' : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' Q → k = k₀ ∧ ∃ z : ℤ, ∃ x ∈ Icc x₁ x₂, s - z = s₀ + ℓ * x := by
    intro k s hs h
    obtain ⟨x, hx, hk, h | ⟨-, z, hz⟩⟩ := hfree k s hs h
    · exact ⟨hk, 0, x, hx, by simp [h]⟩
    · exact ⟨hk, -z, x, hx, by push_cast; linarith⟩
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k s k' s', s ∈ coreDom (n := n) (m := m) k →
      s' ∈ coreDom (n := n) (m := m) k' →
      displaceBand ψ (D u) k₀ c a k (s, 0) = displaceBand ψ (D u) k₀ c a k' (s', 0) →
      SameParam k k' s s' := by
    intro u hu k s k' s' hs hs' h
    have huT := hT hu
    by_cases hw : k = k₀ ∧ ∃ z : ℤ, ∃ x ∈ Icc x₁ x₂, s - z = s₀ + ℓ * x <;>
      by_cases hw' : k' = k₀ ∧ ∃ z : ℤ, ∃ x ∈ Icc x₁ x₂, s' - z = s₀ + ℓ * x
    · obtain ⟨hk, z, x, hx, hzx⟩ := hw
      obtain ⟨hk', z', x', hx', hzx'⟩ := hw'
      rw [hk] at hs
      rw [hk'] at hs'
      rw [hk, hk', hcoreW u huT s hs z x hx hzx, hcoreW u huT s' hs' z' x' hx' hzx'] at h
      have h1 := congrArg (fibreInv ψ) h
      rw [hF.fibreInv_apply, hF.fibreInv_apply] at h1
      have h2 : x = x' := hMinj u hu hx hx' h1
      obtain ⟨-, h3⟩ := hz0 s z hs (by rw [hzx]; exact hW x hx)
      obtain ⟨-, h4⟩ := hz0 s' z' hs' (by rw [hzx']; exact hW x' hx')
      refine ⟨hk.trans hk'.symm, ?_⟩
      rcases h3 with hl | rfl
      · exact Or.inr ⟨by rw [hk]; exact hl, z' - z, by push_cast; rw [h2] at hzx; linarith⟩
      · rcases h4 with hl | rfl
        · exact Or.inr ⟨by rw [hk]; exact hl, z', by
            rw [h2] at hzx
            simp only [Int.cast_zero, sub_zero] at hzx
            linarith⟩
        · refine Or.inl ?_
          rw [h2] at hzx
          simp only [Int.cast_zero, sub_zero] at hzx hzx'
          rw [hzx, hzx']
    · obtain ⟨hk, z, x, hx, hzx⟩ := hw
      rw [hk] at hs
      rw [hk, hcoreW u huT s hs z x hx hzx, hcoreN u huT k' s' hs' hw'] at h
      exact absurd (hfree' k' s' hs' ⟨_, hMbox u hu x hx, h⟩) hw'
    · obtain ⟨hk', z', x', hx', hzx'⟩ := hw'
      rw [hk'] at hs'
      rw [hk', hcoreW u huT s' hs' z' x' hx' hzx', hcoreN u huT k s hs hw] at h
      exact absurd (hfree' k s hs ⟨_, hMbox u hu x' hx', h.symm⟩) hw
    · rw [hcoreN u huT k s hs hw, hcoreN u huT k' s' hs' hw'] at h
      exact hg.sameParam_of_core_eq hs hs' h
  refine ⟨fun u i => displaceBand ψ (D u) k₀ c a (Sum.inl i),
    fun u j => displaceBand ψ (D u) k₀ c a (Sum.inr j),
    hg.isTangleGermFamily_displaceBand hψ hDsm (fun _ => hDper) hK hDK hsupp himm hinj,
    fun u hu k s hs hn t => ?_, fun u hu x hx t ht => ?_, fun u hu => ?_⟩
  · -- equality off the inner window
    rw [elim_displaceBand]
    by_cases hk : k = k₀
    · refine displaceBand_of_eq_zero ψ k₀ c a k ?_
      by_contra hne
      obtain ⟨z, hz, -⟩ := hDne u hu s t hne
      obtain ⟨h1, h2, h3⟩ := hKwin s z hz.le
      rw [hk] at hs
      obtain ⟨-, h5⟩ := hz0 s z hs h3
      have hmem : s - z ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) := by
        rw [abs_lt] at hz
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      refine hn ⟨s - z, hmem, hk, ?_⟩
      rcases h5 with hl | rfl
      · exact Or.inr ⟨by rw [hk]; exact hl, -z, by push_cast; ring⟩
      · exact Or.inl (by simp)
    · rw [displaceBand_of_ne ψ (D u) c a hk]
  · -- the formula along the window
    rw [elim_displaceBand, hNwin u hu x hx t (by linarith), hχ1 t ht, one_smul,
      add_sub_cancel]
  · -- the times at which nothing is implanted
    have hD0 : ∀ q, D u q = 0 := fun q => by
      obtain ⟨z, hz⟩ := hBz q.1
      show B (u, q.2) q.1 = 0
      rw [hz (u, q.2)]
      simp only [hB₀]
      rw [hu, sub_self, smul_zero]
    exact ⟨funext fun i => funext fun q => displaceBand_of_eq_zero ψ k₀ c a (Sum.inl i) (hD0 q),
      funext fun j => funext fun q => displaceBand_of_eq_zero ψ k₀ c a (Sum.inr j) (hD0 q)⟩

/-- **A family of germs given in a wall chart is implanted into a germ of a tangle**, the
family coinciding at all times with the given band `ψ ∘ M₀` off the inner window `(y₁, y₂)`.
There is a smooth family of germs of tangles which are `ψ ∘ M u` on the window, for
`|t| ≤ τ / 3`, and `(c, a)` off the inner window; at the times at which `M u` is `M₀`, it is the
germ `(c, a)`. -/
theorem exists_implant_germ_family (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {M₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hM₀ : ContDiff ℝ ∞ M₀)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ → Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (M₀ (x, t)))
    {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    {M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2)
    (hMstd : ∀ u x t, x ∉ Ioo y₁ y₂ → M u (x, t) = M₀ (x, t))
    (hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ (M u) (x, 0)))
    (hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc x₁ x₂))
    (hMbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, M u (x, 0) ∈ Q) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧
      (∀ u, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) ∧
      (∀ u, ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim (C u) (A u) k₀ (s₀ + ℓ * x, t) = ψ (M u (x, t))) ∧
      ∀ u, (∀ x t, M u (x, t) = M₀ (x, t)) → C u = c ∧ A u = a := by
  obtain ⟨C, A, hG, hoff, hform, hconst⟩ := exists_implant_germ_family_of_subset hψ hg hℓ hlt
    hτ hy hwin hM₀ hstd hfree hM (subset_univ _) (fun u _ => hMstd u) hMimm hMinj hMbox
  exact ⟨C, A, hG, fun u => hoff u (mem_univ u), fun u => hform u (mem_univ u), hconst⟩

/-- **A family of germs given in a wall chart is implanted into a standard window.**  Let the
germ `(c, a)` be standard along a window of the component `k₀`: `ψ (x, 0, z₀ + t)` at the
parameter `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, `|t| ≤ τ`, and let the box `x₁ ≤ x ≤ x₂`, `|y| ≤ 2`,
`|z - z₀| ≤ H` of the chart contain no other point of the cores.  Let `M u`, jointly smooth in
`(u, x, t)`, be for `0 ≤ u ≤ 1` standard off the inner window `(y₁, y₂)`, immersed along the
first axis, with an injective core which stays in the box over the inner window.  Then there is
a smooth family of germs of tangles which for `0 ≤ u ≤ 1` is `ψ ∘ M u` on the window, for small
`t`, and `(c, a)` off the inner window. -/
theorem exists_implant_family (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ z₀ H : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hH : 0 < H) (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ !₂[x, 0, z₀ + t])
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' {q | q 0 ∈ Icc x₁ x₂ ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    {M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2)
    (hMstd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t, x ∉ Ioo y₁ y₂ → M u (x, t) = !₂[x, 0, z₀ + t])
    (hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Injective (fderiv ℝ (M u) (x, 0)))
    (hMinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective fun x => M u (x, 0))
    (hMbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂,
      M u (x, 0) 0 ∈ Icc y₁ y₂ ∧ |M u (x, 0) 1| < 2 ∧ |M u (x, 0) 2 - z₀| < H) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) (τ' : ℝ),
      0 < τ' ∧ τ' ≤ τ ∧ IsTangleGermFamily I X C A ∧
      (∀ u ∈ Icc (0 : ℝ) 1, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ' →
        Sum.elim (C u) (A u) k₀ (s₀ + ℓ * x, t) = ψ (M u (x, t)) := by
  have hyx : Icc y₁ y₂ ⊆ Icc x₁ x₂ := Icc_subset_Icc hy.1.le hy.2.2.le
  obtain ⟨C, A, hG, hoff, hform, -⟩ := exists_implant_germ_family_of_subset hψ hg hℓ hlt hτ hy
    hwin (contDiff_standardBand z₀) hstd hfree hM subset_rfl hMstd (fun u hu x _ => hMimm u hu x)
    (fun u hu => (hMinj u hu).injOn) fun u hu x hx => by
      by_cases hx' : x ∈ Icc y₁ y₂
      · obtain ⟨h1, h2, h3⟩ := hMbox u hu x hx'
        exact ⟨hyx h1, h2.le, h3.le⟩
      · rw [hMstd u hu x 0 fun h => hx' (Ioo_subset_Icc_self h)]
        exact ⟨by simpa using hx, by simp, by simpa using hH.le⟩
  exact ⟨C, A, τ / 3, by positivity, by linarith, hG, hoff, hform⟩

/-- **A germ given in a wall chart is implanted into a germ of a tangle.**  Let the germ
`(c, a)` be standard along a window of the component `k₀`: `ψ (x, 0, z₀ + t)` at the parameter
`s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, `|t| ≤ τ`, and let the box `x₁ ≤ x ≤ x₂`, `|y| ≤ 2`,
`|z - z₀| ≤ H` of the chart contain no other point of the cores.  Let `M` be a smooth map of the
plane into `ℝ³` which is standard off the inner window `(y₁, y₂)`, an immersion along the first
axis, with an injective core which stays in the box over the inner window.  Then there is a germ
of a tangle which is `ψ ∘ M` on the window, for small `t`, and `(c, a)` off the inner window. -/
theorem exists_implant_germ (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ z₀ H : ℝ} (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ)
    (hH : 0 < H) (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ !₂[x, 0, z₀ + t])
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' {q | q 0 ∈ Icc x₁ x₂ ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    {M : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hM : ContDiff ℝ ∞ M)
    (hMstd : ∀ x t, x ∉ Ioo y₁ y₂ → M (x, t) = !₂[x, 0, z₀ + t])
    (hMimm : ∀ x, Injective (fderiv ℝ M (x, 0)))
    (hMinj : Injective fun x => M (x, 0))
    (hMbox : ∀ x ∈ Icc y₁ y₂,
      M (x, 0) 0 ∈ Icc y₁ y₂ ∧ |M (x, 0) 1| < 2 ∧ |M (x, 0) 2 - z₀| < H) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (τ' : ℝ), 0 < τ' ∧
      IsTangleGerm I X c' a' ∧
      EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ' → Sum.elim c' a' k₀ (s₀ + ℓ * x, t) = ψ (M (x, t)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨C, A, τ', hτ', -, hG, hoff, hform⟩ := exists_implant_family hψ hg hℓ hlt hτ hH hy
    hwin hstd hfree (M := fun _ => M) (hM.comp contDiff_snd) (fun _ _ => hMstd)
    (fun _ _ => hMimm) (fun _ _ => hMinj) fun _ _ => hMbox
  exact ⟨C 0, A 0, τ', hτ', hG.isTangleGerm h0, hoff 0 h0, hform 0 h0⟩

end Implant

end Skein.KRel
