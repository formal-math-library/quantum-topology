/-
The two smoothings of a crossing in a cross model: the merged bands and their flat ribbons.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossPlane
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneMirror
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneModelBands
import Canon.Lemmas.Skein.ChebyshevFrobenius.StandardSmoothing
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.Punctured.ProjBand
import Canon.Lemmas.Skein.StripSurgeryChart

/-!
# The two smoothings of a crossing in a cross model

Let two bands of a family cross in a ball, and let `j` be a cross model of the crossing
(`Skein.KCF.IsCrossModel`): an embedding of the thickened once-punctured torus which, at the
height zero, is the plane model of the crossing (`Skein.KCF.planeModel`) near the lines
`x ∈ ℤ + 1/2`, `y ∈ ℤ + 1/2` of the plane.  The `0`-smoothing of the crossing is isotopic to a
family of bands whose merged band is, at the height zero of the model, a thin flat ribbon of
slope `(1, 1)` of the once-punctured torus; the `∞`-smoothing likewise, with the slope `(1, -1)`.

The merged band of the `0`-smoothing is the image under the plane model of a staircase band
(`Skein.KCF.stairBand`).  The staircase with the standard corners and the standard width is the
band of the standard picture of the smoothing; an isotopy of bands makes it thin, and a second
one, through the staircases of `Skein.KCF.stairMix`, sharpens its corners until it lies within
the radius of the cross model of the two lines.  The `∞`-smoothing is the `0`-smoothing of the
reflected crossing (`Skein.KCF.IsPlaneData.mirror`).

## Main results

* `Skein.KCF.IsPlaneData.bandIsotopic_family`: a smooth family of bands of the plane inside the
  region of the plane model gives an isotopy of bands.
* `Skein.KCF.exists_bandIsotopic_thin_first`: thinning one band of a family is an isotopy of
  bands.
* `Skein.KCF.IsPlaneData.exists_smoothing_band`: the thin band of the `0`-smoothing in the plane.
* `Skein.KCF.IsCrossModel.exists_smoothing_zero`, `Skein.KCF.IsCrossModel.exists_smoothing_infty`:
  the two smoothings in a cross model.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

open Skein.Punctured

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {S₁ S₂ : ℝ → ℝ}

/-! ### The other bands -/

omit [IsManifold I ∞ M] in
/-- The bands of a family other than two of them, listed as a family of bands. -/
theorem exists_spectators {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {i₁ i₂ : Fin n}
    (hne : i₁ ≠ i₂) :
    ∃ (m : ℕ) (c : Fin m → ℝ × ℝ → M), IsBandFamily I c ∧
      (∀ k, ∃ i, i ≠ i₁ ∧ i ≠ i₂ ∧ c k = b i) ∧
      bandSet c = ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i := by
  obtain ⟨m, e, h1, h2⟩ := exists_equiv_castAdd_zero_one hne
  have hinj : Function.Injective fun k : Fin m => e (Fin.natAdd 2 k) :=
    e.injective.comp (Fin.natAdd_injective m 2)
  have hne' : ∀ k : Fin m, e (Fin.natAdd 2 k) ≠ i₁ ∧ e (Fin.natAdd 2 k) ≠ i₂ := by
    intro k
    constructor
    · rw [← h1]
      intro h
      have := congrArg Fin.val (e.injective h)
      simp at this
    · rw [← h2]
      intro h
      have := congrArg Fin.val (e.injective h)
      simp at this
      omega
  refine ⟨m, fun k => b (e (Fin.natAdd 2 k)), hb.reindex hinj,
    fun k => ⟨_, (hne' k).1, (hne' k).2, rfl⟩, ?_⟩
  ext x
  simp only [bandSet, mem_ofPred_eq, mem_iUnion, band, mem_image, mem_prod, mem_univ, true_and,
    mem_Icc, mem_compl_iff, mem_insert_iff, mem_singleton_iff, exists_prop, Prod.exists]
  constructor
  · rintro ⟨k, s, t, ht, rfl⟩
    exact ⟨e (Fin.natAdd 2 k), by simp [(hne' k).1, (hne' k).2], s, t, abs_le.1 ht, rfl⟩
  · rintro ⟨i, hi, s, t, ht, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin m, e (Fin.natAdd 2 k) = i := by
      obtain ⟨a, ha⟩ : ∃ a, e a = i := ⟨e.symm i, by simp⟩
      induction a using Fin.addCases with
      | left a =>
        exfalso
        apply hi
        fin_cases a
        · left
          rw [← ha, ← h1]
          rfl
        · right
          rw [← ha, ← h2]
          rfl
      | right k => exact ⟨k, ha⟩
    exact ⟨k, s, t, abs_le.2 ht, by rw [hk]⟩

omit [IsManifold I ∞ M] in
/-- A band which misses the bands of a family, put in front of the family, gives a family of
bands. -/
theorem isBandFamily_append_single {β : ℝ × ℝ → M} (hβ : IsBandFamily I (fun _ : Fin 1 => β))
    {m : ℕ} {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I c)
    (hdis : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ∀ (k : Fin m) (p' : ℝ × ℝ), |p'.2| ≤ 1 → c k p' ≠ β p) :
    IsBandFamily I (Fin.append (fun _ : Fin 1 => β) c) := by
  refine hβ.append hc (Set.disjoint_left.2 ?_)
  rintro x ⟨_, s, t, ht, hx⟩ ⟨k, s', t', ht', hx'⟩
  exact hdis (s, t) ht k (s', t') ht' (hx'.trans hx.symm)

omit [TopologicalSpace M] in
/-- The bands of a family with one band put in front, other than the first, sweep out the set of
the family. -/
theorem iUnion_band_append_single (β : ℝ × ℝ → M) {m : ℕ} (c : Fin m → ℝ × ℝ → M) :
    ⋃ i ∈ ({Fin.castAdd m 0}ᶜ : Set (Fin (1 + m))), band (Fin.append (fun _ : Fin 1 => β) c) i =
      bandSet c := by
  rw [bandSet_eq_iUnion]
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨i, hi, hx⟩
    induction i using Fin.addCases with
    | left a =>
      exfalso
      apply hi
      fin_cases a
      rfl
    | right k =>
      refine ⟨k, ?_⟩
      simpa only [band, Fin.append_right] using hx
  · rintro ⟨k, hx⟩
    refine ⟨Fin.natAdd 1 k, ?_, ?_⟩
    · intro h
      have := congrArg Fin.val h
      simp at this
    · simpa only [band, Fin.append_right] using hx

/-! ### The two isotopies -/

/-- **The isotopy of the corner.**  A jointly smooth family `B θ` of bands of the plane modulo
the lattice, inside the region of the plane model, gives an isotopy of bands between the images
of `B 0` and of `B 1` under the plane model, each taken together with the other bands. -/
theorem IsPlaneData.bandIsotopic_family (hd : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I c)
    (hcs : ∀ k, ∃ i, i ≠ i₁ ∧ i ≠ i₂ ∧ c k = b i) {B : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => B p.1 p.2)
    (hmod : ∀ θ ∈ Icc (0 : ℝ) 1, IsBandFamilyMod lattice (fun _ : Fin 1 => B θ))
    (hreg : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p, B θ p ∈ planeRegion) {L L' : FramedLink I M}
    (hL : (L : Set M) = bandSet (Fin.append
      (fun _ : Fin 1 => fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B 0 p)) c))
    (hL' : (L' : Set M) = bandSet (Fin.append
      (fun _ : Fin 1 => fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B 1 p)) c)) :
    L.BandIsotopic L' := by
  have hst : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨1 + m, fun u => Fin.append (fun _ : Fin 1 => fun p =>
    planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B (Real.smoothTransition u) p)) c,
    fun i => ?_, fun u _ => ?_, ?_, ?_⟩
  · induction i using Fin.addCases with
    | left a =>
      simp only [Fin.append_left]
      exact hd.contMDiff_planeModel_comp
        (f := fun p : ℝ × ℝ × ℝ => B (Real.smoothTransition p.1) p.2)
        (hB.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
        (fun p => hreg _ (hst p.1) p.2)
    | right k =>
      simp only [Fin.append_right]
      exact (hc.1 k).comp contDiff_snd.contMDiff
  · refine isBandFamily_append_single
      (hd.isBandFamily_planeModel_comp (hmod _ (hst u)) (hreg _ (hst u))) hc
      fun p _ k p' hp' => ?_
    obtain ⟨i, hi1, hi2, hik⟩ := hcs k
    rw [hik]
    exact hd.planeModel_ne_band (planeRegion_subset_planeDomain (hreg _ (hst u) p)) hi1 hi2 hp'
  · rw [hL]
    simp only [Real.smoothTransition.zero]
  · rw [hL']
    simp only [Real.smoothTransition.one]

omit [IsManifold I ∞ M] in
/-- **Thinning the first band.**  A framed link swept out by a family of bands is joined by an
isotopy of bands to the framed link swept out by the family with its first band replaced by its
middle part of relative width `w ∈ (0, 1]`. -/
theorem exists_bandIsotopic_thin_first {β : ℝ × ℝ → M} {m : ℕ} {c : Fin m → ℝ × ℝ → M}
    (hb : IsBandFamily I (Fin.append (fun _ : Fin 1 => β) c)) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet (Fin.append (fun _ : Fin 1 => β) c)) :
    ∃ L' : FramedLink I M, (L' : Set M) =
        bandSet (Fin.append (fun _ : Fin 1 => fun p : ℝ × ℝ => β (p.1, w * p.2)) c) ∧
      L.BandIsotopic L' := by
  set ρ : ℝ → Fin (1 + m) → ℝ := fun u =>
    Fin.append (fun _ : Fin 1 => 1 - u + u * w) (fun _ : Fin m => 1) with hρ
  have hF : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I
      (fun i p => Fin.append (fun _ : Fin 1 => β) c i (p.1, ρ u i * p.2)) := by
    intro u hu
    refine isBandFamily_comp_mul_snd hb (fun i => ?_) (fun i => ?_)
    · induction i using Fin.addCases with
      | left a =>
        simp only [hρ, Fin.append_left]
        nlinarith [hu.1, hu.2]
      | right k =>
        simp only [hρ, Fin.append_right]
        exact one_pos
    · induction i using Fin.addCases with
      | left a =>
        simp only [hρ, Fin.append_left]
        nlinarith [hu.1, hu.2]
      | right k =>
        simp only [hρ, Fin.append_right]
        exact le_refl _
  have e0 : (fun i p => Fin.append (fun _ : Fin 1 => β) c i (p.1, ρ 0 i * p.2)) =
      Fin.append (fun _ : Fin 1 => β) c := by
    funext i p
    induction i using Fin.addCases with
    | left a => simp [hρ]
    | right k => simp [hρ]
  have e1 : (fun i p => Fin.append (fun _ : Fin 1 => β) c i (p.1, ρ 1 i * p.2)) =
      Fin.append (fun _ : Fin 1 => fun p : ℝ × ℝ => β (p.1, w * p.2)) c := by
    funext i p
    induction i using Fin.addCases with
    | left a => simp [hρ]
    | right k => simp [hρ]
  haveI := L.isManifold
  haveI := L.t2Space
  refine ⟨⟨_, _, _, hF 1 ⟨zero_le_one, le_refl _⟩, rfl⟩, congrArg bandSet e1, 1 + m,
    fun u i p => Fin.append (fun _ : Fin 1 => β) c i (p.1, ρ u i * p.2), fun i => ?_, hF,
    hL.trans (congrArg bandSet e0.symm), rfl⟩
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, ρ p.1 i * p.2.2) := by
    refine contDiff_snd.fst.prodMk (ContDiff.mul ?_ contDiff_snd.snd)
    induction i using Fin.addCases with
    | left a =>
      simp only [hρ, Fin.append_left]
      exact (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)
    | right k =>
      simp only [hρ, Fin.append_right]
      exact contDiff_const
  exact (hb.1 i).comp h1.contMDiff

/-! ### The thin band of the smoothing in the plane -/

/-- **The thin band of the `0`-smoothing in the plane.**  For the plane model of a crossing and
`0 < r ≤ 1/32`, `0 < ρ ≤ 1`, there are a family of bands `b₀` of the manifold, isotopic to the
`0`-smoothing of the crossing, with a marked band `m₀`, its other bands sweeping out the bands of
the family other than the two which cross, and a band `B` of the plane modulo the lattice,
avoiding the lattice, with centre line of slope `(1, 1)`, which lies within `r` of the cross of
the lines `x ∈ ℤ + 1/2`, `y ∈ ℤ + 1/2` and which the plane model carries onto the middle part, of
relative width `ρ`, of the marked band. -/
theorem IsPlaneData.exists_smoothing_band (hd : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {r : ℝ} (hr : 0 < r) (hr1 : 32 * r ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → M) (m₀ : Fin n₀) (B : ℝ × ℝ → ℝ × ℝ),
      IsBandFamily I b₀ ∧
      (∀ L L' : FramedLink I M, (L : Set M) = bandSet b₀ →
        (L' : Set M) = smoothingSet φ b zeroSmoothing → L.IsotopicB L') ∧
      IsBandFamilyMod lattice (fun _ : Fin 1 => B) ∧ (∀ p, B p ∉ lattice) ∧
      IsPLoop (fun s => B (s, 0)) (1, 1) ∧
      (∀ s u, |u| ≤ 1 → (|offHalf (B (s, u)).1| ≤ r ∨ |offHalf (B (s, u)).2| ≤ r) ∧
        planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (B (s, u)) = b₀ m₀ (s, ρ * u)) ∧
      ⋃ i ∈ ({m₀}ᶜ : Set (Fin n₀)), band b₀ i = ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i := by
  -- the sharpness of the corner and the half-width of the thin band
  have hν : (8 : ℝ) ≤ 4 / r := by
    rw [le_div_iff₀ hr]
    linarith
  have hνr : 1 / (4 / r) = r / 4 := by
    field_simp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hh0 : r / 16 ≠ 0 := by positivity
  have hh : 2 * |r / 16| < 1 / (4 / r) := by
    rw [hνr, abs_of_pos (by positivity)]
    linarith
  have hh32 : |r / 16| < 1 / 32 := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hρh0 : ρ * (r / 16) ≠ 0 := by positivity
  have hρh : 2 * |ρ * (r / 16)| < 1 / (4 / r) := by
    rw [hνr, abs_of_pos (by positivity)]
    nlinarith
  -- the other bands
  obtain ⟨m, c, hc, hcs, hcset⟩ := exists_spectators hd.crossing.bands hd.ne
  have hmiss : ∀ q ∈ planeDomain, ∀ (k : Fin m) (p' : ℝ × ℝ), |p'.2| ≤ 1 →
      c k p' ≠ planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ q := by
    intro q hq k p' hp'
    obtain ⟨i, hi1, hi2, hik⟩ := hcs k
    rw [hik]
    exact hd.planeModel_ne_band hq hi1 hi2 hp'
  -- the family of the bands of the plane
  have hmod : ∀ θ ∈ Icc (0 : ℝ) 1,
      IsBandFamilyMod lattice (fun _ : Fin 1 => stairBand (4 / r) θ (r / 16)) :=
    fun θ hθ => isBandFamilyMod_stairBand hν hθ hh0 hh
  have hreg : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p, stairBand (4 / r) θ (r / 16) p ∈ planeRegion :=
    fun θ hθ p => stairBand_mem_planeRegion hν hθ hh32 p
  have hb₀ : IsBandFamily I (Fin.append (fun _ : Fin 1 => fun p =>
      planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (stairBand (4 / r) 0 (r / 16) p)) c) :=
    isBandFamily_append_single (hd.isBandFamily_planeModel_comp (hmod 0 h0) (hreg 0 h0)) hc
      fun p _ k p' hp' => hmiss _ (planeRegion_subset_planeDomain (hreg 0 h0 p)) k p' hp'
  refine ⟨1 + m, _, Fin.castAdd m 0, stairBand (4 / r) 0 (ρ * (r / 16)), hb₀, fun L L' hL hL' => ?_,
    isBandFamilyMod_stairBand hν h0 hρh0 hρh, stairBand_notMem_lattice hν h0 hρh, ?_,
    fun s u hu => ⟨?_, ?_⟩, ?_⟩
  · -- the isotopy
    obtain ⟨β, hβ, hβval, hβset⟩ := hd.exists_standard_zero
    have hb₁ : IsBandFamily I (Fin.append (fun _ : Fin 1 => β) c) := by
      refine isBandFamily_append_single hβ hc fun p hp k p' hp' => ?_
      rw [show p = (p.1, p.2) from rfl, hβval p.1 p.2 hp]
      refine hmiss _ (stair_mem_planeDomain (le_refl _) h1 ?_) k p' hp'
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      nlinarith [abs_nonneg p.2]
    obtain ⟨L₂, hL₂, h₁⟩ := exists_bandIsotopic_thin_first hb₁ hr (by linarith : r ≤ 1)
      (L := L') (by rw [hL', ← hβset, bandSet_append, hcset])
    have h₂ : L.BandIsotopic L₂ := by
      refine hd.bandIsotopic_family hc hcs (contDiff_stairBand_family (by linarith) (r / 16))
        hmod hreg hL (hL₂.trans ?_)
      refine bandSet_congr_of_eqOn_strip fun i s t ht => ?_
      induction i using Fin.addCases with
      | left a =>
        have ht' : |r * t| ≤ 1 := by
          rw [abs_mul, abs_of_pos hr]
          nlinarith [abs_nonneg t]
        simp only [Fin.append_left]
        rw [hβval s (r * t) ht', stairBand_of_abs_le _ _ _ (by simpa using ht.trans (by norm_num))]
        congr 1
        simp only [stair, stairMix_one]
        ring_nf
      | right k => simp only [Fin.append_right]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h₂)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h₁))
  · -- the centre line
    have e : (fun s : ℝ => stairBand (4 / r) 0 (ρ * (r / 16)) (s, 0)) =
        fun s => stair (4 / r) 0 (ρ * (r / 16)) (s, 0) :=
      funext fun s => stairBand_of_abs_le _ _ _ (by simp; norm_num)
    rw [e]
    exact isPLoop_stair hν h0 (ρ * (r / 16))
  · -- the band lies in the thin cross
    rw [stairBand_of_abs_le _ _ _ (by simpa using hu.trans (by norm_num))]
    refine stair_zero_mem_thin hν
      (by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ four_ne_zero]) ?_
    simp only
    rw [abs_mul, abs_of_pos (by positivity)]
    have : ρ * (r / 16) * |u| ≤ 1 * (r / 16) * 1 := by gcongr
    linarith
  · -- the plane model of the band
    have hu' : |ρ * u| ≤ 1 := by
      rw [abs_mul, abs_of_pos hρ]
      nlinarith [abs_nonneg u]
    rw [Fin.append_left, stairBand_of_abs_le _ _ _ (by simpa using hu.trans (by norm_num)),
      stairBand_of_abs_le _ _ _ (by simpa using hu'.trans (by norm_num)), stair_mul]
  · rw [iUnion_band_append_single, hcset]

/-! ### The two smoothing clauses -/

/-- The radius of a cross model of a crossing is at most `1/32`. -/
theorem IsCrossModel.radius_le (hc : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {r : ℝ}
    {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M} {j : Surface.puncturedTorus × ℝ → M}
    (hj : IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j) : 32 * r ≤ 1 := by
  have := hj.tube₁.radius_le
  rwa [abs_mul, hc.sign₁, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at this

/-- **The `0`-smoothing in a cross model.**  For a cross model `j` of a crossing of two bands of
a family, with reparametrisations affine on the window, and `0 < ρ ≤ 1`, there are a family of
bands `b₀` isotopic to the `0`-smoothing of the crossing, with a marked band `m₀`, its other
bands sweeping out the bands of the family other than the two which cross, and a flat ribbon
`τc` of slope `(1, 1)` of the once-punctured torus which `j` carries at the height zero onto the
middle part, of relative width `ρ`, of the marked band. -/
theorem IsCrossModel.exists_smoothing_zero (hc : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hne : i₁ ≠ i₂) {r : ℝ} {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M}
    {j : Surface.puncturedTorus × ℝ → M} (hj : IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j)
    (hS₁ : ∀ x, |x - 1 / 2| ≤ 5 / 16 → S₁ x = t₁ + c₁ * (8 * (x - 1 / 2)))
    (hS₂ : ∀ y, |y - 1 / 2| ≤ 5 / 16 → S₂ y = t₂ + c₂ * (8 * (y - 1 / 2)))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → M) (m₀ : Fin n₀) (τc : ℝ × ℝ → Surface.puncturedTorus),
      IsBandFamily I b₀ ∧ (∀ L L' : FramedLink I M, (L : Set M) = bandSet b₀ →
        (L' : Set M) = smoothingSet φ b zeroSmoothing → L.IsotopicB L') ∧ IsFlatRibbon τc (1, 1) ∧
      (∀ s u, |u| ≤ 1 → j (τc (s, u), 0) = b₀ m₀ (s, ρ * u)) ∧
      ⋃ i ∈ ({m₀}ᶜ : Set (Fin n₀)), band b₀ i = ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i := by
  have hr1 := hj.radius_le hc
  obtain ⟨n₀, b₀, m₀, B, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (hj.isPlaneData hc hne hS₁ hS₂).exists_smoothing_band hj.tube₁.radius_pos hr1 hρ hρ1
  refine ⟨n₀, b₀, m₀, fun p => proj (B p), h1, h2,
    ⟨isBandFamily_proj_comp h3 fun _ => h4, fun s => B (s, 0), (1, 1), Or.inl rfl, h5, rfl⟩,
    fun s u hu => ?_, h7⟩
  rw [hj.apply_proj_zero hc.bands (by linarith) (h6 s u hu).1, (h6 s u hu).2]

/-- **The `∞`-smoothing in a cross model.**  The same for the `∞`-smoothing of the crossing, with
a flat ribbon `τd` of slope `(1, -1)`. -/
theorem IsCrossModel.exists_smoothing_infty (hc : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (hne : i₁ ≠ i₂) {r : ℝ} {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M}
    {j : Surface.puncturedTorus × ℝ → M} (hj : IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j)
    (hS₁ : ∀ x, |x - 1 / 2| ≤ 5 / 16 → S₁ x = t₁ + c₁ * (8 * (x - 1 / 2)))
    (hS₂ : ∀ y, |y - 1 / 2| ≤ 5 / 16 → S₂ y = t₂ + c₂ * (8 * (y - 1 / 2)))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (n₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → M) (m₁ : Fin n₁) (τd : ℝ × ℝ → Surface.puncturedTorus),
      IsBandFamily I b₁ ∧ (∀ L L' : FramedLink I M, (L : Set M) = bandSet b₁ →
        (L' : Set M) = smoothingSet φ b inftySmoothing → L.IsotopicB L') ∧
      IsFlatRibbon τd (1, -1) ∧
      (∀ s u, |u| ≤ 1 → j (τd (s, u), 0) = b₁ m₁ (s, ρ * u)) ∧
      ⋃ i ∈ ({m₁}ᶜ : Set (Fin n₁)), band b₁ i = ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i := by
  have hr1 := hj.radius_le hc
  obtain ⟨n₁, b₁, m₁, B, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (hj.isPlaneData hc hne hS₁ hS₂).mirror.exists_smoothing_band hj.tube₁.radius_pos hr1 hρ hρ1
  rw [smoothingSet_comp_crossingMirror] at h2
  refine ⟨n₁, b₁, m₁, fun p => proj (flip (B p)), h1, h2,
    ⟨isBandFamily_proj_comp (isBandFamilyMod_flip h3)
      fun _ p => (flip_mem_lattice_iff _).not.2 (h4 p), fun s => flip (B (s, 0)), (-1, 1),
      Or.inr rfl, isPLoop_flip h5, rfl⟩, fun s u hu => ?_, h7⟩
  obtain ⟨h8, h9⟩ := h6 s u hu
  have h10 : |offHalf (flip (B (s, u))).1| ≤ r ∨ |offHalf (flip (B (s, u))).2| ≤ r := by
    simpa only [flip, abs_offHalf_one_sub] using h8
  rw [hj.apply_proj_zero hc.bands (by linarith) h10, ← h9, planeModel_comp_crossingMirror]
  rcases h8 with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end Skein.KCF
