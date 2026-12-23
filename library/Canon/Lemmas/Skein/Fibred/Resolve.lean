/-
The skein relation at a crossing of regular cores under a fibred map.
-/
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Fibred.SmoothingCores
import Canon.Lemmas.Skein.Fibred.StandardBand
import Canon.Lemmas.Skein.Fibred.StandardChart
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.SmoothingTransfer

/-!
# The skein relation at a crossing

Let `p : M → F` be a fibred map from an oriented three-manifold (`Skein.Fibred.IsFibred`) and let
`c` be a system of core curves whose shadows are regular and have a crossing.  This file shows
that the span of the classes of the framed links with cores `c` lies in the sum of the spans for
two systems of core curves with regular shadows and fewer crossings: the cores of the two
smoothings of the crossing.

The cores are standard at a crossing in a fibre chart
(`Skein.Fibred.exists_isStandardCores`); every family of bands with these cores is isotopic to
one which is the standard crossing in the cube of the chart
(`Skein.Fibred.IsStandardCores.exists_band`); its two smoothings are swept out by families of
bands (`Skein.exists_bands_of_smoothing`) whose cores are regular with fewer crossings
(`Skein.Fibred.IsStandardCores.isRegularOver_smoothing`), and the three framed links form a
skein triple.  The points of the cores of the smoothings do not depend on the family of bands,
so one pair of core systems serves all framed links with cores `c`
(`Skein.Fibred.coreSpan_eq_of_iUnion_range_eq`).

## Main results

* `Skein.Fibred.isSkeinTriple_of_smoothings`: a standard crossing and its two smoothings form a
  skein triple.
* `Skein.Fibred.IsStandardCores.exists_smoothings`: the two smoothings of a framed link at a
  standard crossing of its cores.
* `Skein.Fibred.exists_coreSpan_le_sup_of_crossing`: the skein relation at a crossing.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open Skein.KauffmanSphere (zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The three framed links of a crossing in standard position and of its two smoothings form a
skein triple. -/
theorem isSkeinTriple_of_smoothings {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hover : IsCrossStrip b φ overStrip)
    (hunder : IsCrossStrip b φ underStrip)
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {Lp L0 Li : FramedLink I M} (hLp : (Lp : Set M) = bandSet b)
    (h0 : (L0 : Set M) = (bandSet b \ φ '' standardBall) ∪ φ '' (zeroSmoothing ∩ standardBall))
    (hi : (Li : Set M) = (bandSet b \ φ '' standardBall) ∪ φ '' (inftySmoothing ∩ standardBall)) :
    IsSkeinTriple o Lp L0 Li := by
  have hsub : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), φ '' (T ∩ standardBall) ⊆ φ '' standardBall :=
    fun T => image_mono inter_subset_right
  refine ⟨φ, hφ, ⟨n, b, hb, hLp, hover, hunder⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLp, hinter]
  · rw [h0, union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left.2 (hsub _)]
  · rw [hi, union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left.2 (hsub _)]
  · rw [hLp, h0, union_sdiff_distrib, sdiff_sdiff, union_self, sdiff_eq_empty.2 (hsub _),
      union_empty]
  · rw [hLp, hi, union_sdiff_distrib, sdiff_sdiff, union_self, sdiff_eq_empty.2 (hsub _),
      union_empty]

/-- **The two smoothings of a band at a standard crossing.**  Let the core system `c`, with
regular shadows, be standard at a crossing in the fibre chart `φ`.  Every framed link with cores
`c` is, in the skein module, the combination `A [L₀] + A⁻¹ [L₁]` of two framed links whose cores
have regular shadows with fewer crossings; the points of these cores are the points of `c`
outside the image of the standard ball together with the arcs of the two smoothings, so they do
not depend on the framed link. -/
theorem IsStandardCores.exists_smoothings [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) (R : Type*) [CommRing R]
    (A : Rˣ) {n : ℕ} {c : Fin n → ℝ → M}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → M) (n₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → M)
      (L₀ L₁ : FramedLink I M), IsBandFamily I b₀ ∧ IsBandFamily I b₁ ∧
      (L₀ : Set M) = bandSet b₀ ∧ (L₁ : Set M) = bandSet b₁ ∧
      (∀ x, (∃ i s, b₀ i (s, 0) = x) ↔
        ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall)) ∧
      (∀ x, (∃ i s, b₁ i (s, 0) = x) ↔
        ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (inftyArcs ∩ standardBall)) ∧
      IsRegularOver o p (fun i s => b₀ i (s, 0)) univ ∧
      IsRegularOver o p (fun i s => b₁ i (s, 0)) univ ∧
      (crossingSet p fun i s => b₀ i (s, 0)).ncard < (crossingSet p c).ncard ∧
      (crossingSet p fun i s => b₁ i (s, 0)).ncard < (crossingSet p c).ncard ∧
      SkeinModule.mk o R A L = (A : R) • SkeinModule.mk o R A L₀ +
        ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A L₁ := by
  have hchart := hst.chart
  have : FiniteDimensional ℝ E := hchart.finiteDimensional
  -- the signs: the same side up at a self-crossing
  obtain ⟨e₂, he₂, hside⟩ : ∃ e₂ : ℝ, |e₂| = 1 ∧ c₁ * 1 * (c₂ * e₂) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hst.speed_over hst.speed_under) with h | h
    · exact ⟨1, abs_one, by simpa using h⟩
    · exact ⟨-1, by simp, by simp only [mul_one, mul_neg]; linarith⟩
  obtain ⟨b', L', hb', hL', hiso, hbc', hover, hunder, hinter⟩ :=
    hst.exists_band hp hb hbc abs_one he₂ hL
  have hcore' : ∀ x, (∃ i s, b' i (s, 0) = x) ↔ ∃ i s, c i s = x := fun x =>
    ⟨fun ⟨i, s, h⟩ => ⟨i, s, (hbc' i s).symm.trans h⟩, fun ⟨i, s, h⟩ => ⟨i, s, (hbc' i s).trans h⟩⟩
  obtain ⟨n₀, b₀, hb₀, hset₀, hcore₀, hloc₀⟩ := exists_bands_of_smoothing hb' hchart.contMDiff
    hchart.injective.injOn (fun q _ => hchart.injective_mfderiv q)
    (fun q _ => hchart.isInteriorPoint q) hst.speed_over hst.speed_under abs_one he₂ hover hunder
    hinter (fun _ => hside) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n₁, b₁, hb₁, hset₁, hcore₁, hloc₁⟩ := exists_bands_of_smoothing hb' hchart.contMDiff
    hchart.injective.injOn (fun q _ => hchart.injective_mfderiv q)
    (fun q _ => hchart.isInteriorPoint q) hst.speed_over hst.speed_under abs_one he₂ hover hunder
    hinter (fun _ => hside) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hreg₀, hlt₀⟩ := hst.isRegularOver_smoothing hp hc hreg hbc' (Or.inl rfl) hb₀
    hcore₀ hloc₀
  obtain ⟨hreg₁, hlt₁⟩ := hst.isRegularOver_smoothing hp hc hreg hbc' (Or.inr rfl) hb₁
    hcore₁ hloc₁
  refine ⟨n₀, b₀, n₁, b₁, ⟨bandSet b₀, n₀, b₀, hb₀, rfl⟩, ⟨bandSet b₁, n₁, b₁, hb₁, rfl⟩, hb₀,
    hb₁, rfl, rfl, fun x => ?_, fun x => ?_, hreg₀, hreg₁, hlt₀, hlt₁, ?_⟩
  · rw [hcore₀ x, hcore' x]
  · rw [hcore₁ x, hcore' x]
  · rw [SkeinModule.mk_eq_of_isotopic o R A hiso]
    exact SkeinModule.mk_skeinTriple o R A (isSkeinTriple_of_smoothings hchart.isOrientedBall hb'
      ⟨i₁, t₁, c₁, 1, hst.speed_over, abs_one, hover⟩
      ⟨i₂, t₂, c₂, e₂, hst.speed_under, he₂, hunder⟩ hinter hL' hset₀ hset₁)

/-- (RES) **The skein relation at a crossing.**  The framed links whose cores have regular
shadows with a crossing are combinations of framed links whose cores have regular shadows with
fewer crossings: the two smoothings of the crossing. -/
theorem exists_coreSpan_le_sup_of_crossing [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ)
    (hx : (crossingSet p c).Nonempty) :
    ∃ (n₀ : ℕ) (c₀ : Fin n₀ → ℝ → M) (n₁ : ℕ) (c₁ : Fin n₁ → ℝ → M),
      IsCoreSystem I c₀ ∧ IsRegularOver o p c₀ Set.univ ∧
      IsCoreSystem I c₁ ∧ IsRegularOver o p c₁ Set.univ ∧
      (crossingSet p c₀).ncard < (crossingSet p c).ncard ∧
      (crossingSet p c₁).ncard < (crossingSet p c).ncard ∧
      coreSpan o R A c ≤ coreSpan o R A c₀ ⊔ coreSpan o R A c₁ := by
  by_cases hne : ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧ ∀ i s, b i (s, 0) = c i s
  swap
  · -- no band has the cores `c`: the span is zero, and the empty systems do
    have hfin := hreg.finite_crossingSet hp hc
    have hempty : crossingSet p (fun i : Fin 0 => (i.elim0 : ℝ → M)) = ∅ := by
      ext y
      simp only [crossingSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩
      exact i.elim0
    have hcore : IsCoreSystem I (fun i : Fin 0 => (i.elim0 : ℝ → M)) :=
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have hregular : IsRegularOver o p (fun i : Fin 0 => (i.elim0 : ℝ → M)) univ :=
      ⟨fun _ _ _ i => i.elim0, fun _ _ _ i => i.elim0, fun i => i.elim0⟩
    have hpos : (crossingSet p (fun i : Fin 0 => (i.elim0 : ℝ → M))).ncard <
        (crossingSet p c).ncard := by
      rw [hempty, ncard_empty]
      exact (ncard_pos hfin).2 hx
    refine ⟨0, _, 0, _, hcore, hregular, hcore, hregular, hpos, hpos, Submodule.span_le.2 ?_⟩
    rintro _ ⟨b, L, hb, -, hbc, rfl⟩
    exact absurd ⟨b, hb, hbc⟩ hne
  · obtain ⟨bs, hbs, hbsc⟩ := hne
    obtain ⟨e, φ, i₁, i₂, t₁, c₁, t₂, c₂, hst⟩ := exists_isStandardCores hp hc hreg hx
    obtain ⟨n₀, b₀, n₁, b₁, -, -, hb₀, hb₁, -, -, hcore₀, hcore₁, hreg₀, hreg₁, hlt₀, hlt₁, -⟩ :=
      hst.exists_smoothings hp R A hc hreg hbs hbsc (L := ⟨bandSet bs, n, bs, hbs, rfl⟩) rfl
    refine ⟨n₀, fun i s => b₀ i (s, 0), n₁, fun i s => b₁ i (s, 0),
      isCoreSystem_of_isBandFamily hb₀, hreg₀, isCoreSystem_of_isBandFamily hb₁, hreg₁, hlt₀,
      hlt₁, Submodule.span_le.2 ?_⟩
    rintro _ ⟨b, L, hb, hL, hbc, rfl⟩
    obtain ⟨m₀, d₀, m₁, d₁, L₀, L₁, hd₀, hd₁, hL₀, hL₁, hdcore₀, hdcore₁, -, -, -, -, hrel⟩ :=
      hst.exists_smoothings hp R A hc hreg hb hbc hL
    have hrange : ∀ {m m' : ℕ} {d : Fin m → ℝ × ℝ → M} {d' : Fin m' → ℝ × ℝ → M}
        {S : Set M}, (∀ x, (∃ i s, d i (s, 0) = x) ↔ x ∈ S) →
        (∀ x, (∃ i s, d' i (s, 0) = x) ↔ x ∈ S) →
        (⋃ i, range fun s => d i (s, 0)) = ⋃ j, range fun s => d' j (s, 0) := by
      intro m m' d d' S h h'
      ext x
      simp only [mem_iUnion, mem_range]
      rw [h x, h' x]
    have h₀ : SkeinModule.mk o R A L₀ ∈ coreSpan o R A fun i s => b₀ i (s, 0) := by
      rw [← coreSpan_eq_of_iUnion_range_eq o R A (isCoreSystem_of_isBandFamily hd₀)
        (isCoreSystem_of_isBandFamily hb₀) (hrange hdcore₀ hcore₀)]
      exact mk_mem_coreSpan o R A hd₀ hL₀
    have h₁ : SkeinModule.mk o R A L₁ ∈ coreSpan o R A fun i s => b₁ i (s, 0) := by
      rw [← coreSpan_eq_of_iUnion_range_eq o R A (isCoreSystem_of_isBandFamily hd₁)
        (isCoreSystem_of_isBandFamily hb₁) (hrange hdcore₁ hcore₁)]
      exact mk_mem_coreSpan o R A hd₁ hL₁
    rw [SetLike.mem_coe, hrel]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left h₀))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right h₁))

end Skein.Fibred
