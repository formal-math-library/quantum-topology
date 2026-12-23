import Canon.Other.Proofs.Lemmas.Analysis.SlitEnds
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.RadialChart

/-!
# Charts of the regions off a pants decomposition

After the bands about the curves of a pants decomposition with at least two curves are narrowed,
every region is the plane without `-1` and `1`, with the sides of the bands as polar coordinates
about the three ends: at `-1` and at `1` the angle `1/2` of a band points along the real axis
away from the other end, at infinity the angles `1/4` and `3/4` point along it.

## Main definitions

* `Canon.PantsChart P b`: a chart of a region compatible with the bands `b`.

## Main results

* `Canon.PantsChart.band_mem_image`: the points of the bands in a region are read at its ends;
* `Canon.SimpleDiagram.IsPantsDecomposition.exists_pantsCharts`: the charts.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

namespace Canon

/-- The height of the standard chart of the disc is smooth. -/
lemma contDiff_discHeight : ContDiff ℝ ∞ fun s : ℝ => (√(1 + s ^ 2))⁻¹ * s :=
  ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => by positivity).inv
    (fun s => (Real.sqrt_pos.2 (by positivity)).ne') |>.mul contDiff_id

/-- The height of the standard chart of the disc is less than one. -/
lemma discHeight_lt_one (s : ℝ) : (√(1 + s ^ 2))⁻¹ * s < 1 := by
  rw [inv_mul_lt_iff₀ (Real.sqrt_pos.2 (by positivity)), mul_one]
  exact (le_abs_self s).trans_lt ((Real.sqrt_sq_eq_abs s).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)))

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A chart of a region off a diagram with bands `b`: the plane without `-1` and `1`, with three
sides of the bands, squeezed into a small width, in polar coordinates at the three ends. -/
structure PantsChart (P : SimpleDiagram (𝓡 2) F) (b : Fin P.numComponents → ℝ × ℝ → F) where
  /-- The map onto the region. -/
  toFun : ℂ → F
  /-- The sides at the ends `-1`, `1` and infinity. -/
  side : Fin 3 → Fin P.numComponents × Bool
  /-- The senses of rotation at the ends. -/
  turn : Fin 3 → ℝ
  turn_eq : ∀ l, turn l = 1 ∨ turn l = -1
  /-- The radius of the discs about the ends filled by the bands. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 4
  isLocalDiffeomorphAt : ∀ z, z ≠ -1 → z ≠ 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ toFun z
  injOn : InjOn toFun {-1, 1}ᶜ
  image_eq : toFun '' {-1, 1}ᶜ = P.sideRegion b (side 0)
  injective_side : Injective side
  range_side : Set.range side = {p | P.sideRegion b p = P.sideRegion b (side 0)}
  apply_end : ∀ l t s, 0 < s →
    toFun (Complex.slitEnd l (width * ((√(1 + s ^ 2))⁻¹ * s)) t) =
      b (side l).1 (turn l * t, (bif (side l).2 then 1 else -1) * s)

namespace PantsChart

variable {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F} (C : PantsChart P b)

/-- The sign of the side at an end. -/
def sign (l : Fin 3) : ℝ := bif (C.side l).2 then 1 else -1

/-- The sign of a side is `±1`. -/
lemma sign_eq (l : Fin 3) : C.sign l = 1 ∨ C.sign l = -1 := by
  cases h : (C.side l).2 <;> simp [sign, h]

/-- Squeezed heights are positive and below the width. -/
lemma radius_mem {s : ℝ} (hs : 0 < s) :
    C.width * ((√(1 + s ^ 2))⁻¹ * s) ∈ Ioo 0 C.width :=
  ⟨mul_pos C.width_pos (mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) hs),
    mul_lt_of_lt_one_right C.width_pos (discHeight_lt_one s)⟩

/-- The ends of a chart are in the plane without `-1` and `1`. -/
lemma end_mem {s : ℝ} (hs : 0 < s) (t : ℝ) (l : Fin 3) :
    Complex.slitEnd l (C.width * ((√(1 + s ^ 2))⁻¹ * s)) t ∈ ({-1, 1}ᶜ : Set ℂ) :=
  Complex.slitEnd_mem_compl l (C.radius_mem hs).1
    ((C.radius_mem hs).2.trans_le (C.width_le.trans (by norm_num))) t

/-- A point of the side at an end, read in the chart. -/
theorem band_eq {l : Fin 3} {i : Fin P.numComponents} (hi : (C.side l).1 = i) {s : ℝ}
    (hs : 0 < C.sign l * s) (t : ℝ) : b i (t, s) =
      C.toFun (Complex.slitEnd l (C.width * ((√(1 + |s| ^ 2))⁻¹ * |s|)) (C.turn l * t)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hsgn : C.sign l * |s| = s := by
    rcases C.sign_eq l with h | h <;> rw [h] at hs ⊢
    · rw [abs_of_pos (by linarith), one_mul]
    · rw [abs_of_neg (by linarith)]
      ring
  have he := C.apply_end l (C.turn l * t) |s| (abs_pos.2 hs0)
  rw [show (bif (C.side l).2 then (1 : ℝ) else -1) * |s| = s from hsgn,
    show C.turn l * (C.turn l * t) = t by rcases C.turn_eq l with h' | h' <;> simp [h'], hi] at he
  exact he.symm

variable (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
include hb hbd

/-- A point off the core of a band that lies in the image of a set of the plane without `-1` and
`1` is, in that set, at the end of its side. -/
theorem band_mem_image {S : Set ℂ} (hS : S ⊆ {-1, 1}ᶜ) {i : Fin P.numComponents} {t s : ℝ}
    (hs : s ≠ 0) (h : b i (t, s) ∈ C.toFun '' S) :
    ∃ l, (C.side l).1 = i ∧ 0 < C.sign l * s ∧
      Complex.slitEnd l (C.width * ((√(1 + |s| ^ 2))⁻¹ * |s|)) (C.turn l * t) ∈ S := by
  have hmem : b i (t, s) ∈ P.sideRegion b (i, decide (0 < s)) := by
    refine SimpleDiagram.band_mem_sideRegion hb hbd i _ ?_
    rcases hs.lt_or_gt with h' | h' <;> simp [h', h'.not_gt]
  have hreg : P.sideRegion b (i, decide (0 < s)) = P.sideRegion b (C.side 0) :=
    (connectedComponentIn_eq hmem).trans
      (connectedComponentIn_eq (C.image_eq.le (image_mono hS h))).symm
  obtain ⟨l, hl⟩ := C.range_side.ge hreg
  have hpos : 0 < C.sign l * s := by
    rcases hs.lt_or_gt with h' | h' <;> simp [sign, hl, h', h'.not_gt]
  refine ⟨l, congrArg Prod.fst hl, hpos, ?_⟩
  obtain ⟨z, hz, hzeq⟩ := h
  rw [C.band_eq (congrArg Prod.fst hl) hpos] at hzeq
  rwa [← C.injOn (hS hz) (C.end_mem (abs_pos.2 hs) _ _) hzeq]

end PantsChart

namespace SimpleDiagram.IsPantsDecomposition

variable [CompactSpace F] [T2Space F] [ConnectedSpace F] [IsManifold (𝓡 2) ∞ F]
  {P : SimpleDiagram (𝓡 2) F} (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
  (hn : 1 < P.numComponents) {b : Fin P.numComponents → ℝ × ℝ → F}
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
include hP o hn hb hbd

/-- **Charts of the regions.** Inside given bands about the curves of a pants decomposition with
at least two curves there are bands with a chart on each region of the complement. -/
theorem exists_pantsCharts :
    ∃ b' : Fin P.numComponents → ℝ × ℝ → F,
      (∀ i, IsAnnularBand (𝓡 2) (b' i) ∧ ∀ t, b' i (t, 0) = P.component i t) ∧
      Pairwise (Disjoint on fun i => Set.range (b' i)) ∧
      (∀ i, Set.range (b' i) ⊆ Set.range (b i)) ∧
      (∀ q, P.sideRegion b' q = P.sideRegion b q) ∧
      ∃ (m : ℕ) (C : Fin m → PantsChart P b'),
        ∀ x ∉ P.support,
          ∃! j, P.sideRegion b' ((C j).side 0) = connectedComponentIn P.supportᶜ x := by
  classical
  set R := Set.range (P.sideRegion b)
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃ R) := ⟨_, ⟨(Finite.equivFin R).symm⟩⟩
  choose p hp using fun j => (e j).2
  choose ψ side σ ρ hρ hdiff hinj himg hside hrange hσ hend using fun j =>
    exists_radialChart (x := b (p j).1 (0, bif (p j).2 then 1 else -1)) hP o hn
      (band_notMem_support hb hbd _ (by cases (p j).2 <;> simp)) hb hbd ![0, 1 / 2, 1 / 4]
  obtain ⟨δ, ⟨hδρ, hδ4⟩, hδ⟩ : ∃ δ, ((∀ j, δ < ρ j) ∧ δ < 1 / 4) ∧ 0 < δ :=
    ((((eventually_all.2 fun j => eventually_lt_nhds (hρ j)).and
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))).filter_mono
        nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set h : ℝ → ℝ := fun s => (√(1 + s ^ 2))⁻¹ * s
  have hneg : ∀ s, h (-s) = -h s := fun s => by simp [h]
  have hpos : ∀ {s}, 0 < s → 0 < h s := fun hs =>
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) hs
  have hφ : ContDiff ℝ ∞ fun s => h (δ * h s) :=
    contDiff_discHeight.comp (contDiff_const.mul contDiff_discHeight)
  have hφi : Injective fun s => h (δ * h s) := fun a c hac =>
    injective_discHeight (mul_left_cancel₀ hδ.ne' (injective_discHeight hac))
  have hφd : ∀ s, deriv (fun s => h (δ * h s)) s ≠ 0 := fun s => by
    have h1 : HasDerivAt (fun s => h (δ * h s)) _ s :=
      (hasDerivAt_discHeight _).comp s ((hasDerivAt_discHeight s).const_mul δ)
    rw [h1.deriv]
    positivity
  set b' : Fin P.numComponents → ℝ × ℝ → F := fun i q => b i (q.1, h (δ * h q.2))
  have hsub : ∀ i, Set.range (b' i) ⊆ Set.range (b i) :=
    fun i => range_subset_iff.2 fun q => mem_range_self _
  have hreg : ∀ q, P.sideRegion b' q = P.sideRegion b q := fun q => by
    refine (connectedComponentIn_eq (band_mem_sideRegion hb hbd q.1 q.2 ?_)).symm
    cases q.2
    · simpa [hneg] using hpos (mul_pos hδ (hpos one_pos))
    · simpa using hpos (mul_pos hδ (hpos one_pos))
  have hreg0 : ∀ j, P.sideRegion b (side j 0) = P.sideRegion b (p j) := fun j =>
    (hrange j).le (mem_range_self _)
  let C : ∀ j, PantsChart P b' := fun j =>
    { toFun := ψ j
      side := side j
      turn := σ j
      turn_eq := hσ j
      width := δ
      width_pos := hδ
      width_le := hδ4.le
      isLocalDiffeomorphAt := hdiff j
      injOn := hinj j
      image_eq := by rw [hreg, hreg0]; exact himg j
      injective_side := hside j
      range_side := by simp only [hreg, hreg0]; exact hrange j
      apply_end := fun l t s hs => ?_ }
  · refine ⟨b', fun i => ⟨(hb i).1.comp_height hφ hφi hφd, fun t => by simp [b', h, (hb i).2]⟩,
      fun i i' hii => (hbd hii).mono (hsub i) (hsub i'), hsub, hreg, m, C, fun x hx => ?_⟩
    obtain ⟨q, hq⟩ := exists_sideRegion hP o hn hx hb hbd
    refine ⟨e.symm ⟨_, q, hq⟩, ?_, fun j hj => (Equiv.eq_symm_apply e).2 (Subtype.ext ?_)⟩
    · show P.sideRegion b' (side _ 0) = _
      rw [hreg, hreg0, hp, Equiv.apply_symm_apply]
    · change P.sideRegion b' (side j 0) = _ at hj
      rw [hreg, hreg0, hp] at hj
      exact hj
  · have hr : 0 < δ * h s := mul_pos hδ (hpos hs)
    have hr' : δ * h s < ρ j :=
      (mul_lt_of_lt_one_right hδ (discHeight_lt_one s)).trans (hδρ j)
    have hexp : ∀ a : ℝ, Complex.exp ((2 * π * (t + a) : ℝ) * Complex.I) =
        Complex.exp ((2 * π * t : ℝ) * Complex.I) *
          Complex.exp ((2 * π * a : ℝ) * Complex.I) := fun a => by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    have h2 : Complex.exp ((2 * π * (1 / 2) : ℝ) * Complex.I) = -1 := by
      rw [show 2 * π * (1 / 2) = π by ring, Complex.exp_pi_mul_I]
    calc ψ j (Complex.slitEnd l (δ * h s) t) = b (side j l).1 (σ j l * t,
          (bif (side j l).2 then 1 else -1) * h (δ * h s)) := by
          refine Eq.trans (congrArg (ψ j) ?_) (hend j (δ * h s) t hr hr' l)
          fin_cases l
          · show -1 + _ = -1 + (↑(δ * h s) : ℂ) *
              Complex.exp ((2 * π * (t + 0) : ℝ) * Complex.I)
            rw [add_zero]
          · show 1 - _ = 1 + (↑(δ * h s) : ℂ) *
              Complex.exp ((2 * π * (t + 1 / 2) : ℝ) * Complex.I)
            rw [hexp, h2]
            ring
          · rfl
      _ = b' (side j l).1 (σ j l * t, (bif (side j l).2 then 1 else -1) * s) := by
          cases (side j l).2 <;> simp [b', hneg]

end SimpleDiagram.IsPantsDecomposition

end Canon

end
