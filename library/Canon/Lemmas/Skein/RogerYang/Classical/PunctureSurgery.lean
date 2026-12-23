/-
The two resolutions of two ends at a puncture as parametrised links.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Relative.Narrow
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension
import Canon.Lemmas.Skein.RogerYang.Classical.BandProduct
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureEnds
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Param
import Canon.Lemmas.Skein.StripExtension
import Canon.Lemmas.Skein.Wall.CupDefs

/-!
# Surgery at a puncture

Let two ends of arcs of a link run along the two standard strands of a puncture ball.  A
resolution of the puncture-skein relation is swept out by the other bands and, when the ends
belong to two arcs, the one arc that runs along the first arc, the turning ribbon and the second
arc, or, when they belong to one arc, the one closed band that runs along the arc and the
turning ribbon.

## Main definitions

* `Skein.RogerYang.resolutionPoint e`: the turning ribbon on the side `e`.
* `Skein.RogerYang.resolutionArc`, `Skein.RogerYang.resolutionStrip`: the new arc and the closed
  band.
* `Skein.RogerYang.IsPunctureSetting`: two ends of a link along the strands.

## Main statements

* `Skein.RogerYang.IsPunctureSetting.union_resolution_eq`: the points of a resolution.
* `Skein.RogerYang.IsPunctureSetting.exists_arc`: surgery on two arcs.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang

/-- The turning ribbon on the side `e`: over the graph `y = e * hill x`, descending from the
height `1` to the height `-1`. -/
def resolutionPoint (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, e * hill p.1, 1 - 2 * Real.smoothTransition ((p.1 + 1) / 2) + p.2 / 4]

@[simp]
theorem resolutionPoint_zero (e : ℝ) (p : ℝ × ℝ) : resolutionPoint e p 0 = p.1 := rfl

@[simp]
theorem resolutionPoint_one (e : ℝ) (p : ℝ × ℝ) : resolutionPoint e p 1 = e * hill p.1 := rfl

@[simp]
theorem resolutionPoint_two (e : ℝ) (p : ℝ × ℝ) :
    resolutionPoint e p 2 = 1 - 2 * Real.smoothTransition ((p.1 + 1) / 2) + p.2 / 4 := rfl

theorem contDiff_resolutionPoint (e : ℝ) : ContDiff ℝ ∞ (resolutionPoint e) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition ((p.1 + 1) / 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => hill p.1 := contDiff_hill.comp contDiff_fst
  refine (contDiff_piLp (p := 2)).2 fun k => ?_
  fin_cases k <;> simp [resolutionPoint] <;> fun_prop

/-- The turning ribbon is injective. -/
theorem injective_resolutionPoint (e : ℝ) : Injective (resolutionPoint e) := by
  intro p q h
  have h0 : p.1 = q.1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
  simp only [resolutionPoint_two, h0] at h2
  exact Prod.ext h0 (by linarith)

/-- The turning ribbon is immersed. -/
theorem injective_fderiv_resolutionPoint (e : ℝ) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (resolutionPoint e) p) := by
  have h := ((contDiff_resolutionPoint e).differentiable (by simp) p).hasFDerivAt
  have h0 := ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt.comp
    p h
  have h2 := ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt.comp
    p h
  have hs : HasDerivAt (fun x : ℝ => 1 - 2 * Real.smoothTransition ((x + 1) / 2))
      (deriv (fun x : ℝ => 1 - 2 * Real.smoothTransition ((x + 1) / 2)) p.1) p.1 :=
    ((contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => (x + 1) / 2)))).differentiable
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp) p.1).hasDerivAt
  have e0 := h0.unique (show HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p
    from (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
  have e2 := h2.unique (show HasFDerivAt (fun q : ℝ × ℝ =>
      1 - 2 * Real.smoothTransition ((q.1 + 1) / 2) + q.2 * (4 : ℝ)⁻¹)
    (deriv (fun x : ℝ => 1 - 2 * Real.smoothTransition ((x + 1) / 2)) p.1 •
      ContinuousLinearMap.fst ℝ ℝ ℝ + (4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p from
      (hs.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul_const (4 : ℝ)⁻¹))
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have w0 := DFunLike.congr_fun e0 w
  have w2 := DFunLike.congr_fun e2 w
  simp only [ContinuousLinearMap.comp_apply, hw, map_zero] at w0 w2
  have hw1 : w.1 = 0 := w0.symm
  simp [hw1] at w2
  exact Prod.ext hw1 w2

/-- The turning ribbon is in the standard ball up to the distance `3`. -/
theorem resolutionPoint_mem_standardBall {e : ℝ} (he : |e| = 1) {p : ℝ × ℝ} (hx : |p.1| ≤ 3)
    (ht : |p.2| ≤ 1) : resolutionPoint e p ∈ standardBall := by
  intro k
  fin_cases k
  · simpa using hx
  · simp only [Fin.reduceFinMk, resolutionPoint_one, abs_mul, he, one_mul,
      abs_of_nonneg (hill_nonneg _)]
    linarith [hill_le_one p.1]
  · simp only [Fin.reduceFinMk, resolutionPoint_two, abs_le]
    have h1 := Real.smoothTransition.nonneg ((p.1 + 1) / 2)
    have h2 := Real.smoothTransition.le_one ((p.1 + 1) / 2)
    constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]

/-- Beyond the distance `1` the turning ribbon is the higher strand on the negative side. -/
theorem resolutionPoint_of_le (e : ℝ) {x : ℝ} (hx : x ≤ -1) (t : ℝ) :
    resolutionPoint e (x, t) = strandPoint 1 (-x, t) := by
  ext k
  fin_cases k
  · simp
  · simp [hill_eq_zero_iff.2 (show 1 ≤ |x| by rw [abs_of_nonpos (by linarith)]; linarith)]
  · simp [Real.smoothTransition.zero_of_nonpos (x := (x + 1) / 2) (by linarith)]

/-- Beyond the distance `1` the turning ribbon is the lower strand on the positive side. -/
theorem resolutionPoint_of_ge (e : ℝ) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    resolutionPoint e (x, t) = strandPoint (-1) (x, t) := by
  ext k
  fin_cases k
  · simp
  · simp [hill_eq_zero_iff.2 (show 1 ≤ |x| by rwa [abs_of_nonneg (by linarith)])]
  · simp [Real.smoothTransition.one_of_one_le (x := (x + 1) / 2) (by linarith)]
    ring

/-- The standard resolution is the turning ribbon. -/
theorem mem_punctureResolution_iff {e : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ punctureResolution e ↔ ∃ p : ℝ × ℝ, |p.2| ≤ 1 ∧ resolutionPoint e p = q := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(q 0, 4 * (q 2 - (1 - 2 * Real.smoothTransition ((q 0 + 1) / 2)))), ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · ext k
      fin_cases k <;> simp [h1]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [resolutionPoint_two, resolutionPoint_zero, add_sub_cancel_left, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

variable {M : Type*}

/-- The arc that runs back along `A₁`, along the turning ribbon of the ball `φ` and along `A₂`,
for bands that run along the strands up to the time `lam`. -/
def resolutionArc (φ : EuclideanSpace ℝ (Fin 3) → M) (lam e : ℝ) (A₁ A₂ : ℝ × ℝ → M)
    (p : ℝ × ℝ) : M :=
  if |2 * p.1 - 1| ≤ lam then φ (resolutionPoint e (5 / 2 / lam * (2 * p.1 - 1), p.2))
  else if 2 * p.1 - 1 < 0 then A₁ (1 - 2 * p.1, p.2) else A₂ (2 * p.1 - 1, p.2)

/-- The strip of period `1` that runs along `A` and, around the integers, back along the turning
ribbon of the ball `φ`, for a band that runs along the strands at its two ends up to the time
`lam`. -/
def resolutionStrip (φ : EuclideanSpace ℝ (Fin 3) → M) (lam e : ℝ) (A : ℝ × ℝ → M)
    (p : ℝ × ℝ) : M :=
  if |Int.fract (p.1 + 1 / 2) - 1 / 2| ≤ lam then
    φ (resolutionPoint e (-(5 / 2 / lam * (Int.fract (p.1 + 1 / 2) - 1 / 2)), p.2))
  else A (Int.fract p.1, p.2)

/-- Near any time nearer than `lam` the new arc is the turning ribbon. -/
theorem resolutionArc_middle {φ : EuclideanSpace ℝ (Fin 3) → M} {lam e : ℝ}
    {A₁ A₂ : ℝ × ℝ → M} {p : ℝ × ℝ} (hx : |2 * p.1 - 1| ≤ lam) :
    resolutionArc φ lam e A₁ A₂ p =
      φ (resolutionPoint e (5 / 2 / lam * (2 * p.1 - 1), p.2)) :=
  if_pos hx

/-- Beyond the time `2 / 5 * lam` on the first side the new arc is the band that runs along the
higher strand. -/
theorem IsStrandEnd.resolutionArc_left {φ : EuclideanSpace ℝ (Fin 3) → M} {lam e : ℝ}
    {A₁ A₂ : ℝ × ℝ → M} (h : IsStrandEnd φ 1 lam A₁) (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4))
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (hx : 2 * p.1 - 1 ≤ -(lam * (2 / 5))) :
    resolutionArc φ lam e A₁ A₂ p = A₁ (1 - 2 * p.1, p.2) := by
  unfold resolutionArc
  split_ifs with h1 h2
  · have hle : 1 - 2 * p.1 ≤ lam := by linarith [(abs_le.1 h1).1]
    have hneg : 5 / 2 / lam * (2 * p.1 - 1) ≤ -1 := by
      calc 5 / 2 / lam * (2 * p.1 - 1) ≤ 5 / 2 / lam * -(lam * (2 / 5)) :=
            mul_le_mul_of_nonneg_left hx (div_nonneg (by norm_num) hlam.1.le)
        _ = -1 := by field_simp [hlam.1.ne']
    rw [resolutionPoint_of_le e hneg]
    refine (Eq.trans ?_ (h (1 - 2 * p.1, p.2)
      ⟨⟨by linarith, by linarith [hp.1.1]⟩, hp.2⟩ hle).symm)
    congr 2
    exact Prod.ext (by ring) rfl
  · rfl
  · exact absurd (by linarith [hlam.1] : 2 * p.1 - 1 < 0) h2

/-- Beyond the time `2 / 5 * lam` on the second side the new arc is the band that runs along the
lower strand. -/
theorem IsStrandEnd.resolutionArc_right {φ : EuclideanSpace ℝ (Fin 3) → M} {lam e : ℝ}
    {A₁ A₂ : ℝ × ℝ → M} (h : IsStrandEnd φ (-1) lam A₂) (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4))
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (hx : lam * (2 / 5) ≤ 2 * p.1 - 1) :
    resolutionArc φ lam e A₁ A₂ p = A₂ (2 * p.1 - 1, p.2) := by
  unfold resolutionArc
  split_ifs with h1 h2
  · have hle : 2 * p.1 - 1 ≤ lam := (abs_le.1 h1).2
    have hge : 1 ≤ 5 / 2 / lam * (2 * p.1 - 1) := by
      calc (1 : ℝ) = 5 / 2 / lam * (lam * (2 / 5)) := by field_simp [hlam.1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hx (div_nonneg (by norm_num) hlam.1.le)
    rw [resolutionPoint_of_ge e hge]
    exact (h (2 * p.1 - 1, p.2) ⟨⟨by linarith [hlam.1], by linarith [hp.1.2]⟩, hp.2⟩ hle).symm
  · exact absurd h2 (by linarith [hlam.1])
  · rfl

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
  {j₁ j₂ : Fin m} {η₁ η₂ : Bool} {lam e : ℝ}

/-- A link in a puncture ball, two ends of whose arcs run along the two standard strands. -/
structure IsPunctureSetting (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m) (η₁ η₂ : Bool) (lam : ℝ) : Prop where
  /-- The ball is a puncture ball. -/
  ball : IsPunctureBall o V v φ
  /-- The bands parametrise a link. -/
  param : IsLinkParam V c a
  /-- In the ball the link is the two strands. -/
  inter : bandSystemSet c a ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)
  /-- The time along the strands is small. -/
  lam_mem : lam ∈ Ioc (0 : ℝ) (1 / 4)
  /-- The two ends differ. -/
  ne : (j₁, η₁) ≠ (j₂, η₂)
  /-- The first end runs along the higher strand. -/
  upper : IsStrandEnd φ 1 lam (a j₁ ∘ endFlip η₁)
  /-- The second end runs along the lower strand. -/
  lower : IsStrandEnd φ (-1) lam (a j₂ ∘ endFlip η₂)

/-- The points of the link that are off the parts of the strands nearer than `1`. -/
def keptSet (φ : EuclideanSpace ℝ (Fin 3) → M) (L : Set M) : Set M :=
  {y ∈ L | ∀ d : ℝ, (d = 1 ∨ d = -1) → ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    y ≠ φ (strandPoint d p)}

namespace IsPunctureSetting

variable (hS : IsPunctureSetting o V v φ c a j₁ j₂ η₁ η₂ lam)
include hS

omit [T2Space Sbar] in
/-- The ball is injective on the standard ball. -/
theorem injOn : InjOn φ standardBall := hS.ball.1.2.2

omit [T2Space Sbar] in
/-- A point of the turning ribbon nearer than `1` is not on the link. -/
theorem resolution_notMem (he : |e| = 1) {p : ℝ × ℝ} (hx : |p.1| < 1) (ht : |p.2| ≤ 1) :
    φ (resolutionPoint e p) ∉ bandSystemSet c a := by
  intro hy
  have hb := resolutionPoint_mem_standardBall he (p := p) (by linarith) ht
  obtain ⟨q, ⟨hq, hqb⟩, hqe⟩ := hS.inter.subset ⟨hy, mem_image_of_mem φ hb⟩
  obtain rfl := hS.injOn hqb hb hqe
  have h1 : resolutionPoint e p 1 = 0 := by
    rcases hq with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  rw [resolutionPoint_one, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · simp [h1] at he
  · exact (hill_pos_iff.2 hx).ne' h1

omit [T2Space Sbar] in
/-- A point of the turning ribbon is off the punctures. -/
theorem resolution_fst_notMem (he : |e| = 1) {p : ℝ × ℝ} (hx : |p.1| ≤ 3) (ht : |p.2| ≤ 1) :
    (φ (resolutionPoint e p)).1 ∉ V := by
  rw [hS.ball.fst_mem_iff (resolutionPoint_mem_standardBall he hx ht)]
  rintro ⟨h0, h1⟩
  rw [resolutionPoint_zero] at h0
  rw [resolutionPoint_one, h0, hill_zero, mul_one] at h1
  simp [h1] at he

omit [T2Space Sbar] in
/-- The scaled time of a strand is in the rectangle. -/
theorem scale_mem {p : ℝ × ℝ} (hx : p.1 ∈ Icc (0 : ℝ) (5 / 2)) (ht : p.2 ∈ Icc (-1 : ℝ) 1) :
    (lam * (2 / 5) * p.1, p.2) ∈ bandRect ∧ lam * (2 / 5) * p.1 ≤ lam := by
  have h := hS.lam_mem
  have hle : lam * (2 / 5) * p.1 ≤ lam := by nlinarith [hx.2, h.1]
  exact ⟨⟨⟨mul_nonneg (by linarith [h.1]) hx.1, by linarith [h.2]⟩, ht⟩, hle⟩

omit [T2Space Sbar] in
/-- Up to the distance `5 / 2` the higher strand is the beginning of the first end. -/
theorem eq_upper {p : ℝ × ℝ} (hx : p.1 ∈ Icc (0 : ℝ) (5 / 2)) (ht : p.2 ∈ Icc (-1 : ℝ) 1) :
    φ (strandPoint 1 p) = a j₁ (endFlip η₁ (lam * (2 / 5) * p.1, p.2)) := by
  obtain ⟨hm, hle⟩ := hS.scale_mem hx ht
  have hlam := hS.lam_mem.1.ne'
  refine (Eq.trans ?_ (hS.upper _ hm hle).symm)
  congr 2
  exact Prod.ext (by field_simp) rfl

omit [T2Space Sbar] in
/-- Up to the distance `5 / 2` the lower strand is the beginning of the second end. -/
theorem eq_lower {p : ℝ × ℝ} (hx : p.1 ∈ Icc (0 : ℝ) (5 / 2)) (ht : p.2 ∈ Icc (-1 : ℝ) 1) :
    φ (strandPoint (-1) p) = a j₂ (endFlip η₂ (lam * (2 / 5) * p.1, p.2)) := by
  obtain ⟨hm, hle⟩ := hS.scale_mem hx ht
  have hlam := hS.lam_mem.1.ne'
  refine (Eq.trans ?_ (hS.lower _ hm hle).symm)
  congr 2
  exact Prod.ext (by field_simp) rfl

omit [T2Space Sbar] in
/-- A point of an arc is off the removed parts of the strands unless it is the scaled time of
one of the two ends. -/
theorem arc_mem_keptSet {k : Fin m} {q : ℝ × ℝ} (hq : q ∈ bandRect)
    (h₁ : k = j₁ → lam * (2 / 5) ≤ (endFlip η₁ q).1)
    (h₂ : k = j₂ → lam * (2 / 5) ≤ (endFlip η₂ q).1) :
    a k q ∈ keptSet φ (bandSystemSet c a) := by
  refine ⟨Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hq⟩), fun d hd p hp e => ?_⟩
  have hx : p.1 ∈ Icc (0 : ℝ) (5 / 2) := ⟨hp.1.1, by linarith [hp.1.2]⟩
  have hpos : 0 < lam * (2 / 5) := by linarith [hS.lam_mem.1]
  have hlt : lam * (2 / 5) * p.1 < lam * (2 / 5) := mul_lt_of_lt_one_right hpos hp.1.2
  rcases hd with rfl | rfl
  · rw [hS.eq_upper hx hp.2] at e
    obtain ⟨hk, hqe⟩ := hS.param.2.2.2.2.1 k j₁ q hq _
      (mapsTo_endFlip η₁ (hS.scale_mem hx hp.2).1) e
    have := h₁ hk
    rw [hqe, endFlip_endFlip] at this
    linarith
  · rw [hS.eq_lower hx hp.2] at e
    obtain ⟨hk, hqe⟩ := hS.param.2.2.2.2.1 k j₂ q hq _
      (mapsTo_endFlip η₂ (hS.scale_mem hx hp.2).1) e
    have := h₂ hk
    rw [hqe, endFlip_endFlip] at this
    linarith

omit [T2Space Sbar] in
/-- The closed bands are off the removed parts of the strands. -/
theorem bandSet_subset_keptSet : bandSet c ⊆ keptSet φ (bandSystemSet c a) := by
  refine fun y hy => ⟨Or.inl hy, fun d hd p hp e => ?_⟩
  have hx : p.1 ∈ Icc (0 : ℝ) (5 / 2) := ⟨hp.1.1, by linarith [hp.1.2]⟩
  refine disjoint_left.1 hS.param.2.2.2.2.2.2.2.2 hy ?_
  rcases hd with rfl | rfl
  · rw [e, hS.eq_upper hx hp.2]
    exact mem_iUnion.2 ⟨j₁, mem_image_of_mem _ (mapsTo_endFlip η₁ (hS.scale_mem hx hp.2).1)⟩
  · rw [e, hS.eq_lower hx hp.2]
    exact mem_iUnion.2 ⟨j₂, mem_image_of_mem _ (mapsTo_endFlip η₂ (hS.scale_mem hx hp.2).1)⟩

omit [T2Space Sbar] in
/-- A point of an arc that is kept is at least at the scaled time `1` of the two ends. -/
theorem le_of_arc_mem_keptSet {k : Fin m} {q : ℝ × ℝ} (hq : q ∈ bandRect)
    (hy : a k q ∈ keptSet φ (bandSystemSet c a)) :
    (k = j₁ → lam * (2 / 5) ≤ (endFlip η₁ q).1) ∧
      (k = j₂ → lam * (2 / 5) ≤ (endFlip η₂ q).1) := by
  have hlam := hS.lam_mem
  have hpos : 0 < lam * (2 / 5) := by linarith [hlam.1]
  constructor
  all_goals
    rintro rfl
    by_contra hlt
    rw [not_le] at hlt
  · have hm := mapsTo_endFlip η₁ hq
    have hp : ((endFlip η₁ q).1 / (lam * (2 / 5)), (endFlip η₁ q).2) ∈
        Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨div_nonneg hm.1.1 hpos.le, (div_lt_one hpos).2 hlt⟩, hm.2⟩
    refine hy.2 1 (Or.inl rfl) _ hp ?_
    rw [hS.eq_upper ⟨hp.1.1, by linarith [hp.1.2]⟩ hm.2]
    simp only
    rw [mul_div_cancel₀ _ hpos.ne', endFlip_endFlip]
  · have hm := mapsTo_endFlip η₂ hq
    have hp : ((endFlip η₂ q).1 / (lam * (2 / 5)), (endFlip η₂ q).2) ∈
        Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨div_nonneg hm.1.1 hpos.le, (div_lt_one hpos).2 hlt⟩, hm.2⟩
    refine hy.2 (-1) (Or.inr rfl) _ hp ?_
    rw [hS.eq_lower ⟨hp.1.1, by linarith [hp.1.2]⟩ hm.2]
    simp only
    rw [mul_div_cancel₀ _ hpos.ne', endFlip_endFlip]

omit [T2Space Sbar] in
/-- A resolution is the kept part of the link and the near part of the turning ribbon. -/
theorem union_resolution_eq (he : |e| = 1) :
    bandSystemSet c a \ φ '' standardBall ∪ φ '' (punctureResolution e ∩ standardBall) =
      keptSet φ (bandSystemSet c a) ∪
        (fun p => φ (resolutionPoint e p)) '' (Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hone : ∀ d : ℝ, d = 1 ∨ d = -1 → |d| = 1 := fun d hd => by
    rcases hd with rfl | rfl <;> simp
  refine Subset.antisymm ?_ ?_
  · rintro y (⟨hy, hout⟩ | ⟨q, ⟨hq, hqb⟩, rfl⟩)
    · refine Or.inl ⟨hy, fun d hd p hp e' => hout ⟨_, ?_, e'.symm⟩⟩
      exact strandPoint_mem_standardBall (hone d hd)
        (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (abs_le.2 hp.2)
    · obtain ⟨⟨x, t⟩, ht, rfl⟩ := mem_punctureResolution_iff.1 hq
      have hx3 : |x| ≤ 3 := by simpa using hqb 0
      rcases lt_or_ge |x| 1 with hx | hx
      · exact Or.inr ⟨_, ⟨abs_lt.1 hx, abs_le.1 ht⟩, rfl⟩
      · -- beyond the distance one it is a point of a strand
        obtain ⟨d, hd, x', hx', hx'3, e'⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∃ x' : ℝ, 1 ≤ x' ∧
            x' ≤ 3 ∧ resolutionPoint e (x, t) = strandPoint d (x', t) := by
          rcases le_abs.1 hx with h | h
          · exact ⟨-1, Or.inr rfl, x, h, (le_abs_self x).trans hx3,
              resolutionPoint_of_ge e h t⟩
          · exact ⟨1, Or.inl rfl, -x, h, (neg_le_abs x).trans hx3,
              resolutionPoint_of_le e (by linarith) t⟩
        refine Or.inl ⟨?_, fun d' hd' p hp e'' => ?_⟩
        · exact (hS.inter.symm.subset ⟨_, ⟨mem_punctureStrands_iff.2
            ⟨d, hd, (x', t), by simp only; linarith, ht, e'.symm⟩, hqb⟩, rfl⟩).1
        · have hb := strandPoint_mem_standardBall (hone d' hd') (p := p)
            (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) (abs_le.2 hp.2)
          have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => |u 0|)
            ((hS.injOn hqb hb e'').symm.trans e')
          simp only [strandPoint_zero, abs_neg, abs_mul, hone d hd, hone d' hd', one_mul] at h0
          rw [abs_of_nonneg hp.1.1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x')] at h0
          linarith [hp.1.2]
  · rintro y (⟨hy, hk⟩ | ⟨p, ⟨hx, ht⟩, rfl⟩)
    · by_cases hball : y ∈ φ '' standardBall
      · obtain ⟨q, ⟨hq, hqb⟩, rfl⟩ := hS.inter.subset ⟨hy, hball⟩
        obtain ⟨d, hd, ⟨x, t⟩, hx0, ht, rfl⟩ := mem_punctureStrands_iff.1 hq
        have hx1 : 1 ≤ x := not_lt.1 fun h => hk d hd (x, t) ⟨⟨hx0, h⟩, abs_le.1 ht⟩ rfl
        refine Or.inr ⟨_, ⟨mem_punctureResolution_iff.2 ?_, hqb⟩, rfl⟩
        rcases hd with rfl | rfl
        · exact ⟨(-x, t), ht, by rw [resolutionPoint_of_le e (by linarith), neg_neg]⟩
        · exact ⟨(x, t), ht, resolutionPoint_of_ge e hx1 t⟩
      · exact Or.inl ⟨hy, hball⟩
    · have hxle : |p.1| ≤ 3 := (abs_lt.2 hx).le.trans (by norm_num)
      exact Or.inr ⟨_, ⟨mem_punctureResolution_iff.2 ⟨p, abs_le.2 ht, rfl⟩,
        resolutionPoint_mem_standardBall he hxle (abs_le.2 ht)⟩, rfl⟩

omit [T2Space Sbar] in
/-- Beyond the time `2 / 5 * lam` on the first side the new arc is the first band. -/
theorem resolutionArc_left {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hx : 2 * p.1 - 1 ≤ -(lam * (2 / 5))) :
    resolutionArc φ lam e (a j₁ ∘ endFlip η₁) (a j₂ ∘ endFlip η₂) p =
      a j₁ (endFlip η₁ (1 - 2 * p.1, p.2)) :=
  hS.upper.resolutionArc_left hS.lam_mem hp hx

omit [T2Space Sbar] in
/-- Beyond the time `2 / 5 * lam` on the second side the new arc is the second band. -/
theorem resolutionArc_right {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hx : lam * (2 / 5) ≤ 2 * p.1 - 1) :
    resolutionArc φ lam e (a j₁ ∘ endFlip η₁) (a j₂ ∘ endFlip η₂) p =
      a j₂ (endFlip η₂ (2 * p.1 - 1, p.2)) :=
  hS.lower.resolutionArc_right hS.lam_mem hp hx

end IsPunctureSetting

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A map that agrees near a point of a set with an immersed map read in immersed parameters is
smooth and immersed there. -/
theorem contMDiffWithinAt_and_injective_of_eqOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {B : ℝ × ℝ → Sbar × ℝ} {A : G → Sbar × ℝ} {D : Set (ℝ × ℝ)} {D' : Set G}
    (hA : ContMDiffOn 𝓘(ℝ, G) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A D')
    (hD : UniqueDiffOn ℝ D) {g : ℝ × ℝ → G} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ} (hp : p ∈ D)
    (hgi : Injective (fderiv ℝ g p))
    (hAi : Injective (mfderivWithin 𝓘(ℝ, G) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A D' (g p)))
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 p) (hmaps : MapsTo g (D ∩ U) D')
    (he : EqOn B (A ∘ g) (D ∩ U)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B D p ∧
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) B D p) := by
  have hpU : p ∈ D ∩ U := ⟨hp, mem_of_mem_nhds hU⟩
  refine ⟨((hA _ (hmaps hpU)).comp p (hg.contMDiff p).contMDiffWithinAt hmaps).congr he (he hpU)
    |>.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin D hU), ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (D ∩ U) p := (hD p hp).uniqueMDiffWithinAt.inter hU
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, G) g p :=
    hg.contMDiff.mdifferentiableAt (by simp)
  rw [← mfderivWithin_inter (s := D) hU, mfderivWithin_congr_of_mem he hpU,
    mfderivWithin_comp p ((hA _ (hmaps hpU)).mdifferentiableWithinAt (by simp))
      hgd.mdifferentiableWithinAt hmaps hu, mfderivWithin_eq_mfderiv hu hgd, mfderiv_eq_fderiv]
  exact hAi.comp hgi

/-- An affine change of the lengthwise variable is immersed. -/
theorem injective_fderiv_affine {u w : ℝ} (hw : w ≠ 0) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => (u + w * q.1, q.2)) p) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => (u + w * q.1, q.2))
      ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul w).const_add u).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  rw [h.fderiv]
  intro x y hxy
  simpa [Prod.ext_iff, hw] using hxy

/-- The turning ribbon read at a constant speed is immersed. -/
theorem injective_fderiv_resolutionPoint_affine (e : ℝ) {u w : ℝ} (hw : w ≠ 0) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => resolutionPoint e (u + w * q.1, q.2)) p) := by
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => (u + w * q.1, q.2) := by fun_prop
  rw [show (fun q : ℝ × ℝ => resolutionPoint e (u + w * q.1, q.2)) =
      resolutionPoint e ∘ fun q : ℝ × ℝ => (u + w * q.1, q.2) from rfl,
    fderiv_comp p ((contDiff_resolutionPoint e).differentiable (by simp) _)
      (ha.differentiable (by simp) p)]
  exact (injective_fderiv_resolutionPoint e _).comp (injective_fderiv_affine hw p)

/-- The strip `ℝ × [-1, 1]` has unique derivatives. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))

namespace IsPunctureSetting

variable (hS : IsPunctureSetting o V v φ c a j₁ j₂ η₁ η₂ lam)
include hS

omit [T2Space Sbar] in
/-- **The new arc is an arc.** -/
theorem isArcParam_resolutionArc (hj : j₁ ≠ j₂) (he : |e| = 1) :
    IsArcParam V (resolutionArc φ lam e (a j₁ ∘ endFlip η₁) (a j₂ ∘ endFlip η₂)) := by
  have hlam := hS.lam_mem
  set B := resolutionArc φ lam e (a j₁ ∘ endFlip η₁) (a j₂ ∘ endFlip η₂)
  have hA₁ := (hS.param.isArcParam j₁).comp_endFlip η₁
  have hA₂ := (hS.param.isArcParam j₂).comp_endFlip η₂
  have hh : 0 < lam * (2 / 5) := by linarith [hlam.1]
  have hhl : lam * (2 / 5) < lam := by linarith [hlam.1]
  -- smooth and immersed
  have hloc : ∀ p ∈ bandRect,
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ B bandRect p ∧
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) B bandRect p) := by
    intro p hp
    have hud : UniqueDiffOn ℝ bandRect :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
    rcases lt_or_ge |2 * p.1 - 1| lam with hmid | hside
    · refine contMDiffWithinAt_and_injective_of_eqOn (G := EuclideanSpace ℝ (Fin 3)) (D' := univ)
        (g := fun q => resolutionPoint e (-(5 / 2 / lam) + 2 * (5 / 2 / lam) * q.1, q.2))
        hS.ball.1.1.contMDiffOn hud
        ((contDiff_resolutionPoint e).comp (by fun_prop)) hp
        (injective_fderiv_resolutionPoint_affine e
          (mul_ne_zero two_ne_zero (div_ne_zero (by norm_num) hlam.1.ne')) p)
        (by rw [mfderivWithin_univ]; exact (hS.ball.1.bijective_mfderiv _).1)
        (U := {q | |2 * q.1 - 1| < lam}) ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hmid)
        (mapsTo_univ _ _) fun q hq => ?_
      refine (resolutionArc_middle hq.2.le).trans ?_
      simp only [comp_apply]
      congr 3
      ring
    · rcases le_abs.1 hside with h | h
      · refine contMDiffWithinAt_and_injective_of_eqOn (g := fun q => (-1 + 2 * q.1, q.2))
          hA₂.contMDiffOn hud (by fun_prop) hp (injective_fderiv_affine two_ne_zero p)
          (hA₂.injective_mfderivWithin _ ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩)
          (U := {q | lam * (2 / 5) < 2 * q.1 - 1})
          ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (by
            show lam * (2 / 5) < 2 * p.1 - 1
            linarith))
          (fun q hq => ⟨⟨by linarith [hq.2.out], by linarith [hq.1.1.2]⟩, hq.1.2⟩) fun q hq => ?_
        refine (hS.resolutionArc_right hq.1 hq.2.out.le).trans ?_
        simp only [comp_apply]
        congr 3
        ring
      · refine contMDiffWithinAt_and_injective_of_eqOn (g := fun q => (1 + -2 * q.1, q.2))
          hA₁.contMDiffOn hud (by fun_prop) hp (injective_fderiv_affine (by norm_num) p)
          (hA₁.injective_mfderivWithin _ ⟨⟨by linarith, by linarith [hp.1.1]⟩, hp.2⟩)
          (U := {q | 2 * q.1 - 1 < -(lam * (2 / 5))})
          ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
            show 2 * p.1 - 1 < -(lam * (2 / 5))
            linarith))
          (fun q hq => ⟨⟨by linarith [hq.2.out], by linarith [hq.1.1.1]⟩, hq.1.2⟩) fun q hq => ?_
        refine (hS.resolutionArc_left hq.1 hq.2.out.le).trans ?_
        simp only [comp_apply]
        congr 3
        ring
  -- the three parts
  have hcases : ∀ p ∈ bandRect,
      (|5 / 2 / lam * (2 * p.1 - 1)| < 1 ∧ |2 * p.1 - 1| ≤ lam) ∨
        2 * p.1 - 1 ≤ -(lam * (2 / 5)) ∨ lam * (2 / 5) ≤ 2 * p.1 - 1 := by
    intro p _
    rcases lt_or_ge |2 * p.1 - 1| (lam * (2 / 5)) with h | h
    · refine Or.inl ⟨?_, (h.trans hhl).le⟩
      rw [abs_mul, abs_of_pos (div_pos (by norm_num) hlam.1)]
      calc 5 / 2 / lam * |2 * p.1 - 1| < 5 / 2 / lam * (lam * (2 / 5)) :=
            mul_lt_mul_of_pos_left h (div_pos (by norm_num) hlam.1)
        _ = 1 := by field_simp [hlam.1.ne']
    · rcases le_abs.1 h with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (by linarith))
  have hmemL : ∀ k q, q ∈ bandRect → a k q ∈ bandSystemSet c a := fun k q hq =>
    Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ hq⟩)
  have hleft : ∀ p ∈ bandRect, 2 * p.1 - 1 ≤ -(lam * (2 / 5)) →
      ((1 - 2 * p.1, p.2) : ℝ × ℝ) ∈ bandRect := fun p hp h =>
    ⟨⟨by linarith, by linarith [hp.1.1]⟩, hp.2⟩
  have hright : ∀ p ∈ bandRect, lam * (2 / 5) ≤ 2 * p.1 - 1 →
      ((2 * p.1 - 1, p.2) : ℝ × ℝ) ∈ bandRect := fun p hp h =>
    ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩
  refine ⟨fun p hp => (hloc p hp).1, fun p hp => (hloc p hp).2, fun p hp q hq heq => ?_,
    fun p hp => ?_, fun t ht s hs => ?_, fun t ht => ?_⟩
  · have hmid : ∀ p ∈ bandRect, ∀ q ∈ bandRect, |5 / 2 / lam * (2 * p.1 - 1)| < 1 →
        |2 * p.1 - 1| ≤ lam → B p = B q → p = q := by
      intro p hp q hq hp1 hp2 heq
      have hnot := hS.resolution_notMem he (p := (5 / 2 / lam * (2 * p.1 - 1), p.2)) hp1
        (abs_le.2 hp.2)
      rw [show B p = _ from resolutionArc_middle hp2] at heq
      rcases hcases q hq with ⟨hq1, hq2⟩ | hq1 | hq1
      · rw [show B q = _ from resolutionArc_middle hq2] at heq
        have h := injective_resolutionPoint e (hS.injOn
          (resolutionPoint_mem_standardBall he (p := (5 / 2 / lam * (2 * p.1 - 1), p.2))
            (le_trans hp1.le (by norm_num)) (abs_le.2 hp.2))
          (resolutionPoint_mem_standardBall he (p := (5 / 2 / lam * (2 * q.1 - 1), q.2))
            (le_trans hq1.le (by norm_num)) (abs_le.2 hq.2))
          heq)
        simp only [Prod.mk.injEq, mul_eq_mul_left_iff, div_eq_zero_iff, hlam.1.ne'] at h
        exact Prod.ext (by linarith [h.1.resolve_right (by norm_num)]) h.2
      · rw [show B q = _ from hS.resolutionArc_left hq hq1] at heq
        exact absurd (heq.symm ▸ hmemL _ _ (mapsTo_endFlip η₁ (hleft q hq hq1))) hnot
      · rw [show B q = _ from hS.resolutionArc_right hq hq1] at heq
        exact absurd (heq.symm ▸ hmemL _ _ (mapsTo_endFlip η₂ (hright q hq hq1))) hnot
    rcases hcases p hp with ⟨hp1, hp2⟩ | hp1 | hp1
    · exact hmid p hp q hq hp1 hp2 heq
    all_goals rcases hcases q hq with ⟨hq1, hq2⟩ | hq1 | hq1
    · exact (hmid q hq p hp hq1 hq2 heq.symm).symm
    · rw [show B p = _ from hS.resolutionArc_left hp hp1,
        show B q = _ from hS.resolutionArc_left hq hq1] at heq
      have h := hA₁.injOn (hleft p hp hp1) (hleft q hq hq1) heq
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by linarith [h.1]) h.2
    · rw [show B p = _ from hS.resolutionArc_left hp hp1,
        show B q = _ from hS.resolutionArc_right hq hq1] at heq
      exact absurd (hS.param.2.2.2.2.1 _ _ _ (mapsTo_endFlip η₁ (hleft p hp hp1)) _
        (mapsTo_endFlip η₂ (hright q hq hq1)) heq).1 hj
    · exact (hmid q hq p hp hq1 hq2 heq.symm).symm
    · rw [show B p = _ from hS.resolutionArc_right hp hp1,
        show B q = _ from hS.resolutionArc_left hq hq1] at heq
      exact absurd (hS.param.2.2.2.2.1 _ _ _ (mapsTo_endFlip η₂ (hright p hp hp1)) _
        (mapsTo_endFlip η₁ (hleft q hq hq1)) heq).1 hj.symm
    · rw [show B p = _ from hS.resolutionArc_right hp hp1,
        show B q = _ from hS.resolutionArc_right hq hq1] at heq
      have h := hA₂.injOn (hright p hp hp1) (hright q hq hq1) heq
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by linarith [h.1]) h.2
  · rcases hcases p hp with ⟨hp1, hp2⟩ | hp1 | hp1
    · rw [show B p = _ from resolutionArc_middle hp2]
      refine iff_of_false (hS.resolution_fst_notMem he (le_trans hp1.le (by norm_num))
        (abs_le.2 hp.2)) ?_
      rintro (h | h) <;> rw [h] at hp2 <;> norm_num at hp2 <;> linarith [hlam.2]
    · rw [show B p = _ from hS.resolutionArc_left hp hp1]
      refine (hA₁.mem_iff _ (hleft p hp hp1)).trans ⟨?_, ?_⟩
      · rintro (h | h) <;> simp only at h
        · linarith
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by simp [h])
        · linarith
    · rw [show B p = _ from hS.resolutionArc_right hp hp1]
      refine (hA₂.mem_iff _ (hright p hp hp1)).trans ⟨?_, ?_⟩
      · rintro (h | h) <;> simp only at h
        · linarith
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · linarith
        · refine Or.inr ?_
          simp only [h]
          norm_num
  all_goals rcases ht with rfl | rfl
  · rw [show B (0, s) = _ from hS.resolutionArc_left ⟨left_mem_Icc.2 zero_le_one, hs⟩
      (by simp only; linarith [hlam.2]),
      show B (0, 0) = _ from hS.resolutionArc_left
        ⟨left_mem_Icc.2 zero_le_one, by norm_num, zero_le_one⟩ (by simp only; linarith [hlam.2])]
    simpa using hA₁.vertical 1 (Or.inr rfl) s hs
  · rw [show B (1, s) = _ from hS.resolutionArc_right ⟨right_mem_Icc.2 zero_le_one, hs⟩
      (by simp only; linarith [hlam.2]),
      show B (1, 0) = _ from hS.resolutionArc_right
        ⟨right_mem_Icc.2 zero_le_one, by norm_num, zero_le_one⟩ (by simp only; linarith [hlam.2])]
    norm_num
    exact hA₂.vertical 1 (Or.inr rfl) s hs
  · refine (hA₁.strictMonoOn 1 (Or.inr rfl)).congr fun s hs => ?_
    rw [show B (0, s) = _ from hS.resolutionArc_left ⟨left_mem_Icc.2 zero_le_one, hs⟩
      (by simp only; linarith [hlam.2])]
    norm_num
  · refine (hA₂.strictMonoOn 1 (Or.inr rfl)).congr fun s hs => ?_
    rw [show B (1, s) = _ from hS.resolutionArc_right ⟨right_mem_Icc.2 zero_le_one, hs⟩
      (by simp only; linarith [hlam.2])]
    norm_num

omit [T2Space Sbar] in
/-- The new arc sweeps out the kept parts of the two arcs and the near part of the turning
ribbon. -/
theorem image_resolutionArc :
    resolutionArc φ lam e (a j₁ ∘ endFlip η₁) (a j₂ ∘ endFlip η₂) '' bandRect =
      a j₁ '' {q ∈ bandRect | lam * (2 / 5) ≤ (endFlip η₁ q).1} ∪
        a j₂ '' {q ∈ bandRect | lam * (2 / 5) ≤ (endFlip η₂ q).1} ∪
        (fun p => φ (resolutionPoint e p)) '' (Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hlam := hS.lam_mem
  have hc : 0 < 5 / 2 / lam := div_pos (by norm_num) hlam.1
  have hc1 : 5 / 2 / lam * (lam * (2 / 5)) = 1 := by field_simp [hlam.1.ne']
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rcases le_or_gt (2 * p.1 - 1) (-(lam * (2 / 5))) with h | h
    · rw [hS.resolutionArc_left hp h]
      have hm : ((1 - 2 * p.1, p.2) : ℝ × ℝ) ∈ bandRect :=
        ⟨⟨by linarith [hlam.1], by linarith [hp.1.1]⟩, hp.2⟩
      exact Or.inl (Or.inl (mem_image_of_mem _
        ⟨mapsTo_endFlip η₁ hm, by simp only [endFlip_endFlip]; linarith⟩))
    · rcases le_or_gt (lam * (2 / 5)) (2 * p.1 - 1) with h' | h'
      · rw [hS.resolutionArc_right hp h']
        have hm : ((2 * p.1 - 1, p.2) : ℝ × ℝ) ∈ bandRect :=
          ⟨⟨by linarith [hlam.1], by linarith [hp.1.2]⟩, hp.2⟩
        exact Or.inl (Or.inr (mem_image_of_mem _
          ⟨mapsTo_endFlip η₂ hm, by simp only [endFlip_endFlip]; exact h'⟩))
      · rw [resolutionArc_middle (abs_le.2 ⟨by linarith [hlam.1], by linarith [hlam.1]⟩)]
        refine Or.inr ⟨(5 / 2 / lam * (2 * p.1 - 1), p.2), ⟨⟨?_, ?_⟩, hp.2⟩, rfl⟩
        · show -1 < 5 / 2 / lam * (2 * p.1 - 1)
          calc (-1 : ℝ) = 5 / 2 / lam * -(lam * (2 / 5)) := by rw [mul_neg, hc1]
            _ < _ := mul_lt_mul_of_pos_left h hc
        · show 5 / 2 / lam * (2 * p.1 - 1) < 1
          calc 5 / 2 / lam * (2 * p.1 - 1) < 5 / 2 / lam * (lam * (2 / 5)) :=
                mul_lt_mul_of_pos_left h' hc
            _ = 1 := hc1
  · rintro y ((⟨q, ⟨hq, hle⟩, rfl⟩ | ⟨q, ⟨hq, hle⟩, rfl⟩) | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩)
    · have hm := mapsTo_endFlip η₁ hq
      refine ⟨((1 - (endFlip η₁ q).1) / 2, (endFlip η₁ q).2),
        ⟨⟨by linarith [hm.1.2], by linarith [hm.1.1]⟩, hm.2⟩, ?_⟩
      rw [hS.resolutionArc_left (p := ((1 - (endFlip η₁ q).1) / 2, (endFlip η₁ q).2))
        ⟨⟨by linarith [hm.1.2], by linarith [hm.1.1]⟩, hm.2⟩ (by simp only; linarith)]
      rw [show (1 - 2 * ((1 - (endFlip η₁ q).1) / 2), (endFlip η₁ q).2) = endFlip η₁ q from
        Prod.ext (by ring) rfl, endFlip_endFlip]
    · have hm := mapsTo_endFlip η₂ hq
      refine ⟨(((endFlip η₂ q).1 + 1) / 2, (endFlip η₂ q).2),
        ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩, hm.2⟩, ?_⟩
      rw [hS.resolutionArc_right (p := (((endFlip η₂ q).1 + 1) / 2, (endFlip η₂ q).2))
        ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩, hm.2⟩ (by simp only; linarith)]
      rw [show (2 * (((endFlip η₂ q).1 + 1) / 2) - 1, (endFlip η₂ q).2) = endFlip η₂ q from
        Prod.ext (by ring) rfl, endFlip_endFlip]
    · have hb : |x * (lam * (2 / 5))| ≤ lam := by
        rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, hlam.1]
      have e' : (2 * ((x * (lam * (2 / 5)) + 1) / 2) - 1) = x * (lam * (2 / 5)) := by ring
      refine ⟨((x * (lam * (2 / 5)) + 1) / 2, t),
        ⟨⟨by linarith [(abs_le.1 hb).1, hlam.2], by linarith [(abs_le.1 hb).2, hlam.2]⟩, ht⟩, ?_⟩
      rw [resolutionArc_middle (by simp only [e']; exact hb)]
      congr 2
      refine Prod.ext ?_ rfl
      simp only [e']
      field_simp [hlam.1.ne']

/-- **Surgery on two arcs.**  A product of band values takes, up to one common factor, the
product of the values of the two arcs on the link and the value of the new arc on each
resolution. -/
theorem exists_arc {F : Type*} [CommMonoid F] {kv av : (ℝ × ℝ → Sbar × ℝ) → F} {W : Link V → F}
    (hW : ∀ (L : Link V) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam V c a → L.1 = bandSystemSet c a →
        W L = (∏ i, kv (c i)) * ∏ j, av (a j))
    (hj : j₁ ≠ j₂) {L : Link V} (hL : L.1 = bandSystemSet c a) :
    ∃ K : F, W L = K * (av (a j₁) * av (a j₂)) ∧ ∀ e : ℝ, |e| = 1 →
      IsLinkParam V (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ)
        (fun _ : Fin 1 => resolutionArc φ lam e (a j₁ ∘ endFlip η₁) (a j₂ ∘ endFlip η₂)) ∧
      ∀ L' : Link V, L'.1 = L.1 \ φ '' standardBall ∪
          φ '' (punctureResolution e ∩ standardBall) →
        W L' = K * av (resolutionArc φ lam e (a j₁ ∘ endFlip η₁) (a j₂ ∘ endFlip η₂)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := j₂.isLt; omega⟩
  obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hj
  have hsub : IsLinkParam V c (fun i => a (j₂.succAbove i)) :=
    hS.param.comp_injective Fin.succAbove_right_injective
  refine ⟨(∏ i, kv (c i)) * ∏ i ∈ Finset.univ.erase i₁, av (a (j₂.succAbove i)), ?_,
    fun e he => ?_⟩
  · rw [hW L n _ c a hS.param hL, Fin.prod_univ_succAbove _ j₂,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁), hi₁, mul_assoc]
    congr 1
    rw [← mul_assoc, mul_comm (av (a j₂)), mul_comm]
  set B := resolutionArc φ lam e (a j₁ ∘ endFlip η₁) (a j₂ ∘ endFlip η₂)
  have hB := hS.isArcParam_resolutionArc hj he
  refine ⟨?_, fun L' hL' => ?_⟩
  · have h1 := (hS.param.single_rect j₁).update_arc (0 : Fin 1) hB (disjoint_left.2 fun y _ hy => by
      rcases hy with ⟨i, -⟩ | hy
      · exact i.elim0
      · simp only [mem_iUnion] at hy
        obtain ⟨i, hi, -⟩ := hy
        exact hi (Subsingleton.elim _ _))
    rwa [show Function.update (fun _ : Fin 1 => a j₁) 0 B = fun _ : Fin 1 => B from
      funext fun i => by rw [Subsingleton.elim i 0, update_self]] at h1
  have hK := hS.union_resolution_eq he
  rw [← hL] at hK
  have himg := hS.image_resolutionArc (e := e)
  have hdis : Disjoint (B '' bandRect) (restSet c (fun i => a (j₂.succAbove i)) i₁) := by
    rw [himg, disjoint_left]
    have hother : ∀ y ∈ restSet c (fun i => a (j₂.succAbove i)) i₁,
        y ∈ restSet c a j₁ ∧ y ∈ restSet c a j₂ ∧ y ∈ bandSystemSet c a := by
      rintro y (hy | hy)
      · exact ⟨Or.inl hy, Or.inl hy, Or.inl hy⟩
      · simp only [mem_iUnion] at hy
        obtain ⟨i, hi, q, hq, rfl⟩ := hy
        refine ⟨Or.inr (mem_iUnion₂.2 ⟨_, ?_, mem_image_of_mem _ hq⟩),
          Or.inr (mem_iUnion₂.2 ⟨_, Fin.succAbove_ne j₂ i, mem_image_of_mem _ hq⟩),
          Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ hq⟩)⟩
        exact fun h => hi (Fin.succAbove_right_injective (h.trans hi₁.symm))
    rintro y ((⟨q, ⟨hq, -⟩, rfl⟩ | ⟨q, ⟨hq, -⟩, rfl⟩) | ⟨p, ⟨hx, ht⟩, rfl⟩) hy
    · exact disjoint_left.1 (hS.param.disjoint_image_restSet j₁) (mem_image_of_mem _ hq)
        (hother _ hy).1
    · exact disjoint_left.1 (hS.param.disjoint_image_restSet j₂) (mem_image_of_mem _ hq)
        (hother _ hy).2.1
    · exact hS.resolution_notMem he (abs_lt.2 hx) (abs_le.2 ht) (hother _ hy).2.2
  have hnew := hsub.update_arc i₁ hB hdis
  have hset : L'.1 = bandSystemSet c (update (fun i => a (j₂.succAbove i)) i₁ B) := by
    rw [hL', hK, hL]
    refine Subset.antisymm ?_ ?_
    · rintro y (⟨hy, hk⟩ | hy)
      · rcases hy with hy | hy
        · exact Or.inl hy
        · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
          obtain ⟨h1, h2⟩ := hS.le_of_arc_mem_keptSet hq ⟨Or.inr hy, hk⟩
          refine Or.inr (mem_iUnion.2 ?_)
          by_cases hj1 : j = j₁
          · exact ⟨i₁, by rw [update_self, himg]; exact Or.inl (Or.inl
            ⟨q, ⟨hq, h1 hj1⟩, by rw [hj1]⟩)⟩
          by_cases hj2 : j = j₂
          · exact ⟨i₁, by rw [update_self, himg]; exact Or.inl (Or.inr
            ⟨q, ⟨hq, h2 hj2⟩, by rw [hj2]⟩)⟩
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj2
          exact ⟨i, by rw [update_of_ne fun h => hj1 (by rw [h, hi₁])]; exact mem_image_of_mem _ hq⟩
      · exact Or.inr (mem_iUnion.2 ⟨i₁, by rw [update_self, himg]; exact Or.inr hy⟩)
    · rintro y (hy | hy)
      · exact Or.inl (hS.bandSet_subset_keptSet hy)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        rcases eq_or_ne i i₁ with rfl | hne
        · rw [update_self, himg] at hi
          rcases hi with (⟨q, ⟨hq, hle⟩, rfl⟩ | ⟨q, ⟨hq, hle⟩, rfl⟩) | hi
          · exact Or.inl (hS.arc_mem_keptSet hq (fun _ => hle) fun h => absurd h hj)
          · exact Or.inl (hS.arc_mem_keptSet hq (fun h => absurd h hj.symm) fun _ => hle)
          · exact Or.inr hi
        · rw [update_of_ne hne] at hi
          obtain ⟨q, hq, rfl⟩ := hi
          exact Or.inl (hS.arc_mem_keptSet hq
            (fun h => absurd (Fin.succAbove_right_injective (h.trans hi₁.symm)) hne)
            fun h => absurd h (Fin.succAbove_ne j₂ i))
  rw [hW L' n _ c _ hnew hset, mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁), update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]

end IsPunctureSetting

end Skein.RogerYang

end
