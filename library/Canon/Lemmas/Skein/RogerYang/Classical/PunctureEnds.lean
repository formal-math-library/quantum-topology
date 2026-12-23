/-
The two ends of a link at a puncture, in standard parameters.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.RibbonSurgery.RectEndGerm
import Canon.Lemmas.Skein.RogerYang.Classical.Reparam
import Canon.Lemmas.Skein.RogerYang.Span.Straighten
import Canon.Lemmas.Skein.Wall.RectTransition

/-!
# The ends of a link in a standard ball around a puncture

When a generalized framed link is two standard strands in a standard ball around a puncture, the
two strands are the beginnings of two ends of its arcs, and the arcs can be read in parameters
which run along the strands at a constant speed with the standard transversals.

## Main definitions

* `Skein.RogerYang.strandPoint e`: the standard strand at the height `e = 1` or `e = -1`, run
  through away from the puncture.
* `Skein.RogerYang.strandBox e`: the part of the standard ball near the height `e`.
* `Skein.RogerYang.IsStrandEnd φ e lam A`: up to the time `lam` the band `A` runs along the
  strand to the distance `5 / 2`.

## Main statements

* `Skein.RogerYang.IsLinkParam.exists_arc_of_isPreconnected`: a connected part of a link with a
  point over a puncture lies in one arc.
* `Skein.RogerYang.exists_isStrandEnd`: the standard parameters.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Skein.RibbonSurgery Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang

/-- The standard strand at the height `e = 1` or `e = -1`, run through away from the puncture:
the point at the distance `p.1` from the axis and the height `e + p.2 / 4`. -/
def strandPoint (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(e * p.1), 0, e + p.2 / 4]

/-- The band `A` runs at constant speed along the strand of height `e` of the ball `φ`, up to the
distance `5 / 2` at the time `lam`, with the standard transversals. -/
def IsStrandEnd {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) (e lam : ℝ)
    (A : ℝ × ℝ → M) : Prop :=
  ∀ p ∈ bandRect, p.1 ≤ lam → A p = φ (strandPoint e (5 / 2 / lam * p.1, p.2))

@[simp]
theorem strandPoint_zero (e : ℝ) (p : ℝ × ℝ) : strandPoint e p 0 = -(e * p.1) := rfl

@[simp]
theorem strandPoint_one (e : ℝ) (p : ℝ × ℝ) : strandPoint e p 1 = 0 := rfl

@[simp]
theorem strandPoint_two (e : ℝ) (p : ℝ × ℝ) : strandPoint e p 2 = e + p.2 / 4 := rfl

theorem contDiff_strandPoint (e : ℝ) : ContDiff ℝ ∞ (strandPoint e) :=
  (contDiff_piLp (p := 2)).2 fun k => by
    fin_cases k <;> simp [strandPoint] <;> fun_prop

/-- The linear part of a strand. -/
theorem hasFDerivAt_strandPoint (e : ℝ) (p : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivAt (strandPoint e) L p ∧
      ∀ w, (L w).ofLp 0 = -(e * w.1) ∧ (L w).ofLp 2 = w.2 / 4 := by
  refine ⟨_, ((contDiff_strandPoint e).differentiable (by simp) p).hasFDerivAt, fun w => ?_⟩
  have h := ((contDiff_strandPoint e).differentiable (by simp) p).hasFDerivAt
  have h0 := ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt.comp
    p h
  have h2 := ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt.comp
    p h
  have e0 := h0.unique (show HasFDerivAt (fun q : ℝ × ℝ => -(e * q.1))
    (-(e • ContinuousLinearMap.fst ℝ ℝ ℝ)) p from
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).const_mul e).neg)
  have e2 := h2.unique (show HasFDerivAt (fun q : ℝ × ℝ => e + q.2 / 4)
    ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p from
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).mul_const (4 : ℝ)⁻¹).const_add e)
  refine ⟨(DFunLike.congr_fun e0 w).trans (by simp), (DFunLike.congr_fun e2 w).trans ?_⟩
  simp [div_eq_inv_mul]

/-- A strand is in the standard ball up to the distance `3`. -/
theorem strandPoint_mem_standardBall {e : ℝ} (he : |e| = 1) {p : ℝ × ℝ} (hx : |p.1| ≤ 3)
    (ht : |p.2| ≤ 1) : strandPoint e p ∈ standardBall := by
  intro k
  fin_cases k
  · simpa [abs_mul, he] using hx
  · simp
  · simp only [Fin.reduceFinMk, strandPoint_two]
    refine (abs_add_le _ _).trans ?_
    rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

/-- The two standard strands are the two images of the half strip. -/
theorem mem_punctureStrands_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ punctureStrands ↔ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ |p.2| ≤ 1 ∧ strandPoint e p = q := by
  constructor
  · rintro (⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩)
    · refine ⟨1, Or.inl rfl, (-q 0, 4 * (q 2 - 1)), by simpa using h0, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · ext k
        fin_cases k <;> simp [h1]
    · refine ⟨-1, Or.inr rfl, (q 0, 4 * (q 2 + 1)), h0, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · ext k
        fin_cases k <;> simp [h1]
  · rintro ⟨e, he, p, h0, h2, rfl⟩
    rcases he with rfl | rfl
    · refine Or.inl ⟨rfl, by simpa using h0, ?_⟩
      rw [strandPoint_two, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · refine Or.inr ⟨rfl, by simpa using h0, ?_⟩
      rw [strandPoint_two, neg_add_cancel_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A connected part of a link with a point over a puncture lies in one arc. -/
theorem IsLinkParam.exists_arc_of_isPreconnected (h : IsLinkParam V c a) {C : Set (Sbar × ℝ)}
    (hC : IsPreconnected C) (hsub : C ⊆ bandSystemSet c a) {x : Sbar × ℝ} (hx : x ∈ C)
    (hV : x.1 ∈ V) : ∃ j, C ⊆ a j '' bandRect := by
  obtain ⟨j, hj⟩ : ∃ j, x ∈ a j '' bandRect := by
    rcases hsub hx with hxc | hxa
    · exact absurd hV (h.2.1 x hxc)
    · exact mem_iUnion.1 hxa
  set w := ⋃ (k : Fin n ⊕ Fin m) (_ : k ≠ Sum.inr j), tangleBand c a k
  have hw : IsClosed w := isClosed_iUnion_of_finite fun k =>
    isClosed_iUnion_of_finite fun _ => h.isClosed_tangleBand k
  have hd : Disjoint (a j '' bandRect) w := by
    refine disjoint_iUnion_right.2 fun k => disjoint_iUnion_right.2 fun hk => ?_
    exact h.pairwise_disjoint_tangleBand hk.symm
  have hcov : C ⊆ a j '' bandRect ∪ w := fun y hy => by
    have hy' := hsub hy
    rw [bandSystemSet_eq_iUnion_tangleBand, mem_iUnion] at hy'
    obtain ⟨k, hk⟩ := hy'
    rcases eq_or_ne k (Sum.inr j) with rfl | hne
    · exact Or.inl hk
    · exact Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩)
  refine ⟨j, ?_⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC _ _
      (h.isClosed_tangleBand (Sum.inr j)) hw hcov
      (by
        show C ∩ (a j '' bandRect ∩ w) = ∅
        rw [disjoint_iff_inter_eq_empty.1 hd, inter_empty]) with h1 | h1
  · exact h1
  · exact absurd (h1 hx) (disjoint_left.1 hd hj)

omit [T2Space Sbar] in
/-- The points of a standard ball over a puncture are the points of the axis. -/
theorem IsPunctureBall.fst_mem_iff (hB : IsPunctureBall o V v φ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ standardBall) : (φ q).1 ∈ V ↔ q 0 = 0 ∧ q 1 = 0 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := hB
  exact h q hq

omit [T2Space Sbar] in
/-- A strand of the ball is injective up to the distance `3`. -/
theorem injOn_strand (hφ : IsOrientedBall (thickenedOrientation o) φ) {e : ℝ} (he : |e| = 1) :
    InjOn (fun p => φ (strandPoint e p)) (Icc 0 3 ×ˢ Icc (-1) 1) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ h
  have h0 : e ≠ 0 := fun h0 => by simp [h0] at he
  have hb : ∀ {x t : ℝ}, x ∈ Icc (0 : ℝ) 3 → t ∈ Icc (-1 : ℝ) 1 →
      strandPoint e (x, t) ∈ standardBall := fun {x t} hx ht =>
    strandPoint_mem_standardBall he (abs_le.2 ⟨by linarith [hx.1], hx.2⟩) (abs_le.2 ht)
  have hp := hφ.2.2 (hb hx ht) (hb hx' ht') h
  refine Prod.ext ?_ ?_
  · simpa [h0] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hp
  · simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hp

omit [T2Space Sbar] in
/-- A strand read at a constant speed is immersed. -/
theorem injective_mfderivWithin_strand (hφ : IsOrientedBall (thickenedOrientation o) φ) {e : ℝ}
    (he : |e| = 1) {L : ℝ} (hL : L ≠ 0) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun q => φ (strandPoint e (L * q.1, q.2))) bandRect p) := by
  have h0 : e ≠ 0 := fun h0 => by simp [h0] at he
  obtain ⟨D, hD, hDval⟩ := hasFDerivAt_strandPoint e (L * p.1, p.2)
  have hg : HasFDerivAt (fun q : ℝ × ℝ => strandPoint e (L * q.1, q.2))
      (D.comp ((L • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    hD.comp (f := fun q : ℝ × ℝ => (L * q.1, q.2)) p ((L • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
  have hgm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q : ℝ × ℝ => strandPoint e (L * q.1, q.2)) p := hg.differentiableAt.mdifferentiableAt
  have hφm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) φ
      (strandPoint e (L * p.1, p.2)) := hφ.1.mdifferentiableAt (by simp)
  have hu := (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
  rw [show (fun q => φ (strandPoint e (L * q.1, q.2))) =
      φ ∘ fun q : ℝ × ℝ => strandPoint e (L * q.1, q.2) from rfl,
    mfderivWithin_eq_mfderiv hu (hφm.comp p hgm), mfderiv_comp p hφm hgm, mfderiv_eq_fderiv,
    hg.fderiv]
  refine (hφ.bijective_mfderiv _).1.comp ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
  obtain ⟨w0, w2⟩ := hDval (L * w.1, w.2)
  have hw' : D (L * w.1, w.2) = 0 := hw
  rw [hw'] at w0 w2
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at w0 w2
  exact Prod.ext (show w.1 = 0 by simpa [h0, hL] using w0.symm)
    (show w.2 = 0 by simpa using w2.symm)

/-- The part of the standard ball at heights less than `1 / 2` from `e`. -/
def strandBox (e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q ∈ standardBall ∧ |q 2 - e| < 1 / 2}

/-- **The end of an arc on a strand.**  If a link is, in the box of height `e` of an oriented
ball whose axis is the only line over a puncture and increases, one standard strand, then that
strand is, up to the distance `11 / 4`, an end of an arc. -/
theorem exists_isEndEmbedding_strand (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hax : ∀ q ∈ standardBall, (φ q).1 ∈ V ↔ q 0 = 0 ∧ q 1 = 0)
    (hmono : StrictMonoOn (fun z : ℝ => (φ !₂[0, 0, z]).2) (Icc (-3) 3))
    (h : IsLinkParam V c a) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hset : bandSystemSet c a ∩ φ '' strandBox e = φ '' ((strandPoint e ''
      (Ici 0 ×ˢ Icc (-1) 1)) ∩ strandBox e)) :
    ∃ (j : Fin m) (η : Bool) (ψ : ℝ × ℝ → ℝ × ℝ), IsEndEmbedding ψ ∧
      (∀ q ∈ bandRect, ((ψ q).1 = 0 ↔ q.1 = 0) ∧ (ψ q).1 < 1) ∧
      (∃ U, IsOpen U ∧ U ∩ bandRect = ψ '' (Ico 0 1 ×ˢ Icc (-1) 1)) ∧
      ∀ q ∈ bandRect, a j (endFlip η (ψ q)) = φ (strandPoint e (11 / 4 * q.1, q.2)) := by
  have he1 : |e| = 1 := by rcases he with rfl | rfl <;> simp
  let f : ℝ × ℝ → Sbar × ℝ := fun q => φ (strandPoint e (11 / 4 * q.1, q.2))
  have hball : ∀ q ∈ bandRect, strandPoint e (11 / 4 * q.1, q.2) ∈ standardBall := fun q hq =>
    strandPoint_mem_standardBall he1 (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
      (abs_le.2 hq.2)
  have hfL : f '' bandRect ⊆ bandSystemSet c a := by
    rintro _ ⟨q, hq, rfl⟩
    refine (hset.symm.subset ⟨strandPoint e (11 / 4 * q.1, q.2),
      ⟨mem_image_of_mem _ ⟨mul_nonneg (by norm_num) hq.1.1, hq.2⟩, hball q hq, ?_⟩, rfl⟩).1
    rw [strandPoint_two, add_sub_cancel_left, abs_lt]
    constructor <;> linarith [hq.2.1, hq.2.2]
  have hfs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f bandRect :=
    (hφ.1.comp ((contDiff_strandPoint e).comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).contMDiff).contMDiffOn
  have hfd := fun q hq =>
    injective_mfderivWithin_strand hφ he1 (L := 11 / 4) (p := q) (by norm_num) hq
  have hfV : ∀ q ∈ bandRect, (f q).1 ∈ V ↔ q.1 = 0 := fun q hq => by
    have he0 : e ≠ 0 := fun h0 => by simp [h0] at he1
    rw [hax _ (hball q hq)]
    simp [he0]
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, zero_le_one⟩
  obtain ⟨j, hj⟩ := h.exists_arc_of_isPreconnected
    ((((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected).image f
      hfs.continuousOn)
    hfL (mem_image_of_mem f h00) ((hfV _ h00).2 rfl)
  -- the end of the arc over the puncture
  set θ₀ := rectTransition (a j) f with hθ₀
  have hA := h.isArcParam j
  have hθc : ContinuousOn θ₀ bandRect :=
    continuousOn_rectTransition hfs.continuousOn hA.contMDiffOn.continuousOn hA.injOn hj
  have hθm : ∀ {q}, q ∈ bandRect → θ₀ q ∈ bandRect ∧ a j (θ₀ q) = f q := fun {q} hq =>
    ⟨rectTransition_mem hj hq, apply_rectTransition hj hq⟩
  have hval : ∀ q ∈ bandRect, ((θ₀ q).1 = 0 ∨ (θ₀ q).1 = 1) ↔ q.1 = 0 := fun q hq => by
    rw [← hA.mem_iff _ (hθm hq).1, (hθm hq).2, hfV q hq]
  obtain ⟨η, hη⟩ : ∃ η : Bool, (endFlip η (θ₀ (0, 0))).1 = 0 := by
    rcases (hval _ h00).2 rfl with h1 | h1
    · exact ⟨false, h1⟩
    · exact ⟨true, by simp [endFlip, h1]⟩
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q => endFlip η (θ₀ q)
  have hψm : MapsTo ψ bandRect bandRect := fun q hq => mapsTo_endFlip η (hθm hq).1
  have hψ : ∀ q ∈ bandRect, a j (endFlip η (ψ q)) = f q := fun q hq => by
    simp only [ψ, endFlip_endFlip, (hθm hq).2]
  have hψval : ∀ q ∈ bandRect, ((ψ q).1 = 0 ∨ (ψ q).1 = 1) ↔ q.1 = 0 := fun q hq => by
    refine Iff.trans ?_ (hval q hq)
    cases η
    · exact Iff.rfl
    · simp only [ψ, endFlip, sub_eq_zero, sub_eq_self]
      exact ⟨fun h => h.elim (fun h => Or.inr h.symm) Or.inl,
        fun h => h.elim Or.inr fun h => Or.inl h.symm⟩
  have hψc : ContinuousOn ψ bandRect := (contDiff_endFlip η).continuous.comp_continuousOn hθc
  have hψ0 : ∀ t ∈ Icc (-1 : ℝ) 1, (ψ (0, t)).1 = 0 := fun t ht => by
    have hc : ContinuousOn (fun t : ℝ => (ψ (0, t)).1) (Icc (-1) 1) :=
      continuous_fst.comp_continuousOn (hψc.comp (by fun_prop)
        fun t ht => (⟨⟨le_rfl, zero_le_one⟩, ht⟩ : ((0 : ℝ), t) ∈ bandRect))
    refine (eq_of_continuousOn_of_forall_exists_intCast isPreconnected_Icc hc (fun s hs => ?_) ht
      (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)).trans hη
    rcases (hψval ((0 : ℝ), s) ⟨⟨le_rfl, zero_le_one⟩, hs⟩).2 rfl with h1 | h1
    · exact ⟨0, by simpa using h1⟩
    · exact ⟨1, by simpa using h1⟩
  have hfst : ∀ q ∈ bandRect, ((ψ q).1 = 0 ↔ q.1 = 0) ∧ (ψ q).1 < 1 := fun q hq => by
    have e0 : q.1 = 0 → (ψ q).1 = 0 := fun hq0 => by
      have := hψ0 q.2 hq.2
      rwa [show ((0 : ℝ), q.2) = q from Prod.ext hq0.symm rfl] at this
    refine ⟨⟨fun h0 => (hψval q hq).1 (Or.inl h0), e0⟩, (hψm hq).1.2.lt_of_ne fun h1 => ?_⟩
    exact zero_ne_one ((e0 ((hψval q hq).1 (Or.inr h1))).symm.trans h1)
  -- smoothness
  have hinjf : InjOn f bandRect := fun q hq q' hq' e' => by
    have hm : ∀ q ∈ bandRect, ((11 / 4 : ℝ) * q.1, q.2) ∈ Icc (0 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 :=
      fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    have := injOn_strand hφ he1 (hm q hq) (hm q' hq') e'
    exact Prod.ext (by simpa using congrArg Prod.fst this) (congrArg Prod.snd this :)
  set g' : ℝ × ℝ → Sbar × ℝ := a j ∘ endFlip η with hg'
  have hA' := hA.comp_endFlip η
  have himg : f '' bandRect ⊆ g' '' bandRect := by
    rw [hg', image_comp, image_endFlip]
    exact hj
  have hψeq : ∀ q ∈ bandRect, rectTransition g' f q = ψ q := fun q hq =>
    rectTransition_eq hA'.injOn (hψm hq) (hψ q hq)
  have hψs : ContDiffOn ℝ ∞ ψ bandRect :=
    (contDiffOn_rectTransition hfs hA'.contMDiffOn hA'.injOn himg
      hA'.injective_mfderivWithin).congr fun q hq => (hψeq q hq).symm
  have hψinj : InjOn ψ bandRect := fun q hq q' hq' e' =>
    hinjf hq hq' (by rw [← hψ q hq, ← hψ q' hq', e'])
  have hψd : ∀ q ∈ bandRect, Injective (fderivWithin ℝ ψ bandRect q) := fun q hq => by
    rw [fderivWithin_congr (fun x hx => (hψeq x hx).symm) (hψeq q hq).symm]
    exact injective_fderivWithin_rectTransition hfs hA'.contMDiffOn hA'.injOn himg
      hA'.injective_mfderivWithin hq (hfd q hq)
  -- the image is open in the rectangle
  let U₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | (∀ k, |q k| < 3) ∧ |q 2 - e| < 1 / 2 ∧ -(e * q 0) < 11 / 4}
  have hU₀ : IsOpen U₀ := by
    simp only [U₀, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hUo : IsOpen (φ '' U₀) :=
    (isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1).isLocalHomeomorph.isOpenMap _ hU₀
  have hsmall : ∀ q : ℝ × ℝ, q ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      strandPoint e (11 / 4 * q.1, q.2) ∈ U₀ := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hx3 : |-(e * (11 / 4 * x))| < 3 := by
      rw [abs_neg, abs_mul, he1, one_mul, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    refine ⟨fun k => ?_, ?_, ?_⟩
    · fin_cases k
      · simpa using hx3
      · simp
      · simp only [Fin.reduceFinMk, strandPoint_two, abs_lt]
        rcases he with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
    · rw [strandPoint_two, add_sub_cancel_left, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · simp only [strandPoint_zero]
      rcases he with rfl | rfl <;> linarith [hx.1, hx.2]
  obtain ⟨W, hW, hWe⟩ := continuousOn_iff'.1 hA'.contMDiffOn.continuousOn _ hUo
  have hWeq : W ∩ bandRect = ψ '' (Ico 0 1 ×ˢ Icc (-1) 1) := by
    rw [← hWe]
    ext q
    constructor
    · rintro ⟨⟨u, hu, hue⟩, hq⟩
      have hub : u ∈ standardBall := fun k => (hu.1 k).le
      have hmem : φ u ∈ bandSystemSet c a :=
        hue ▸ Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (mapsTo_endFlip η hq)⟩)
      obtain ⟨u', ⟨hu', hu'b, -⟩, hue'⟩ :=
        hset.subset ⟨hmem, mem_image_of_mem φ ⟨hub, hu.2.1⟩⟩
      obtain rfl := hφ.2.2 hu'b hub hue'
      obtain ⟨p, ⟨hp0, hp2'⟩, rfl⟩ := hu'
      have hp2 : |p.2| ≤ 1 := abs_le.2 hp2'
      obtain ⟨-, h2, h0⟩ := hu
      have hpx : p.1 < 11 / 4 := by
        rw [strandPoint_zero] at h0
        rcases he with rfl | rfl <;> linarith
      have hr : (4 / 11 * p.1, p.2) ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨mul_nonneg (by norm_num) hp0, by linarith⟩, abs_le.1 hp2⟩
      have hrR : (4 / 11 * p.1, p.2) ∈ bandRect := ⟨Ico_subset_Icc_self hr.1, hr.2⟩
      refine ⟨_, hr, hA'.injOn (hψm hrR) hq ?_⟩
      show a j (endFlip η (ψ _)) = g' q
      rw [hψ _ hrR]
      refine Eq.trans ?_ hue
      exact congrArg φ (congrArg (strandPoint e) (Prod.ext (by ring) rfl))
    · rintro ⟨r, hr, rfl⟩
      have hrR : r ∈ bandRect := ⟨Ico_subset_Icc_self hr.1, hr.2⟩
      exact ⟨⟨_, hsmall r hr, (hψ r hrR).symm⟩, hψm hrR⟩
  -- the long sides
  have hopen : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ s : ℝ, |s| = 1 → |(ψ (x, s)).2| = 1 := by
    intro x hx s hs
    have hxI : (x, s) ∈ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨Ioo_subset_Ico_self hx, abs_le.1 hs.le⟩
    have hxR : (x, s) ∈ bandRect := ⟨Ioo_subset_Icc_self hx, hxI.2⟩
    by_contra hne
    have hlt : |(ψ (x, s)).2| < 1 := lt_of_le_of_ne (abs_le.2 (hψm hxR).2) hne
    obtain ⟨hq1, hq1'⟩ := hfst _ hxR
    have hqint : ψ (x, s) ∈ interior bandRect := by
      rw [interior_bandRect]
      exact ⟨⟨(hψm hxR).1.1.lt_of_ne fun h0 => hx.1.ne' (hq1.1 h0.symm), hq1'⟩, abs_lt.1 hlt⟩
    have hnb : W ∩ bandRect ∈ 𝓝 (ψ (x, s)) :=
      Filter.inter_mem (hW.mem_nhds (hWeq.symm.subset (mem_image_of_mem ψ hxI)).1)
        (mem_interior_iff_mem_nhds.1 hqint)
    obtain ⟨r, hr, hball'⟩ := Metric.mem_nhds_iff.1 hnb
    -- a small rectangle around the point
    let A : ℝ × ℝ → ℝ × ℝ := fun q => ψ (x, s) + (r / 2) • (q - ((1 / 2 : ℝ), (0 : ℝ)))
    have hAm : A '' bandRect ⊆ ψ '' bandRect := by
      rintro _ ⟨q, hq, rfl⟩
      refine image_mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl) (hWeq.subset (hball' ?_))
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < r / 2), Prod.norm_def]
      have h1 : ‖(q - ((1 / 2 : ℝ), (0 : ℝ))).1‖ ≤ 1 := by
        simp only [Prod.fst_sub, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hq.1.1, hq.1.2]
      have h2 : ‖(q - ((1 / 2 : ℝ), (0 : ℝ))).2‖ ≤ 1 := by
        simpa [abs_le] using hq.2
      calc _ ≤ r / 2 * 1 := by gcongr; exact max_le h1 h2
        _ < r := by linarith
    have hAd : ∀ q, HasFDerivAt A ((r / 2) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := fun q =>
      (((hasFDerivAt_id q).sub_const _).const_smul (r / 2)).const_add _
    have hAs : ContDiff ℝ ∞ A :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul (r / 2))
    have hc : ((1 / 2 : ℝ), (0 : ℝ)) ∈ interior bandRect := by
      rw [interior_bandRect]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hint := rectTransition_mem_interior (I := 𝓘(ℝ, ℝ × ℝ)) hAs.contMDiff.contMDiffOn
      hψs.contMDiffOn hψinj hAm
      (fun q hq => by rw [mfderivWithin_eq_fderivWithin]; exact hψd q hq) hc (by
        rw [mfderivWithin_eq_fderivWithin, (hAd _).hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_bandRect _ (interior_subset hc))]
        exact smul_right_injective (ℝ × ℝ) (by positivity : r / 2 ≠ 0))
    rw [rectTransition_eq hψinj hxR (by simp [A]), interior_bandRect] at hint
    exact (abs_lt.2 hint.2).ne hs
  have hsd : ∀ s : ℝ, |s| = 1 → ∀ x ∈ Icc (0 : ℝ) 1, (ψ (x, s)).2 = (ψ (0, s)).2 ∧
      |(ψ (x, s)).2| = 1 := by
    intro s hs
    have hc : ContinuousOn (fun x : ℝ => (ψ (x, s)).2) (Icc 0 1) :=
      continuous_snd.comp_continuousOn (hψc.comp (by fun_prop)
        fun x hx => (⟨hx, abs_le.1 hs.le⟩ : (x, s) ∈ bandRect))
    have h1 : EqOn (fun x : ℝ => |(ψ (x, s)).2|) (fun _ => 1) (Icc 0 1) :=
      EqOn.of_subset_closure (fun x hx => hopen x hx s hs) hc.abs continuousOn_const
        Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset
    intro x hx
    refine ⟨(isPreconnected_Icc.constant_of_mapsTo (T := ({-1, 1} : Set ℝ))
      (toFinite _).isDiscrete hc (fun y hy => ?_) hx
      (left_mem_Icc.2 zero_le_one) :), h1 hx⟩
    rcases (abs_eq zero_le_one).1 (h1 hy) with e' | e' <;> simp [e']
  -- along the end the heights increase
  have hends : (ψ (0, -1)).2 < (ψ (0, 1)).2 := by
    have hlt : (f (0, -1)).2 < (f (0, 1)).2 := by
      have hz : ∀ t : ℝ, f (0, t) = φ !₂[0, 0, e + t / 4] := fun t =>
        congrArg φ (by ext k; fin_cases k <;> simp)
      rw [hz, hz]
      exact hmono (by rcases he with rfl | rfl <;> norm_num)
        (by rcases he with rfl | rfl <;> norm_num) (by norm_num)
    have hend : ∀ t ∈ Icc (-1 : ℝ) 1, (f (0, t)).2 = (g' (0, (ψ (0, t)).2)).2 := fun t ht => by
      rw [← hψ _ ⟨⟨le_rfl, zero_le_one⟩, ht⟩]
      exact congrArg (fun q => (g' q).2) (Prod.ext (hψ0 t ht) rfl)
    rw [hend _ (by norm_num), hend _ (by norm_num)] at hlt
    exact ((hA'.strictMonoOn 0 (Or.inl rfl)).lt_iff_lt
      (hψm (⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩ : ((0 : ℝ), (-1 : ℝ)) ∈ bandRect)).2
      (hψm (⟨⟨le_rfl, zero_le_one⟩, by norm_num, le_rfl⟩ : ((0 : ℝ), (1 : ℝ)) ∈ bandRect)).2).1 hlt
  refine ⟨j, η, ψ, ⟨hψs, hψm, hψinj, hψd, hψ0, fun x hx => ?_⟩, hfst, ⟨W, hW, hWeq⟩, hψ⟩
  obtain ⟨e1, a1⟩ := hsd (-1) (by simp) x hx
  obtain ⟨e2, a2⟩ := hsd 1 (by simp) x hx
  rw [e1] at a1
  rw [e2] at a2
  rw [e1, e2]
  rcases (abs_eq zero_le_one).1 a1 with h1 | h1 <;>
    rcases (abs_eq zero_le_one).1 a2 with h2 | h2 <;>
    constructor <;> linarith

omit [T2Space Sbar] in
/-- In the box of one of its two heights a link that is the two standard strands is one strand. -/
theorem inter_strandBox (hφ : IsOrientedBall (thickenedOrientation o) φ) {L : Set (Sbar × ℝ)}
    (hset : L ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall))
    {e : ℝ} (he : e = 1 ∨ e = -1) :
    L ∩ φ '' strandBox e =
      φ '' ((strandPoint e '' (Ici 0 ×ˢ Icc (-1) 1)) ∩ strandBox e) := by
  ext x
  constructor
  · rintro ⟨hx, q, hq, rfl⟩
    obtain ⟨q', ⟨hs, hb⟩, hqq⟩ := hset.subset ⟨hx, mem_image_of_mem φ hq.1⟩
    obtain rfl := hφ.2.2 hb hq.1 hqq
    obtain ⟨e', he', p, hp0, hp2, rfl⟩ := mem_punctureStrands_iff.1 hs
    have hee : e' = e := by
      have h2 := hq.2
      rw [strandPoint_two, abs_lt] at h2
      obtain ⟨hlo, hhi⟩ := abs_le.1 hp2
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
        first | rfl | (exfalso; linarith [h2.1, h2.2])
    subst hee
    exact ⟨_, ⟨⟨p, ⟨hp0, abs_le.1 hp2⟩, rfl⟩, hq⟩, rfl⟩
  · rintro ⟨_, ⟨⟨p, ⟨hp0, hp2⟩, rfl⟩, hq⟩, rfl⟩
    refine ⟨(hset.symm.subset ⟨_, ⟨?_, hq.1⟩, rfl⟩).1, mem_image_of_mem φ hq⟩
    exact mem_punctureStrands_iff.2 ⟨e, he, p, hp0, abs_le.2 hp2, rfl⟩

/-! ### The standard parameters -/

/-- Two changes of parameters of the rectangle in turn are one. -/
theorem isRectReparam_comp {R Q : ℝ × ℝ → ℝ × ℝ} (hR : IsRectReparam R) (hQ : IsRectReparam Q) :
    IsRectReparam (R ∘ Q) := by
  have hmem : ∀ {x s : ℝ}, x ∈ ({0, 1} : Set ℝ) → s ∈ Icc (-1 : ℝ) 1 → (x, s) ∈ bandRect :=
    fun {x s} hx hs => ⟨by rcases hx with rfl | rfl <;> simp, hs⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have he : ∀ {x : ℝ}, x ∈ ({0, 1} : Set ℝ) → (Q (x, 0)).1 ∈ ({0, 1} : Set ℝ) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, Q (x, s) = ((Q (x, 0)).1, (Q (x, s)).2) := fun {x} hx =>
    ⟨(hQ.end_iff _ (hmem hx h0)).2 hx, fun s hs => Prod.ext (hQ.end_fst x hx s hs) rfl⟩
  refine ⟨hR.contDiffOn.comp hQ.contDiffOn hQ.mapsTo, hR.mapsTo.comp hQ.mapsTo,
    hR.injOn.comp hQ.injOn hQ.mapsTo, hR.surjOn.comp hQ.surjOn, fun p hp => ?_,
    fun p hp => (hR.end_iff _ (hQ.mapsTo hp)).trans (hQ.end_iff p hp), fun x hx s hs => ?_,
    fun x hx s hs s' hs' hlt => ?_⟩
  · rw [fderivWithin_comp p ((hR.contDiffOn _ (hQ.mapsTo hp)).differentiableWithinAt (by simp))
      ((hQ.contDiffOn p hp).differentiableWithinAt (by simp)) hQ.mapsTo
      (uniqueDiffOn_bandRect p hp)]
    exact (hR.injective_fderivWithin _ (hQ.mapsTo hp)).comp (hQ.injective_fderivWithin p hp)
  · obtain ⟨h1, h2⟩ := he hx
    simp only [comp_apply]
    rw [h2 s hs, h2 0 h0, hR.end_fst _ h1 _ (hQ.mapsTo (hmem hx hs)).2,
      hR.end_fst _ h1 _ (hQ.mapsTo (hmem hx h0)).2]
  · obtain ⟨h1, h2⟩ := he hx
    simp only [comp_apply]
    rw [h2 s hs, h2 s' hs']
    exact hR.strictMonoOn _ h1 (hQ.mapsTo (hmem hx hs)).2 (hQ.mapsTo (hmem hx hs')).2
      (hQ.strictMonoOn x hx hs hs' hlt)

/-- The identity and the flip of the rectangle are changes of parameters. -/
theorem isRectReparam_endFlip (η : Bool) : IsRectReparam (endFlip η) := by
  have hd : ∀ p, Injective (fderiv ℝ (endFlip η) p) := fun p => by
    have hinv : fderiv ℝ (endFlip η ∘ endFlip η) p =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [show endFlip η ∘ endFlip η = id from funext (endFlip_endFlip η), fderiv_id]
    rw [fderiv_comp p ((contDiff_endFlip η).differentiable (by simp) _)
      ((contDiff_endFlip η).differentiable (by simp) _)] at hinv
    exact fun x y e => by
      simpa [e] using (DFunLike.congr_fun hinv x).symm.trans
        ((congrArg (fderiv ℝ (endFlip η) (endFlip η p)) e).trans (DFunLike.congr_fun hinv y))
  refine ⟨(contDiff_endFlip η).contDiffOn, mapsTo_endFlip η,
    (Function.LeftInverse.injective (endFlip_endFlip η)).injOn, (image_endFlip η).symm.subset,
    fun p hp => ?_, fun p _ => ?_, fun x _ s _ => ?_, fun x _ s _ s' _ h => ?_⟩
  · rw [fderivWithin_eq_fderiv (uniqueDiffOn_bandRect p hp)
      ((contDiff_endFlip η).differentiable (by simp) p)]
    exact hd p
  · cases η
    · exact Iff.rfl
    · simp only [endFlip, sub_eq_zero, sub_eq_self]
      exact ⟨fun h => h.elim (fun h => Or.inr h.symm) Or.inl,
        fun h => h.elim Or.inr fun h => Or.inl h.symm⟩
  · cases η <;> rfl
  · cases η <;> exact h

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- An arc of a link read in new parameters. -/
theorem IsLinkParam.update_reparam (h : IsLinkParam V c a) (j : Fin m) {R : ℝ × ℝ → ℝ × ℝ}
    (hR : IsRectReparam R) :
    IsLinkParam V c (update a j (a j ∘ R)) ∧
      bandSystemSet c (update a j (a j ∘ R)) = bandSystemSet c a := by
  have hA := h.isArcParam j
  have himg : (a j ∘ R) '' bandRect = a j '' bandRect := by
    rw [image_comp, Subset.antisymm hR.mapsTo.image_subset hR.surjOn]
  have hmem : ∀ {x s : ℝ}, x ∈ ({0, 1} : Set ℝ) → s ∈ Icc (-1 : ℝ) 1 → (x, s) ∈ bandRect :=
    fun {x s} hx hs => ⟨by rcases hx with rfl | rfl <;> simp, hs⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨h.update_arc j ⟨hA.contMDiffOn.comp (contMDiffOn_iff_contDiffOn.2 hR.contDiffOn)
    hR.mapsTo, fun p hp => ?_, hA.injOn.comp hR.injOn hR.mapsTo,
    fun p hp => (hA.mem_iff _ (hR.mapsTo hp)).trans (hR.end_iff p hp), fun x hx s hs => ?_,
    fun x hx s hs s' hs' hlt => ?_⟩ (himg.symm ▸ h.disjoint_image_restSet j), ?_⟩
  · rw [mfderivWithin_comp p ((hA.contMDiffOn.mdifferentiableOn (by simp)) _ (hR.mapsTo hp))
      (((contMDiffOn_iff_contDiffOn.2 hR.contDiffOn).mdifferentiableOn (by simp)) p hp) hR.mapsTo
      (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt, mfderivWithin_eq_fderivWithin]
    exact (hA.injective_mfderivWithin _ (hR.mapsTo hp)).comp (hR.injective_fderivWithin p hp)
  · have e := hR.end_fst x hx
    have h1 : (R (x, 0)).1 ∈ ({0, 1} : Set ℝ) := (hR.end_iff _ (hmem hx h0)).2 hx
    simp only [comp_apply]
    rw [show R (x, s) = ((R (x, 0)).1, (R (x, s)).2) from Prod.ext (e s hs) rfl,
      hA.vertical _ h1 _ (hR.mapsTo (hmem hx hs)).2, show R (x, 0) = ((R (x, 0)).1, (R (x, 0)).2)
      from rfl, hA.vertical _ h1 _ (hR.mapsTo (hmem hx h0)).2]
  · have e := hR.end_fst x hx
    have h1 : (R (x, 0)).1 ∈ ({0, 1} : Set ℝ) := (hR.end_iff _ (hmem hx h0)).2 hx
    simp only [comp_apply]
    rw [show R (x, s) = ((R (x, 0)).1, (R (x, s)).2) from Prod.ext (e s hs) rfl,
      show R (x, s') = ((R (x, 0)).1, (R (x, s')).2) from Prod.ext (e s' hs') rfl]
    exact hA.strictMonoOn _ h1 (hR.mapsTo (hmem hx hs)).2 (hR.mapsTo (hmem hx hs')).2
      (hR.strictMonoOn x hx hs hs' hlt)
  · simp only [bandSystemSet, arcBandSet]
    congr 1
    refine iUnion_congr fun k => ?_
    rcases eq_or_ne k j with rfl | hk
    · rw [update_self, himg]
    · rw [update_of_ne hk]

/-- **The two ends in standard parameters.**  A link which is the two standard strands in a
standard ball around a puncture has parameters in which two ends of its arcs run along the
strands at one constant speed with the standard transversals. -/
theorem exists_isStrandEnd (hB : IsPunctureBall o V v φ) (h : IsLinkParam V c a)
    (hset : bandSystemSet c a ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)) :
    ∃ (a' : Fin m → ℝ × ℝ → Sbar × ℝ) (j₁ j₂ : Fin m) (η₁ η₂ : Bool) (lam : ℝ),
      lam ∈ Ioc (0 : ℝ) (1 / 4) ∧ (j₁, η₁) ≠ (j₂, η₂) ∧ IsLinkParam V c a' ∧
      bandSystemSet c a' = bandSystemSet c a ∧
      IsStrandEnd φ 1 lam (a' j₁ ∘ endFlip η₁) ∧ IsStrandEnd φ (-1) lam (a' j₂ ∘ endFlip η₂) := by
  have hmono : StrictMonoOn (fun z : ℝ => (φ !₂[0, 0, z]).2) (Icc (-3) 3) := by
    obtain ⟨ψ₀, hh, hhm, -, hφe, -⟩ := hB.2
    intro z _ z' _ hzz
    simp only [hφe]
    simpa using hhm hzz
  obtain ⟨j₁, η₁, ψ₁, hψ₁, hfst₁, hop₁, hval₁⟩ :=
    exists_isEndEmbedding_strand hB.1 (fun _ hq => hB.fst_mem_iff hq) hmono h (Or.inl rfl)
      (inter_strandBox hB.1 hset (e := 1) (Or.inl rfl))
  obtain ⟨j₂, η₂, ψ₂, hψ₂, hfst₂, hop₂, hval₂⟩ :=
    exists_isEndEmbedding_strand hB.1 (fun _ hq => hB.fst_mem_iff hq) hmono h (Or.inr rfl)
      (inter_strandBox hB.1 hset (e := -1) (Or.inr rfl))
  have hsep : ∀ q ∈ bandRect, ∀ q' ∈ bandRect,
      a j₁ (endFlip η₁ (ψ₁ q)) ≠ a j₂ (endFlip η₂ (ψ₂ q')) := fun q hq q' hq' e => by
    rw [hval₁ q hq, hval₂ q' hq'] at e
    have hb : ∀ {x : ℝ × ℝ}, x ∈ bandRect → ∀ d : ℝ, |d| = 1 →
        strandPoint d (11 / 4 * x.1, x.2) ∈ standardBall := fun {x} hx d hd =>
      strandPoint_mem_standardBall hd (abs_le.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
        (abs_le.2 hx.2)
    have e' := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2)
      (hB.1.2.2 (hb hq 1 (by simp)) (hb hq' (-1) (by simp)) e)
    simp only [strandPoint_two] at e'
    linarith [hq.2.1, hq'.2.2]
  have honto : ∀ {ψ : ℝ × ℝ → ℝ × ℝ}, IsEndEmbedding ψ →
      ∃ t ∈ Icc (-1 : ℝ) 1, ψ (0, t) = (0, 0) := fun {ψ} hψ => by
    obtain ⟨e1, e2⟩ := hψ.side 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨t, ht, het⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (continuous_snd.comp_continuousOn (hψ.contDiffOn.continuousOn.comp
        (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t)))
        fun t ht => (⟨⟨le_rfl, zero_le_one⟩, ht⟩ : ((0 : ℝ), t) ∈ bandRect)))
      (show (0 : ℝ) ∈ Icc (ψ (0, -1)).2 (ψ (0, 1)).2 by rw [e1, e2]; norm_num)
    exact ⟨t, ht, Prod.ext (hψ.fst_zero t ht) het⟩
  have hne : (j₁, η₁) ≠ (j₂, η₂) := fun e => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    obtain ⟨t, ht, e1⟩ := honto hψ₁
    obtain ⟨t', ht', e2⟩ := honto hψ₂
    exact hsep (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩ (0, t') ⟨⟨le_rfl, zero_le_one⟩, ht'⟩
      (by rw [e1, e2])
  -- the distances between the two ends
  obtain ⟨q₀, hq₀, hmax⟩ := isCompact_bandRect.exists_isMaxOn
    ⟨((0 : ℝ), (0 : ℝ)), ⟨le_rfl, zero_le_one⟩, by norm_num, zero_le_one⟩
    (continuous_fst.comp_continuousOn hψ₂.contDiffOn.continuousOn)
  set δ := min (1 / 2) (1 - (ψ₂ q₀).1)
  have hδ : 0 < δ := lt_min (by norm_num) (sub_pos.2 (hfst₂ q₀ hq₀).2)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hfar : ∀ q ∈ bandRect, δ ≤ 1 - (ψ₂ q).1 := fun q hq =>
    (min_le_right _ _).trans (sub_le_sub_left (hmax hq) _)
  obtain ⟨l₁, hl₁, hG₁⟩ := exists_isRectReparam_endGerm hfst₁ hψ₁ hop₁ (a := 10 / 11)
    ⟨by norm_num, by norm_num⟩ (δ := δ) ⟨hδ, by linarith⟩
  obtain ⟨l₂, hl₂, hG₂⟩ := exists_isRectReparam_endGerm hfst₂ hψ₂ hop₂ (a := 10 / 11)
    ⟨by norm_num, by norm_num⟩ (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  set lam := min (min l₁ l₂) (δ / 2)
  have hlam : 0 < lam := lt_min (lt_min hl₁ hl₂) (half_pos hδ)
  have hlamδ : lam < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨Ψ₁, hΨ₁, hΨ₁v, hΨ₁i⟩ := hG₁ lam ⟨hlam, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨Ψ₂, hΨ₂, hΨ₂v, hΨ₂i⟩ := hG₂ lam ⟨hlam, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hR₁ := isRectReparam_comp (isRectReparam_endFlip η₁)
    (isRectReparam_comp hΨ₁ (isRectReparam_endFlip η₁))
  have hR₂ := isRectReparam_comp (isRectReparam_endFlip η₂)
    (isRectReparam_comp hΨ₂ (isRectReparam_endFlip η₂))
  set R₁ := endFlip η₁ ∘ Ψ₁ ∘ endFlip η₁
  set R₂ := endFlip η₂ ∘ Ψ₂ ∘ endFlip η₂
  obtain ⟨h₁, e₁⟩ := h.update_reparam j₁ hR₁
  obtain ⟨h₂, e₂⟩ := h₁.update_reparam j₂ hR₂
  -- the values at the two ends
  have hscale : ∀ p ∈ bandRect, p.1 ≤ lam → (10 / 11 / lam * p.1, p.2) ∈ bandRect :=
    fun p hp hle => ⟨⟨mul_nonneg (by positivity) hp.1.1, by
      calc 10 / 11 / lam * p.1 ≤ 10 / 11 / lam * lam := by gcongr
        _ = 10 / 11 := div_mul_cancel₀ _ hlam.ne'
        _ ≤ 1 := by norm_num⟩, hp.2⟩
  have hend₁ : ∀ p ∈ bandRect, p.1 ≤ lam →
      a j₁ (R₁ (endFlip η₁ p)) = φ (strandPoint 1 (5 / 2 / lam * p.1, p.2)) := fun p hp hle => by
    simp only [R₁, comp_apply, endFlip_endFlip]
    rw [hΨ₁v p hp hle, hval₁ _ (hscale p hp hle)]
    congr 3
    ring
  have hend₂ : ∀ p ∈ bandRect, p.1 ≤ lam →
      a j₂ (R₂ (endFlip η₂ p)) = φ (strandPoint (-1) (5 / 2 / lam * p.1, p.2)) :=
    fun p hp hle => by
      simp only [R₂, comp_apply, endFlip_endFlip]
      rw [hΨ₂v p hp hle, hval₂ _ (hscale p hp hle)]
      congr 3
      ring
  refine ⟨_, j₁, j₂, η₁, η₂, lam, ⟨hlam, (min_le_right _ _).trans (by linarith)⟩, hne, h₂,
    e₂.trans e₁, fun p hp hle => ?_, fun p hp hle => ?_⟩
  · rw [comp_apply]
    rcases eq_or_ne j₂ j₁ with rfl | hj
    · -- the change at the other end does not move the points near this end
      have hη : η₂ = !η₁ := by
        cases η₁ <;> cases η₂ <;> first | rfl | exact absurd rfl hne
      have hfix : R₂ (endFlip η₁ p) = endFlip η₁ p := by
        have hq : endFlip η₂ (endFlip η₁ p) = (1 - p.1, p.2) := by
          subst hη
          cases η₁ <;> simp [endFlip]
        simp only [R₂, comp_apply]
        rw [hΨ₂i _ (mapsTo_endFlip _ (mapsTo_endFlip _ hp)) (by rw [hq]; linarith) ?_,
          endFlip_endFlip]
        rw [hq]
        rintro ⟨q, hqm, e⟩
        have := hfar q ⟨Ico_subset_Icc_self hqm.1, hqm.2⟩
        rw [e] at this
        linarith
      rw [update_self, comp_apply, hfix, update_self, comp_apply]
      exact hend₁ p hp hle
    · rw [update_of_ne hj.symm, update_self, comp_apply]
      exact hend₁ p hp hle
  · rw [comp_apply, update_self, comp_apply]
    rcases eq_or_ne j₂ j₁ with rfl | hj
    · have hη : η₁ = !η₂ := by
        cases η₁ <;> cases η₂ <;> first | rfl | exact absurd rfl hne
      rw [update_self, comp_apply]
      have hx := hΨ₂v p hp hle
      have hq2 := hscale p hp hle
      have hR : R₂ (endFlip η₂ p) = endFlip η₂ (ψ₂ (10 / 11 / lam * p.1, p.2)) := by
        simp only [R₂, comp_apply, endFlip_endFlip, hx]
      have hfix : R₁ (R₂ (endFlip η₂ p)) = R₂ (endFlip η₂ p) := by
        rw [hR]
        set w := endFlip η₂ (ψ₂ (10 / 11 / lam * p.1, p.2)) with hw
        have hwR : w ∈ bandRect := mapsTo_endFlip _ (hψ₂.mapsTo hq2)
        simp only [R₁, comp_apply]
        rw [hΨ₁i _ (mapsTo_endFlip _ hwR) ?_ ?_, endFlip_endFlip]
        · have e : (endFlip η₁ w).1 = 1 - (ψ₂ (10 / 11 / lam * p.1, p.2)).1 := by
            subst hη
            cases η₂ <;> simp [hw, endFlip]
          rw [e]
          exact hfar _ hq2
        · rintro ⟨q, hqm, e⟩
          refine hsep q ⟨Ico_subset_Icc_self hqm.1, hqm.2⟩ _ hq2 ?_
          rw [e, endFlip_endFlip]
      rw [hfix]
      exact hend₂ p hp hle
    · rw [update_of_ne hj]
      exact hend₂ p hp hle

end Skein.RogerYang

end
