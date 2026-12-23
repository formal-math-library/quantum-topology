/-
Fans of straight strands over the ideal triangle and identity tangles of its strip.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links5.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Skein.TangleStates
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EndOrder
import Canon.Other.Proofs.Lemmas.Skein.StripModel.Levels
import Canon.Published5.IdentityTangle

/-!
# Fans are identity tangles

The identity tangles of the strip `[0, 1] × ℝ` are represented by straight strands.  The ideal
triangle is the strip without a point of its right side.  A fan is a tangle of framed curves that is
isotopic to straight strands across the triangle, with heights in `(0, 1)`.  So fans are the
identity tangles, with states, where one point of the right side has been removed.

## Main definitions

* `Links5.IsStraightIn φ n T`: the tangle `T` consists of `n` straight strands across the strip with
  the coordinates `φ`.
* `Links5.triangleChart`: the strip without a point of its right side, as the ideal triangle.

## Main results

* `Links5.isIdentityTangle_iff`: the identity tangles are represented by straight strands across the
  whole strip.
* `Links5.Thickens.isFan_iff`: a tangle of framed curves is a fan exactly when the tangles of bands
  that thicken it are isotopic to straight strands across the strip without a point.
-/

noncomputable section

open Set Filter Function Skein
open Canon.Skein (endTime endTime_mem thickeningModel)
open Canon.Skein.Bigon (Spot)
open Canon.Skein.StripModel
open scoped Manifold ContDiff Topology

namespace Links5

section Straight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The tangle `T` in the thickened surface `S × ℝ` consists of `n` straight strands across the
strip of `S` with the coordinates `φ`: the `j`-th strand runs over the segment `[0, 1] × {y j}` of
the strip at the constant height `h j`, and has the vertical framing. -/
def IsStraightIn (φ : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × ℝ) S) (n : ℕ)
    (T : StatedTangle I X L) : Prop :=
  ∃ (y h : Fin n → ℝ) (r : ℝ), 0 < r ∧ (∀ i j, i ≠ j → 2 * r < |h i - h j|) ∧
    (∀ j t, (t, y j) ∈ φ.source) ∧ T.1.1 = {q | ∃ j t, φ (t, y j) = q.1 ∧ |q.2 - h j| ≤ r}

/-- Across the whole strip, these are the straight strands that represent identity tangles. -/
theorem isStraightIn_refl_iff {n : ℕ} {T : Published5.LevelTangle} :
    IsStraightIn (OpenPartialHomeomorph.refl _) n T ↔ Published5.IsStraightTangle n T := by
  refine exists₃_congr fun y h r => and_congr_right fun _ => and_congr_right fun _ =>
    (and_iff_right fun _ _ => mem_univ _).trans (Eq.congr_right (ext fun q => exists_congr fun j =>
      ⟨fun ⟨t, h1, h2⟩ => ⟨(congrArg Prod.snd h1).symm, h2⟩,
        fun ⟨h1, h2⟩ => ⟨q.1.1, Prod.ext rfl h1.symm, h2⟩⟩))

/-- **The identity tangles are represented by straight strands across the whole strip.** -/
theorem isIdentityTangle_iff {n : ℕ} {t : Published5.LevelTangle.Class} :
    Published5.IsIdentityTangle n t ↔ ∃ T : Published5.LevelTangle,
      IsStraightIn (OpenPartialHomeomorph.refl _) n T ∧ Quot.mk _ T = t :=
  exists_congr fun _ => and_congr_left fun _ => isStraightIn_refl_iff.symm

end Straight

/-- A point of the strip at any height belongs to the triangle unless it is the point left out. -/
theorem mem_stripSet_false {x y h : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x, y, h) ∈ stripSet false ↔ (x = 1 → y ≠ 0) :=
  ⟨fun h => h.2.1, fun h => ⟨hx, h, by simp⟩⟩

/-- The strip without a point of its right side, as the ideal triangle. -/
def triangleChart : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × ℝ) (surface false).punctured where
  toFun p := (pointAt false (p.1, p.2, 0)).1
  invFun q := (⟨(coordAt false (q, 0)).1, (coordAt_mem (q, 0)).1⟩, (coordAt false (q, 0)).2.1)
  source := {p | (p.1 : ℝ) = 1 → p.2 ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := (coordAt_mem (q, 0)).2.1
  left_inv' p hp := by
    have e := coordAt_pointAt ((mem_stripSet_false (y := p.2) (h := 0) p.1.2).2 hp)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : Spot => z.2.1) e)
  right_inv' q _ := congrArg Prod.fst (pointAt_coordAt (b := false) (q, 0))
  open_source := by
    have h : IsClosed {p : Icc (0 : ℝ) 1 × ℝ | (p.1 : ℝ) = 1 ∧ p.2 = 0} :=
      (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)
    convert h.isOpen_compl using 1
    ext p
    simp
  open_target := isOpen_univ
  continuousOn_toFun := continuous_fst.comp_continuousOn
    ((contMDiffOn_pointAt false).continuousOn.comp (by fun_prop) fun p hp =>
      (mem_stripSet_false p.1.2).2 hp)
  continuousOn_invFun := by
    have h : Continuous fun q : (surface false).punctured => coordAt false (q, 0) :=
      (contMDiff_coordAt false).continuous.comp (by fun_prop)
    exact (Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp h) _)
      (continuous_fst.comp (continuous_snd.comp h))).continuousOn

/-- The straight band across the triangle at the place `y`, about the height `z`, with the
half-width `r`. -/
def straightStrand (y z r : ℝ) (p : ℝ × ℝ) : (surface false).punctured × ℝ :=
  pointAt false (p.1, y, z + r * p.2)

theorem coordAt_straightStrand {y : ℝ} (hy : y ≠ 0) (z r : ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    coordAt false (straightStrand y z r p) = (p.1, y, z + r * p.2) :=
  coordAt_pointAt ((mem_stripSet_false hp.1).2 fun _ => hy)

variable {N : ℕ} {y z : Fin N → ℝ} {r : ℝ}

/-- Different strands have no common height. -/
theorem eq_of_height_eq (hr : 0 < r) (hz : ∀ i j, i ≠ j → 2 * r < |z i - z j|) {i j : Fin N}
    {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (h : z i + r * s = z j + r * s') : i = j ∧ s = s' := by
  have hij : i = j := by
    by_contra hne
    have h1 := hz i j hne
    rw [show z i - z j = r * (s' - s) by linarith, abs_mul, abs_of_pos hr] at h1
    have h2 : |s' - s| ≤ 2 := abs_le.2 ⟨by linarith [hs.2, hs'.1], by linarith [hs.1, hs'.2]⟩
    nlinarith
  subst hij
  exact ⟨rfl, mul_left_cancel₀ hr.ne' (add_left_cancel h)⟩

/-- Straight strands at distinct heights are a tangle. -/
theorem isTangleParam_straightStrand (hr : 0 < r) (hy : ∀ j, y j ≠ 0)
    (hz : ∀ i j, i ≠ j → 2 * r < |z i - z j|)
    (c : Fin 0 → ℝ × ℝ → (surface false).punctured × ℝ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (surface false).punctured) c
      fun j => straightStrand (y j) (z j) r := by
  have hco := fun (j : Fin N) {p : ℝ × ℝ} (hp : p ∈ bandRect) =>
    coordAt_straightStrand (hy j) (z j) r hp
  have hA : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, y j, z j + r * p.2) : Spot) := fun j => by
    fun_prop
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (straightStrand (y j) (z j) r)
      bandRect := fun j =>
    (contMDiffOn_pointAt false).comp (hA j).contMDiff.contMDiffOn fun p hp =>
      (mem_stripSet_false hp.1).2 fun _ => hy j
  have hbd : ∀ j, ∀ p ∈ bandRect, ((straightStrand (y j) (z j) r p).1 ∈
      (𝓡∂ 2).boundary (surface false).punctured ↔ p.1 = 0 ∨ p.1 = 1) := fun j p hp => by
    refine Iff.trans isBoundaryPoint_iff ?_
    rw [hco j hp]
  have hinj : ∀ i j, ∀ p ∈ bandRect, ∀ q ∈ bandRect,
      straightStrand (y i) (z i) r p = straightStrand (y j) (z j) r q → i = j ∧ p = q := by
    intro i j p hp q hq e
    have e' := congrArg (coordAt false) e
    rw [hco i hp, hco j hq] at e'
    obtain ⟨h1, h2⟩ := eq_of_height_eq hr hz hp.2 hq.2 (congrArg (fun x : Spot => x.2.2) e')
    exact ⟨h1, Prod.ext (congrArg (fun x : Spot => x.1) e') h2⟩
  refine ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, hsm, fun j p hp => ?_, hinj,
    fun j p hp => mem_boundary_thickening.trans (hbd j p hp), ?_⟩, fun j t ht s hs => ⟨?_, rfl⟩,
    fun j t ht s hs s' hs' hlt => ?_, ?_⟩
  · let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (straightStrand (y j) (z j) r) bandRect p
    have h1 : HasFDerivWithinAt (fun q => coordAt false (straightStrand (y j) (z j) r q))
        ((coordDeriv false (straightStrand (y j) (z j) r p)).comp D) bandRect p :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 ((hasMFDerivAt_coordAt _).comp_hasMFDerivWithinAt p
        ((hsm j p hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, y j, z j + r * q.2) : Spot))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
          (r • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_const (y j) p).prodMk
        ((hasFDerivAt_snd.const_mul r).const_add (z j)))
    have e := (uniqueDiffOn_bandRect p hp).eq h1
      (h2.hasFDerivWithinAt.congr' (fun q hq => hco j hq) hp)
    intro v w (hvw : D v = D w)
    have e' := (DFunLike.congr_fun e v).symm.trans
      ((congrArg (coordDeriv false _) hvw).trans (DFunLike.congr_fun e w))
    exact Prod.ext (congrArg (fun x : Spot => x.1) e')
      (mul_left_cancel₀ hr.ne' (congrArg (fun x : Spot => x.2.2) e'))
  · rw [disjoint_left]
    rintro _ ⟨i, -⟩
    exact i.elim0
  · exact (hbd j (t, s) ⟨by rcases ht with rfl | rfl <;> simp, hs⟩).2 ht
  · exact add_lt_add_right (mul_lt_mul_of_pos_left hlt hr) _
  · intro p hp q hq hpb hqb hcomp hpq
    replace hp := hp.resolve_left fun ⟨i, _⟩ => i.elim0
    replace hq := hq.resolve_left fun ⟨i, _⟩ => i.elim0
    obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨rfl, h2⟩ := eq_of_height_eq hr hz hv.2 hw.2 hpq
    have h1 := (sameEdge_of_sameBoundaryEdge (b := false) (hcomp ▸ mem_connectedComponentIn
      (mem_boundary_thickening.1 hqb))).1
    rw [hco i hv, hco i hw] at h1
    exact congrArg _ (Prod.ext h1 h2)

/-- The points of straight strands. -/
theorem bandSystemSet_straightStrand (hr : 0 < r)
    (c : Fin 0 → ℝ × ℝ → (surface false).punctured × ℝ) :
    bandSystemSet c (fun j => straightStrand (y j) (z j) r) =
      {q | ∃ j t, triangleChart (t, y j) = q.1 ∧ |q.2 - z j| ≤ r} := by
  ext q
  constructor
  · intro hq
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 (hq.resolve_left fun ⟨i, _⟩ => i.elim0)
    refine ⟨j, ⟨p.1, hp.1⟩, rfl, ?_⟩
    show |z j + r * p.2 - z j| ≤ r
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.2 hp.2)
  · rintro ⟨j, t, h1, h2⟩
    refine .inr (mem_iUnion.2 ⟨j, (t, (q.2 - z j) / r), ⟨t.2, abs_le.1 ?_⟩, Prod.ext h1 ?_⟩)
    · rwa [abs_div, abs_of_pos hr, div_le_one hr]
    · show z j + r * ((q.2 - z j) / r) = q.2
      rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel]

/-- Straight strands as framed curves in coordinates. -/
def fanCurves (y z : Fin N → ℝ) : Fin 0 ⊕ Fin N → ℝ → Spot × Spot :=
  Sum.elim Fin.elim0 fun i t => ((t, y i, z i), ((0 : ℝ), (0 : ℝ), (1 : ℝ)))

theorem isBand_fanCurves (hy : ∀ j, y j ≠ 0) (hz : Injective z) (hI : ∀ j, z j ∈ Ioo (0 : ℝ) 1) :
    IsBand false (fanCurves y z) := by
  have hd : ∀ (i : Fin N) (t : ℝ), HasDerivAt (fun u : ℝ => ((u, y i, z i) : Spot)) (1, 0, 0) t :=
    fun i t => (hasDerivAt_id t).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_const t _))
  have hd' : ∀ (i : Fin N), ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun u : ℝ => ((u, y i, z i) : Spot)) (Icc 0 1) t = (1, 0, 0) := fun i t ht =>
    (hd i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  refine ⟨?_, fun i => i.elim0, ?_, ?_, fun i => i.elim0, fun i t ht => ht, fun i e => ?_, ?_, ?_,
    fun i e => ?_, fun i e => ⟨1, one_pos, rfl⟩, fun p q hpq h he => ?_⟩
  · rintro (i | i)
    · exact i.elim0
    · exact ContDiff.contDiffOn
        (f := fun t : ℝ => (((t, y i, z i), (0, 0, 1)) : Spot × Spot)) (by fun_prop)
  · rintro (i | i) t ht
    exacts [i.elim0, (mem_stripSet_false ht).2 fun _ => hy i]
  · rintro (i | i) t ht
    exacts [i.elim0, hI i]
  · cases e <;> simp [fanCurves, endTime]
  · rintro (i | i) (j | j) s hs t ht e
    exacts [i.elim0, i.elim0, j.elim0, ⟨congrArg _ (hz (congrArg (fun x : Spot => x.2.2) e)),
      .inl (congrArg (fun x : Spot => x.1) e)⟩]
  · rintro (i | i) t ht
    · exact i.elim0
    · refine LinearIndependent.pair_iff.2 fun a b h => ?_
      replace h : a • derivWithin (fun u : ℝ => ((u, y i, z i) : Spot)) (Icc 0 1) t +
        b • ((0, 0, 1) : Spot) = 0 := h
      rw [hd' i t ht] at h
      simpa using h
  · show (derivWithin (fun u : ℝ => ((u, y i, z i) : Spot)) (Icc 0 1) (endTime e)).1 ≠ 0
    rw [hd' i _ (endTime_mem e)]
    exact one_ne_zero
  · refine hpq (Prod.ext (hz he) ?_)
    have h1 : endTime p.2 = endTime q.2 := h.1
    cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq, endTime] at h1 ⊢

/-- **Straight bands thicken straight strands.** -/
theorem thickens_fanCurves (hr : 0 < r) (hy : ∀ j, y j ≠ 0)
    (hz : ∀ i j, i ≠ j → 2 * r < |z i - z j|) (hB : IsBand false (fanCurves y z))
    (c : Fin 0 → ℝ × ℝ → (surface false).punctured × ℝ) (σ : Fin N → Bool → ℤˣ) :
    Thickens ⟨hB.tangle, fun q => σ q.1 q.2⟩
      (StatedTangle.ofParam (isTangleParam_straightStrand hr hy hz c) σ) := by
  refine ⟨c, _, isTangleParam_straightStrand hr hy hz c, ⟨fun i => i.elim0, fun j t ht => ?_,
    fun i => i.elim0, fun j t ht θ hθ => ?_⟩, rfl⟩
  · show pointAt false (t, y j, z j + r * 0) = pointAt false (t, y j, z j)
    rw [mul_zero, add_zero]
  · have hw : bandWidth (straightStrand (y j) (z j) r) t = (0, r) := by
      have hd : HasDerivAt (fun s : ℝ => z j + r * s) r 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add (z j)
      exact (bandWidth_of_vertical (fun _ => rfl) hd.differentiableAt).trans
        (congrArg (Prod.mk 0) hd.deriv)
    have hv : (hB.tangle.arc j t).vector = (0, 1) :=
      pointDeriv_vertical (hB.mem (.inr j) t ht) 1
    have hpos : 0 < (1 - θ) + θ * r := by
      rcases hθ.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · linarith [mul_pos h0 hr, hθ.2]
    have hi := hB.tangle.isTangleBand.independent j t ht
    rw [hw]
    show LinearIndependent ℝ ![_, (1 - θ) • (hB.tangle.arc j t).vector + θ • _]
    have e : (1 - θ) • (hB.tangle.arc j t).vector + θ • ((0 : EuclideanSpace ℝ (Fin 2)), r) =
        ((1 - θ) + θ * r) • (hB.tangle.arc j t).vector := by
      rw [hv]
      simp
    rw [e]
    refine LinearIndependent.pair_iff.2 fun p q h => ?_
    rw [smul_smul] at h
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hi _ _ h
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hpos.ne'⟩

/-- The heights of straight strands can be moved near `1 / 2`. -/
theorem isotopicB_straightStrand (hr : 0 < r) (hy : ∀ j, y j ≠ 0)
    (hz : ∀ i j, i ≠ j → 2 * r < |z i - z j|) {k : ℝ} (hk : 0 < k)
    (hz' : ∀ i j, i ≠ j → 2 * (k * r) < |(k * z i + 1 / 2) - (k * z j + 1 / 2)|)
    (c : Fin 0 → ℝ × ℝ → (surface false).punctured × ℝ) (σ : Fin N → Bool → ℤˣ) :
    (StatedTangle.ofParam (isTangleParam_straightStrand hr hy hz c) σ).IsotopicB
      (StatedTangle.ofParam (isTangleParam_straightStrand (mul_pos hk hr) hy hz' c) σ) := by
  let κ : ℝ → ℝ := fun u => 1 - u + u * k
  have hκ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < κ u := fun u hu => by
    rcases hu.1.eq_or_lt with h0 | h0
    · simp [κ, ← h0]
    · linarith [mul_pos h0 hk, hu.2, show κ u = 1 - u + u * k from rfl]
  refine ⟨0, N, fun _ => c, fun u j => straightStrand (y j) (κ u * z j + u / 2) (κ u * r), σ,
    ⟨fun i => i.elim0, fun j => ?_⟩, fun u hu => isTangleParam_straightStrand
      (mul_pos (hκ u hu) hr) hy (fun i j hij => ?_) c, ?_, ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        ((p.2.1, y j, κ p.1 * z j + p.1 / 2 + κ p.1 * r * p.2.2) : Spot) := by
      unfold κ
      fun_prop
    exact (contMDiffOn_pointAt false).comp hc.contMDiff.contMDiffOn fun p hp =>
      (mem_stripSet_false hp.2.1).2 fun _ => hy j
  · rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (hκ u hu)]
    linarith [mul_lt_mul_of_pos_left (hz i j hij) (hκ u hu)]
  · have e : (fun j => straightStrand (y j) (κ 0 * z j + 0 / 2) (κ 0 * r)) =
        fun j => straightStrand (y j) (z j) r := by simp [κ]
    exact congrArg (fun a => (bandSystemSet c a, bandEnds a σ)) e.symm
  · have e : (fun j => straightStrand (y j) (κ 1 * z j + 1 / 2) (κ 1 * r)) =
        fun j => straightStrand (y j) (k * z j + 1 / 2) (k * r) := by simp [κ]
    exact congrArg (fun a => (bandSystemSet c a, bandEnds a σ)) e.symm

/-- **Fans are the identity tangles of the strip without a point.**  A tangle of framed curves over
the ideal triangle is a fan exactly when the class of the tangles of bands that thicken it is
represented by straight strands. -/
theorem Thickens.isFan_iff {α : Canon.Skein.StatedTangle (surface false).punctured}
    {T : StatedSurfaceTangle (𝓡∂ 2) (surface false).punctured} (h : Thickens α T) :
    IsFan α.toTangle ↔ ∃ (n : ℕ) (T' : StatedSurfaceTangle (𝓡∂ 2) (surface false).punctured),
      IsStraightIn triangleChart n T' ∧
        (Quot.mk _ T' : StatedTangle.Class (𝓡∂ 2) _ ℤˣ) = Quot.mk _ T := by
  let c : Fin 0 → ℝ × ℝ → (surface false).punctured × ℝ := fun i => i.elim0
  constructor
  · rintro ⟨N, y, z, hB, hz, hiso⟩
    have hy : ∀ j, y j ≠ 0 := fun j => (hB.mem (.inr j) 1 ⟨zero_le_one, le_rfl⟩).2.1 rfl
    obtain ⟨r, hr, hrz⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 2 * r < |z i - z j| := by
      have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2 * r < |z i - z j| := by
        refine nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
        by_cases hij : i = j
        · exact Eventually.of_forall fun r h => (h hij).elim
        · have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) := by
            exact Continuous.tendsto (by fun_prop) 0
          rw [mul_zero] at h2
          exact (h2.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 fun e => hij (hz e))))).mono
            fun r h _ => h
      obtain ⟨r, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨r, h2, h1⟩
    obtain ⟨f, -, -, hs⟩ := hiso.exists_endEquiv_isAbove
    let σ : Fin N → Bool → ℤˣ := fun j b => α.state (f.symm (j, b))
    have hσ : α.IsIsotopic ⟨hB.tangle, fun q => σ q.1 q.2⟩ := by
      have e := hs fun q => σ q.1 q.2
      simp only [σ, Prod.mk.eta, Equiv.symm_apply_apply] at e
      exact e
    exact ⟨N, StatedTangle.ofParam (isTangleParam_straightStrand hr hy hrz c) σ,
      ⟨y, z, r, hr, hrz, fun j _ _ => hy j, bandSystemSet_straightStrand hr c⟩,
      Quot.sound ((thickens_fanCurves hr hy hrz hB c σ).isotopicB h (hσ.symm _ _))⟩
  · rintro ⟨N, T₀, ⟨y, z, r, hr, hrz, hsrc, hT₀⟩, hiso⟩
    have hy : ∀ j, y j ≠ 0 := fun j => hsrc j ⟨1, by simp⟩ rfl
    have hp := isTangleParam_straightStrand hr hy hrz c
    have hT₁ := hT₀.trans (bandSystemSet_straightStrand hr c).symm
    obtain ⟨σ, hσ⟩ := T₀.exists_labels_of_bands_eq hp hT₁
    -- the heights are moved into the interval `(0, 1)`
    obtain ⟨k, hk, hkz⟩ : ∃ k : ℝ, 0 < k ∧ ∀ j, k * z j + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
      have h0 : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      refine ⟨1 / (2 * (1 + ∑ i, |z i|)), by positivity, fun j => ?_⟩
      have h1 : |z j| ≤ ∑ i, |z i| :=
        Finset.single_le_sum (f := fun i => |z i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : |1 / (2 * (1 + ∑ i, |z i|)) * z j| < 1 / 2 := by
        rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div, div_lt_div_iff₀ (by positivity)
          two_pos]
        linarith
      obtain ⟨h3, h4⟩ := abs_lt.1 h2
      constructor <;> linarith
    have hkr : ∀ i j, i ≠ j → 2 * (k * r) < |(k * z i + 1 / 2) - (k * z j + 1 / 2)| :=
      fun i j hij => by
        rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hk]
        linarith [mul_lt_mul_of_pos_left (hrz i j hij) hk]
    have hinj : Injective fun j => k * z j + 1 / 2 := fun i j e => by
      by_contra hij
      have h1 := hkr i j hij
      rw [show k * z i + 1 / 2 = k * z j + 1 / 2 from e, sub_self, abs_zero] at h1
      linarith [mul_pos hk hr]
    have hB := isBand_fanCurves hy hinj hkz
    have hβ := thickens_fanCurves (mul_pos hk hr) hy hkr hB c σ
    let o := Manifold.Orientation.ofOther (surface false).puncturedOrientation
    have hα := classEquiv_mk o h
    rw [← hiso, show T₀ = StatedTangle.ofParam hp σ from Subtype.ext (Prod.ext hT₁ hσ),
      Quot.sound (isotopicB_straightStrand hr hy hrz hk hkr c σ)] at hα
    exact ⟨N, y, _, hB, hinj, Canon.Skein.StatedTangle.IsIsotopic.toTangle
      (Quotient.exact (hα.symm.trans (classEquiv_mk o hβ)))⟩

end Links5
