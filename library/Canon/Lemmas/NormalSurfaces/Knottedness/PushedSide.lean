/-
A side of the boundary pushed into the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.RunPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.SurfaceExact
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A side pushed in

Choose vertices of the boundary. The links of the chosen vertices, banded along the edges of the
boundary between two of them, form a surface just inside the complex: it has a point near every
chosen end of every other edge, and its arcs run past the banded edges. If the links are discs
and the changes along the banded edges that vanish round the lakes among them come from values at
the vertices, then this surface is exact.

## Main definitions

* `PatternedComplex.IsVertexSide`: chosen vertices, given on the darts at their tails.
* `PatternedComplex.sidePattern`: the surface.
* `PatternedComplex.HasBandPotential`: the condition on the banded edges.

## Main results

* `PatternedComplex.IsVertexSide.isExact_sidePattern`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- Chosen vertices, given on the darts by their tails, away from the caps. -/
structure IsVertexSide (t : Fin C.size → Bool) : Prop where
  /-- The choice is one of vertices. -/
  vertex : ∀ d e, C.vertexSetoid d e → t d = t e
  /-- No vertex of a cap is chosen. -/
  cap : ∀ d, C.kind d = .cap → t d = false

/-- The edge of the complex of a dart is in the boundary. -/
def IsOnBoundary (d : Fin C.size) : Prop :=
  ∃ e, C.kind e ≠ .glued ∧ circleSetoid C.flip C.glue d e

/-- An edge in the boundary between chosen vertices. -/
def SideBand (t : Fin C.size → Bool) (d : Fin C.size) : Prop :=
  t d = true ∧ t (C.next d) = true ∧ C.IsOnBoundary d

/-- A point is put near the tail. -/
def SideTail (t : Fin C.size → Bool) (d : Fin C.size) : Prop :=
  t d = true ∧ ¬ C.SideBand t d

/-- A point is put near the head. -/
def SideHead (t : Fin C.size → Bool) (d : Fin C.size) : Prop :=
  t (C.next d) = true ∧ ¬ C.SideBand t d

/-- Values on the banded edges that sum to zero round every lake all of whose edges are banded
come from values at the vertices. -/
def HasBandPotential (t : Fin C.size → Bool) : Prop :=
  ∀ w : Fin C.size → ZMod 2, (∀ d, C.SideBand t d → w (C.flip d) = w d) →
    (∀ d, C.SideBand t d → C.kind d = .glued → w (C.glue d) = w d) →
    (∀ d, C.kind d = .lake → (∀ e ∈ C.regionDarts d, C.SideBand t e) →
      ∑ e ∈ C.regionDarts d, w e = 0) →
    ∃ a : Fin C.size → ZMod 2, (∀ d e, C.vertexSetoid d e → a d = a e) ∧
      ∀ d, C.SideBand t d → w d = a d + a (C.next d)

variable {C} {t : Fin C.size → Bool}

/-- Darts of one edge are on the boundary together. -/
theorem isOnBoundary_iff {d e : Fin C.size} (h : circleSetoid C.flip C.glue d e) :
    C.IsOnBoundary e ↔ C.IsOnBoundary d :=
  exists_congr fun _ => and_congr_right fun _ =>
    ⟨Setoid.trans' _ h, Setoid.trans' _ (Setoid.symm' _ h)⟩

/-- A corner of the complex is one vertex. -/
theorem vertexSetoid_rot (d : Fin C.size) : C.vertexSetoid d (C.rot d) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- The head of a glued dart is the tail of its partner. -/
theorem vertexSetoid_glue {d : Fin C.size} (h : C.kind d = .glued) :
    C.vertexSetoid (C.glue d) (C.next d) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨by rw [C.kind_glue, h], by rw [C.glue_glue]⟩)

namespace IsVertexSide

variable (h : C.IsVertexSide t)
include h

/-- The choice at the tail of a flipped dart is the choice at the head. -/
theorem apply_flip (d : Fin C.size) : t (C.flip d) = t (C.next d) :=
  h.vertex _ _ (vertexSetoid_rot _)

/-- The choice at the head of a flipped dart is the choice at the tail. -/
theorem apply_next_flip (d : Fin C.size) : t (C.next (C.flip d)) = t d := by
  rw [next_flip]
  exact (h.vertex _ _ (vertexSetoid_rot d)).symm

/-- The choice at the tail of a partner is the choice at the head. -/
theorem apply_glue {d : Fin C.size} (hd : C.kind d = .glued) : t (C.glue d) = t (C.next d) :=
  h.vertex _ _ (vertexSetoid_glue hd)

/-- The choice at the head of a partner is the choice at the tail. -/
theorem apply_next_glue {d : Fin C.size} (hd : C.kind d = .glued) :
    t (C.next (C.glue d)) = t d := by
  rw [← h.apply_glue (d := C.glue d) (by rw [C.kind_glue, hd]), C.glue_glue]

/-- Bands are seen alike from both sides. -/
theorem sideBand_flip (d : Fin C.size) : C.SideBand t (C.flip d) ↔ C.SideBand t d := by
  rw [SideBand, SideBand, h.apply_flip, h.apply_next_flip,
    isOnBoundary_iff (circleSetoid_left C.flip C.glue d), and_left_comm]

/-- Bands are seen alike from glued regions. -/
theorem sideBand_glue (d : Fin C.size) : C.SideBand t (C.glue d) ↔ C.SideBand t d := by
  by_cases hd : C.kind d = .glued
  · rw [SideBand, SideBand, h.apply_glue hd, h.apply_next_glue hd,
      isOnBoundary_iff (circleSetoid_right C.flip C.glue d), and_left_comm]
  · rw [C.glue_eq_self hd]

/-- The marks of a side pushed in. -/
theorem isRunMarking :
    C.IsRunMarking (C.SideBand t) (C.SideTail t) (C.SideHead t) where
  not_band_of_tail hd := hd.2
  not_band_of_head hd := hd.2
  tail_firstReturn {d} hd := by
    refine ⟨?_, (firstReturn C.next (fun e => ¬ C.SideBand t e) ⟨d, hd.2⟩).2⟩
    show t ((C.next ^ (returnTime C.next _ _ + 1)) d) = true
    rcases Nat.eq_zero_or_pos (returnTime C.next (fun e => ¬ C.SideBand t e) ⟨d, hd.2⟩) with
      h0 | hpos
    · rw [h0, zero_add, pow_one]
      exact hd.1
    · rw [pow_succ', Perm.mul_apply]
      exact (not_not.1 (not_mem_of_le_returnTime (π := C.next)
        (P := fun e => ¬ C.SideBand t e) (a := ⟨d, hd.2⟩) hpos le_rfl)).2.1
  head_firstReturn {d} hd := by
    refine ⟨?_, (firstReturn C.next⁻¹ (fun e => ¬ C.SideBand t e) ⟨d, hd.2⟩).2⟩
    show t (C.next ((C.next⁻¹ ^ (returnTime C.next⁻¹ _ _ + 1)) d)) = true
    rw [pow_succ', Perm.mul_apply, show ∀ x, C.next (C.next⁻¹ x) = x from C.next.apply_symm_apply]
    rcases Nat.eq_zero_or_pos (returnTime C.next⁻¹ (fun e => ¬ C.SideBand t e) ⟨d, hd.2⟩) with
      h0 | hpos
    · rw [h0]
      exact hd.1
    · exact (not_not.1 (not_mem_of_le_returnTime (π := C.next⁻¹)
        (P := fun e => ¬ C.SideBand t e) (a := ⟨d, hd.2⟩) hpos le_rfl)).1
  tail_flip d := by rw [SideTail, SideHead, h.sideBand_flip, h.apply_flip]
  tail_glue {d} hd := by rw [SideTail, SideHead, h.sideBand_glue, h.apply_glue hd]
  band_glue := h.sideBand_glue
  not_tail_of_cap {d} hd ht := Bool.false_ne_true ((h.cap d hd).symm.trans ht.1)
  not_head_of_cap {d} hd hh := Bool.false_ne_true
    ((h.cap _ (by rw [next_apply, C.kind_next, hd])).symm.trans hh.1)

end IsVertexSide

/-- **The side pushed in.** -/
noncomputable def sidePattern (h : C.IsVertexSide t) : C.Pattern :=
  runPattern h.isRunMarking

/-- A sum over the points of marks is one over the marked darts. -/
theorem sum_markPoint {tail head : Fin C.size → Prop} [DecidablePred tail] [DecidablePred head]
    (f : Point (markCount tail head) → ZMod 2) :
    ∑ p, f p = ∑ d, ((if hd : tail d then f (tailPoint hd) else 0) +
      if hd : head d then f (headPoint hd) else 0) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases ht : tail d <;> by_cases hh : head d
  all_goals simp only [dif_pos, dif_neg, ht, hh, not_false_iff, add_zero, zero_add]
  · have hc : markCount tail head d = 2 := by simp [markCount, ht, hh]
    rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (congrArg f (Point.ext_val rfl rfl))
      (congrArg f (Point.ext_val rfl (by simp [headPoint, hc])))
  · have hc : markCount tail head d = 1 := by simp [markCount, ht, hh]
    rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_one]
    exact congrArg f (Point.ext_val rfl rfl)
  · have hc : markCount tail head d = 1 := by simp [markCount, ht, hh]
    rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_one]
    exact congrArg f (Point.ext_val rfl (by simp [headPoint, hc]))
  · rw [← (finCongr (markCount_eq_zero ht hh).symm).sum_comp]
    simp

/-- Reversing along an involution carries a point near a tail to one near a head. -/
theorem reversePoint_tailPoint {tail head : Fin C.size → Prop} (f : Perm (Fin C.size))
    (hf : ∀ d, f (f d) = d) (hc : ∀ d, markCount tail head (f d) = markCount tail head d)
    {d : Fin C.size} (hne : f d ≠ d) (hd : tail d) (hfd : head (f d)) :
    reversePoint f hf hc (tailPoint hd) = headPoint hfd := by
  show (if f d = d then _ else _) = _
  rw [if_neg hne]
  refine Point.ext_val rfl ?_
  show markCount tail head d - 1 - 0 = markCount tail head (f d) - 1
  rw [hc, Nat.sub_zero]

open Classical in
/-- The dart whose tail is the chosen end of the edge of a point. -/
noncomputable def endDart (t : Fin C.size → Bool)
    (p : Point (markCount (C.SideTail t) (C.SideHead t))) : Fin C.size :=
  if C.SideTail t p.1 ∧ p.2.1 = 0 then p.1 else C.flip p.1

/-- The end of a point near a tail. -/
theorem endDart_tailPoint {d : Fin C.size} (hd : C.SideTail t d) :
    endDart t (tailPoint hd) = d :=
  if_pos ⟨hd, rfl⟩

/-- The end of a point near a head. -/
theorem endDart_headPoint {d : Fin C.size} (hd : C.SideHead t d) :
    endDart t (headPoint hd) = C.flip d :=
  if_neg fun ⟨ht, h0⟩ => by simp [headPoint, markCount, show C.SideTail t d from ht, hd] at h0

open Classical in
/-- The values added to both ends along the bands, from values on the banded darts. -/
noncomputable def bandSum (t : Fin C.size → Bool) :
    (Fin C.size → ZMod 2) →ₗ[ZMod 2] (Fin C.size → ZMod 2) :=
  { toFun := fun x d => if C.SideBand t d then
      x d + (if C.kind d = .glued then x (C.glue d) else 0) else 0
    map_add' := fun x y => funext fun d => by
      simp only [Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun a x => funext fun d => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

/-- The values at the chosen corners, of values before and after them. -/
def cornerSum (t : Fin C.size → Bool) (σ τ : Fin C.size → ZMod 2) (d : Fin C.size) : ZMod 2 :=
  if t d = true then σ (C.next.symm d) + τ d else 0

/-- The sum of values round a triangle of corners. -/
def triSum (u : Fin C.size → ZMod 2) (d : Fin C.size) : ZMod 2 :=
  u d + u (C.rot d) + u (C.rot (C.rot d))

/-- A functional of sums round triangles is a sum against its values summed round triangles. -/
theorem dual_triSum_cornerSum (f : Module.Dual (ZMod 2) (Fin C.size → ZMod 2))
    (σ τ : Fin C.size → ZMod 2) :
    let M := triSum fun d => f (fun e => if d = e then 1 else 0)
    f (triSum (cornerSum t σ τ)) =
      ∑ k, ((if t (C.next k) = true then M (C.next k) * σ k else 0) +
        if t k = true then M k * τ k else 0) := by
  classical
  intro M
  let y : Fin C.size → ZMod 2 := fun d => f (fun e => if d = e then 1 else 0)
  have hfy : ∀ u, f u = ∑ d, u d * y d := fun u => LinearMap.pi_apply_eq_sum_univ f u
  have h1 : f (triSum (cornerSum t σ τ)) = ∑ d, cornerSum t σ τ d * M d := by
    rw [hfy]
    have e₁ : ∑ d, cornerSum t σ τ (C.rot d) * y d =
        ∑ d, cornerSum t σ τ d * y (C.rot (C.rot d)) := by
      rw [← Equiv.sum_comp C.rot (fun d => cornerSum t σ τ d * y (C.rot (C.rot d)))]
      simp only [C.rot_rot_rot]
    have e₂ : ∑ d, cornerSum t σ τ (C.rot (C.rot d)) * y d =
        ∑ d, cornerSum t σ τ d * y (C.rot d) := by
      rw [← Equiv.sum_comp (C.rot * C.rot) (fun d => cornerSum t σ τ d * y (C.rot d))]
      simp only [Perm.mul_apply, C.rot_rot_rot]
    simp only [triSum, add_mul, Finset.sum_add_distrib, e₁, e₂, M, y, mul_add]
    ring
  rw [h1, Finset.sum_add_distrib]
  have e₃ : ∑ k, (if t (C.next k) = true then M (C.next k) * σ k else 0) =
      ∑ d, if t d = true then M d * σ (C.next.symm d) else 0 := by
    rw [← Equiv.sum_comp C.next (fun d => if t d = true then M d * σ (C.next.symm d) else 0)]
    simp only [Equiv.symm_apply_apply]
  rw [e₃, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [cornerSum]
  split <;> ring

namespace IsVertexSide

variable (h : C.IsVertexSide t)
include h

/-- Flipping a point near a tail gives one near a head. -/
theorem flipPoint_tailPoint {d : Fin C.size} (hd : C.SideTail t d) :
    (sidePattern h).flipPoint (tailPoint hd) =
      headPoint ((h.isRunMarking.head_flip d).2 hd) :=
  reversePoint_tailPoint _ _ _ (C.flip_ne d) hd _

/-- Gluing a point near a tail gives one near a head. -/
theorem gluePoint_tailPoint {d : Fin C.size} (hk : C.kind d = .glued) (hd : C.SideTail t d) :
    (sidePattern h).gluePoint (tailPoint hd) =
      headPoint ((h.isRunMarking.head_glue hk).2 hd) :=
  reversePoint_tailPoint _ _ _ ((C.glue_ne_iff d).2 hk) hd _

/-- The end is the same from both sides of a point. -/
theorem endDart_flipPoint (p : Point (sidePattern h).count) :
    endDart t ((sidePattern h).flipPoint p) = endDart t p := by
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · exact ((congrArg (endDart t) (h.flipPoint_tailPoint hd)).trans
      ((endDart_headPoint _).trans (C.flip_flip d))).trans (endDart_tailPoint hd).symm
  · have ht : C.SideTail t (C.flip d) := (h.isRunMarking.tail_flip d).2 hd
    have e : (sidePattern h).flipPoint (tailPoint ht) = headPoint hd :=
      (h.flipPoint_tailPoint ht).trans (headPoint_congr (C.flip_flip d) _ hd)
    exact ((congrArg (endDart t) ((congrArg (sidePattern h).flipPoint e.symm).trans
      ((sidePattern h).flipPoint_flipPoint _))).trans (endDart_tailPoint ht)).trans
      (endDart_headPoint hd).symm

/-- The end seen from the glued region is an end of the same edge at the same vertex. -/
theorem endSetoid_endDart_gluePoint (p : Point (sidePattern h).count) :
    C.endSetoid (endDart t p) (endDart t ((sidePattern h).gluePoint p)) := by
  by_cases hk : C.kind p.1 = .glued
  swap
  · rw [Pattern.gluePoint_eq_self _ hk]
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · have e := (congrArg (endDart t) (h.gluePoint_tailPoint hk hd)).trans (endDart_headPoint _)
    exact (congrArg₂ (fun u v => C.endSetoid u v) (endDart_tailPoint hd) e).mpr
      (Relation.EqvGen.rel _ _ ⟨hk, rfl⟩)
  · have hk' : C.kind (C.glue d) = .glued := (C.kind_glue d).trans hk
    have ht : C.SideTail t (C.glue d) := (h.isRunMarking.tail_glue hk).2 hd
    have e : (sidePattern h).gluePoint (tailPoint ht) = headPoint hd :=
      (h.gluePoint_tailPoint hk' ht).trans (headPoint_congr (C.glue_glue d) _ hd)
    have e' := (congrArg (endDart t) ((congrArg (sidePattern h).gluePoint e.symm).trans
      ((sidePattern h).gluePoint_gluePoint _))).trans (endDart_tailPoint ht)
    exact (congrArg₂ (fun u v => C.endSetoid u v) (endDart_headPoint hd) e').mpr
      (Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨hk', by rw [C.glue_glue]⟩))

/-- A value of corners that no correction along the bands sees is constant along the bands. -/
theorem apply_next_eq_of_sum_eq_zero {M : Fin C.size → ZMod 2}
    (hMrot : ∀ d, M (C.rot d) = M d)
    (hzero : ∀ u : Fin C.size → ZMod 2,
      ∑ k, ((if t (C.next k) = true then M (C.next k) * bandSum t u k else 0) +
        if t k = true then M k * bandSum t u k else 0) = 0)
    {k : Fin C.size} (hb : C.SideBand t k) : M (C.next k) = M k := by
  classical
  let Φ : Fin C.size → ZMod 2 := fun k =>
    if C.SideBand t k then M (C.next k) + M k else 0
  have hzero' : ∀ u : Fin C.size → ZMod 2,
      ∑ k, Φ k * (u k + if C.kind k = .glued then u (C.glue k) else 0) = 0 := by
    intro u
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hzero u)
    by_cases hb : C.SideBand t k
    · simp only [Φ, bandSum, LinearMap.coe_mk, AddHom.coe_mk, if_pos hb, hb.1, hb.2.1, if_true]
      ring
    · simp [Φ, bandSum, if_neg hb]
  have hΦglue : ∀ k, Φ k + (if C.kind k = .glued then Φ (C.glue k) else 0) = 0 := by
    intro k
    refine Eq.trans ?_ (hzero' (Pi.single k 1))
    have e₄ : ∑ j, Φ j * (if C.kind j = .glued then
        (Pi.single k (1 : ZMod 2) : Fin C.size → ZMod 2) (C.glue j) else 0) =
        if C.kind k = .glued then Φ (C.glue k) else 0 := by
      rw [← Equiv.sum_comp C.glue (fun j => Φ j * (if C.kind j = .glued then
        (Pi.single k (1 : ZMod 2) : Fin C.size → ZMod 2) (C.glue j) else 0))]
      simp only [C.glue_glue, C.kind_glue]
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
      simp [mul_ite]
    simp only [mul_add, Finset.sum_add_distrib, e₄]
    simp [Pi.single_apply]
  have hΦflip : ∀ k, Φ (C.flip k) = Φ k := fun k => by
    simp only [Φ, h.sideBand_flip, next_flip, hMrot]
    rw [next_apply, hMrot, add_comm]
  have hΦg : ∀ k, Φ (C.glue k) = Φ k := fun k => by
    by_cases hk : C.kind k = .glued
    · have := hΦglue k
      rw [if_pos hk] at this
      exact (CharTwo.add_eq_zero.1 this).symm
    · rw [C.glue_eq_self hk]
  obtain ⟨e, he, hke⟩ := hb.2.2
  have he0 : Φ e = 0 := by simpa [if_neg he] using hΦglue e
  have : Φ k = Φ e := circleSetoid_le (r := Setoid.ker Φ) (fun j => (hΦflip j).symm)
    (fun j => (hΦg j).symm) hke
  rw [he0] at this
  simp only [Φ, if_pos hb] at this
  exact CharTwo.add_eq_zero.1 this

/-- The values near the ends are corrected along the bands to sum to zero round triangles. -/
theorem exists_bandCorrection {z : Point (sidePattern h).count → ZMod 2}
    (hz : (sidePattern h).IsClosedCochain z) :
    open Classical in
    ∃ x : Fin C.size → ZMod 2,
      triSum (cornerSum t (bandSum t x) (bandSum t x)) = triSum (cornerSum t
        (fun d => if hd : C.SideHead t d then (sidePattern h).halfValue z (headPoint hd) else 0)
        fun d => if hd : C.SideTail t d then (sidePattern h).halfValue z (tailPoint hd)
          else 0) := by
  classical
  let Q := sidePattern h
  let β : Point Q.count → ZMod 2 := Q.halfValue z
  let B₀ : Fin C.size → ZMod 2 := fun d =>
    if hd : C.SideTail t d then β (tailPoint hd) else 0
  let B₁ : Fin C.size → ZMod 2 := fun d =>
    if hd : C.SideHead t d then β (headPoint hd) else 0
  let L : (Fin C.size → ZMod 2) →ₗ[ZMod 2] (Fin C.size → ZMod 2) :=
    { toFun := fun x => triSum (cornerSum t (bandSum t x) (bandSum t x))
      map_add' := fun x y => funext fun d => by
        simp only [triSum, cornerSum, map_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a x => funext fun d => by
        simp only [triSum, cornerSum, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  suffices triSum (cornerSum t B₁ B₀) ∈ LinearMap.range L from this
  by_contra hne
  obtain ⟨f, hfne, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  let y : Fin C.size → ZMod 2 := fun d => f (fun e => if d = e then 1 else 0)
  let M : Fin C.size → ZMod 2 := triSum y
  have hMrot : ∀ d, M (C.rot d) = M d := fun d => by
    simp only [M, triSum, C.rot_rot_rot]; ring
  have hsum : ∀ σ τ : Fin C.size → ZMod 2, f (triSum (cornerSum t σ τ)) =
      ∑ k, ((if t (C.next k) = true then M (C.next k) * σ k else 0) +
        if t k = true then M k * τ k else 0) := dual_triSum_cornerSum f
  have hM : ∀ k, C.SideBand t k → M (C.next k) = M k := fun k =>
    h.apply_next_eq_of_sum_eq_zero hMrot fun u =>
      (hsum (bandSum t u) (bandSum t u)).symm.trans
        ((Submodule.mem_bot _).1 (hf ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self L u)))
  have hb0 : f (triSum (cornerSum t B₁ B₀)) = ∑ p, M (endDart t p) * β p := by
    rw [hsum]
    refine Eq.trans ?_ (sum_markPoint (tail := C.SideTail t) (head := C.SideHead t)
      fun p => M (endDart t p) * β p).symm
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hd : C.SideTail t d
      · simp [B₀, hd, hd.1, endDart_tailPoint]
      · simp [B₀, hd]
    · by_cases hd : C.SideHead t d
      · simp only [B₁, dif_pos hd, hd.1, if_true, endDart_headPoint]
        rw [next_apply, hMrot]
      · simp [B₁, hd]
  have hrun : ∀ (d : Fin C.size) (hd : C.SideHead t d),
      M (endDart t (Q.arc (headPoint hd))) = M (endDart t (headPoint hd)) := by
    intro d hd
    rw [show Q.arc (headPoint hd) = _ from h.isRunMarking.markArc_headPoint hd,
      endDart_tailPoint, endDart_headPoint]
    have key : ∀ j ≤ returnTime C.next (fun e => ¬ C.SideBand t e) ⟨d, hd.2⟩,
        M ((C.next ^ (j + 1)) d) = M (C.flip d) := by
      intro j
      induction j with
      | zero => intro _; rw [zero_add, pow_one, next_apply, hMrot]
      | succ j ih =>
        intro hj
        rw [pow_succ', Perm.mul_apply,
          hM _ (not_not.1 (not_mem_of_le_returnTime (π := C.next)
            (P := fun e => ¬ C.SideBand t e) (a := ⟨d, hd.2⟩) (Nat.succ_pos j) hj)),
          ih (by omega)]
    exact key _ le_rfl
  refine hfne (hb0.trans (Pattern.IsClosedCochain.sum_mul_eq_zero Q hz
    (m := fun p => M (endDart t p)) (fun p => ?_)
    fun p => congrArg M (h.endDart_flipPoint p)))
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · have e : Q.arc (tailPoint hd) = headPoint (h.isRunMarking.head_firstReturn hd) :=
      h.isRunMarking.markArc_tailPoint hd
    have e' : Q.arc (headPoint (h.isRunMarking.head_firstReturn hd)) = tailPoint hd :=
      (congrArg Q.arc e.symm).trans (Q.arc_arc _)
    exact (congrArg (fun x => M (endDart t x)) e).trans
      ((hrun _ (h.isRunMarking.head_firstReturn hd)).symm.trans
        (congrArg (fun x => M (endDart t x)) e'))
  · exact hrun d hd

omit h in
/-- Values round a banded lake whose steps are those of corners sum to zero over the edges. -/
theorem sum_band_eq_zero {g σ τ S : Fin C.size → ZMod 2}
    (hσ : ∀ k, C.SideBand t k → σ k = S k) (hτ : ∀ k, C.SideBand t k → τ k = S k)
    (hg : ∀ k, cornerSum t σ τ k = g k + g (C.rot⁻¹ k))
    {d : Fin C.size} (hall : ∀ e ∈ C.regionDarts d, C.SideBand t e) :
    ∑ k ∈ C.regionDarts d, (g k + g (C.flip k)) = 0 := by
  classical
  have hmem : ∀ k, C.next k ∈ C.regionDarts d ↔ k ∈ C.regionDarts d := fun k => by
    simp only [mem_regionDarts]
    exact Perm.sameCycle_apply_right
  have hcorner : ∀ k ∈ C.regionDarts d,
      g (C.next k) + g (C.flip k) = S k + S (C.next k) := by
    intro k hk
    have hb := hall k hk
    have hb' := hall _ ((hmem k).2 hk)
    have := hg (C.next k)
    rw [show C.rot⁻¹ (C.next k) = C.flip k from C.rot.symm_apply_apply _] at this
    rw [← this]
    simp only [cornerSum, hb.2.1, if_true, Equiv.symm_apply_apply, hσ k hb, hτ _ hb']
  have hshift : ∀ u : Fin C.size → ZMod 2,
      ∑ k ∈ C.regionDarts d, u (C.next k) = ∑ k ∈ C.regionDarts d, u k :=
    fun u => Finset.sum_equiv C.next (fun k => (hmem k).symm) fun _ _ => rfl
  rw [Finset.sum_add_distrib, ← hshift g, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl hcorner, Finset.sum_add_distrib, hshift S,
        CharTwo.add_self_eq_zero]

/-- Along a run the value of a cochain is the change of the values at the ends. -/
theorem apply_headPoint_eq {z : Point (sidePattern h).count → ZMod 2}
    (hz : (sidePattern h).IsClosedCochain z) {σ τ G₀ : Fin C.size → ZMod 2}
    (hstep : ∀ k, t (C.next k) = true → τ (C.next k) + G₀ (C.next k) = σ k + G₀ (C.flip k))
    (hG₀band : ∀ k, C.SideBand t k → G₀ (C.flip k) = G₀ k)
    (hband : ∀ k, C.SideBand t k → τ k = σ k)
    (hτend : ∀ {k} (hk : C.SideTail t k), τ k = (sidePattern h).halfValue z (tailPoint hk))
    {d : Fin C.size} (hd : C.SideHead t d)
    (hσ : σ d = (sidePattern h).halfValue z (headPoint hd)) :
    z (headPoint hd) =
      G₀ (C.flip d) + G₀ (endDart t ((sidePattern h).arc (headPoint hd))) := by
  classical
  let Q := sidePattern h
  let β : Point Q.count → ZMod 2 := Q.halfValue z
  have harc : Q.arc (headPoint hd) = tailPoint (h.isRunMarking.tail_firstReturn hd) :=
    h.isRunMarking.markArc_headPoint hd
  have hβ := Q.halfValue_add_arc hz.arc (headPoint hd)
  rw [harc] at hβ ⊢
  rw [endDart_tailPoint, ← hβ]
  set K := returnTime C.next (fun e => ¬ C.SideBand t e) ⟨d, hd.2⟩
  have key : ∀ j ≤ K, τ ((C.next ^ (j + 1)) d) + G₀ ((C.next ^ (j + 1)) d) =
      σ d + G₀ (C.flip d) := by
    intro j
    induction j with
    | zero => intro _; rw [zero_add, pow_one]; exact hstep d hd.1
    | succ j ih =>
      intro hj
      have hb := not_not.1 (not_mem_of_le_returnTime (π := C.next)
        (P := fun e => ¬ C.SideBand t e) (a := ⟨d, hd.2⟩) (Nat.succ_pos j) hj)
      rw [pow_succ', Perm.mul_apply, hstep _ hb.2.1, ← ih (by omega), hG₀band _ hb]
      rw [hband _ hb]
  have hend := key K le_rfl
  have htl : C.SideTail t ((C.next ^ (K + 1)) d) := h.isRunMarking.tail_firstReturn hd
  rw [hτend htl, hσ] at hend
  change β (tailPoint htl) + _ = β (headPoint hd) + _ at hend
  show β _ + β _ = G₀ (C.flip d) + G₀ ((C.next ^ (K + 1)) d)
  exact (by decide : ∀ p q u v : ZMod 2, p + u = q + v → q + p = v + u) _ _ _ _ hend

omit h in
/-- Values at the ends that agree across the glued edges are values at the vertices of ends. -/
theorem apply_eq_of_endSetoid {g a : Fin C.size → ZMod 2}
    (hgend : ∀ k, C.kind k = .glued → g (C.flip (C.glue k)) = g k)
    (ha : ∀ d e, C.vertexSetoid d e → a d = a e) {u v : Fin C.size} (huv : C.endSetoid u v) :
    (g + a) u = (g + a) v := by
  classical
  induction huv with
  | rel i j hij =>
    obtain ⟨hk, rfl⟩ := hij
    simp only [Pi.add_apply, hgend i hk]
    exact congrArg (g i + ·) (ha _ _ (Setoid.trans' _ (Relation.EqvGen.rel _ _
      (Or.inr ⟨hk, rfl⟩)) (Setoid.symm' _ (vertexSetoid_rot _))))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A side pushed in is exact** when the links are discs and the bands have potentials. -/
theorem isExact_sidePattern (hlinks : C.HasDiscLinks) (hband : C.HasBandPotential t) :
    (sidePattern h).IsExact := by
  classical
  intro z hz
  let Q := sidePattern h
  let β : Point Q.count → ZMod 2 := Q.halfValue z
  let B₀ : Fin C.size → ZMod 2 := fun d =>
    if hd : C.SideTail t d then β (tailPoint hd) else 0
  let B₁ : Fin C.size → ZMod 2 := fun d =>
    if hd : C.SideHead t d then β (headPoint hd) else 0
  let S := bandSum (C := C) t
  obtain ⟨x, hx⟩ : ∃ x, triSum (cornerSum t (S x) (S x)) = triSum (cornerSum t B₁ B₀) :=
    h.exists_bandCorrection hz
  have hSglue : ∀ d, S x (C.glue d) = S x d := by
    intro d
    by_cases hk : C.kind d = .glued
    · simp only [S, bandSum, LinearMap.coe_mk, AddHom.coe_mk, h.sideBand_glue, C.glue_glue,
        C.kind_glue, hk, if_true, add_comm (x (C.glue d))]
    · rw [C.glue_eq_self hk]
  let σ : Fin C.size → ZMod 2 := S x + B₁
  let τ : Fin C.size → ZMod 2 := S x + B₀
  let z' := cornerSum t σ τ
  have hσband : ∀ k, C.SideBand t k → σ k = S x k := fun k hb => by
    simp only [σ, Pi.add_apply, show B₁ k = 0 from dif_neg fun e => e.2 hb, add_zero]
  have hτband : ∀ k, C.SideBand t k → τ k = S x k := fun k hb => by
    simp only [τ, Pi.add_apply, show B₀ k = 0 from dif_neg fun e => e.2 hb, add_zero]
  have hmirror : ∀ d, C.kind d = .glued → σ (C.glue d) = τ d := by
    intro d hk
    simp only [σ, τ, Pi.add_apply, hSglue]
    refine congrArg (S x d + ·) ?_
    by_cases hd : C.SideTail t d
    · rw [show B₁ (C.glue d) = β (headPoint ((h.isRunMarking.head_glue hk).2 hd)) from dif_pos _,
        show B₀ d = β (tailPoint hd) from dif_pos hd, ← h.gluePoint_tailPoint hk hd]
      exact Q.halfValue_gluePoint hz.glue _
    · rw [show B₁ (C.glue d) = 0 from dif_neg fun e => hd ((h.isRunMarking.head_glue hk).1 e),
        show B₀ d = 0 from dif_neg hd]
  obtain ⟨g, hgend, hg⟩ := hlinks.exists_potential (z := z') (fun d hd => by
    have hk : C.kind (C.next (C.glue d)) = .glued := kind_next_glue hd
    have hp : C.next.symm d = C.glue (C.next (C.glue d)) := by
      rw [Equiv.symm_apply_eq]
      exact (next_glue_next_glue hd).symm
    simp only [z', cornerSum, h.apply_next_glue hd, Equiv.symm_apply_apply, hmirror d hd]
    rw [hp, hmirror _ hk, add_comm]) fun d => by
    have e := congrFun hx d
    show triSum z' d = 0
    rw [show triSum z' d = triSum (cornerSum t (S x) (S x)) d + triSum (cornerSum t B₁ B₀) d by
      simp only [triSum, z', σ, τ, cornerSum, Pi.add_apply]
      split_ifs <;> ring, e, CharTwo.add_self_eq_zero]
  have hflip : ∀ k, C.kind k = .glued → g (C.glue k) = g (C.flip k) := fun k hk => by
    have := hgend (C.glue k) (by rw [C.kind_glue, hk])
    rwa [C.glue_glue, eq_comm] at this
  obtain ⟨a, ha, haw⟩ := hband (fun k => g k + g (C.flip k))
    (fun k _ => by rw [C.flip_flip, add_comm])
    (fun k _ hk => by rw [hgend k hk, hflip k hk, add_comm]) fun d _ hall =>
      sum_band_eq_zero (S := S x) hσband hτband hg hall
  let G₀ : Fin C.size → ZMod 2 := g + a
  have hG₀band : ∀ k, C.SideBand t k → G₀ (C.flip k) = G₀ k := by
    intro k hk
    have e := haw k hk
    have ea : a (C.flip k) = a (C.next k) := ha _ _ (vertexSetoid_rot _)
    simp only [G₀, Pi.add_apply, ea]
    generalize g k = u, g (C.flip k) = v, a k = c, a (C.next k) = c' at e ⊢
    revert u v c c'
    decide
  have hstep : ∀ k, t (C.next k) = true →
      τ (C.next k) + G₀ (C.next k) = σ k + G₀ (C.flip k) := by
    intro k hk
    have e := hg (C.next k)
    rw [show C.rot⁻¹ (C.next k) = C.flip k from C.rot.symm_apply_apply _] at e
    simp only [z', cornerSum, hk, if_true, Equiv.symm_apply_apply] at e
    have ea : a (C.flip k) = a (C.next k) := ha _ _ (vertexSetoid_rot _)
    simp only [G₀, Pi.add_apply, ea]
    generalize τ (C.next k) = p, σ k = q, g (C.next k) = u, g (C.flip k) = v,
      a (C.next k) = c at e ⊢
    revert p q u v c
    decide
  have hhead : ∀ (d : Fin C.size) (hd : C.SideHead t d),
      z (headPoint hd) = G₀ (C.flip d) + G₀ (endDart t (Q.arc (headPoint hd))) := fun d hd =>
    h.apply_headPoint_eq hz hstep hG₀band (fun k hb => (hτband k hb).trans (hσband k hb).symm)
      (fun {k} hk => by
        simp only [τ, S, bandSum, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, if_neg hk.2,
          zero_add]
        exact dif_pos hk) hd (by
        simp only [σ, S, bandSum, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, if_neg hd.2,
          zero_add]
        exact dif_pos hd)
  refine ⟨fun p => G₀ (endDart t p), fun p => congrArg G₀ (h.endDart_flipPoint p), fun p => ?_,
    fun p => ?_⟩
  · show G₀ _ = G₀ _
    exact (apply_eq_of_endSetoid hgend ha (h.endSetoid_endDart_gluePoint p)).symm
  · rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have harc : Q.arc (tailPoint hd) = headPoint (h.isRunMarking.head_firstReturn hd) :=
        h.isRunMarking.markArc_tailPoint hd
      have := hhead _ (h.isRunMarking.head_firstReturn hd)
      have e₁ : Q.arc (headPoint (h.isRunMarking.head_firstReturn hd)) = tailPoint hd :=
        (congrArg Q.arc harc.symm).trans (Q.arc_arc _)
      have e₂ : z (headPoint (h.isRunMarking.head_firstReturn hd)) = z (tailPoint hd) :=
        (congrArg z harc.symm).trans (hz.arc _)
      rw [← e₂, this, e₁, harc]
      simp only [endDart_headPoint]
      exact add_comm _ _
    · rw [hhead d hd]
      simp only [endDart_headPoint]
      rfl

end IsVertexSide

end NormalSurfaces.Knottedness.PatternedComplex
