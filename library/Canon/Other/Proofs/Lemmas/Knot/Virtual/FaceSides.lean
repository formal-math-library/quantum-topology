import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowSides
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Basic

/-!
# One region along each face of paired points

When paired points are placed in order on the projection of a link, the crossings at their double
points with the signs of those, each end of an edge has a region beside it, and the face
permutation keeps the region. So the ends of one face all border one component of the complement
of the projection.

## Main definitions

* `Canon.SurfaceLink.endRegion`: the region of an end.
* `Canon.SurfaceLink.IsPlacing`: paired points placed on the projection.

## Main results

* `Canon.SurfaceLink.IsPlacing.endRegion_face`,
  `Canon.SurfaceLink.IsPlacing.endRegion_eq_of_sameCycle`;
* `Canon.SurfaceLink.endRegion_eq_sideRegion`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon.SurfaceLink

variable {S : ClosedOrientedManifold 2} (L : SurfaceLink S)

/-- The sides do not change when a whole number is added to the parameter. -/
theorem sideRegion_add_int (i : Fin L.numComponents) (t : ℝ) (k : ℤ) (left : Bool) :
    L.sideRegion i (t + k) left = L.sideRegion i t left := by
  unfold sideRegion IsLeaving
  rw [L.shadow_add_int, L.shadowVelocity_add_int]

/-- The region on a side just after a parameter, or just before it. -/
def edgeRegion (i : Fin L.numComponents) (t : ℝ) (after left : Bool) : Set S.carrier :=
  {y | ∀ᶠ x in if after then 𝓝[>] t else 𝓝[<] t, y ∈ L.sideRegion i x left}

/-- The regions beside a parameter depend on it modulo the whole numbers only. -/
theorem edgeRegion_eq_of_sameParam {p q : Fin L.numComponents × ℝ} (h : SameParam p q)
    (after left : Bool) : L.edgeRegion p.1 p.2 after left = L.edgeRegion q.1 q.2 after left := by
  suffices key : ∀ {i : Fin L.numComponents} {t : ℝ} (k : ℤ),
      L.edgeRegion i t after left ⊆ L.edgeRegion i (t + k) after left by
    obtain ⟨hi, k, hk⟩ := h
    rw [← hi, hk]
    refine (key k).antisymm (Subset.trans (key (-k)) (Eq.subset ?_))
    simp
  intro i t k y hy
  have hcont : Tendsto (fun x : ℝ => x + (-k : ℤ)) (𝓝 (t + k)) (𝓝 t) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hev : ∀ᶠ x in if after then 𝓝[>] (t + k) else 𝓝[<] (t + k),
      y ∈ L.sideRegion i (x + (-k : ℤ)) left := by
    cases after
    · exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcont.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun x hx => by
          simp only [mem_Iio, Int.cast_neg] at hx ⊢; linarith)).eventually hy
    · exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcont.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun x hx => by
          simp only [mem_Ioi, Int.cast_neg] at hx ⊢; linarith)).eventually hy
  exact hev.mono fun x hx => by rwa [L.sideRegion_add_int] at hx

/-- The region of an end of paired points at the places `v`: beside the edge that leaves the
point, on its right, or beside the one that enters it, on its left. It is the side that is on the
right on the way to the other end of the edge. -/
def endRegion {Q : Type*} (v : Q → Fin L.numComponents × ℝ) (s : Q × Bool) : Set S.carrier :=
  L.edgeRegion (v s.1).1 (v s.1).2 s.2 (!s.2)

/-- Paired points are placed on the projection: each is followed along its component by the next
one with no double point between them, the points on no crossing lie at no double point, and mates
lie over one point, the signs of the crossings being those of the surface. -/
structure IsPlacing {Q : Type*} (A : PairedPoints Q) (τ : Equiv.Perm Q)
    (v : Q → Fin L.numComponents × ℝ) : Prop where
  next : ∀ q, (v (τ q)).1 = (v q).1 ∧ ∃ δ : ℝ, 0 < δ ∧
    (∃ k : ℤ, (v q).2 + δ = (v (τ q)).2 + k) ∧
    ∀ u ∈ Ioo (v q).2 ((v q).2 + δ), ¬L.IsDoublePoint ((v q).1, u)
  not_isDoublePoint : ∀ q, A.mate q = q → ¬L.IsDoublePoint (v q)
  shadow_mate : ∀ q, A.mate q ≠ q →
    L.shadow (v (A.mate q)).1 (v (A.mate q)).2 = L.shadow (v q).1 (v q).2
  positive_iff : ∀ q, A.mate q ≠ q →
    (IsPositiveFrame (S.orientation.orient (L.shadow (v q).1 (v q).2))
      (planeFrame (L.shadowVelocity (v q).1 (v q).2)
        (L.shadowVelocity (v (A.mate q)).1 (v (A.mate q)).2)) ↔ A.flips q = false)

variable {L} (hL : L.IsGeneric)

include hL

/-- The region beside an interval without double points, seen from its left end. -/
theorem edgeRegion_eq_right {i : Fin L.numComponents} {t ε : ℝ}
    (hnd : ∀ u ∈ Ioo t (t + ε), ¬L.IsDoublePoint (i, u)) (left : Bool) {x : ℝ}
    (hx : x ∈ Ioo t (t + ε)) :
    L.edgeRegion i t true left = L.sideRegion i x left := by
  have hev : ∀ᶠ u in 𝓝[>] t, L.sideRegion i u left = L.sideRegion i x left := by
    filter_upwards [Ioo_mem_nhdsGT (hx.1.trans hx.2)] with u hu
    exact sideRegion_eq_of_noDoublePoint hL isPreconnected_Ioo hnd hu hx left
  ext y
  exact (eventually_congr (hev.mono fun u hu => by rw [hu])).trans eventually_const

/-- The region beside an interval without double points, seen from its right end. -/
theorem edgeRegion_eq_left {i : Fin L.numComponents} {t ε : ℝ}
    (hnd : ∀ u ∈ Ioo (t - ε) t, ¬L.IsDoublePoint (i, u)) (left : Bool) {x : ℝ}
    (hx : x ∈ Ioo (t - ε) t) :
    L.edgeRegion i t false left = L.sideRegion i x left := by
  have hev : ∀ᶠ u in 𝓝[<] t, L.sideRegion i u left = L.sideRegion i x left := by
    filter_upwards [Ioo_mem_nhdsLT (hx.1.trans hx.2)] with u hu
    exact sideRegion_eq_of_noDoublePoint hL isPreconnected_Ioo hnd hu hx left
  ext y
  exact (eventually_congr (hev.mono fun u hu => by rw [hu])).trans eventually_const

/-- At a parameter that is no double point the regions just before and just after are those at
it. -/
theorem edgeRegion_eq_sideRegion {i : Fin L.numComponents} {t : ℝ}
    (hnd : ¬L.IsDoublePoint (i, t)) (after left : Bool) :
    L.edgeRegion i t after left = L.sideRegion i t left := by
  obtain ⟨δ, hδ, y, -, -, hy⟩ := exists_sideRegion_near hL hnd left
  have h₀ := hy 0 (by simpa using hδ)
  rw [add_zero] at h₀
  have hev : ∀ᶠ u in 𝓝 t, L.sideRegion i u left = L.sideRegion i t left := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
    have h := hy (u - t) (by simpa [Real.dist_eq] using hu)
    rw [add_sub_cancel] at h
    rw [h, h₀]
  ext z
  cases after
  · exact (eventually_congr
      ((hev.filter_mono nhdsWithin_le_nhds).mono fun u hu => by rw [hu])).trans eventually_const
  · exact (eventually_congr
      ((hev.filter_mono nhdsWithin_le_nhds).mono fun u hu => by rw [hu])).trans eventually_const

/-- The two ends at a point on no crossing have the regions on the two sides at its place. -/
theorem endRegion_eq_sideRegion {Q : Type*} {v : Q → Fin L.numComponents × ℝ} {q : Q}
    (hnd : ¬L.IsDoublePoint (v q)) (o : Bool) :
    L.endRegion v (q, o) = L.sideRegion (v q).1 (v q).2 (!o) :=
  edgeRegion_eq_sideRegion hL hnd o (!o)

namespace IsPlacing

variable {Q : Type*} {A : PairedPoints Q} {τ : Equiv.Perm Q}
  {v : Q → Fin L.numComponents × ℝ} (hv : L.IsPlacing A τ v)

include hv

omit hL in
/-- Each point is preceded by an interval without double points. -/
theorem exists_before (q : Q) : ∃ ε > 0,
    ∀ u ∈ Ioo ((v q).2 - ε) (v q).2, ¬L.IsDoublePoint ((v q).1, u) := by
  obtain ⟨hc, δ, hδ, ⟨k, hk⟩, hfree⟩ := hv.next (τ.symm q)
  rw [τ.apply_symm_apply] at hc hk
  refine ⟨δ, hδ, fun u hu hd => hfree (u + k) ⟨by linarith [hu.1], by linarith [hu.2]⟩ ?_⟩
  rw [← hc]
  exact L.isDoublePoint_congr (p := ((v q).1, u)) ⟨rfl, k, rfl⟩ hd

/-- The region beside an edge is the same from either of its ends. -/
theorem edgeRegion_next (q : Q) (left : Bool) :
    L.edgeRegion (v (τ q)).1 (v (τ q)).2 false left =
      L.edgeRegion (v q).1 (v q).2 true left := by
  obtain ⟨hc, δ, hδ, ⟨k, hk⟩, hfree⟩ := hv.next q
  rw [edgeRegion_eq_right hL hfree left (x := (v q).2 + δ / 2)
      ⟨by linarith, by linarith⟩,
    edgeRegion_eq_left hL (ε := δ) ?_ left (x := (v (τ q)).2 - δ / 2)
      ⟨by linarith, by linarith⟩, hc, ← L.sideRegion_add_int (v q).1 ((v (τ q)).2 - δ / 2) k,
    show (v (τ q)).2 - δ / 2 + k = (v q).2 + δ / 2 by linarith]
  intro u hu hd
  refine hfree (u + k) ⟨by linarith [hu.1], by linarith [hu.2]⟩ ?_
  rw [← hc]
  exact L.isDoublePoint_congr (p := ((v (τ q)).1, u)) ⟨rfl, k, rfl⟩ hd

/-- At a crossing with a positive pair of strands each of the four regions has its two names. -/
theorem edgeRegion_corner {p m : Q}
    (hsh : L.shadow (v p).1 (v p).2 = L.shadow (v m).1 (v m).2)
    (hpos : IsPositiveFrame (S.orientation.orient (L.shadow (v p).1 (v p).2))
      (planeFrame (L.shadowVelocity (v p).1 (v p).2) (L.shadowVelocity (v m).1 (v m).2)))
    (s s' : Bool) :
    L.edgeRegion (v p).1 (v p).2 s s' = L.edgeRegion (v m).1 (v m).2 s' (!s) := by
  obtain ⟨δ, hδ, hcorner⟩ := exists_sideRegion_corner hL hsh hpos
  have key : ∀ (q : Q) (after left : Bool), ∃ ε > 0, ∀ x ∈ Ioo 0 ε,
      L.edgeRegion (v q).1 (v q).2 after left =
        L.sideRegion (v q).1 ((v q).2 + sideSign after * x) left := fun q after left => by
    cases after
    · obtain ⟨ε, hε, hfree⟩ := exists_before hv q
      refine ⟨ε, hε, fun x hx => ?_⟩
      rw [show sideSign false * x = -x by simp [sideSign], ← sub_eq_add_neg]
      exact edgeRegion_eq_left hL hfree left ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · obtain ⟨-, ε, hε, -, hfree⟩ := hv.next q
      refine ⟨ε, hε, fun x hx => ?_⟩
      rw [show sideSign true * x = x by simp [sideSign]]
      exact edgeRegion_eq_right hL hfree left ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ε, hε, hp⟩ := key p s s'
  obtain ⟨ε', hε', hm⟩ := key m s' (!s)
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 (lt_min hδ (lt_min hε hε'))
  simp only [mem_Ioo, lt_min_iff] at hx
  rw [hp x ⟨hx.1, hx.2.2.1⟩, hm x ⟨hx.1, hx.2.2.2⟩]
  exact hcorner s s' x ⟨hx.1, hx.2.1⟩ x ⟨hx.1, hx.2.1⟩

/-- Turned, an end is beside the region that was on its other side. -/
theorem endRegion_turn (p : Q × Bool) :
    L.endRegion v (A.turn p) = L.edgeRegion (v p.1).1 (v p.1).2 p.2 p.2 := by
  obtain ⟨p, o⟩ := p
  by_cases hm : A.mate p = p
  · have hnd := hv.not_isDoublePoint p hm
    simp only [PairedPoints.turn, if_pos hm, endRegion, Bool.not_not]
    rw [edgeRegion_eq_sideRegion hL hnd, edgeRegion_eq_sideRegion hL hnd]
  simp only [PairedPoints.turn, if_neg hm, endRegion]
  cases hf : A.flips p
  · rw [Bool.xor_false, edgeRegion_corner hL hv (hv.shadow_mate p hm).symm
      ((hv.positive_iff p hm).2 hf) o o]
  · have hm' : A.mate (A.mate p) ≠ A.mate p := A.mate_ne_iff.2 hm
    have hf' : A.flips (A.mate p) = false := by rw [A.flips_mate hm, hf]; rfl
    have h := (hv.positive_iff _ hm').2 hf'
    rw [A.mate_mate] at h
    rw [edgeRegion_corner hL hv (hv.shadow_mate p hm) h (xor o true) (!xor o true)]
    cases o <;> rfl

/-- The face permutation keeps the region of an end. -/
theorem endRegion_face (s : Q × Bool) :
    L.endRegion v (A.face τ s) = L.endRegion v s := by
  rw [PairedPoints.face_apply, endRegion_turn hL hv]
  obtain ⟨q, _ | _⟩ := s
  · have h := edgeRegion_next hL hv (τ.symm q) true
    rw [τ.apply_symm_apply] at h
    exact h.symm
  · exact edgeRegion_next hL hv q false

/-- Ends of one face have one region. -/
theorem endRegion_eq_of_sameCycle [Finite Q] {X Y : Q × Bool}
    (h : (A.face τ).SameCycle X Y) : L.endRegion v X = L.endRegion v Y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, endRegion_face hL hv]
    exact ih ((Equiv.Perm.sameCycle_pow_right).2 (Equiv.Perm.SameCycle.refl _ _))

end IsPlacing

end Canon.SurfaceLink

end
