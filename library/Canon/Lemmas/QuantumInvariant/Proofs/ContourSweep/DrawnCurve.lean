/-
The curves along which a link runs through its drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuantumValue.HalfTimes
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.DrawnHalves
import Mathlib.Topology.Order.Rolle

/-!
# The curves of a drawn diagram

A link runs through the halves of the segments of its drawn diagram, each at its own parameters.
Between the events of the diagram the height in the tilted plane is strictly monotone.

## Main definitions

* `GlFoam.drawnCurve`: the curves in the plane of the diagram.
* `GlFoam.HalfTimes.times`: the parameters of the events.

## Main results

* `GlFoam.HalfTimes.drawnCurve_eq_drawnCurve`: the curves meet only at crossings.
* `GlFoam.HalfTimes.not_isLocalExtr`: the height has no extremum between events.
-/

noncomputable section

namespace GlFoam

open FoamCat Set
open scoped Manifold Topology

section Monotone

variable {f : ℝ → ℝ} {a b c t : ℝ}

/-- A function that is strictly monotone on both sides of a point has no extremum there. -/
theorem not_isLocalExtr_of_strictMonoOn (ha : a < t) (hb : t < b)
    (h₁ : StrictMonoOn (fun s => c * f s) (Icc a t))
    (h₂ : StrictMonoOn (fun s => c * f s) (Icc t b)) : ¬ IsLocalExtr f t := by
  intro h
  have key : ∀ {p : ℝ → Prop}, (∀ᶠ s in 𝓝 t, p s) → (∃ s, p s ∧ c * f s < c * f t) ∧
      ∃ s, p s ∧ c * f t < c * f s := fun {p} hp => by
    obtain ⟨s, hs, hs'⟩ := ((hp.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ha)).exists
    obtain ⟨u, hu, hu'⟩ := ((hp.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hb)).exists
    exact ⟨⟨s, hs, h₁ (Ioo_subset_Icc_self hs') (right_mem_Icc.2 ha.le) hs'.2⟩,
      u, hu, h₂ (left_mem_Icc.2 hb.le) (Ioo_subset_Icc_self hu') hu'.1⟩
  rcases h with h | h <;> obtain ⟨⟨s, hs, hs'⟩, u, hu, hu'⟩ := key h <;>
    rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left hs hc).not_gt hs'
  · exact (mul_le_mul_of_nonpos_left hu hc).not_gt hu'
  · exact (mul_le_mul_of_nonneg_left hu hc).not_gt hu'
  · exact (mul_le_mul_of_nonpos_left hs hc).not_gt hs'

end Monotone

variable {D : DrawnDiagram} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

variable (L h) in
/-- The curves in the plane of a diagram along which a link runs. -/
def drawnCurve (i : Fin n) (t : ℝ) : ℝ × ℝ := h.symm (planeProj (L i (2 * Real.pi * t)))

theorem continuous_drawnCurve (i : Fin n) : Continuous (drawnCurve L h i) := by
  have h₁ : Continuous planeProj := by unfold planeProj; fun_prop
  exact h.symm.continuous.comp (h₁.comp ((L.contMDiff i).continuous.comp
    (continuous_const.mul continuous_id)))

theorem drawnCurve_add_int (i : Fin n) (t : ℝ) (z : ℤ) :
    drawnCurve L h i (t + z) = drawnCurve L h i t := by
  have e : 2 * Real.pi * (t + z) = 2 * Real.pi * t + z * (2 * Real.pi) := by ring
  rw [drawnCurve, e, ((L.periodic i).int_mul z) _, drawnCurve]

namespace HalfTimes

variable (S : HalfTimes D L h) {ε : ℝ} {i j : Fin n} {s t : ℝ} {x y : Fin D.numEdges × Bool}

theorem drawnCurve_eq (z : ℤ) (ht : t ∈ Icc (S.start x + z) (S.stop x + z)) :
    drawnCurve L h (S.comp x.1) t =
      AffineMap.lineMap (D.halfTail x) (D.halfHead x) (S.part x (t - z)) := by
  have ht' : t - z ∈ Icc (S.start x) (S.stop x) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e := drawnCurve_add_int (L := L) (h := h) (S.comp x.1) (t - z) z
  rw [sub_add_cancel] at e
  rw [e, drawnCurve, S.planeProj_eq x _ ht', h.symm_apply_apply]

/-- At every parameter the link runs through one half. -/
theorem exists_half (i : Fin n) (t : ℝ) : ∃ x, S.comp x.1 = i ∧ ∃ z : ℤ,
    t ∈ Ico (S.start x + z) (S.stop x + z) := by
  obtain ⟨x, ⟨hx, z, hz⟩, -⟩ := S.existsUnique_half i t
  refine ⟨x, hx, -z, ?_⟩
  push_cast
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem eq_of_mem_Ico (hxy : S.comp x.1 = S.comp y.1) {z z' : ℤ}
    (hx : t ∈ Ico (S.start x + z) (S.stop x + z)) (hy : t ∈ Ico (S.start y + z') (S.stop y + z')) :
    x = y :=
  (S.existsUnique_half (S.comp x.1) t).unique
    ⟨rfl, -z, by push_cast; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    ⟨hxy.symm, -z', by push_cast; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

/-- The height is strictly monotone on every half. -/
theorem strictMonoOn_half (hx : tilt ε (D.dir x.1) ≠ 0) (z : ℤ) :
    StrictMonoOn (fun t => tilt ε (D.dir x.1) * tilt ε (drawnCurve L h (S.comp x.1) t))
      (Icc (S.start x + z) (S.stop x + z)) := by
  obtain ⟨r, hr, e⟩ := D.exists_halfHead_sub x
  have key : ∀ t ∈ Icc (S.start x + z) (S.stop x + z), tilt ε (D.dir x.1) *
      tilt ε (drawnCurve L h (S.comp x.1) t) = tilt ε (D.dir x.1) * tilt ε (D.halfTail x) +
        S.part x (t - z) * (r * (tilt ε (D.dir x.1) * tilt ε (D.dir x.1))) := fun t ht => by
    rw [S.drawnCurve_eq z ht, AffineMap.lineMap_apply, vsub_eq_sub, e, vadd_eq_add, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  intro t ht u hu htu
  have h₁ : S.part x (t - z) < S.part x (u - z) := S.strictMonoOn_part x
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith)
  have h₂ : 0 < r * (tilt ε (D.dir x.1) * tilt ε (D.dir x.1)) :=
    mul_pos hr (mul_self_pos.2 hx)
  beta_reduce
  rw [key t ht, key u hu]
  nlinarith

variable (i) in
/-- The parameters of the events of a component. -/
def times : Set ℝ := {t | ∃ x, D.IsEvent x ∧ S.comp x.1 = i ∧ ∃ z : ℤ, t = S.start x + z}

/-- **The height has no extremum between events.** -/
theorem not_isLocalExtr (hε : D.IsTilt ε) (ht : t ∉ S.times i) :
    ¬ IsLocalExtr (fun t => tilt ε (drawnCurve L h i t)) t := by
  have h0 : ∀ e, tilt ε (D.dir e) ≠ 0 := fun e => by
    by_cases he : PointsDown (D.dir e)
    exacts [((hε e).1 he).ne, ((hε e).2 he).ne']
  obtain ⟨x, rfl, z, hz⟩ := S.exists_half i t
  have hx := S.strictMonoOn_half (h0 x.1) z
  rcases hz.1.lt_or_eq with hlt | heq
  · exact not_isLocalExtr_of_strictMonoOn hlt hz.2 (hx.mono (Icc_subset_Icc_right hz.2.le))
      (hx.mono (Icc_subset_Icc_left hlt.le))
  · obtain ⟨y, hyx, hy⟩ := D.exists_nextHalf_eq x
    replace hy := hy fun hx => ht ⟨x, hx, rfl, z, heq.symm⟩
    have hc : S.comp y.1 = S.comp x.1 := by
      obtain ⟨e, b⟩ := y
      subst hyx
      cases b
      exacts [rfl, (S.comp_succEdge e).symm]
    obtain ⟨w, hw⟩ := S.start_nextHalf y
    rw [hyx] at hw
    have e : S.stop y + ((z + w : ℤ) : ℝ) = t := by
      rw [← heq, hw]; push_cast; ring
    have hy' := S.strictMonoOn_half (h0 y.1) (z + w)
    rw [e, hc] at hy'
    have hpos : 0 < tilt ε (D.dir x.1) / tilt ε (D.dir y.1) := by
      by_cases hd : PointsDown (D.dir x.1)
      · exact div_pos_of_neg_of_neg ((hε _).1 hd) ((hε _).1 (hy.2 hd))
      · exact div_pos ((hε _).2 hd) ((hε _).2 fun h => hd (hy.1 h))
    have hy'' : StrictMonoOn (fun t => tilt ε (D.dir x.1) * tilt ε (drawnCurve L h (S.comp x.1) t))
        (Icc (S.start y + ((z + w : ℤ) : ℝ)) t) := fun a ha b hb hab => by
      have := mul_lt_mul_of_pos_left (hy' ha hb hab) hpos
      simpa only [← mul_assoc, div_mul_cancel₀ _ (h0 y.1)] using this
    refine not_isLocalExtr_of_strictMonoOn (by linarith [S.start_lt_stop y]) hz.2 hy'' ?_
    rw [← heq] at hz ⊢
    exact hx

/-- The height takes no value twice between two events. -/
theorem injOn_tilt (hε : D.IsTilt ε) (hst : ∀ u ∈ Ioo s t, u ∉ S.times i) :
    InjOn (fun t => tilt ε (drawnCurve L h i t)) (Icc s t) := by
  have key : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a < b →
      tilt ε (drawnCurve L h i a) ≠ tilt ε (drawnCurve L h i b) := fun a ha b hb hab e => by
    obtain ⟨u, hu, h'⟩ := exists_isLocalExtr_Ioo hab
      ((continuous_tilt ε).comp (continuous_drawnCurve i)).continuousOn e
    exact S.not_isLocalExtr hε (hst u ⟨ha.1.trans_lt hu.1, hu.2.trans_le hb.2⟩) h'
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  exacts [absurd hab (key a ha b hb h), h, absurd hab.symm (key b hb a ha h)]

/-- Every component has an event. -/
theorem times_nonempty (i : Fin n) : (S.times i).Nonempty := by
  obtain ⟨ε, hε⟩ := D.exists_isTilt
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  refine zero_ne_one ((S.injOn_tilt (i := i) (s := 0) (t := 1) hε fun u _ => by simp [h0])
    (by simp) (by simp) (congrArg (tilt ε) ?_))
  simpa using (drawnCurve_add_int (L := L) (h := h) i 0 1).symm

/-- The part of a half that has been run through is not all of it before its end. -/
theorem part_mem_Ico {z : ℤ} (ht : t ∈ Ico (S.start x + z) (S.stop x + z)) :
    S.part x (t - z) ∈ Ico (0 : ℝ) 1 := by
  have h₁ : t - z ∈ Icc (S.start x) (S.stop x) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨S.part_start x ▸ (S.strictMonoOn_part x).monotoneOn
      (left_mem_Icc.2 (S.start_lt_stop x).le) h₁ h₁.1,
    S.part_stop x ▸ S.strictMonoOn_part x h₁ (right_mem_Icc.2 (S.start_lt_stop x).le)
      (by linarith [ht.2])⟩

/-- The parameter on a half is determined by the part that has been run through. -/
theorem eq_add_of_part_eq {z : ℤ} (hs : s ∈ Ico (S.start x + z) (S.stop x + z))
    (ht : t ∈ Icc (S.start x) (S.stop x)) (h : S.part x (s - z) = S.part x t) : s = t + z := by
  have := (S.strictMonoOn_part x).injOn ⟨by linarith [hs.1], by linarith [hs.2]⟩ ht h
  linarith

/-- **The curves of a diagram meet only at crossings.** -/
theorem drawnCurve_eq_drawnCurve (hst : drawnCurve L h i s = drawnCurve L h j t) :
    (i = j ∧ ∃ z : ℤ, s = t + z) ∨ ∃ q q' : Fin D.numCrossings × Bool, q.1 = q'.1 ∧ q.2 ≠ q'.2 ∧
      (S.comp (D.branch q) = i ∧ ∃ z : ℤ, s = S.start (D.branch q, true) + z) ∧
      S.comp (D.branch q') = j ∧ ∃ z : ℤ, t = S.start (D.branch q', true) + z := by
  obtain ⟨⟨e, b⟩, rfl, z, hz⟩ := S.exists_half i s
  obtain ⟨⟨e', b'⟩, rfl, z', hz'⟩ := S.exists_half j t
  have ha := S.part_mem_Ico hz
  have ha' := S.part_mem_Ico hz'
  rw [S.drawnCurve_eq (x := (e, b)) z (Ico_subset_Icc_self hz),
    S.drawnCurve_eq (x := (e', b')) z' (Ico_subset_Icc_self hz')] at hst
  by_cases hee : e = e'
  · subst hee
    obtain ⟨rfl, hp⟩ := D.eq_of_lineMap_eq ha ha' hst
    refine .inl ⟨rfl, z - z', ?_⟩
    have := S.eq_add_of_part_eq hz ⟨by linarith [hz'.1], by linarith [hz'.2]⟩ hp
    push_cast
    linarith
  · obtain ⟨⟨q, q', hq, hq', rfl, rfl⟩, ⟨rfl, h₀⟩, rfl, h₀'⟩ :=
      D.exists_branch_of_lineMap_eq hee ha ha' hst
    exact .inr ⟨q, q', hq, hq', ⟨rfl, z, S.eq_add_of_part_eq hz
      (left_mem_Icc.2 (S.start_lt_stop _).le) (h₀.trans (S.part_start _).symm)⟩, rfl, z',
      S.eq_add_of_part_eq hz' (left_mem_Icc.2 (S.start_lt_stop _).le)
        (h₀'.trans (S.part_start _).symm)⟩

/-- A piece of a half is a piece of its segment. -/
theorem exists_piece {z : ℤ} (hst : s < t) (hs : S.start x + z ≤ s) (ht : t ≤ S.stop x + z) :
    ∃ η : ℝ, 0 < η ∧ drawnCurve L h (S.comp x.1) t =
        drawnCurve L h (S.comp x.1) s + η • D.dir x.1 ∧
      ∀ r ∈ Icc 0 η, ∃ u ∈ Icc s t, drawnCurve L h (S.comp x.1) u =
        drawnCurve L h (S.comp x.1) s + r • D.dir x.1 := by
  obtain ⟨r, hr, e⟩ := D.exists_halfHead_sub x
  have hsub : ∀ u ∈ Icc s t, u - z ∈ Icc (S.start x) (S.stop x) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcurve : ∀ u ∈ Icc s t, drawnCurve L h (S.comp x.1) u =
      drawnCurve L h (S.comp x.1) s + ((S.part x (u - z) - S.part x (s - z)) * r) • D.dir x.1 :=
    fun u hu => by
      rw [S.drawnCurve_eq z ⟨hs.trans hu.1, hu.2.trans ht⟩,
        S.drawnCurve_eq z ⟨hs, hst.le.trans ht⟩, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        vsub_eq_sub, e, vadd_eq_add, vadd_eq_add]
      module
  have hlt : S.part x (s - z) < S.part x (t - z) := S.strictMonoOn_part x
    (hsub s (left_mem_Icc.2 hst.le)) (hsub t (right_mem_Icc.2 hst.le)) (by linarith)
  refine ⟨_, mul_pos (sub_pos.2 hlt) hr, hcurve t (right_mem_Icc.2 hst.le), fun q hq => ?_⟩
  have hc : ContinuousOn (fun u : ℝ => S.part x (u - z)) (Icc s t) :=
    (S.continuousOn_part x).comp (continuous_id.sub continuous_const).continuousOn hsub
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hst.le hc
    (show q / r + S.part x (s - z) ∈ Icc _ _ from
      ⟨by linarith [div_nonneg hq.1 hr.le], by linarith [(div_le_iff₀ hr).2 hq.2]⟩)
  refine ⟨u, hu, (hcurve u hu).trans ?_⟩
  beta_reduce at hu'
  rw [hu', add_sub_cancel_right, div_mul_cancel₀ _ hr.ne']

/-- Where a half starts the curve runs along its segment. -/
theorem exists_piece_start {z : ℤ} (hst : s < t) (hs : s = S.start x + z) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Icc 0 η, ∃ u ∈ Icc s t, drawnCurve L h (S.comp x.1) u =
      drawnCurve L h (S.comp x.1) s + r • D.dir x.1 := by
  obtain ⟨η, hη, -, H⟩ := S.exists_piece (t := min t (S.stop x + z)) (z := z)
    (lt_min hst (by linarith [S.start_lt_stop x])) hs.ge (min_le_right _ _)
  exact ⟨η, hη, fun r hr => let ⟨u, hu, e⟩ := H r hr; ⟨u, ⟨hu.1, hu.2.trans (min_le_left _ _)⟩, e⟩⟩

/-- Where a half ends the curve runs along its segment. -/
theorem exists_piece_stop {z : ℤ} (hst : s < t) (ht : t = S.stop x + z) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Icc 0 η, ∃ u ∈ Icc s t, drawnCurve L h (S.comp x.1) u =
      drawnCurve L h (S.comp x.1) t + r • -D.dir x.1 := by
  obtain ⟨η, hη, e, H⟩ := S.exists_piece (s := max s (S.start x + z)) (z := z)
    (max_lt hst (by linarith [S.start_lt_stop x])) (le_max_right _ _) ht.le
  refine ⟨η, hη, fun r hr => ?_⟩
  obtain ⟨u, hu, e'⟩ := H (η - r) ⟨sub_nonneg.2 hr.2, by linarith [hr.1]⟩
  refine ⟨u, ⟨(le_max_left _ _).trans hu.1, hu.2⟩, ?_⟩
  rw [e', e]
  module

/-- Between two events the height is strictly monotone, in the direction of every segment with a
piece there. -/
theorem strictMonoOn_of_piece (hε : D.IsTilt ε)
    (hev : ∀ u ∈ Ioo s t, u ∉ S.times i) {e : Fin D.numEdges} {u v r : ℝ} (hu : u ∈ Icc s t)
    (hv : v ∈ Icc s t) (huv : u < v) (hr : 0 < r)
    (h' : drawnCurve L h i v = drawnCurve L h i u + r • D.dir e) :
    StrictMonoOn (fun t => tilt ε (D.dir e) * tilt ε (drawnCurve L h i t)) (Icc s t) := by
  have h0 : tilt ε (D.dir e) ≠ 0 := by
    by_cases he : PointsDown (D.dir e)
    exacts [((hε e).1 he).ne, ((hε e).2 he).ne']
  refine (ContinuousOn.strictMonoOn_of_injOn_Icc' (hu.1.trans hu.2)
    (continuous_const.mul ((continuous_tilt ε).comp (continuous_drawnCurve i))).continuousOn
      fun a ha b hb hab => S.injOn_tilt hε hev ha hb (mul_left_cancel₀ h0 hab)).resolve_right
        fun h₁ => (h₁ hu hv huv).not_gt ?_
  change tilt ε _ * tilt ε (drawnCurve L h i u) < tilt ε _ * tilt ε (drawnCurve L h i v)
  rw [h', map_add, map_smul, smul_eq_mul]
  nlinarith [mul_pos hr (mul_self_pos.2 h0)]

end HalfTimes

end GlFoam

end
