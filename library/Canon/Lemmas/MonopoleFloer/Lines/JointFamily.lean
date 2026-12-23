/-
Forms and equations on joined lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Cores
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.NeckFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.FormSums

/-!
# Forms and equations on joined lines

A line which is joined from two others has their equations on its halves.  A self-dual form on it
consists of forms on both lines if its support avoids the neck.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.isFormRange_forms`: forms on both lines.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.middle_term`: the perturbation on the neck.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.equation_term`: the equations on the halves.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.disjoint_middle_endTerm`: the neck and the
  outer ends.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.exists_family`: families of equations with
  weights on the neck.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter
open Real (smoothTransition)
open FurtherProofs.PropertyP (lateTime_lt_iff lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D' f f'}

theorem ends_inl {p : ℝ × D.Slice} (hp : p.1 < 0) :
    (V.ends.map (.inl ()) p).1 = V.start - 20 + p.1 :=
  (congrArg Prod.fst (V.map_inl (p.1 + -1 * 20) p.2 (by linarith))).trans
    (show V.start + (p.1 + -1 * 20) = V.start - 20 + p.1 by ring)

theorem ends_inr {p : ℝ × D'.Slice} (hp : 0 < p.1) :
    (V.ends.map (.inr ()) p).1 = V.stop + 20 + p.1 :=
  (congrArg Prod.fst (V.map_inr (p.1 + 1 * 20) p.2 (by linarith))).trans
    (show V.stop + (p.1 + 1 * 20) = V.stop + 20 + p.1 by ring)

theorem mem_source_inl {p : ℝ × D.Slice} : p ∈ (V.ends.map (.inl ())).source ↔ p.1 < 0 :=
  (V.ends.mem_source_map (.inl ()) p).trans
    (show 0 < -1 * p.1 ↔ p.1 < 0 by rw [neg_one_mul, neg_pos])

theorem mem_source_inr {p : ℝ × D'.Slice} : p ∈ (V.ends.map (.inr ())).source ↔ 0 < p.1 :=
  (V.ends.mem_source_map (.inr ()) p).trans (show 0 < 1 * p.1 ↔ 0 < p.1 by rw [one_mul])

section Half

variable {T T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {S : SpincBundle T}
  {S' : SpincBundle T'} {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)}

/-- A self-dual form which is zero on a half off the part between the cylinders. -/
private theorem eventually_exists_mem {B : Set (ℝ × Y → PairSpace)}
    (hB : V.bundle.IsFormRange V.core B) (hj : V.bundle.minus.IsIdentification S.minus j)
    (hV : V.core ⊆ j.source) {η : ℝ × Y → PairSpace} (hη : S.IsForm η)
    (h0 : ∀ x ∈ j.source, x ∉ V.core → η (j x) = 0) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∃ ζ ∈ B, ∀ x ∈ j.source, (c • η) (j x) = ζ x := by
  have := f.toHomeomorph.t2Space
  have := f.toHomeomorph.compactSpace
  have hK := V.isCompact_core
  have h1 : ∀ x ∉ V.core, j.source.indicator (η ∘ j) x = 0 := fun x hx =>
    indicator_apply_eq_zero.2 fun hx' => h0 x hx' hx
  have h2 : tsupport (j.source.indicator (η ∘ j)) ⊆ V.core :=
    closure_minimal (fun x hx => by_contra fun h => hx (h1 x h)) hK.isClosed
  have h3 : V.bundle.IsForm (j.source.indicator (η ∘ j)) := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_,
      hK.of_isClosed_subset (isClosed_tsupport _) h2, fun x => ?_⟩
    · by_cases hx : x ∈ j.source
      · refine (((SpincBundle.isIdentification_targets hj).isSmoothAt_comp_iff hx).2
          (hη.isSmooth.isSmoothAt _)).congr_of_eventuallyEq ?_
        filter_upwards [j.open_source.mem_nhds hx] with z hz using indicator_of_mem hz _
      · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hV h)] with z hz
        exact h1 z hz
    · by_cases hx : x ∈ j.source
      · rw [indicator_of_mem hx]
        exact hη.eq_zero _
      · rw [indicator_of_notMem hx]
        exact ⟨rfl, rfl⟩
  filter_upwards [hB.eventually_smul_mem h3 h2] with c hc
  exact ⟨_, hc, fun x hx => congrArg (c • ·) (indicator_of_mem hx (η ∘ j)).symm⟩

/-- The perturbation of a neck on the half `j`, where the neck has other times. -/
private theorem term_comp {n : SliceDatum} {I I' : Set ℝ}
    {φ φ' : OpenPartialHomeomorph (ℝ × n.Slice) (ℝ × Y)} {h₁ h₂ h₃ h₄ h₅ h₆} (s : ℝ → ℝ)
    (h : ∀ p ∈ φ'.source, φ' p ∈ j.source → (s p.1, p.2) ∈ φ.source ∧
      ∀ y, φ' (p.1, y) ∈ j.source ∧ φ (s p.1, y) = j (φ' (p.1, y)))
    (h' : ∀ p ∈ φ.source, φ p ∈ j.target → ∃ q ∈ φ'.source, φ' q ∈ j.source ∧ j (φ' q) = φ p)
    (β : ℝ → ℝ) {u v : ℝ × Y → PairSpace} (huv : ∀ x ∈ j.source, u x = v (j x)) {x : ℝ × Y}
    (hx : x ∈ j.source) : SpincBundle.Neck.term (S := S) ⟨n, I, φ, h₁, h₂, h₃⟩ β v (j x) =
      SpincBundle.Neck.term (S := S') ⟨n, I', φ', h₄, h₅, h₆⟩ (fun t => β (s t)) u x := by
  by_cases hx' : x ∈ φ'.target
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ φ'.source, φ' p = x :=
      ⟨_, φ'.map_target hx', φ'.right_inv hx'⟩
    obtain ⟨h1, h2⟩ := h (t, y) hp hx
    have h3 : (n.pathEquiv.symm fun p => v (φ p)).2 (s t) =
        (n.pathEquiv.symm fun p => u (φ' p)).2 t :=
      slices_congr fun y => (congrArg v (h2 y).2).trans (huv _ (h2 y).1).symm
    rw [← (h2 y).2]
    refine (if_pos (φ.map_source h1)).trans (Eq.trans ?_ (if_pos (φ'.map_source hp)).symm)
    rw [φ.left_inv h1, φ'.left_inv hp]
    exact congrArg (β (s t) • ·) (congrArg (fun z : MonopoleFloer.Field n.Slice =>
      n.pathEquiv (0, fun _ => z) (t, y)) (congrArg n.perturbation h3))
  · refine (if_neg fun h1 => hx' ?_).trans (if_neg hx').symm
    obtain ⟨q, hq, h2, h3⟩ := h' _ (φ.map_target h1)
      ((φ.right_inv h1).symm ▸ j.map_source hx)
    exact j.injOn h2 hx (h3.trans (φ.right_inv h1)) ▸ φ'.map_source hq

/-- The perturbation of a neck with another weight. -/
private theorem term_eq (n : S.Neck) {β β' : ℝ → ℝ} {v : ℝ × Y → PairSpace} {x : ℝ × Y}
    (h : ∀ p ∈ n.map.source, n.map p = x → β p.1 = β' p.1) : n.term β v x = n.term β' v x := by
  by_cases hx : x ∈ n.map.target
  · exact (if_pos hx).trans (Eq.trans (congrArg (· • _)
      (h _ (n.map.map_target hx) (n.map.right_inv hx))) (if_pos hx).symm)
  · exact (if_neg hx).trans (if_neg hx).symm

end Half

namespace Joint

variable {V' : D'.Line D'' f' f''} (J : V.Joint V') {B B' : Set (ℝ × Y → PairSpace)}

theorem mem_left {x : ℝ × Y} :
    x ∈ J.neck.left.source ↔ x.1 < V.stop + 20 + (2 * J.radius + 3) := by
  rw [J.neck.isNeckHalf_left.source_eq]
  refine (lateTime_lt_iff (mul_pos two_pos J.neck.pos)).trans ?_
  constructor <;> intro h <;> linarith

theorem mem_right {x : ℝ × Y} :
    x ∈ J.neck.right.source ↔ V'.start - 20 - (2 * J.radius + 3) < x.1 := by
  rw [J.neck.isNeckHalf_right.source_eq]
  refine (lateTime_lt_iff (mul_pos two_pos J.neck.pos)).trans ?_
  constructor <;> intro h <;> linarith

private theorem inr_mem_left {p : ℝ × D'.Slice} (hp : 0 < p.1) :
    V.ends.map (.inr ()) p ∈ J.neck.left.source ↔ p.1 < 2 * J.radius + 3 :=
  J.mem_left.trans ((iff_of_eq (congrArg (· < V.stop + 20 + (2 * J.radius + 3))
    (ends_inr hp))).trans (add_lt_add_iff_left _))

private theorem inl_mem_right {p : ℝ × D'.Slice} (hp : p.1 < 0) :
    V'.ends.map (.inl ()) p ∈ J.neck.right.source ↔ -(2 * J.radius + 3) < p.1 := by
  refine J.mem_right.trans ((iff_of_eq (congrArg (V'.start - 20 - (2 * J.radius + 3) < ·)
    (ends_inl hp))).trans ?_)
  rw [sub_eq_add_neg (V'.start - 20), add_lt_add_iff_left]

/-- Points of the left half which are on the right half, too. -/
private theorem lt_of_mem_right {x : ℝ × Y} (hx : x ∈ J.neck.left.source)
    (h : J.neck.left x ∈ J.neck.right.target) : V.stop + 23 < x.1 := by
  have h1 := lateTime_pos_iff.1 (J.neck.mem_source_trans_iff.1 ⟨hx, h⟩).1
  linarith

private theorem lt_of_mem_left {x : ℝ × Y} (hx : x ∈ J.neck.right.source)
    (h : J.neck.right x ∈ J.neck.left.target) : x.1 < V'.start - 23 := by
  have h1 := lateTime_pos_iff.1 (J.neck.swap.mem_source_trans_iff.1 ⟨hx, h⟩).1
  linarith

/-- On the left half only the first line is between its cylinders. -/
private theorem mem_core_left {x : ℝ × Y} (hx : x ∈ J.neck.left.source)
    (h : J.neck.left x ∈ J.neck.left '' V.core ∪ J.neck.right '' V'.core) : x ∈ V.core := by
  rcases h with ⟨y, hy, h⟩ | ⟨y, hy, h⟩
  · exact J.neck.left.injOn (J.mem_source_left hy.1.2) hx h ▸ hy
  · linarith [J.lt_of_mem_left (J.mem_source_right hy.1.1) (h ▸ J.neck.left.map_source hx), hy.1.1]

private theorem mem_core_right {x : ℝ × Y} (hx : x ∈ J.neck.right.source)
    (h : J.neck.right x ∈ J.neck.left '' V.core ∪ J.neck.right '' V'.core) : x ∈ V'.core := by
  rcases h with ⟨y, hy, h⟩ | ⟨y, hy, h⟩
  · linarith [J.lt_of_mem_right (J.mem_source_left hy.1.2) (h ▸ J.neck.right.map_source hx), hy.1.2]
  · exact J.neck.right.injOn (J.mem_source_right hy.1.1) hx h ▸ hy

/-- **Self-dual forms on both lines** are forms on the joined line. -/
theorem isFormRange_forms (hB : V.bundle.IsFormRange V.core B)
    (hB' : V'.bundle.IsFormRange V'.core B') : J.line.bundle.IsFormRange
      (J.neck.left '' V.core ∪ J.neck.right '' V'.core) (J.forms B B') where
  convex := by
    rintro η ⟨h1, ⟨ζ, hζ, h2⟩, ζ', hζ', h3⟩ θ ⟨h4, ⟨ξ, hξ, h5⟩, ξ', hξ', h6⟩ a b ha hb hab
    exact ⟨(h1.const_smul a).add (h4.const_smul b), ⟨_, hB.convex hζ hξ ha hb hab, fun x hx =>
      congrArg₂ (a • · + b • ·) (h2 x hx) (h5 x hx)⟩, _, hB'.convex hζ' hξ' ha hb hab, fun x hx =>
        congrArg₂ (a • · + b • ·) (h3 x hx) (h6 x hx)⟩
  isForm h := h.1
  tsupport_subset {η} h := by
    have := f.toHomeomorph.t2Space
    have := f.toHomeomorph.compactSpace
    obtain ⟨-, ⟨ζ, hζ, h1⟩, ζ', hζ', h2⟩ := h
    refine closure_minimal (fun x hx => ?_) J.isCompact_cores.isClosed
    rcases lt_or_ge (J.neck.time x) J.radius with h | h
    · have h3 : x ∈ J.neck.left.target := J.neck.isNeckHalf_left.target_eq ▸ h
      have h4 := h1 _ (J.neck.left.map_target h3)
      rw [J.neck.left.right_inv h3] at h4
      exact .inl ⟨_, hB.tsupport_subset hζ (subset_tsupport _ fun h => hx (h4.trans h)),
        J.neck.left.right_inv h3⟩
    · have h3 : x ∈ J.neck.right.target := J.neck.isNeckHalf_right.target_eq ▸
        (by linarith [J.neck.pos] : -J.neck.time x < J.radius)
      have h4 := h2 _ (J.neck.right.map_target h3)
      rw [J.neck.right.right_inv h3] at h4
      exact .inr ⟨_, hB'.tsupport_subset hζ' (subset_tsupport _ fun h => hx (h4.trans h)),
        J.neck.right.right_inv h3⟩
  eventually_smul_mem {η} hη h := by
    filter_upwards [eventually_exists_mem hB J.isNeckOf.isIdentification_minus_left
        (fun x hx => J.mem_source_left hx.1.2) hη fun x hx hx' =>
          image_eq_zero_of_notMem_tsupport fun h' => hx' (J.mem_core_left hx (h h')),
      eventually_exists_mem hB' J.isNeckOf.isIdentification_minus_right
        (fun x hx => J.mem_source_right hx.1.1) hη fun x hx hx' =>
          image_eq_zero_of_notMem_tsupport fun h' => hx' (J.mem_core_right hx (h h'))] with c hc hc'
    exact ⟨hη.const_smul c, hc, hc'⟩

theorem outer_left {p : ℝ × D.Slice} (hp : p.1 < 0) :
    V.ends.map (.inl ()) p ∈ J.neck.left.source ∧
      J.line.ends.map (.inl ()) p = J.neck.left (V.ends.map (.inl ()) p) := by
  refine ⟨J.mem_left.2 ?_, J.hasOuterEnds.apply_left () p (mem_source_inl.2 hp)⟩
  rw [ends_inl hp]
  linarith [V.start_lt_stop, J.neck.pos]

theorem outer_right {p : ℝ × D''.Slice} (hp : 0 < p.1) :
    V'.ends.map (.inr ()) p ∈ J.neck.right.source ∧
      J.line.ends.map (.inr ()) p = J.neck.right (V'.ends.map (.inr ()) p) := by
  refine ⟨J.mem_right.2 ?_, J.hasOuterEnds.apply_right () p (mem_source_inr.2 hp)⟩
  rw [ends_inr hp]
  linarith [V'.start_lt_stop, J.neck.pos]

private theorem mem_source_middle {p : ℝ × D'.Slice} :
    p ∈ J.middle.map.source ↔ p.1 ∈ Ioo 0 (2 * J.radius + 6) :=
  (Set.ext_iff.1 J.middle.source_map p).trans (and_iff_left (mem_univ p.2))

/-- The neck in the middle on the left half. -/
theorem middle_eq_left {p : ℝ × D'.Slice} (hp : p.1 ∈ Ioo 0 (2 * J.radius + 3)) :
    V.ends.map (.inr ()) p ∈ J.neck.left.source ∧
      J.middle.map p = J.neck.left (V.ends.map (.inr ()) p) :=
  ⟨(J.inr_mem_left hp.1).2 hp.2,
    (J.isNeckOf.exists_map ()).choose_spec.2.2.2.1 p.1 p.2 (by simpa using hp)⟩

/-- The neck in the middle on the right half. -/
theorem middle_eq_right {p : ℝ × D'.Slice} (hp : p.1 ∈ Ioo (-(2 * J.radius + 3)) 0) :
    V'.ends.map (.inl ()) p ∈ J.neck.right.source ∧
      J.middle.map (p.1 + (2 * J.radius + 6), p.2) = J.neck.right (V'.ends.map (.inl ()) p) := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨(J.inl_mem_right h2).2 h1, ((J.isNeckOf.exists_map ()).choose_spec.2.2.2.2.1 _ p.2
    ⟨by linarith, by linarith⟩).trans ?_⟩
  rw [one_mul, add_neg_cancel_right]
  rfl

/-- Points of the neck in the middle which are on the left half. -/
private theorem exists_eq_left {p : ℝ × D'.Slice} (hp : p ∈ J.middle.map.source)
    (h : J.middle.map p ∈ J.neck.left.target) : ∃ q : ℝ × D'.Slice, 0 < q.1 ∧
      V.ends.map (.inr ()) q ∈ J.neck.left.source ∧
        J.neck.left (V.ends.map (.inr ()) q) = J.middle.map p := by
  have h1 := J.mem_source_middle.1 hp
  have h2 := ((J.isNeckOf.exists_map ()).choose_spec.2.2.2.2.2 p.1 p.2 (by simpa using h1)).1 h
  have h3 := J.middle_eq_left ⟨h1.1, by linarith⟩
  exact ⟨p, h1.1, h3.1, h3.2.symm⟩

private theorem exists_eq_right {p : ℝ × D'.Slice} (hp : p ∈ J.middle.map.source)
    (h : J.middle.map p ∈ J.neck.right.target) : ∃ q : ℝ × D'.Slice, q.1 < 0 ∧
      V'.ends.map (.inl ()) q ∈ J.neck.right.source ∧
        J.neck.right (V'.ends.map (.inl ()) q) = J.middle.map p := by
  have h1 := J.mem_source_middle.1 hp
  have h2 := ((J.isNeckOf.exists_map ()).choose_spec.2.2.2.2.2 p.1 p.2 (by simpa using h1)).2 h
  have h4 : p.1 - (2 * J.radius + 6) < 0 := by linarith [h1.2]
  have h3 := J.middle_eq_right (p := (_, p.2)) ⟨by linarith, h4⟩
  exact ⟨(_, p.2), h4, h3.1, h3.2.symm.trans
    (congrArg J.middle.map (Prod.ext (sub_add_cancel _ _) rfl))⟩

/-- **The perturbation on the neck** is on both halves one of an end. -/
theorem middle_term {β : ℝ → ℝ} {v u : ℝ × Y → PairSpace} {x : ℝ × Y} :
    (x ∈ J.neck.left.source → (∀ x ∈ J.neck.left.source, u x = v (J.neck.left x)) →
      J.middle.term β v (J.neck.left x) = (V.ends.toEnd (.inr ())).term β u x) ∧
    (x ∈ J.neck.right.source → (∀ x ∈ J.neck.right.source, u x = v (J.neck.right x)) →
      J.middle.term β v (J.neck.right x) =
        (V'.ends.toEnd (.inl ())).term (fun t => β (t + (2 * J.radius + 6))) u x) := by
  have hr := J.neck.pos
  refine ⟨fun hx huv => term_comp (fun t => t) (fun p hp h => ?_) (fun p hp h => ?_) β huv hx,
    fun hx huv => term_comp (fun t => t + (2 * J.radius + 6)) (fun p hp h => ?_)
      (fun p hp h => ?_) β huv hx⟩
  · have h1 := mem_source_inr.1 hp
    have h2 := (J.inr_mem_left h1).1 h
    exact ⟨J.mem_source_middle.2 ⟨h1, by linarith⟩, fun y => J.middle_eq_left ⟨h1, h2⟩⟩
  · obtain ⟨q, hq, h1⟩ := J.exists_eq_left hp h
    exact ⟨q, mem_source_inr.2 hq, h1⟩
  · have h1 := mem_source_inl.1 hp
    have h2 := (J.inl_mem_right h1).1 h
    exact ⟨J.mem_source_middle.2 ⟨by linarith, by linarith⟩, fun y =>
      J.middle_eq_right (p := (p.1, y)) ⟨h2, h1⟩⟩
  · obtain ⟨q, hq, h1⟩ := J.exists_eq_right hp h
    exact ⟨q, mem_source_inl.2 hq, h1⟩

/-- The perturbations on the outer ends are those of the lines. -/
theorem outer_term {β : ℝ → ℝ} {v u : ℝ × Y → PairSpace} {x : ℝ × Y} :
    (x ∈ J.neck.left.source → (∀ x ∈ J.neck.left.source, u x = v (J.neck.left x)) →
      (J.line.ends.toEnd (.inl ())).term β v (J.neck.left x) =
          (V.ends.toEnd (.inl ())).term β u x ∧
        (J.line.ends.toEnd (.inr ())).term β v (J.neck.left x) = 0) ∧
    (x ∈ J.neck.right.source → (∀ x ∈ J.neck.right.source, u x = v (J.neck.right x)) →
      (J.line.ends.toEnd (.inr ())).term β v (J.neck.right x) =
          (V'.ends.toEnd (.inr ())).term β u x ∧
        (J.line.ends.toEnd (.inl ())).term β v (J.neck.right x) = 0) := by
  refine ⟨fun hx huv => ⟨term_comp (fun t => t) (fun p hp _ => ?_) (fun p hp _ => ?_) β huv hx,
    if_neg fun h => ?_⟩, fun hx huv => ⟨term_comp (fun t => t) (fun p hp _ => ?_)
      (fun p hp _ => ?_) β huv hx, if_neg fun h => ?_⟩⟩
  · have h1 := mem_source_inl.1 hp
    exact ⟨mem_source_inl.2 h1, fun y => J.outer_left (p := (p.1, y)) h1⟩
  · have h1 := mem_source_inl.1 hp
    exact ⟨p, mem_source_inl.2 h1, (J.outer_left h1).1, (J.outer_left h1).2.symm⟩
  · have h4 := mem_source_inr.1 ((J.line.ends.map (.inr ())).map_target h)
    have h5 := J.lt_of_mem_left (J.outer_right h4).1 ((J.outer_right h4).2 ▸
      ((J.line.ends.map (.inr ())).right_inv h).symm ▸ J.neck.left.map_source hx)
    linarith [(ends_inr h4).symm.trans_lt h5, V'.start_lt_stop]
  · have h1 := mem_source_inr.1 hp
    exact ⟨mem_source_inr.2 h1, fun y => J.outer_right (p := (p.1, y)) h1⟩
  · have h1 := mem_source_inr.1 hp
    exact ⟨p, mem_source_inr.2 h1, (J.outer_right h1).1, (J.outer_right h1).2.symm⟩
  · have h4 := mem_source_inl.1 ((J.line.ends.map (.inl ())).map_target h)
    have h5 := J.lt_of_mem_right (J.outer_left h4).1 ((J.outer_left h4).2 ▸
      ((J.line.ends.map (.inl ())).right_inv h).symm ▸ J.neck.right.map_source hx)
    linarith [h5.trans_eq (ends_inl h4), V.start_lt_stop]

theorem equation_one_term (u : ℝ × Y → PairSpace) (x : ℝ × Y) : (V.equation 1).term u x =
    (V.ends.endTerm (.inl ())).term (V.ends.endTerm (.inl ())).weight u x +
      (V.ends.endTerm (.inr ())).term (V.ends.endTerm (.inr ())).weight u x + V.base x := by
  show (∑ k, (V.ends.endTerm k).term (V.ends.endTerm k).weight u) x + V.base x = _
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  rfl

variable {c : D'.Slice → Fin 3 → ℝ} (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (c, 0))

/-- **The equation of the joined line** is on both halves that of the lines. -/
theorem equation_term {v u : ℝ × Y → PairSpace} {x : ℝ × Y} :
    (x ∈ J.neck.left.source → (∀ x ∈ J.neck.left.source, u x = v (J.neck.left x)) →
      (J.equation hc (J.weight 0 0)).term v (J.neck.left x) = (V.equation 1).term u x) ∧
    (x ∈ J.neck.right.source → (∀ x ∈ J.neck.right.source, u x = v (J.neck.right x)) →
      (J.equation hc (J.weight 0 0)).term v (J.neck.right x) = (V'.equation 1).term u x) := by
  have h1 (y : ℝ × Y) : (J.equation hc (J.weight 0 0)).term v y =
      (J.line.equation 1).term v y + J.middle.term (J.weight 0 0) v y := by
    refine (congrArg ((J.line.equation 1).term v y + J.middle.term (J.weight 0 0) v y + ·) ?_).trans
      (add_zero _)
    simp only [sub_self, SpincBundle.Neck.term, zero_smul, ite_self]
  have hw (t : ℝ) : J.weight 0 0 t =
      smoothTransition (t - 1) * smoothTransition (2 * J.radius + 5 - t) := by
    simp [weight]
  refine ⟨fun hx huv => ?_, fun hx huv => ?_⟩
  · have h2 := (J.outer_term (β := fun t => smoothTransition (-1 * t - 1))).1 hx huv
    have h3 := (J.outer_term (β := fun t => smoothTransition (1 * t - 1))).1 hx huv
    have h4 : (V.ends.toEnd (.inr ())).term (J.weight 0 0) u x =
        (V.ends.toEnd (.inr ())).term (fun t => smoothTransition (1 * t - 1)) u x := by
      refine term_eq _ fun p hp hpx => ?_
      have h5 := mem_source_inr.1 hp
      have h6 := (J.inr_mem_left h5).1 (hpx ▸ hx)
      rw [hw, smoothTransition.one_of_one_le (x := 2 * J.radius + 5 - p.1) (by linarith), mul_one,
        one_mul]
    rw [h1, equation_one_term, equation_one_term, J.middle_term.1 hx huv, h4, J.base_left x hx]
    refine (congrArg₂ (fun p q => p + q + V.base x + _) h2.1 h3.2).trans ?_
    rw [add_zero]
    exact add_right_comm _ _ _
  · have h2 := (J.outer_term (β := fun t => smoothTransition (1 * t - 1))).2 hx huv
    have h3 := (J.outer_term (β := fun t => smoothTransition (-1 * t - 1))).2 hx huv
    have h4 : (V'.ends.toEnd (.inl ())).term (fun t => J.weight 0 0 (t + (2 * J.radius + 6))) u x =
        (V'.ends.toEnd (.inl ())).term (fun t => smoothTransition (-1 * t - 1)) u x := by
      refine term_eq _ fun p hp hpx => ?_
      have h5 := mem_source_inl.1 hp
      have h6 := (J.inl_mem_right h5).1 (hpx ▸ hx)
      rw [hw, smoothTransition.one_of_one_le (by linarith), one_mul]
      exact congrArg smoothTransition (by ring)
    rw [h1, equation_one_term, equation_one_term, J.middle_term.2 hx huv, h4, J.base_right x hx]
    refine (congrArg₂ (fun p q => p + q + V'.base x + _) h3.2 h2.1).trans ?_
    rw [zero_add, add_right_comm]
    exact congrArg (· + V'.base x) (add_comm _ _)

private theorem lt_of_left_eq {p : ℝ × D'.Slice} (hp : p ∈ J.middle.map.source) {x : ℝ × Y}
    (hx : x ∈ J.neck.left.source) (h : J.neck.left x = J.middle.map p) : V.stop + 20 < x.1 := by
  obtain ⟨q, hq, h1, h2⟩ := J.exists_eq_left hp (h ▸ J.neck.left.map_source hx)
  rw [J.neck.left.injOn hx h1 (h.trans h2.symm)]
  exact lt_of_lt_of_eq (by linarith) (ends_inr hq).symm

private theorem lt_of_right_eq {p : ℝ × D'.Slice} (hp : p ∈ J.middle.map.source) {x : ℝ × Y}
    (hx : x ∈ J.neck.right.source) (h : J.neck.right x = J.middle.map p) : x.1 < V'.start - 20 := by
  obtain ⟨q, hq, h1, h2⟩ := J.exists_eq_right hp (h ▸ J.neck.right.map_source hx)
  rw [J.neck.right.injOn hx h1 (h.trans h2.symm)]
  exact (ends_inl hq).trans_lt (by linarith)

private theorem mem_middle_of_mem {p : ℝ × D'.Slice} (hp : p ∈ Icc 1 (2 * J.radius + 5) ×ˢ univ) :
    p ∈ J.middle.map.source :=
  J.mem_source_middle.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩

/-- The perturbations on the outer ends act at points of the ends of the lines. -/
private theorem exists_eq_of_mem_support {k : Unit ⊕ Unit} {z : ℝ × Y}
    (hz : z ∈ (J.line.ends.endTerm k).support) :
    (∃ x ∈ J.neck.left.source, x.1 < V.start - 20 ∧ J.neck.left x = z) ∨
      ∃ x ∈ J.neck.right.source, V'.stop + 20 < x.1 ∧ J.neck.right x = z := by
  have h1 := (SpincBundle.Ends.mem_of_mem_support_endTerm hz).1
  rcases k with k | k
  · have h2 := mem_source_inl.1 ((J.line.ends.map (.inl ())).map_target h1)
    obtain ⟨h3, h4⟩ := J.outer_left h2
    exact .inl ⟨_, h3, (ends_inl h2).trans_lt (by linarith),
      h4.symm.trans ((J.line.ends.map (.inl ())).right_inv h1)⟩
  · have h2 := mem_source_inr.1 ((J.line.ends.map (.inr ())).map_target h1)
    obtain ⟨h3, h4⟩ := J.outer_right h2
    exact .inr ⟨_, h3, lt_of_lt_of_eq (by linarith) (ends_inr h2).symm,
      h4.symm.trans ((J.line.ends.map (.inr ())).right_inv h1)⟩

/-- **The neck in the middle** does not meet the places where the outer ends are perturbed. -/
theorem disjoint_middle_endTerm (k : Unit ⊕ Unit) :
    Disjoint (J.middle.map '' (Icc 1 (2 * J.radius + 5) ×ˢ univ))
      (J.line.ends.endTerm k).support := by
  refine disjoint_left.2 fun z ⟨p, hp, h⟩ hz => ?_
  have hp' := J.mem_middle_of_mem hp
  rcases J.exists_eq_of_mem_support hz with ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩
  · linarith [J.lt_of_left_eq hp' hx (h2.trans h.symm), V.start_lt_stop]
  · linarith [J.lt_of_right_eq hp' hx (h2.trans h.symm), V'.start_lt_stop]

/-- The perturbations of the slices do not act between the cylinders. -/
private theorem disjoint_cores {A : Set (ℝ × Y)}
    (hA : A ⊆ J.middle.map '' (Icc 1 (2 * J.radius + 5) ×ˢ univ) ∪
      ⋃ k, (J.line.ends.endTerm k).support) :
    Disjoint (J.neck.left '' V.core ∪ J.neck.right '' V'.core) A := by
  refine disjoint_left.2 fun z hz hzA => ?_
  rcases hA hzA with ⟨p, hp, rfl⟩ | h
  · have hp' := J.mem_middle_of_mem hp
    rcases hz with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · linarith [J.lt_of_left_eq hp' (J.mem_source_left hx.1.2) h, hx.1.2]
    · linarith [J.lt_of_right_eq hp' (J.mem_source_right hx.1.1) h, hx.1.1]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rcases J.exists_eq_of_mem_support hk with ⟨x, hx, h1, rfl⟩ | ⟨x, hx, h1, rfl⟩
    · linarith [(J.mem_core_left hx hz).1.1]
    · linarith [(J.mem_core_right hx hz).1.2]

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {w w' : ℝ → ℝ}
  (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w') (hs : tsupport w ⊆ Icc 1 (2 * J.radius + 5))
  (hs' : tsupport w' ⊆ Icc 1 (2 * J.radius + 5)) {b : Λ → ℝ} (hb : ContDiff ℝ ∞ b)
include hw hw' hs hs' hb

/-- The forms of the equation of the joined line are added to a family. -/
private theorem exists_addForm (P : J.line.bundle.Family Λ) {G : Λ → J.line.frame.Stretch}
    (hP : ∀ l, P.equation l =
      (J.line.ends.equation (G l)).add (J.middle.term fun t => w t + b l * w' t)) :
    ∃ P' : J.line.bundle.Family Λ, (P.HasNecks J.line.ends → P'.HasNecks J.line.ends) ∧
      (P.IsOver J.line.ends → P'.IsOver J.line.ends) ∧
      (∀ m, ∃ m', P'.neckTerm m = P.neckTerm m') ∧
      ∀ l, P'.equation l = ⟨G l, (J.equation hc fun t => w t + b l * w' t).term⟩ := by
  have := f.toHomeomorph.t2Space
  have hr := J.neck.pos
  have ht : Icc 1 (2 * J.radius + 5) ⊆ J.middle.times := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 (t : ℝ) : J.weight 0 0 t =
      smoothTransition (t - 1) * smoothTransition (2 * J.radius + 5 - t) := by
    simp [weight]
  have h2 : ContDiff ℝ ∞ fun t => J.weight 0 0 t - w t := by
    simp only [h1]
    exact ((smoothTransition.contDiff.comp (by fun_prop)).mul
      (smoothTransition.contDiff.comp (by fun_prop))).sub hw
  have h3 : tsupport (fun t => J.weight 0 0 t - w t) ⊆ Icc 1 (2 * J.radius + 5) := by
    refine closure_minimal (fun t ht => by_contra fun h => ht ?_) isClosed_Icc
    have h4 : w t = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (hs h')
    have h5 : smoothTransition (t - 1) * smoothTransition (2 * J.radius + 5 - t) = 0 := by
      rcases lt_or_ge t 1 with h6 | h6
      · rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      · rw [smoothTransition.zero_of_nonpos (x := 2 * J.radius + 5 - t)
          (by linarith [not_le.1 fun h7 => h ⟨h6, h7⟩]), mul_zero]
    exact (congrArg₂ (· - ·) ((h1 t).trans h5) h4).trans (sub_zero 0)
  have hζ := J.middle.isForm_term hc ht h2 h3 0
  have hζ' := J.middle.isForm_term hc ht hw' hs' 0
  refine ⟨((P.addForm (contDiff_const (c := 1)) J.line.isForm_base).addForm
    (contDiff_const (c := 1)) hζ).addForm hb.neg hζ', fun h =>
      ((h.addForm contDiff_const J.line.isForm_base).addForm contDiff_const hζ).addForm hb.neg hζ',
    fun h => ⟨h.posDef, h.exists_endTerm, h.isInner, h.disjoint⟩, fun m => ⟨m, rfl⟩, fun l => ?_⟩
  refine congrArg₂ Equation.mk (congrArg Equation.metric (hP l))
    (funext fun v => funext fun x => ?_)
  have h5 : P.term l v x = (J.line.ends.equation 1).term v x +
      J.middle.term (fun t => w t + b l * w' t) v x :=
    congrFun (congrFun (congrArg Equation.term (hP l)) v) x
  have h6 : (J.middle.perturb hc).term (fun t => J.weight 0 0 t - (w t + b l * w' t)) v x =
      (J.middle.perturb hc).term (fun t => J.weight 0 0 t - w t) 0 x +
        -b l • (J.middle.perturb hc).term w' 0 x := by
    by_cases hx : x ∈ J.middle.map.target
    · refine (if_pos hx).trans (Eq.trans ?_
        (congrArg₂ (fun p q => p + -b l • q) (if_pos hx) (if_pos hx)).symm)
      rw [smul_smul, ← add_smul]
      congr 1
      ring
    · exact (if_neg hx).trans ((congrArg₂ (fun p q : PairSpace => p + -b l • q)
        (if_neg hx) (if_neg hx)).trans (by simp)).symm
  have h7 : (J.equation hc fun t => w t + b l * w' t).term v x =
      (J.line.ends.equation 1).term v x + J.line.base x +
        J.middle.term (fun t => w t + b l * w' t) v x +
          (J.middle.perturb hc).term (fun t => J.weight 0 0 t - (w t + b l * w' t)) v x := rfl
  rw [h7, h6, SpincBundle.Family.addForm_term, SpincBundle.Family.addForm_term,
    SpincBundle.Family.addForm_term, h5, one_smul, one_smul]
  abel

/-- **Families of equations on joined lines** whose perturbation on the neck has the weight
`w + b l w'`. -/
theorem exists_family {G : Λ → J.line.frame.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (hG0 : ∀ l x, ((G l).toFun x).PosDef) {K : Set (ℝ × Y)} (hK : IsCompact K)
    (hG1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
    (hKn : Disjoint K (J.middle.map '' ((tsupport w ∪ tsupport w') ×ˢ univ)))
    (hKe : ∀ k, Disjoint K (SpincBundle.Ends.endTerm J.line.ends k).support) :
    ∃ P : J.line.bundle.Family Λ, P.HasNecks J.line.ends ∧
      (∀ m, Disjoint (J.neck.left '' V.core ∪ J.neck.right '' V'.core) (P.neckTerm m).support) ∧
      (∀ l, P.equation l = ⟨G l, (J.equation hc fun t => w t + b l * w' t).term⟩) ∧
      ∀ l, (tsupport fun t => w t + b l * w' t).OrdConnected → ∃ Q : J.line.bundle.Family Unit,
        Q.IsOver J.line.ends ∧ Q.equation () = P.equation l ∧
        ∀ m, Disjoint (J.neck.left '' V.core ∪ J.neck.right '' V'.core) (Q.neckTerm m).support := by
  have := f.toHomeomorph.t2Space
  have := f.toHomeomorph.compactSpace
  have hn := image_mono (f := J.middle.map) (prod_mono_left (t := univ) (union_subset hs hs'))
  have ht : Icc 1 (2 * J.radius + 5) ⊆ J.middle.times := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨P, hP, hPs, hPe, hPl⟩ := SpincBundle.exists_family J.line.ends J.middle ht
    (Metric.isBounded_Ioo _ _) J.disjoint_middle_endTerm hw hw' hs hs' hb hG hG0 hK hG1 hKn hKe
  obtain ⟨P', h1, -, h2, h3⟩ := J.exists_addForm hc hw hw' hs hs' hb P hPe
  refine ⟨P', h1 hP, fun m => ?_, h3, fun l hl => ?_⟩
  · obtain ⟨m', hm⟩ := h2 m
    exact hm ▸ J.disjoint_cores ((hPs m').trans (union_subset_union_left _ hn))
  · obtain ⟨Q, hQ, hQe, hQs⟩ := hPl l hl
    obtain ⟨Q', -, h4, h5, h6⟩ := J.exists_addForm hc hw hw' hs hs' (contDiff_const (c := b l)) Q
      (G := fun _ => G l) fun _ => hQe.trans (hPe l)
    refine ⟨Q', h4 hQ, (h6 ()).trans (h3 l).symm, fun m => ?_⟩
    obtain ⟨m', hm⟩ := h5 m
    exact hm ▸ J.disjoint_cores ((hQs m').trans (union_subset_union_left _ hn))

end Family

end Joint

end FurtherProofs.MonopoleKnot.SliceDatum.Line
