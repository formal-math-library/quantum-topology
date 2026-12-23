/-
Lines which are joined in necks of the same length.
-/
import Canon.Lemmas.MonopoleFloer.Lines.JointFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Stretch

/-!
# Joints are unique

Two lines are joined in two necks of the same length.  Then both joined lines are isomorphic, and
their equations correspond to each other.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.exists_isFlat`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer
open FurtherProofs.PropertyP (lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D' f f'}
  {V' : D'.Line D'' f' f''} (J J' : V.Joint V') (h : J'.radius = J.radius)
include h

private theorem mem_left_iff {x : ℝ × Y} : x ∈ J'.neck.left.source ↔ x ∈ J.neck.left.source := by
  rw [J.mem_left, J'.mem_left, h]

private theorem mem_right_iff {x : ℝ × Y} :
    x ∈ J'.neck.right.source ↔ x ∈ J.neck.right.source := by
  rw [J.mem_right, J'.mem_right, h]

/-- Both necks connect the same points of the halves. -/
private theorem exists_eq_right {x : ℝ × Y} (hx : x ∈ J.neck.left.source)
    (h' : J.neck.left x ∈ J.neck.right.target) : ∃ y ∈ J.neck.right.source,
      J.neck.left x = J.neck.right y ∧ J'.neck.left x = J'.neck.right y := by
  have h1 := lateTime_pos_iff.1 (J.neck.mem_source_trans_iff.1 ⟨hx, h'⟩).1
  have h2 := J.mem_left.1 hx
  obtain ⟨t, y, ht, rfl⟩ : ∃ (t : ℝ) (y : D'.Slice), t ∈ Ioo 3 (2 * J.radius + 3) ∧
      V.ends.map (.inr ()) (1 * t, y) = x :=
    ⟨x.1 - (V.stop + 20), f'.symm x.2, ⟨by linarith, by linarith⟩,
      (V.map_inr (1 * (x.1 - (V.stop + 20)) + 1 * 20) (f'.symm x.2) (by linarith)).trans
        (Prod.ext (by ring) (f'.apply_symm_apply _))⟩
  have h3 : 1 * (t - (2 * J.radius + 6)) < 0 := by linarith [ht.2]
  refine ⟨V'.ends.map (.inl ()) (1 * (t - (2 * J.radius + 6)), y), J.mem_right.2 ?_,
    J.isNeckOf.apply_neck () t y ht, (J'.isNeckOf.apply_neck () t y (h ▸ ht)).trans
      (congrArg (fun r => J'.neck.right (V'.ends.map (.inl ()) (1 * (t - (2 * r + 6)), y))) h)⟩
  exact lt_of_lt_of_eq (by linarith [ht.1]) (ends_inl (p := (_, y)) h3).symm

omit h in
/-- Each point lies on one of the halves. -/
private theorem exists_eq (z : ℝ × Y) : (∃ x ∈ J.neck.left.source, J.neck.left x = z) ∨
    ∃ x ∈ J.neck.right.source, J.neck.right x = z := by
  rcases lt_or_ge (J.neck.time z) J.radius with h | h
  · have h1 : z ∈ J.neck.left.target := J.neck.isNeckHalf_left.target_eq ▸ h
    exact .inl ⟨_, J.neck.left.map_target h1, J.neck.left.right_inv h1⟩
  · have h1 : z ∈ J.neck.right.target := J.neck.isNeckHalf_right.target_eq ▸
      (by linarith [J.neck.pos] : -J.neck.time z < J.radius)
    exact .inr ⟨_, J.neck.right.map_target h1, J.neck.right.right_inv h1⟩

/-- The isomorphism of the spin-c structures. -/
private theorem exists_isIdentification : ∃ e : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y),
    e.source = univ ∧ e.target = univ ∧
      J'.line.bundle.plus.IsIdentification J.line.bundle.plus e ∧
      (∀ x ∈ J.neck.left.source, e (J'.neck.left x) = J.neck.left x) ∧
      ∀ x ∈ J.neck.right.source, e (J'.neck.right x) = J.neck.right x := by
  have hl {x : ℝ × Y} := J.mem_left_iff J' h (x := x)
  have hr {x : ℝ × Y} := J.mem_right_iff J' h (x := x)
  have h1 := J'.isNeckOf.isIdentification_plus_left.symm.trans
    J.isNeckOf.isIdentification_plus_left
  have h2 := J'.isNeckOf.isIdentification_plus_right.symm.trans
    J.isNeckOf.isIdentification_plus_right
  have h3 {x : ℝ × Y} (hx : x ∈ J.neck.left.source) :
      J'.neck.left x ∈ (J'.neck.left.symm.trans J.neck.left).source :=
    ⟨J'.neck.left.map_source (hl.2 hx), (congrArg (· ∈ J.neck.left.source)
      (J'.neck.left.left_inv (hl.2 hx))).mpr hx⟩
  have h4 {x : ℝ × Y} (hx : x ∈ J.neck.right.source) :
      J'.neck.right x ∈ (J'.neck.right.symm.trans J.neck.right).source :=
    ⟨J'.neck.right.map_source (hr.2 hx), (congrArg (· ∈ J.neck.right.source)
      (J'.neck.right.left_inv (hr.2 hx))).mpr hx⟩
  obtain ⟨y⟩ : Nonempty D.Slice := inferInstance
  have : Nonempty (ℝ × Y) := ⟨(0, f y)⟩
  obtain ⟨e, hs, -, he, he', -, -⟩ := exists_openPartialHomeomorph_union
    (J'.neck.left.symm.trans J.neck.left) (J'.neck.right.symm.trans J.neck.right)
    h1.contMDiffOn h1.contMDiffOn_symm h2.contMDiffOn h2.contMDiffOn_symm
    (fun z hz hz' => by
      have h5 := J'.neck.left.right_inv hz.1
      obtain ⟨y, hy, h6, h7⟩ := J'.exists_eq_right J h.symm (J'.neck.left.map_target hz.1)
        (h5.symm ▸ hz'.1)
      exact h7.trans (congrArg J.neck.right ((J'.neck.right.left_inv hy).symm.trans
        (congrArg J'.neck.right.symm (h6.symm.trans h5))))) fun z hz hz' => by
      obtain ⟨y, hy, -, h5⟩ := J.exists_eq_right J' h (J.neck.left.map_target hz.1)
        ((J.neck.left.right_inv hz.1).symm ▸ hz'.1)
      exact h5 ▸ h4 hy
  have hs' : e.source = univ := eq_univ_of_forall fun z => hs ▸ by
    rcases J'.exists_eq z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    exacts [.inl (h3 (hl.1 hx)), .inr (h4 (hr.1 hx))]
  have h5 {x : ℝ × Y} (hx : x ∈ J.neck.left.source) : e (J'.neck.left x) = J.neck.left x :=
    (he (h3 hx)).trans (congrArg J.neck.left (J'.neck.left.left_inv (hl.2 hx)))
  have h6 {x : ℝ × Y} (hx : x ∈ J.neck.right.source) : e (J'.neck.right x) = J.neck.right x :=
    (he' (h4 hx)).trans (congrArg J.neck.right (J'.neck.right.left_inv (hr.2 hx)))
  refine ⟨e, hs', eq_univ_of_forall fun z => ?_, .of_forall_exists fun z hz => (hs.subset hz).elim
    (fun h => ⟨_, h1, h, he.eventuallyEq_of_mem ((OpenPartialHomeomorph.open_source _).mem_nhds h)⟩)
      fun h => ⟨_, h2, h, he'.eventuallyEq_of_mem
        ((OpenPartialHomeomorph.open_source _).mem_nhds h)⟩, fun _ => h5, fun _ => h6⟩
  rcases J.exists_eq z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [h5 hx ▸ e.map_source (hs' ▸ mem_univ _), h6 hx ▸ e.map_source (hs' ▸ mem_univ _)]

/-- The perturbations on both necks correspond to each other. -/
private theorem middle_term_eq {e : ℝ × Y → ℝ × Y}
    (hl : ∀ x ∈ J.neck.left.source, e (J'.neck.left x) = J.neck.left x)
    (hr : ∀ x ∈ J.neck.right.source, e (J'.neck.right x) = J.neck.right x) (β : ℝ → ℝ)
    (v : ℝ × Y → PairSpace) (x : ℝ × Y) :
    J'.middle.term β (fun x => v (e x)) x = J.middle.term β v (e x) := by
  rcases J'.exists_eq x with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have hx' := (J.mem_left_iff J' h).1 hx
    rw [hl x hx']
    exact ((J'.middle_term (v := fun x => v (e x))).1 hx fun x hx =>
      congrArg v (hl x ((J.mem_left_iff J' h).1 hx)).symm).trans
        (J.middle_term.1 hx' fun _ _ => rfl).symm
  · have hx' := (J.mem_right_iff J' h).1 hx
    rw [hr x hx']
    refine ((J'.middle_term (v := fun x => v (e x))).2 hx fun x hx =>
      congrArg v (hr x ((J.mem_right_iff J' h).1 hx)).symm).trans
        (Eq.trans ?_ (J.middle_term.2 hx' fun _ _ => rfl).symm)
    rw [h]

/-- **Joints are unique**: lines which are joined in necks of the same length are isomorphic, with
their equations and the forms on both parts. -/
theorem exists_isFlat : ∃ (F : J'.line.bundle.Transport J.line.bundle) (θ : _),
    F.IsFlat J'.line.ends J.line.ends θ ∧
      (∀ {c : D'.Slice → Fin 3 → ℝ} (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (c, 0)) β,
        F.Relates (J'.equation hc β) (J.equation hc β)) ∧
      ∀ {B B'}, ∀ η ∈ J.forms B B', (fun x => F.value x (η (F.map x))) ∈ J'.forms B B' := by
  have := f.toHomeomorph.t2Space
  obtain ⟨e, hs, ht, hi, hl, hr⟩ := J.exists_isIdentification J' h
  have hi' : J'.line.bundle.plus.IsIdentification (J.line.bundle.stretch 1).plus e :=
    (hi.trans (J.line.bundle.isIdentification_stretch (G := 1) isOpen_univ fun _ _ =>
      rfl).1).of_eqOnSource ⟨by simp, fun _ _ => rfl⟩
  let F : J'.line.bundle.Transport J.line.bundle :=
    .ofIdentification isCompact_empty (fun _ _ => rfl) hi' hs ht
  have hF (x : ℝ × Y) (w : PairSpace) : F.value x w = w :=
    SpincBundle.Transport.value_ofIdentification _ _ _ _ _ x w
  have h1 : F.IsFlat J'.line.ends J.line.ends fun _ _ => 1 := by
    refine SpincBundle.Transport.isFlat_ofIdentification _ _ _ _ _ (fun _ => Matrix.PosDef.one) ?_
      fun _ _ => rfl
    rintro (k | k) p hp
    · have h0 : p.1 < 0 := by linarith [show 0 < -1 * p.1 from hp]
      exact (congrArg e (J'.outer_left h0).2).trans
        ((hl _ (J.outer_left h0).1).trans (J.outer_left h0).2.symm)
    · have h0 : 0 < p.1 := by linarith [show 0 < 1 * p.1 from hp]
      exact (congrArg e (J'.outer_right h0).2).trans
        ((hr _ (J.outer_right h0).1).trans (J.outer_right h0).2.symm)
  refine ⟨F, _, h1, fun hc β => ⟨rfl, rfl, fun {u} x hu => ?_⟩,
    fun η ⟨h2, ⟨ζ, hζ, h3⟩, ξ, hξ, h4⟩ => ⟨F.isForm_value_iff.2 h2,
      ⟨ζ, hζ, fun x hx => ?_⟩, ξ, hξ, fun x hx => ?_⟩⟩
  · have h2 : F.carry u = fun x => u (e x) :=
      (SpincBundle.Transport.carry_ofIdentification _ _ _ _ _ u).trans
        (funext fun x => stretchPair_of_eq_one u rfl)
    have h3 : J'.line.base x = J.line.base (e x) := by
      rcases J'.exists_eq x with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have hx' := (J.mem_left_iff J' h).1 hx
        rw [hl x hx', J'.base_left x hx, J.base_left x hx']
      · have hx' := (J.mem_right_iff J' h).1 hx
        rw [hr x hx', J'.base_right x hx, J.base_right x hx']
    have h4 (k : Unit ⊕ Unit) := (h1.term_carry hu k x).trans (hF _ _)
    have h5 : J'.weight 0 0 = J.weight 0 0 := funext fun t => by simp only [weight, h]
    refine Eq.trans ?_ (hF _ _).symm
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ((equation_one_term _ _).trans
      ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (h4 (.inl ())) (h4 (.inr ()))) h3).trans
        (equation_one_term _ _).symm)) ?_) ?_
    · exact (congrArg (J'.middle.term β · x) h2).trans (J.middle_term_eq J' h hl hr β u x)
    · rw [h2, h5]
      exact (J.change ⟨_, D.isTame, D.allowed, D.gaugeField_mem⟩ ⟨_, hc, ∅, fun _ _ _ => id⟩
        ⟨_, D''.isTame, D''.allowed, D''.gaugeField_mem⟩).middle_term_eq (J'.change _ _ _) h hl hr
          (fun t => J.weight 0 0 t - β t) u x
  · exact (hF _ _).trans ((congrArg η (hl x ((J.mem_left_iff J' h).1 hx))).trans
      (h3 x ((J.mem_left_iff J' h).1 hx)))
  · exact (hF _ _).trans ((congrArg η (hr x ((J.mem_right_iff J' h).1 hx))).trans
      (h4 x ((J.mem_right_iff J' h).1 hx)))

end FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint
