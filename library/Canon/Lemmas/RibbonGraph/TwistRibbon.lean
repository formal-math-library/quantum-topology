/-
A diagram that a motion of space carries onto a single ribbon over the centre of the square is a
single ribbon, and a deformation of such a diagram keeps its twist.
-/
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.TwistUnique

/-!
# Diagrams isotopic to a single ribbon

Let `A` and `B` be the one-point boundaries at the centre of the square, framed by the first
coordinate direction.  If a motion of space carries a diagram `D` from `A` to `B` onto a single
ribbon in the sense of `RibbonGraphB.Twist.HasTwist`, then `D` is itself a single ribbon
(`RibbonGraphB.Twist.exists_hasTwist_of_isIsotopy`):

* `D` has no coupon, because the figure of its image has none;
* the ribbon `r₀` with a base at the point of `A` is not an annulus, and its other base is free
  and lies at the point of `B`;
* the last map of the motion carries `r₀` into the arc of the image ribbon and fixes both ends,
  so it covers the whole arc (`RibbonGraphB.Twist.exists_eq_of_forall_mem_arc`); being injective
  on the diagram, it leaves no room for another ribbon (`RibbonGraphB.Twist.exists_isSingle`);
* hence the figure of `D` is that of the curve of `r₀`, run from the bottom to the top
  (`RibbonGraphB.Twist.IsSingle.figure_eq`), which is a framed ribbon
  (`RibbonGraphB.Twist.IsSingle.isParam`) and has a linking integral with its small push-offs
  (`RibbonGraphB.Twist.IsParam.exists_hasTwist`).

In a smooth family of diagrams the ribbon `r₀` runs through a family of framed arcs, along which the
linking integral is constant (`RibbonGraphB.Twist.hasTwist_iff_of_isDeformationStep`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB.Twist

variable {C : Type u} [Category.{v} C]

/-- A path in an arc that passes through the two ends of the arc passes through every point of
the arc. -/
theorem exists_eq_of_forall_mem_arc {c P : ℝ → ℝ × ℝ × ℝ} (hc : ContinuousOn c (Icc 0 1))
    (hinj : InjOn c (Icc 0 1)) (hP : ContinuousOn P (Icc 0 1))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, P s = c s') {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (h0 : P a = c 0) (h1 : P b = c 1)
    {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1) : ∃ s ∈ Icc (0 : ℝ) 1, P s = c s' := by
  let φ : Icc (0 : ℝ) 1 → ℝ × ℝ × ℝ := fun x => c x
  have hφc : Continuous φ := continuousOn_iff_continuous_domRestrict.mp hc
  have hφi : Function.Injective φ := fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy)
  have hemb : Topology.IsClosedEmbedding φ := hφc.isClosedEmbedding hφi
  let e := hemb.isEmbedding.toHomeomorph
  have hrange : ∀ x : Icc (0 : ℝ) 1, P x ∈ range φ := fun x => by
    obtain ⟨t, ht, h⟩ := hmem x x.2
    exact ⟨⟨t, ht⟩, h.symm⟩
  let g : Icc (0 : ℝ) 1 → ℝ := fun x => (e.symm ⟨P x, hrange x⟩ : Icc (0 : ℝ) 1)
  have hg : Continuous g := continuous_subtype_val.comp (e.symm.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp hP).subtype_mk _))
  have hgeq : ∀ x : Icc (0 : ℝ) 1, c (g x) = P x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨P x, hrange x⟩)
  have hg0 : g ⟨a, ha⟩ = 0 := by
    have h := hgeq ⟨a, ha⟩
    rw [h0] at h
    exact hinj (e.symm _).2 ⟨le_rfl, zero_le_one⟩ h
  have hg1 : g ⟨b, hb⟩ = 1 := by
    have h := hgeq ⟨b, hb⟩
    rw [h1] at h
    exact hinj (e.symm _).2 ⟨zero_le_one, le_rfl⟩ h
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hsub : Icc (0 : ℝ) 1 ⊆ range g :=
    (isPreconnected_range hg).Icc_subset ⟨_, hg0⟩ ⟨_, hg1⟩
  obtain ⟨x, hx⟩ := hsub hs'
  exact ⟨x, x.2, by rw [← hgeq x, hx]⟩

/-- A smooth framed curve from the centre of the bottom face of the cube to the centre of the
top face, injective, framed at both ends by the first coordinate direction and inside the open
cube between its ends, is a framed ribbon in the sense of `RibbonGraphB.Twist.IsParam`. -/
theorem isParam_of_mem_openCube {c v : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hv : ContDiff ℝ ∞ v) (hinj : InjOn c (Icc 0 1))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv c t, v t])
    (h0 : c 0 = (1 / 2, 1 / 2, 0)) (h1 : c 1 = (1 / 2, 1 / 2, 1)) (hv0 : v 0 = (1, 0, 0))
    (hv1 : v 1 = (1, 0, 0)) (hcube : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ openCube) : IsParam c v where
  contDiff := hc
  contDiff_frame := hv
  start := h0
  finish := h1
  isFramedArc := by
    have hcases : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact Or.inl h.symm
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    refine ⟨fun s hs t ht h => hinj hs ht (turn_injective h), fun t ht => ?_,
      by simp [hv0, turnL], by simp [hv1, turnL], by simp [h0, turn], by simp [h1, turn],
      fun t ht => ?_, fun t ht e he hx hz => ?_⟩
    · rw [(hasDerivAt_turn (hc.differentiable (by simp)).differentiableAt.hasDerivAt).deriv]
      have h := hind t ht
      rw [LinearIndependent.pair_iff] at h ⊢
      intro a b hab
      exact h a b (eq_zero_of_turnL_eq_zero (by rw [turnL_add_smul, ← hab]))
    · rcases hcases t ht with rfl | rfl | h
      · simp [h0, turn]
      · simp [h1, turn]
      · have hx := (hcube t h).1.1
        simp only [turn]
        rw [abs_lt]
        constructor <;> linarith [hx.1, hx.2]
    · simp only [turn] at hz
      rcases hcases t ht with rfl | rfl | h
      · rcases he with rfl | rfl
        · rfl
        · rw [h0, h1] at hz
          norm_num at hz
      · rcases he with rfl | rfl
        · rw [h0, h1] at hz
          norm_num at hz
        · rfl
      · have hzt := (hcube t h).2
        rcases he with rfl | rfl
        · rw [h0] at hz
          exact absurd hz hzt.1.ne'
        · rw [h1] at hz
          exact absurd hz hzt.2.ne

/-- Reversing the parameter of a ribbon and its direction does not change its figure. -/
theorem ribbonFigure_reverse (c v : ℝ → ℝ × ℝ × ℝ) (X : C) (d : Bool) :
    ribbonFigure (fun s => c (1 - s)) (fun s => v (1 - s)) X (!d) = ribbonFigure c v X d := by
  have hd : outward (!d) = -outward d := by cases d <;> simp [outward]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, a, ha, b, hb, -e, ?_⟩
    rw [deriv_comp_const_sub, hd, mul_neg, neg_smul, smul_neg, neg_neg, smul_neg, neg_smul]
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, a, ha, b, hb, -e, ?_⟩
    rw [deriv_comp_const_sub, hd, mul_neg, neg_smul, smul_neg, neg_neg, smul_neg, neg_smul,
      neg_neg]
    simp only [sub_sub_cancel]

/-- The figure of a framed ribbon has a linking integral with its small push-offs. -/
theorem IsParam.exists_hasTwist {c v : ℝ → ℝ × ℝ × ℝ} (hp : IsParam c v) (X : C) (d : Bool) :
    ∃ L, HasTwist (ribbonFigure c v X d) L := by
  have hturn : ContDiff ℝ ∞ turn := by
    unfold turn
    fun_prop
  have hturnL : ContDiff ℝ ∞ turnL := by
    unfold turnL
    fun_prop
  obtain ⟨ε₀, hε₀, hconst⟩ := GaussLinking.exists_pos_forall_pushLinking_eq
    (c := fun _ s => turn (c s)) (v := fun _ s => turnL (v s))
    ((hturn.comp (hp.contDiff.comp contDiff_snd)).of_le (by simp))
    ((hturnL.comp (hp.contDiff_frame.comp contDiff_snd)).of_le (by simp))
    (fun _ _ => hp.isFramedArc)
  exact ⟨_, c, v, X, d, hp, rfl, ε₀, hε₀, fun ε hε =>
    hconst 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ ε hε ε₀ ⟨hε₀, le_rfl⟩⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram that a map of space carries onto a single ribbon has no coupon. -/
theorem isEmpty_coupons_of_map_eq_ribbonFigure {A B : Boundary C} {D : Diagram A B}
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c v : ℝ → ℝ × ℝ × ℝ} {X : C} {d : Bool}
    (hfig : D.figure.map h = ribbonFigure c v X d) : IsEmpty (Fin D.graph.coupons) := by
  have h2 : (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (h ∘ w.1, w.2)) '' D.couponFigure =
      ∅ := congrArg Prod.snd hfig
  rw [image_eq_empty, Diagram.couponFigure, range_eq_empty_iff] at h2
  exact h2

/-- A map of space that carries a diagram onto a single ribbon maps the points of the ribbons of
the diagram to points of that ribbon. -/
theorem exists_map_strand_eq {A B : Boundary C} {D : Diagram A B}
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c v : ℝ → ℝ × ℝ × ℝ} {X : C} {d : Bool}
    (hfig : D.figure.map h = ribbonFigure c v X d) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ s' ∈ Icc (0 : ℝ) 1, h (D.strand r s) = c s' := by
  have hz : (h (D.strand r s),
      fderiv ℝ h (D.strand r s) ((1 * outward (D.graph.dir r)) • deriv (D.strand r) s),
      fderiv ℝ h (D.strand r s) ((1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s),
      D.colouring.ribbon r) ∈ (D.figure.map h).1 :=
    ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  rw [hfig] at hz
  obtain ⟨s', hs', a, -, b, -, e, he⟩ := hz
  exact ⟨s', hs', congrArg Prod.fst he⟩

/-- In a diagram between one-point objects at the centre of the square, a free base of a ribbon
lies over the centre, on the bottom or the top face, and the framing there is the first
coordinate direction. -/
theorem free_end_centre {X : C} {d : Bool} {A B : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hB : B.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) (D : Diagram A B)
    {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b) :
    (∃ top, D.strand b.1 (level b.2) = (1 / 2, 1 / 2, level top)) ∧
      D.framing b.1 (level b.2) = (1, 0, 0) := by
  obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end b hb
  have ha' : a = ((1 / 2, 1 / 2), (1, 0), X, d) := by
    cases top
    · simpa [hA] using ha
    · simpa [hB] using ha
  subst ha'
  exact ⟨⟨top, hv.1⟩, hv.2.1⟩

/-- The parameter of a ribbon that is run through from its base `e`. -/
def fromBase (e : Bool) (s : ℝ) : ℝ :=
  cond e (1 - s) s

theorem contDiff_fromBase (e : Bool) : ContDiff ℝ ∞ (fromBase e) := by
  cases e
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

theorem fromBase_zero (e : Bool) : fromBase e 0 = level e := by
  cases e <;> simp [fromBase, level]

theorem fromBase_one (e : Bool) : fromBase e 1 = level !e := by
  cases e <;> simp [fromBase, level]

/-- The diagram `D` consists of the one ribbon `r`, whose base `e` lies on the bottom. -/
structure IsSingle {A B : Boundary C} (D : Diagram A B) (r : Fin D.graph.ribbons) (e : Bool) :
    Prop where
  isEmpty_coupons : IsEmpty (Fin D.graph.coupons)
  eq : ∀ r', r' = r
  annular : D.graph.annular r = false
  bottom : D.strand r (level e) = (1 / 2, 1 / 2, 0)

namespace IsSingle

variable {A B : Boundary C} {D : Diagram A B} {r : Fin D.graph.ribbons} {e : Bool}

/-- The figure of a diagram that is one ribbon is that of the ribbon, run through from the
bottom. -/
theorem figure_eq (h : IsSingle D r e) :
    D.figure = ribbonFigure (fun s => D.strand r (fromBase e s))
      (fun s => D.framing r (fromBase e s)) (D.colouring.ribbon r) (e ^^ D.graph.dir r) := by
  have := h.isEmpty_coupons
  have key : D.figure = ribbonFigure (D.strand r) (D.framing r) (D.colouring.ribbon r)
      (D.graph.dir r) := by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (range_eq_empty _)
    · rintro ⟨r', s, hs, a, ha, b, hb, e, rfl⟩
      obtain rfl := h.eq r'
      exact ⟨s, hs, a, ha, b, hb, e, rfl⟩
    · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
  cases e
  · simpa [fromBase] using key
  · simpa [fromBase] using key.trans (ribbonFigure_reverse _ _ _ _).symm

/-- A ribbon that is a diagram between one-point objects at the centre of the square is a framed
ribbon from the bottom to the top. -/
theorem isParam {X : C} {d : Bool} (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hB : B.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) (h : IsSingle D r e) :
    IsParam (fun s => D.strand r (fromBase e s)) fun s => D.framing r (fromBase e s) := by
  have := h.isEmpty_coupons
  have hfree (e : Bool) : D.graph.IsFree (r, e) := ⟨h.annular, fun c => isEmptyElim c⟩
  have hinj : InjOn (D.strand r) (Icc 0 1) := fun s hs t ht hst => by
    rcases (D.strand_injective r r s t hs ht hst).2 with h' | ⟨h', -⟩
    · exact h'
    · rw [h.annular] at h'
      exact absurd h' Bool.false_ne_true
  have htop : D.strand r (level !e) = (1 / 2, 1 / 2, 1) := by
    obtain ⟨⟨top, ht⟩, -⟩ := free_end_centre hA hB D (hfree !e)
    cases top
    · have h' := hinj (level_mem_Icc e) (level_mem_Icc (!e)) (h.bottom.trans ht.symm)
      cases e <;> simp [level] at h'
    · exact ht
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : fromBase e s ∈ Icc (0 : ℝ) 1 := by
    cases e
    · exact hs
    · exact ⟨by simpa [fromBase] using hs.2, by simpa [fromBase] using hs.1⟩
  refine isParam_of_mem_openCube ((D.strand_contDiff r).comp (contDiff_fromBase e))
    ((D.framing_contDiff r).comp (contDiff_fromBase e)) (fun s hs t ht hst => ?_) (fun t ht => ?_)
    ?_ ?_ ?_ ?_ fun t ht => ?_
  · have h' := hinj (hmem hs) (hmem ht) hst
    cases e
    · exact h'
    · simpa [fromBase] using h'
  · have hind := D.framing_independent r _ (hmem ht)
    cases e
    · exact hind
    · simp only [fromBase, cond_true] at hind ⊢
      rw [deriv_comp_const_sub]
      rw [LinearIndependent.pair_iff] at hind ⊢
      intro a b hab
      have h2 := hind (-a) b (by rw [neg_smul, ← smul_neg]; exact hab)
      exact ⟨neg_eq_zero.mp h2.1, h2.2⟩
  · simpa only [fromBase_zero] using h.bottom
  · simpa only [fromBase_one] using htop
  · simpa only [fromBase_zero] using (free_end_centre hA hB D (hfree e)).2
  · simpa only [fromBase_one] using (free_end_centre hA hB D (hfree !e)).2
  · refine D.strand_mem_openCube r _ (hmem ⟨ht.1.le, ht.2.le⟩) fun e' _ => ?_
    cases e <;> cases e' <;> simp only [fromBase, cond_true, cond_false, level] <;>
      simp [ht.1.ne', ht.2.ne, sub_eq_zero, ht.2.ne']

end IsSingle

/-- A diagram between one-point objects at the centre of the square that a map of space, which fixes
the complement of the open cube, carries onto a single ribbon is itself a single ribbon. -/
theorem exists_isSingle {X : C} {d : Bool} {A B : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hB : B.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {D : Diagram A B}
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Continuous h) (hfix : ∀ p ∉ openCube, h p = p)
    (hinj : InjOn h D.support) {c' v' : ℝ → ℝ × ℝ × ℝ} {X' : C} {d' : Bool} (hp' : IsParam c' v')
    (hfig : D.figure.map h = ribbonFigure c' v' X' d') : ∃ r e, IsSingle D r e := by
  have := isEmpty_coupons_of_map_eq_ribbonFigure hfig
  obtain ⟨⟨r₀, e₀⟩, hfree, hbot⟩ := D.boundary_covered false ((1 / 2, 1 / 2), (1, 0), X, d)
    (by rw [if_neg Bool.false_ne_true, hA]; rfl)
  have hann : D.graph.annular r₀ = false := hfree.1
  have hfree' : D.graph.IsFree (r₀, !e₀) := ⟨hann, fun c => isEmptyElim c⟩
  obtain ⟨⟨top, htop⟩, -⟩ := free_end_centre hA hB D hfree'
  have hbot' : D.strand r₀ (level e₀) = (1 / 2, 1 / 2, 0) := hbot
  have htop' : D.strand r₀ (level !e₀) = (1 / 2, 1 / 2, 1) := by
    cases top
    · rcases (D.strand_injective r₀ r₀ _ _ (level_mem_Icc e₀) (level_mem_Icc (!e₀))
        (hbot.trans htop.symm)).2 with h | ⟨h, -⟩
      · cases e₀ <;> simp [level] at h
      · rw [hann] at h
        exact absurd h Bool.false_ne_true
    · exact htop
  have hnot0 : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∉ openCube := fun h => lt_irrefl _ h.2.1
  have hnot1 : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∉ openCube := fun h => lt_irrefl _ h.2.2
  have hcov : ∀ s' ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, h (D.strand r₀ s) = c' s' :=
    fun s' hs' => exists_eq_of_forall_mem_arc (P := fun s => h (D.strand r₀ s))
      hp'.contDiff.continuous.continuousOn
      (fun s hs t ht h => hp'.isFramedArc.injOn hs ht (congrArg turn h))
      (hh.comp (D.strand_contDiff r₀).continuous).continuousOn
      (fun s hs => exists_map_strand_eq hfig r₀ hs) (level_mem_Icc e₀) (level_mem_Icc (!e₀))
      (by rw [hbot', hfix _ hnot0, hp'.start]) (by rw [htop', hfix _ hnot1, hp'.finish]) hs'
  refine ⟨r₀, e₀, this, fun r => ?_, hann, hbot'⟩
  obtain ⟨s', hs', h1⟩ := exists_map_strand_eq hfig r (s := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨s, hs, h2⟩ := hcov s' hs'
  exact (D.strand_injective r r₀ 0 s ⟨le_rfl, zero_le_one⟩ hs
    (hinj (D.strand_mem_support r ⟨le_rfl, zero_le_one⟩) (D.strand_mem_support r₀ hs)
      (h1.trans h2.symm))).1

/-- A diagram between one-point objects at the centre of the square that a motion of space carries
onto a single ribbon is itself a single ribbon: it has a linking integral with its push-offs. -/
theorem exists_hasTwist_of_isIsotopy {X : C} {d : Bool} {A B : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hB : B.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {D D' : Diagram A B}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : D.IsIsotopy H D') {L' : ℝ}
    (hL : HasTwist D'.figure L') : ∃ L, HasTwist D.figure L := by
  obtain ⟨hH, -, ⟨K, -, hKsub, hK⟩, hstep, hD'⟩ := h
  obtain ⟨c', v', X', d', hp', hfig', -⟩ := hL
  obtain ⟨r, e, hr⟩ := exists_isSingle hA hB
    (hH.continuous.comp (continuous_const.prodMk continuous_id))
    (fun p hp => hK 1 p fun hp' => hp (interior_cube_subset_openCube (interior_mono hKsub hp')))
    (hstep 1 ⟨zero_le_one, le_rfl⟩).1 hp'
    ((FurtherNotions.CouponTurn.eq_of_forgetParameters_eq hD' (by rw [hfig']; rfl)).symm.trans hfig')
  rw [hr.figure_eq]
  exact (hr.isParam hA hB).exists_hasTwist _ _

/-- The diagrams of a smooth family that has one ribbon at one time have the same linking integral
of the ribbon with its push-offs. -/
theorem exists_hasTwist_diagram {X : C} {d : Bool} {A B : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hB : B.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) (F : Diagram.Family A B univ) {t₀ : ℝ} {L₀ : ℝ}
    (hL : HasTwist (F.diagram t₀ trivial).figure L₀) :
    ∃ L, ∀ t ∈ Icc (0 : ℝ) 1, HasTwist (F.diagram t trivial).figure L := by
  obtain ⟨c, v, X', d', hp, hfig, -⟩ := hL
  obtain ⟨r, e, hr⟩ := exists_isSingle hA hB continuous_id (fun _ _ => rfl) (injOn_id _) hp
    ((Figure.map_id _).trans hfig)
  have hfree : F.graph.IsFree (r, e) := ⟨hr.annular, fun c => hr.isEmpty_coupons.elim c⟩
  have key (t : ℝ) : IsSingle (F.diagram t trivial) r e := ⟨hr.isEmpty_coupons, hr.eq, hr.annular,
    (F.strand_free_eq isPreconnected_univ hfree (mem_univ t) (mem_univ t₀)).trans hr.bottom⟩
  have hturn : ContDiff ℝ ∞ turn := by
    unfold turn
    fun_prop
  have hturnL : ContDiff ℝ ∞ turnL := by
    unfold turnL
    fun_prop
  have hbase : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, fromBase e z.2) :=
    contDiff_fst.prodMk ((contDiff_fromBase e).comp contDiff_snd)
  have hs : ContDiff ℝ ∞ (F.strand r) :=
    contDiffOn_univ.1 ((F.strand_contDiffOn r).mono fun _ _ => ⟨trivial, trivial⟩)
  have hf : ContDiff ℝ ∞ (F.framing r) :=
    contDiffOn_univ.1 ((F.framing_contDiffOn r).mono fun _ _ => ⟨trivial, trivial⟩)
  obtain ⟨ε₀, hε₀, hconst⟩ := GaussLinking.exists_pos_forall_pushLinking_eq
    (c := fun u s => turn (F.strand r (u, fromBase e s)))
    (v := fun u s => turnL (F.framing r (u, fromBase e s)))
    ((hturn.comp (hs.comp hbase)).of_le (by simp)) ((hturnL.comp (hf.comp hbase)).of_le (by simp))
    fun u _ => ((key u).isParam hA hB).isFramedArc
  exact ⟨_, fun t ht => ⟨_, _, _, _, (key t).isParam hA hB, (key t).figure_eq, ε₀, hε₀,
    fun ε hε => hconst t ht 0 ⟨le_rfl, zero_le_one⟩ ε hε ε₀ ⟨hε₀, le_rfl⟩⟩⟩

/-- A deformation through diagrams between one-point objects at the centre of the square keeps the
linking integral of a single ribbon with its push-offs. -/
theorem hasTwist_iff_of_isDeformationStep {X : C} {d : Bool} {A B : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)})
    (hB : B.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {D D' : Diagram A B}
    (h : D.IsDeformationStep D') (L : ℝ) : HasTwist D.figure L ↔ HasTwist D'.figure L := by
  obtain ⟨F, rfl, rfl⟩ := h.exists_family
  constructor
  all_goals
    intro hL
    obtain ⟨L', h'⟩ := exists_hasTwist_diagram hA hB F hL
    have h0 := h' 0 ⟨le_rfl, zero_le_one⟩
    have h1 := h' 1 ⟨zero_le_one, le_rfl⟩
  · rwa [hasTwist_unique hL h0]
  · rwa [hasTwist_unique hL h1]

end RibbonGraphB.Twist
