import Canon.Diagram.MarkedSymmetry
import Canon.Other.Proofs.Knot.Surface.MarkedDiagram

/-!
# Marked corners and marked pairs of corners

`Diagram.MarkedDiagram` marks one of the four corners at every vertex, `Canon.MarkedDiagram` a pair
of opposite corners.  This file compares the two: a marked corner determines the pair that contains
it, every diagram with marked pairs arises in this way, and reversal of components is the same
operation on both sides.

## Main definitions and results

* `Published3.Links.MarkedDiagram.toPair`: the diagram in which the pair of opposite corners
  containing the marked corner is marked.
* `Published3.Links.MarkedDiagram.ofPair`, `Published3.Links.MarkedDiagram.toPair_ofPair`: every
  diagram with marked pairs is of this form.
* `Published3.Links.MarkedDiagram.toPair_eq_iff`: two diagrams have the same marked pairs exactly
  when their marked corners are equal or opposite.
* `Published3.Links.MarkedDiagram.toPair_reorient`,
  `Published3.Links.MarkedDiagram.reverseComponents_eq`: reversal of components agrees.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n : ℕ}

/-- The parameter of the circle `ℝ / 2π` that corresponds to the parameter `t` of `ℝ / ℤ`. -/
def angle (t : ℝ) : ℝ := 2 * Real.pi * t

/-- The change of parameter commutes with reversal. -/
lemma angle_neg (t : ℝ) : angle (-t) = -angle t := by simp [angle]

/-- The change of parameter takes one turn to `2π`. -/
lemma angle_add_one (t : ℝ) : angle (t + 1) = angle t + 2 * Real.pi := by
  simp only [angle]; ring

/-- The change of parameter commutes with the reversal of chosen components. -/
lemma angle_flipParam (b : Bool) (t : ℝ) :
    angle (Canon.PlaneDiagram.flipParam b t) = Diagram.PlaneDiagram.flipParam b (angle t) := by
  cases b
  · rfl
  · exact angle_neg t

/-- Two parameters name the same point of the circles `ℝ / ℤ` exactly when the corresponding
parameters name the same point of the circles `ℝ / 2π`. -/
lemma sameParam_angle {i j : Fin n} {s t : ℝ} :
    Diagram.SameParam i j (angle s) (angle t) ↔ Canon.SameParam (i, s) (j, t) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h : 2 * Real.pi * (s - t) = 2 * Real.pi * k := by
      simp only [angle] at hk
      linarith
    have := mul_left_cancel₀ (by positivity) h
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [angle] at hk ⊢
    push_cast
    rw [hk]
    ring

/-- The change of parameter is smooth. -/
lemma contMDiff_angle : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ angle :=
  (contDiff_const.mul contDiff_id).contMDiff

/-- The velocity of a curve after the change of the parameter is `2π` times its velocity. -/
lemma curveVelocity_comp_angle {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (t : ℝ) :
    (Canon.curveVelocity J (fun u => γ (angle u)) t : E) =
      (2 * Real.pi) • (mfderiv 𝓘(ℝ) J γ (angle t) (1 : ℝ) : E) := by
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) angle t ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).const_smul (2 * Real.pi)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ) J (fun u => γ (angle u)) t _ :=
    ((hγ.mdifferentiable (by simp)) (angle t)).hasMFDerivAt.comp t h1
  show mfderiv 𝓘(ℝ) J (fun u => γ (angle u)) t (1 : ℝ) = _
  rw [h2.mfderiv]
  exact map_smul (mfderiv 𝓘(ℝ) J γ (angle t)) (2 * Real.pi) (1 : ℝ)

/-- Whether the half-branch ahead bounds the marked corner depends only on the point of the
circle. -/
lemma isAhead_congr (D : Diagram.MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}
    (h : Diagram.SameParam i j s t) : D.IsAhead i s ↔ D.IsAhead j t := by
  obtain ⟨rfl, k, hk⟩ := h
  have hp : Function.Periodic (D.IsAhead i) (2 * Real.pi) := fun u =>
    propext (D.isAhead_periodic i u)
  rw [show s = t + k * (2 * Real.pi) by linarith]
  exact iff_of_eq (hp.int_mul k t)

/-- The point of a component depends only on the point of the circle. -/
lemma apply_congr (D : Diagram.MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}
    (h : Diagram.SameParam i j s t) : D i s = D j t := by
  obtain ⟨rfl, k, hk⟩ := h
  rw [show s = t + k * (2 * Real.pi) by linarith]
  exact (D.periodic i).int_mul k t

variable [IsManifold J ∞ F] [T2Space F]

/-- The marked diagram `D` with the pair of opposite corners that contains the marked corner marked
at every vertex, and with circles of length one.  The corner spanned by the two velocities belongs
to the marked pair exactly when the marked corner lies ahead on both branches or behind on both. -/
def toPair (D : Diagram.MarkedDiagram J F n) : Canon.MarkedDiagram J F where
  numComponents := n
  curve i t := D i (angle t)
  IsMarked p q := (D p.1 (angle p.2) = D q.1 (angle q.2) ∧ ¬ Canon.SameParam p q) ∧
    (D.IsAhead p.1 (angle p.2) ↔ D.IsAhead q.1 (angle q.2))
  finrank_eq := D.finrank_eq_two'
  smooth i := (D.contMDiff i).comp contMDiff_angle
  periodic i t := by
    show D i (angle (t + 1)) = D i (angle t)
    rw [angle_add_one]
    exact D.periodic i _
  velocity_ne_zero i t := by
    intro h
    refine D.mfderiv_ne_zero' i (angle t) (ContinuousLinearMap.ext_ring ?_)
    exact (smul_eq_zero.1 ((curveVelocity_comp_angle (D.contMDiff i) t).symm.trans h)).resolve_left
      (by positivity)
  isInteriorPoint i t := D.interior' i _
  no_triple p q r h h' := by
    have := D.no_triple h.symm h'
    simp only [sameParam_angle] at this
    rcases this with h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  transverse p q h hne := by
    have h1 := D.transversal h (mt sameParam_angle.1 hne)
    rw [curveVelocity_comp_angle (D.contMDiff p.1), curveVelocity_comp_angle (D.contMDiff q.1)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h2 := LinearIndependent.pair_iff.1 h1 (a * (2 * Real.pi)) (b * (2 * Real.pi))
      ((congrArg₂ (· + ·) (mul_smul _ _ _) (mul_smul _ _ _)).trans hab)
    exact ⟨(mul_eq_zero.1 h2.1).resolve_right (by positivity),
      (mul_eq_zero.1 h2.2).resolve_right (by positivity)⟩
  marked_symm p q h := ⟨⟨h.1.1.symm, fun h' => h.1.2 h'.symm⟩, h.2.symm⟩
  marked_congr p q p' q' hp hq h := by
    have hp' := sameParam_angle.2 hp
    have hq' := sameParam_angle.2 hq
    refine ⟨⟨?_, fun h' => h.1.2 (hp.trans (h'.trans hq.symm))⟩, ?_⟩
    · rw [← apply_congr D hp', ← apply_congr D hq']
      exact h.1.1
    · rw [← isAhead_congr D hp', ← isAhead_congr D hq']
      exact h.2
  marked_double p q h := h.1

/-- Two diagrams with marked pairs of corners are equal when they have the same components and the
same marked pairs. -/
lemma pair_ext {D D' : Canon.MarkedDiagram J F} (h : D.numComponents = D'.numComponents)
    (hc : ∀ i t, D.curve i t = D'.curve (Fin.cast h i) t)
    (hm : ∀ p q, D.IsMarked p q ↔ D'.IsMarked (Fin.cast h p.1, p.2) (Fin.cast h q.1, q.2)) :
    D = D' := by
  obtain ⟨m, c, M⟩ := D
  obtain ⟨m', c', M'⟩ := D'
  obtain rfl : m = m' := h
  obtain rfl : c = c' := funext fun i => funext fun t => hc i t
  obtain rfl : M = M' := funext fun p => funext fun q => propext (hm p q)
  rfl

/-- The branches at the parameters `s` and `t` of two components span a marked corner of `toPair D`
exactly when they meet at a vertex and the marked corner of `D` lies ahead on both branches or
behind on both. -/
lemma toPair_isMarked_iff (D : Diagram.MarkedDiagram J F n) (p q : Fin n × ℝ) :
    (toPair D).IsMarked p q ↔
      (D p.1 (angle p.2) = D q.1 (angle q.2) ∧ ¬ Canon.SameParam p q) ∧
        (D.IsAhead p.1 (angle p.2) ↔ D.IsAhead q.1 (angle q.2)) := Iff.rfl

omit [IsManifold J ∞ F] [T2Space F] in
/-- At a vertex of a diagram with some components reversed, the half-branch ahead bounds the marked
corner if it did so before and the component keeps its direction, or it did not and the component is
reversed. -/
lemma reorient_isAhead_iff (D : Diagram.MarkedDiagram J F n) (ε : Fin n → Bool) {i j : Fin n}
    {s t : ℝ} (h : D.reorient ε i s = D.reorient ε j t) (hne : ¬ Diagram.SameParam i j s t) :
    (D.reorient ε).IsAhead i s ↔
      (D.IsAhead i (Diagram.PlaneDiagram.flipParam (ε i) s) ↔ ε i = false) :=
  and_iff_right ⟨_, _, h, fun h' => hne ((Diagram.PlaneDiagram.sameParam_flipParam ε).1 h')⟩

/-- The marked pairs of corners of `toPair D` with some components reversed are those of `toPair` of
`D` with these components reversed. -/
lemma reverseComponents_isMarked_iff (D : Diagram.MarkedDiagram J F n) (ε : Fin n → Bool)
    (p q : Fin n × ℝ) :
    (toPair (D.reorient ε)).IsMarked p q ↔ ((toPair D).reverseComponents ε).IsMarked p q := by
  have hc : ∀ i t, D i (angle (Canon.PlaneDiagram.flipParam (ε i) t)) =
      D.reorient ε i (angle t) := fun i t => congrArg (D i) (angle_flipParam (ε i) t)
  have hd : (toPair D).IsDouble (p.1, Canon.PlaneDiagram.flipParam (ε p.1) p.2)
      (q.1, Canon.PlaneDiagram.flipParam (ε q.1) q.2) ↔
      D.reorient ε p.1 (angle p.2) = D.reorient ε q.1 (angle q.2) ∧ ¬ Canon.SameParam p q :=
    and_congr (Eq.congr (hc _ _) (hc _ _)) (not_congr (Canon.PlaneDiagram.sameParam_flip ε p q))
  refine (toPair_isMarked_iff _ p q).trans (Iff.trans ?_ (and_congr_left' hd.symm))
  refine and_congr_right fun h => ?_
  have hm : (toPair D).IsMarked (p.1, Canon.PlaneDiagram.flipParam (ε p.1) p.2)
      (q.1, Canon.PlaneDiagram.flipParam (ε q.1) q.2) ↔
      (D.IsAhead p.1 (Diagram.PlaneDiagram.flipParam (ε p.1) (angle p.2)) ↔
        D.IsAhead q.1 (Diagram.PlaneDiagram.flipParam (ε q.1) (angle q.2))) := by
    rw [← angle_flipParam, ← angle_flipParam]
    exact and_iff_right (hd.2 h)
  have hne : ¬ Diagram.SameParam p.1 q.1 (angle p.2) (angle q.2) := fun h' =>
    h.2 (sameParam_angle.1 h')
  have hne' : ¬ Diagram.SameParam q.1 p.1 (angle q.2) (angle p.2) := fun h' =>
    h.2 (sameParam_angle.1 h').symm
  rw [reorient_isAhead_iff D ε h.1 hne, reorient_isAhead_iff D ε h.1.symm hne']
  refine Iff.trans ?_ (iff_congr hm Iff.rfl).symm
  generalize ε p.1 = a, ε q.1 = b
  cases a <;> cases b <;> simp <;> tauto

/-- Reversing the direction of some components is the same operation on diagrams with marked
corners and on diagrams with marked pairs of corners. -/
theorem toPair_reorient (D : Diagram.MarkedDiagram J F n) (ε : Fin n → Bool) :
    toPair (D.reorient ε) = (toPair D).reverseComponents ε :=
  pair_ext rfl (fun i t => congrArg (D i) (angle_flipParam (ε i) t).symm)
    (reverseComponents_isMarked_iff D ε)

/-- The parameter of the circle `ℝ / ℤ` that corresponds to the parameter `t` of `ℝ / 2π`. -/
def turn (t : ℝ) : ℝ := t / (2 * Real.pi)

/-- `turn` is a right inverse of `angle`. -/
lemma angle_turn (t : ℝ) : angle (turn t) = t := by
  simp only [turn, angle]; field_simp

/-- `turn` is a left inverse of `angle`. -/
lemma turn_angle (t : ℝ) : turn (angle t) = t := by
  simp only [turn, angle]; field_simp

/-- The inverse change of parameter takes `2π` to one turn. -/
lemma turn_add (t : ℝ) : turn (t + 2 * Real.pi) = turn t + 1 := by
  simp only [turn]; field_simp

/-- The inverse change of parameter is smooth. -/
lemma contMDiff_turn : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ turn :=
  (contDiff_id.div_const (2 * Real.pi)).contMDiff

omit [IsManifold J ∞ F] [T2Space F] in
/-- The velocity of a curve after the change of the parameter is its velocity divided by `2π`. -/
lemma mfderiv_comp_turn {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ) J ∞ γ) (t : ℝ) :
    (mfderiv 𝓘(ℝ) J (fun u => γ (turn u)) t (1 : ℝ) : E) =
      (2 * Real.pi)⁻¹ • (Canon.curveVelocity J γ (turn t) : E) := by
  have h := curveVelocity_comp_angle (hγ.comp contMDiff_turn) (turn t)
  have h1 : (fun u => (γ ∘ turn) (angle u)) = γ := funext fun u => congrArg γ (turn_angle u)
  rw [h1, angle_turn] at h
  rw [h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rfl

/-- The order of the points of numbered circles: by the number of the circle, then by the
parameter in `[0, 1)`. -/
def Before (p q : Fin n × ℝ) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ Int.fract p.2 < Int.fract q.2

/-- Which point comes first depends only on the points of the circles. -/
lemma before_congr {p p' q q' : Fin n × ℝ} (hp : Canon.SameParam p p')
    (hq : Canon.SameParam q q') : Before p q ↔ Before p' q' := by
  obtain ⟨h1, k, hk⟩ := hp
  obtain ⟨h2, l, hl⟩ := hq
  rw [Before, Before, hk, hl, h1, h2, Int.fract_add_intCast, Int.fract_add_intCast]

/-- Of two different points of the circles exactly one comes first. -/
lemma before_iff_not {p q : Fin n × ℝ} (h : ¬ Canon.SameParam p q) : Before p q ↔ ¬ Before q p := by
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · simp [Before, h1, h1.le, h1.ne, h1.ne']
  · have h2 : Int.fract p.2 ≠ Int.fract q.2 := fun h2 => h ⟨h1, by
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h2
      exact ⟨-k, by push_cast; linarith⟩⟩
    simpa [Before, h1] using h2.le_iff_lt.symm
  · simp [Before, h1, h1.le, h1.ne, h1.ne']

/-- The point of a component depends only on the point of the circle. -/
lemma curve_congr (X : Canon.MarkedDiagram J F) {p q : Fin X.numComponents × ℝ}
    (h : Canon.SameParam p q) : X.curve p.1 p.2 = X.curve q.1 q.2 := by
  obtain ⟨h1, k, hk⟩ := h
  rw [← h1, hk]
  simpa using ((X.periodic p.1).int_mul k p.2).symm

/-- Whether a half-branch ahead is chosen depends only on the point of the circle. -/
lemma ahead_congr (X : Canon.MarkedDiagram J F) {p p' : Fin X.numComponents × ℝ}
    (h : Canon.SameParam p p') (q : Fin X.numComponents × ℝ) :
    X.IsDouble p q ∧ (X.IsMarked p q ∨ Before p q) ↔
      X.IsDouble p' q ∧ (X.IsMarked p' q ∨ Before p' q) := by
  have hq : Canon.SameParam q q := ⟨rfl, 0, by simp⟩
  refine and_congr (and_congr ?_ (not_congr ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩))
    (or_congr ⟨X.marked_congr _ _ _ _ h hq, X.marked_congr _ _ _ _ h.symm hq⟩ (before_congr h hq))
  rw [curve_congr X h]

/-- The diagram `X` with marked pairs of corners, read as a diagram with marked corners: of the
marked pair the corner spanned by the two velocities is chosen if it belongs to the pair, and
otherwise the corner ahead on the branch that comes first. -/
def ofPair (X : Canon.MarkedDiagram J F) : Diagram.MarkedDiagram J F X.numComponents where
  toFun i t := X.curve i (turn t)
  finrank_eq_two' := X.finrank_eq
  contMDiff' i := (X.smooth i).comp contMDiff_turn
  periodic' i t := by
    show X.curve i (turn (t + 2 * Real.pi)) = X.curve i (turn t)
    rw [turn_add]
    exact X.periodic i _
  interior' i t := X.isInteriorPoint i _
  mfderiv_ne_zero' i t h := by
    have h1 := mfderiv_comp_turn (X.smooth i) t
    rw [h] at h1
    exact X.velocity_ne_zero i (turn t) ((smul_eq_zero.1 h1.symm).resolve_left (by positivity))
  transversal' i j s t h hne := by
    have h1 := X.transverse (i, turn s) (j, turn t) h fun h' => hne (by
      simpa only [angle_turn] using sameParam_angle.2 h')
    rw [mfderiv_comp_turn (X.smooth i), mfderiv_comp_turn (X.smooth j)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h2 := LinearIndependent.pair_iff.1 h1 (a * (2 * Real.pi)⁻¹) (b * (2 * Real.pi)⁻¹)
      ((congrArg₂ (· + ·) (mul_smul _ _ _) (mul_smul _ _ _)).trans hab)
    exact ⟨(mul_eq_zero.1 h2.1).resolve_right (by positivity),
      (mul_eq_zero.1 h2.2).resolve_right (by positivity)⟩
  no_triple' i j k s t u h h' := by
    have := X.no_triple (j, turn t) (i, turn s) (k, turn u) h.symm h'
    simp only [← sameParam_angle, angle_turn] at this
    rcases this with ⟨h1, m, hm⟩ | h1 | h1
    · exact Or.inl ⟨h1.symm, -m, by push_cast; linarith⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  IsAhead i t := ∃ q, X.IsDouble (i, turn t) q ∧
    (X.IsMarked (i, turn t) q ∨ Before (i, turn t) q)
  isAhead_periodic' i t := by
    rw [turn_add]
    exact exists_congr fun q =>
      ahead_congr X (p := (i, turn t + 1)) (p' := (i, turn t)) ⟨rfl, -1, by push_cast; ring⟩ q
  isAhead_crossing' i s := fun ⟨q, hq, _⟩ => by
    refine ⟨q.1, angle q.2, ?_, fun h => hq.2 (sameParam_angle.1 (by rwa [angle_turn]))⟩
    rw [turn_angle]
    exact hq.1

/-- At a vertex the half-branch ahead bounds the corner chosen in `ofPair X` exactly when the corner
spanned by the velocities is marked or the branch comes first. -/
lemma ofPair_isAhead_iff (X : Canon.MarkedDiagram J F) {p q : Fin X.numComponents × ℝ}
    (h : X.IsDouble p q) :
    (ofPair X).IsAhead p.1 (angle p.2) ↔ X.IsMarked p q ∨ Before p q := by
  show (∃ q, X.IsDouble (p.1, turn (angle p.2)) q ∧
    (X.IsMarked (p.1, turn (angle p.2)) q ∨ Before (p.1, turn (angle p.2)) q)) ↔ _
  rw [turn_angle]
  refine ⟨fun ⟨r, hr, hr'⟩ => ?_, fun h' => ⟨q, h, h'⟩⟩
  have hp : Canon.SameParam p p := ⟨rfl, 0, by simp⟩
  have hrq : Canon.SameParam r q := by
    rcases X.no_triple p q r h.1 hr.1 with h1 | h1 | h1
    · exact absurd h1 h.2
    · exact absurd h1 hr.2
    · exact h1.symm
  exact hr'.imp (X.marked_congr _ _ _ _ hp hrq) (before_congr hp hrq).1

/-- The marked pairs of corners of `ofPair X` are those of `X`. -/
lemma ofPair_isMarked_iff (X : Canon.MarkedDiagram J F) (p q : Fin X.numComponents × ℝ) :
    (toPair (ofPair X)).IsMarked p q ↔ X.IsMarked p q := by
  have hc : ∀ i t, ofPair X i (angle t) = X.curve i t := fun i t =>
    congrArg (X.curve i) (turn_angle t)
  have hd : ofPair X p.1 (angle p.2) = ofPair X q.1 (angle q.2) ∧ ¬ Canon.SameParam p q ↔
      X.IsDouble p q := and_congr_left' (Eq.congr (hc _ _) (hc _ _))
  rw [toPair_isMarked_iff, hd]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · have hs : X.IsDouble q p := ⟨h.1.symm, fun h'' => h.2 h''.symm⟩
    have hm : X.IsMarked q p ↔ X.IsMarked p q := ⟨X.marked_symm _ _, X.marked_symm _ _⟩
    rw [ofPair_isAhead_iff X h, ofPair_isAhead_iff X hs, hm, before_iff_not h.2] at h'
    tauto
  · have h1 := X.marked_double p q h
    have hs : X.IsDouble q p := ⟨h1.1.symm, fun h'' => h1.2 h''.symm⟩
    exact ⟨h1, iff_of_true ((ofPair_isAhead_iff X h1).2 (Or.inl h))
      ((ofPair_isAhead_iff X hs).2 (Or.inl (X.marked_symm _ _ h)))⟩

/-- Every diagram with marked pairs of corners arises from a diagram with marked corners. -/
theorem toPair_ofPair (X : Canon.MarkedDiagram J F) : toPair (ofPair X) = X :=
  pair_ext rfl (fun i t => congrArg (X.curve i) (turn_angle t)) (ofPair_isMarked_iff X)

/-- Reversal of components of a diagram with marked pairs of corners is reversal of components of a
diagram with marked corners, for any diagram with marked pairs. -/
theorem reverseComponents_eq (X : Canon.MarkedDiagram J F) (r : Fin X.numComponents → Bool) :
    X.reverseComponents r = toPair ((ofPair X).reorient r) := by
  have key : ∀ (Y : Canon.MarkedDiagram J F) (h : Y = X),
      Y.reverseComponents (fun i => r (Fin.cast (h ▸ rfl) i)) = X.reverseComponents r := by
    rintro _ rfl
    rfl
  exact ((toPair_reorient (ofPair X) r).trans (key _ (toPair_ofPair X))).symm

/-- Equal diagrams with marked pairs of corners have the same components and marked pairs. -/
lemma pair_ext_iff {D D' : Diagram.MarkedDiagram J F n} :
    toPair D = toPair D' ↔ (∀ i t, (toPair D).curve i t = (toPair D').curve i t) ∧
      ∀ p q, (toPair D).IsMarked p q ↔ (toPair D').IsMarked p q := by
  refine ⟨fun h => ?_, fun h => pair_ext rfl h.1 h.2⟩
  have key : ∀ X : Canon.MarkedDiagram J F, toPair D = X → ∀ hX : n = X.numComponents,
      (∀ i t, (toPair D).curve i t = X.curve (Fin.cast hX i) t) ∧
        ∀ p q, (toPair D).IsMarked p q ↔
          X.IsMarked (Fin.cast hX p.1, p.2) (Fin.cast hX q.1, q.2) := by
    rintro X rfl _
    exact ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  exact key _ h rfl

/-- Two diagrams with marked corners have the same marked pairs exactly when they have the same
components and, at every vertex, their marked corners are equal or opposite. -/
theorem toPair_eq_iff (D D' : Diagram.MarkedDiagram J F n) :
    toPair D = toPair D' ↔ (∀ i t, D i t = D' i t) ∧
      ∀ i j s t, D i s = D j t → ¬ Diagram.SameParam i j s t →
        ((D.IsAhead i s ↔ D'.IsAhead i s) ↔ (D.IsAhead j t ↔ D'.IsAhead j t)) := by
  have hc : (∀ i t, (toPair D).curve i t = (toPair D').curve i t) ↔ ∀ i t, D i t = D' i t :=
    forall_congr' fun i => ⟨fun h t => by
      have h1 : D i (angle (turn t)) = D' i (angle (turn t)) := h (turn t)
      rwa [angle_turn] at h1, fun h t => h (angle t)⟩
  rw [pair_ext_iff, hc]
  refine and_congr_right fun h => ⟨fun hm i j s t hst hne => ?_, fun hm p q => ?_⟩
  · have h1 := (toPair_isMarked_iff D (i, turn s) (j, turn t)).symm.trans
      ((hm _ _).trans (toPair_isMarked_iff D' (i, turn s) (j, turn t)))
    simp only [← sameParam_angle, angle_turn, ← h, hst, hne, not_false_eq_true, true_and] at h1
    tauto
  · refine (toPair_isMarked_iff D p q).trans (Iff.trans ?_ (toPair_isMarked_iff D' p q).symm)
    simp only [← h]
    refine and_congr_right fun h1 => ?_
    have h2 := hm _ _ _ _ h1.1 fun h' => h1.2 (sameParam_angle.1 h')
    tauto

end Published3.Links.MarkedDiagram
