/-
The pairing of the points of a regluing.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandInfinite
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Translate
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Halves
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PathPairing
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingDevelops

/-!
# The pairing of the points of a regluing

In a face the halves of the segments with their flips and turns make finitely many paths and
closed walks, and the ends of the paths are the points.  So the chords pair the points, a colour
that changes along every step differs at paired points, and the pairing of a lifted regluing lies
over the pairing below.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.nodeTranslate`: points of the lift moved.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.exists_isPairing`: the chords pair the points.
* `NormalSurfaces.Haken.Naming.Regluing.IsPairing.apply_nodeSeg`: colours at paired points.
* `NormalSurfaces.Haken.Naming.Regluing.IsPairing.exists_lift`: the pairing of the lift.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} {R : N.Regluing u}

/-- The halves in one face. -/
abbrev FaceHalf (R : N.Regluing u) (t : τ) (a : Fin 4) : Type :=
  {v : Bool × CellFlag x × ℕ × Bool // R.IsHalf v ∧ v.2.1.tetrahedron = t ∧ v.2.1.face = a}

/-- The halves in one face are finitely many. -/
theorem finite_faceHalf (R : N.Regluing u) (t : τ) (a : Fin 4) : Finite (FaceHalf R t a) := by
  have hfin := ((Naming.finite_setOf_tetrahedron_eq x t).biUnion fun φ _ =>
    (Set.finite_Iio (2 * N.total φ + 1)).image fun h => (φ, h))
  refine ((Set.finite_univ (α := Bool)).prod
    ((hfin.prod (Set.finite_univ (α := Bool))).image
      fun q : (CellFlag x × ℕ) × Bool => (q.1.1, q.1.2, q.2))).subset ?_ |>.to_subtype
  rintro ⟨ℓ, φ, h, b⟩ ⟨⟨hs, -⟩, ht, -⟩
  refine ⟨Set.mem_univ ℓ, ((φ, h), b),
    ⟨Set.mem_biUnion (x := φ) ht ⟨h, ?_, rfl⟩, Set.mem_univ b⟩, rfl⟩
  have h₁ : flagHeight N.arc φ ≤ 2 * N.total φ := N.flagHeight_le 1 φ
  have h₂ : flagHeight N.point φ ≤ 2 * N.total φ := N.flagHeight_le 2 φ
  simp only [Surrounds] at hs
  simp only [Set.mem_Iio]
  omega

/-- The flip on the halves in one face. -/
def flipInFace (R : N.Regluing u) (t : τ) (a : Fin 4) (v : FaceHalf R t a) : FaceHalf R t a :=
  ⟨halfFlip v.1, v.2⟩

/-- The turn on the halves in one face. -/
noncomputable def turnInFace (R : N.Regluing u) (t : τ) (a : Fin 4) (v : FaceHalf R t a) :
    FaceHalf R t a :=
  ⟨R.halfTurn v.1, isHalf_halfTurn v.2.1, (halfTurn_face_eq v.2.1).1.trans v.2.2.1,
    (halfTurn_face_eq v.2.1).2.trans v.2.2.2⟩

/-- The flip of a face is an involution. -/
theorem involutive_flipInFace (t : τ) (a : Fin 4) : Function.Involutive (flipInFace R t a) :=
  fun v => Subtype.ext (halfFlip_halfFlip v.1)

/-- The turn of a face is an involution. -/
theorem involutive_turnInFace (t : τ) (a : Fin 4) : Function.Involutive (turnInFace R t a) :=
  fun v => Subtype.ext (halfTurn_halfTurn v.2.1)

/-- The flip of a face fixes no half. -/
theorem flipInFace_ne (t : τ) (a : Fin 4) (v : FaceHalf R t a) : flipInFace R t a v ≠ v :=
  fun h => by
  have := congrArg (fun w : FaceHalf R t a => w.1.2.2.2) h
  simp [flipInFace, halfFlip] at this

/-- The half at a point. -/
def nodeHalf (n : R.Node) : FaceHalf R n.1.2.tetrahedron n.1.2.face :=
  ⟨(n.1.1, n.1.2, flagHeight N.point n.1.2, true),
    ⟨⟨min_le_right _ _, le_max_right _ _⟩, n.2⟩, rfl, rfl⟩

/-- The turn fixes the half at a point. -/
theorem turnInFace_nodeHalf (n : R.Node) : turnInFace R _ _ (nodeHalf n) = nodeHalf n :=
  Subtype.ext (by simp [turnInFace, nodeHalf, halfTurn])

/-- A half that the turn fixes is at a point. -/
theorem exists_nodeSeg_eq {t : τ} {a : Fin 4} {v : FaceHalf R t a} (h : turnInFace R t a v = v) :
    ∃ m : R.Node, R.nodeSeg m = halfSeg v.1 ∧ v.1.2.2.2 = true := by
  obtain ⟨⟨ℓ, φ, r, b⟩, hv, hface⟩ := v
  obtain ⟨rfl, hr⟩ := isNodeHalf_of_halfTurn_eq hv (congrArg Subtype.val h)
  dsimp only at hr
  subst hr
  exact ⟨⟨(ℓ, φ), hv.2⟩, rfl, rfl⟩

/-- The halves along the path from a point to the other end of it. -/
theorem exists_pathEnd_node (n : R.Node) :
    ∃ m : R.Node, R.nodeSeg m =
      halfSeg (pathEnd (flipInFace R _ _) (turnInFace R _ _) (nodeHalf n)).1 ∧
      (pathEnd (flipInFace R _ _) (turnInFace R _ _) (nodeHalf n)).1.2.2.2 = true :=
  exists_nodeSeg_eq (apply_pathEnd (involutive_flipInFace _ _) (involutive_turnInFace _ _)
    (flipInFace_ne _ _) (turnInFace_nodeHalf n))

/-- A point is told by its segment. -/
theorem nodeSeg_injective : Function.Injective R.nodeSeg := fun _ _ h =>
  Subtype.ext (Prod.ext (congrArg Prod.fst h :) (congrArg (fun s => s.2.1) h :))

/-- The other end of the chord of a point. -/
noncomputable def chordEnd (n : R.Node) : R.Node := (exists_pathEnd_node n).choose

/-- The segment at the other end of a chord is that of the end of the path from the point. -/
theorem nodeSeg_chordEnd (n : R.Node) : R.nodeSeg (chordEnd n) =
    halfSeg (pathEnd (flipInFace R _ _) (turnInFace R _ _) (nodeHalf n)).1 :=
  (exists_pathEnd_node n).choose_spec.1

/-- The other end is on the chord. -/
theorem chordSetoid_chordEnd (n : R.Node) :
    R.chordSetoid (R.nodeSeg n) (R.nodeSeg (chordEnd n)) := by
  rw [nodeSeg_chordEnd]
  refine Quotient.exact (s := R.chordSetoid) ?_
  refine (apply_eq_apply_pathEnd (μ := flipInFace R _ _) (σ := turnInFace R _ _)
    (f := fun v : FaceHalf R _ _ =>
    Quotient.mk R.chordSetoid (halfSeg v.1)) (fun v => rfl) (fun v => ?_) (nodeHalf n)).symm
  exact (Quotient.sound (chordSetoid_halfTurn v.2.1)).symm

/-- A chord has no other end. -/
theorem eq_or_eq_chordEnd {n m : R.Node} (h : R.chordSetoid (R.nodeSeg n) (R.nodeSeg m)) :
    m = n ∨ m = chordEnd n := by
  classical
  let t := n.1.2.tetrahedron
  let a := n.1.2.face
  have hμ := involutive_flipInFace (R := R) t a
  have hσ := involutive_turnInFace (R := R) t a
  have := finite_faceHalf R t a
  let T := turnInFace R t a ∘ flipInFace R t a
  have hT : Function.Injective T := hσ.injective.comp hμ.injective
  let K : Bool × CellFlag x × ℕ → Prop := fun s =>
    ∃ i, halfSeg (T^[i] (nodeHalf n)).1 = s
  have horbit : ∀ i, ∃ j, T^[j] (nodeHalf n) = flipInFace R t a (T^[i] (nodeHalf n)) := by
    intro i
    have hp := minimalPeriod_comp_pos hμ hσ (nodeHalf n)
    let p := Function.minimalPeriod T (nodeHalf n)
    refine ⟨(i + 1) * (p - 1), (hT.iterate (i + 1)) ?_⟩
    rw [← Function.iterate_add_apply, show i + 1 + (i + 1) * (p - 1) = (i + 1) * p by
      rw [Nat.mul_sub_one, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right _ hp)]]
    refine Eq.trans ?_ (Eq.symm (show T^[i + 1] (flipInFace R t a (T^[i] (nodeHalf n))) =
      nodeHalf n from ?_))
    · exact (Function.isPeriodicPt_minimalPeriod T (nodeHalf n)).const_mul (i + 1)
    · rw [Function.iterate_succ_apply]
      show T^[i] (turnInFace R t a (flipInFace R t a (flipInFace R t a (T^[i] (nodeHalf n))))) = _
      rw [hμ, iterate_comp_apply_iterate hμ hσ (turnInFace_nodeHalf n) i]
  have hclosed : ∀ v : FaceHalf R t a, (∃ i, T^[i] (nodeHalf n) = v) →
      ∃ j, T^[j] (nodeHalf n) = turnInFace R t a v := by
    rintro v ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := horbit i
    refine ⟨j + 1, ?_⟩
    rw [Function.iterate_succ_apply', hj]
    show turnInFace R t a (flipInFace R t a (flipInFace R t a _)) = _
    rw [hμ]
  have hK : ∀ v : FaceHalf R t a, K (halfSeg v.1) → ∃ i, T^[i] (nodeHalf n) = v := by
    rintro v ⟨i, hi⟩
    by_cases hb : (T^[i] (nodeHalf n)).1.2.2.2 = v.1.2.2.2
    · refine ⟨i, Subtype.ext ?_⟩
      simp only [halfSeg, Prod.mk.injEq] at hi
      exact Prod.ext hi.1 (Prod.ext hi.2.1 (Prod.ext hi.2.2 hb))
    · obtain ⟨j, hj⟩ := horbit i
      refine ⟨j, hj.trans (Subtype.ext ?_)⟩
      simp only [halfSeg, Prod.mk.injEq] at hi
      exact Prod.ext hi.1 (Prod.ext hi.2.1 (Prod.ext hi.2.2 (Bool.not_eq.2 hb)))
  have hlink : ∀ b c, R.Link b c → (K b ↔ K c) := by
    intro b c hbc
    obtain ⟨v, hv, rfl, rfl⟩ := hbc.exists_half
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h
      have hface : v.2.1.tetrahedron = t ∧ v.2.1.face = a := by
        have e := congrArg (fun s : Bool × CellFlag x × ℕ => s.2.1) hi
        simp only [halfSeg] at e
        exact e ▸ (T^[i] (nodeHalf n)).2.2
      obtain ⟨j, hj⟩ := hclosed ⟨v, hv, hface⟩ (hK ⟨v, hv, hface⟩ ⟨i, hi⟩)
      exact ⟨j, congrArg (fun w : FaceHalf R t a => halfSeg w.1) hj⟩
    · intro h
      obtain ⟨i, hi⟩ := h
      have hface : v.2.1.tetrahedron = t ∧ v.2.1.face = a := by
        have e := congrArg (fun s : Bool × CellFlag x × ℕ => s.2.1) hi
        simp only [halfSeg] at e
        rw [← (halfTurn_face_eq hv).1, ← (halfTurn_face_eq hv).2]
        exact e ▸ (T^[i] (nodeHalf n)).2.2
      let w : FaceHalf R t a := ⟨v, hv, hface⟩
      obtain ⟨j, hj⟩ := hclosed (turnInFace R t a w) (hK (turnInFace R t a w) ⟨i, hi⟩)
      rw [hσ w] at hj
      exact ⟨j, congrArg (fun w : FaceHalf R t a => halfSeg w.1) hj⟩
  have hinv : ∀ b c, R.chordSetoid b c → (K b ↔ K c) := by
    intro b c hbc
    induction hbc with
    | rel b c h => exact hlink b c h
    | refl b => exact Iff.rfl
    | symm b c _ ih => exact ih.symm
    | trans b c d _ _ ih ih' => exact ih.trans ih'
  obtain ⟨i, hi⟩ := (hinv _ _ h).1 ⟨0, rfl⟩
  have hface : m.1.2.tetrahedron = t ∧ m.1.2.face = a := by
    have e := congrArg (fun s : Bool × CellFlag x × ℕ => s.2.1) hi
    simp only [halfSeg, nodeSeg] at e
    exact e ▸ (T^[i] (nodeHalf n)).2.2
  let w : FaceHalf R t a := ⟨(nodeHalf m).1, (nodeHalf m).2.1, hface⟩
  obtain ⟨j, hj⟩ := hK w ⟨i, hi⟩
  have hw : turnInFace R t a w = w := Subtype.ext (by simp [w, turnInFace, nodeHalf, halfTurn])
  rcases eq_or_eq_pathEnd hμ hσ (flipInFace_ne t a) (turnInFace_nodeHalf n)
    (n := j) (show turnInFace R t a (T^[j] (nodeHalf n)) = T^[j] (nodeHalf n) by rw [hj, hw]) with
    e | e <;> [left; right] <;> refine nodeSeg_injective ?_
  · exact congrArg (fun v : FaceHalf R t a => halfSeg v.1) (hj.symm.trans e)
  · rw [nodeSeg_chordEnd]
    exact congrArg (fun v : FaceHalf R t a => halfSeg v.1) (hj.symm.trans e)

/-- The other end is another point. -/
theorem chordEnd_ne (n : R.Node) : chordEnd n ≠ n := fun h => by
  have := finite_faceHalf R n.1.2.tetrahedron n.1.2.face
  refine pathEnd_ne (involutive_flipInFace _ _) (involutive_turnInFace _ _) (flipInFace_ne _ _)
    (turnInFace_nodeHalf n) (Subtype.ext ?_)
  have e := (nodeSeg_chordEnd n).symm.trans (congrArg R.nodeSeg h)
  simp only [halfSeg, nodeSeg, Prod.mk.injEq] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 (Prod.ext e.2.2 (exists_pathEnd_node n).choose_spec.2))

/-- The other end of the other end of a chord is the point. -/
theorem chordEnd_chordEnd (n : R.Node) : chordEnd (chordEnd n) = n := by
  rcases eq_or_eq_chordEnd (Setoid.symm' _ (chordSetoid_chordEnd n)) with h | h
  · exact absurd h.symm (chordEnd_ne n)
  · exact h.symm

/-- A crossing is a crossing on the other side of its face. -/
theorem crossesSide_sheetFlip {φ : CellFlag x} {h : ℕ} (hc : CrossesSide φ N.arc N.point h) :
    CrossesSide (g.sheetFlip hx φ) N.arc N.point h := by
  simpa only [CrossesSide, N.flagHeight_arc_sheetFlip] using hc

variable (R) in
/-- A layer between the arc and the point goes on into the other tetrahedron. -/
theorem mem_sheetFlip_eq (ℓ : Bool) {φ : CellFlag x} {h : ℕ}
    (hs : Surrounds φ N.arc N.point h) :
    R.mem ℓ (g.sheetFlip hx φ, h) = R.mem ℓ (φ, h) :=
  (R.patch ℓ _ _ (Relation.EqvGen.rel (φ, h) _ (Or.inr (Or.inr ⟨hs, rfl⟩)))).symm

/-- Links go to links across the face. -/
theorem Link.sheetFlip {a b : Bool × CellFlag x × ℕ} (h : R.Link a b) :
    R.Link (a.1, g.sheetFlip hx a.2.1, a.2.2) (b.1, g.sheetFlip hx b.2.1, b.2.2) := by
  rcases h with ⟨rfl, hc, hm, hm'⟩ | ⟨ha, rfl, hm⟩ | ⟨⟨φ, j⟩, hc, hj, hj', ha, hb⟩
  · obtain ⟨ℓ, φ, h⟩ := a
    dsimp only at hc hm hm' ⊢
    exact Or.inl ⟨rfl, crossesSide_sheetFlip hc,
      (R.mem_sheetFlip_eq ℓ (surrounds_of_crossesSide hc).1).trans hm,
      (R.mem_sheetFlip_eq ℓ (surrounds_of_crossesSide hc).2).trans hm'⟩
  · obtain ⟨ℓ, φ, h⟩ := a
    dsimp only at ha hm ⊢
    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    · dsimp only
      rw [(N.flagHeight_arc_sheetFlip φ).1, ha]
    · exact Prod.ext rfl (Prod.ext ((g.isFlagSurface hx).comm φ).symm rfl)
    · exact (R.mem_sheetFlip_eq ℓ (ha ▸ ⟨min_le_left _ _, le_max_left _ _⟩)).trans hm
  · have key : ∀ ℓ (p : CellFlag x × ℕ), CrossesSide p.1 N.arc N.point p.2 →
        (jumpsIn (R.mem ℓ) (g.sheetFlip hx p.1, p.2) ↔ jumpsIn (R.mem ℓ) p) ∧
        presentSide (R.mem ℓ) (g.sheetFlip hx p.1, p.2) = presentSide (R.mem ℓ) p := by
      intro ℓ p hp
      obtain ⟨h₁, h₂⟩ := surrounds_of_crossesSide hp
      refine ⟨?_, ?_⟩
      · unfold jumpsIn
        rw [R.mem_sheetFlip_eq ℓ h₁, R.mem_sheetFlip_eq ℓ h₂]
      · exact R.mem_sheetFlip_eq ℓ (surrounds_traceSide hp true)
    have hc' := N.crossesSide_twin (s := 1) (t := 2) (p := (φ, j)) hc
    have ht := N.twin_sheetFlip φ j
    refine Or.inr (Or.inr ⟨(g.sheetFlip hx φ, j), crossesSide_sheetFlip hc, ?_, ?_, ?_, ?_⟩)
    · exact ((key _ (φ, j) hc).1).2 hj
    · rw [ht]
      exact ((key _ _ hc').1).2 hj'
    · rw [(key _ (φ, j) hc).2, show a.2 = _ from ha]
      rfl
    · rw [ht, (key _ _ hc').2, show b.2 = _ from hb]
      rfl

/-- **The chords pair the points.** -/
theorem exists_isPairing (R : N.Regluing u) : ∃ e : Perm R.Node, R.IsPairing e := by
  refine ⟨Function.Involutive.toPerm chordEnd chordEnd_chordEnd, ⟨chordEnd_chordEnd, chordEnd_ne,
    chordSetoid_chordEnd, fun n m h => eq_or_eq_chordEnd h, fun n => ?_⟩⟩
  show chordEnd (R.sheetPerm n) = R.sheetPerm (chordEnd n)
  have key : ∀ a b, R.chordSetoid a b →
      R.chordSetoid (a.1, g.sheetFlip hx a.2.1, a.2.2) (b.1, g.sheetFlip hx b.2.1, b.2.2) := by
    intro a b h
    induction h with
    | rel a b h => exact Relation.EqvGen.rel _ _ h.sheetFlip
    | refl a => exact Setoid.refl' _ _
    | symm a b _ ih => exact Setoid.symm' _ ih
    | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hseg : ∀ m : R.Node, R.nodeSeg (R.sheetPerm m) =
      ((R.nodeSeg m).1, g.sheetFlip hx (R.nodeSeg m).2.1, (R.nodeSeg m).2.2) := fun m =>
    Prod.ext rfl (Prod.ext rfl (N.flagHeight_arc_sheetFlip m.1.2).2)
  rcases eq_or_eq_chordEnd (n := R.sheetPerm n) (m := R.sheetPerm (chordEnd n))
    (by rw [hseg, hseg]; exact key _ _ (chordSetoid_chordEnd n)) with h | h
  · exact absurd (R.sheetPerm.injective h) (chordEnd_ne n)
  · exact h.symm

/-- A pairing is the pairing by chords. -/
theorem IsPairing.eq_chordEnd {e : Perm R.Node} (he : R.IsPairing e) (n : R.Node) :
    e n = chordEnd n :=
  (eq_or_eq_chordEnd (he.chord n)).resolve_left (he.ne n)

/-- **Colours at paired points**: a colour that is equal straight on, changes round the middle of
an arc and, over a jump, by one and the two point sides, differs at paired points. -/
theorem IsPairing.apply_nodeSeg {e : Perm R.Node} (he : R.IsPairing e)
    {f : Bool × CellFlag x × ℕ → ZMod 2}
    (hstraight : ∀ ℓ φ h, CrossesSide φ N.arc N.point h → R.mem ℓ (φ, h) = true →
      R.mem ℓ (φ, h + 1) = true → f (ℓ, φ, h + 1) = f (ℓ, φ, h))
    (hmiddle : ∀ ℓ φ, R.mem ℓ (φ, flagHeight N.arc φ) = true →
      f (ℓ, φ.endFlip, flagHeight N.arc φ) = f (ℓ, φ, flagHeight N.arc φ) + 1)
    (hjump : ∀ ℓ ℓ' p, CrossesSide p.1 N.arc N.point p.2 → jumpsIn (R.mem ℓ) p →
      jumpsIn (R.mem ℓ') (N.twin p) →
      f (ℓ', traceSide (N.twin p) (presentSide (R.mem ℓ') (N.twin p))) =
        f (ℓ, traceSide p (presentSide (R.mem ℓ) p)) + 1 +
          (if (p.2 < flagHeight N.point p.1 ↔
            p.2 < (traceSide p (presentSide (R.mem ℓ) p)).2) then 1 else 0) +
          (if ((N.twin p).2 < flagHeight N.point (N.twin p).1 ↔
            (N.twin p).2 < (traceSide (N.twin p) (presentSide (R.mem ℓ') (N.twin p))).2)
          then 1 else 0))
    (n : R.Node) : f (R.nodeSeg (e n)) = f (R.nodeSeg n) + 1 := by
  have := finite_faceHalf R n.1.2.tetrahedron n.1.2.face
  let F : FaceHalf R n.1.2.tetrahedron n.1.2.face → ZMod 2 := fun v =>
    f (halfSeg v.1) + if v.1.2.2.2 then 1 else 0
  have h₁ : ∀ v, F (flipInFace R _ _ v) = F v + 1 := by
    rintro ⟨⟨ℓ, φ, h, b⟩, hv⟩
    cases b <;> simp [F, flipInFace, halfFlip, halfSeg, add_assoc, CharTwo.add_self_eq_zero]
  have h₂ : ∀ v, turnInFace R _ _ v ≠ v → F (turnInFace R _ _ v) = F v + 1 := by
    rintro ⟨v, hv, hface⟩ hne
    show f (halfSeg (R.halfTurn v)) + (if (R.halfTurn v).2.2.2 then 1 else 0) =
      f (halfSeg v) + (if v.2.2.2 then 1 else 0) + 1
    by_cases he' : v.2.2.1 = if v.2.2.2 then flagHeight N.point v.2.1 else flagHeight N.arc v.2.1
    · obtain ⟨ℓ, φ, h, b⟩ := v
      cases b
      · obtain rfl : h = flagHeight N.arc φ := he'
        simp [halfTurn, halfSeg, hmiddle ℓ φ hv.2]
      · obtain rfl : h = flagHeight N.point φ := he'
        exact absurd (Subtype.ext (by simp [turnInFace, halfTurn])) hne
    · obtain ⟨p, j, hc, hm, hv'⟩ := exists_traceHalf hv he'
      generalize v.1 = ℓ at hv' hm
      subst hv'
      rw [halfTurn_traceHalf hc]
      rcases straight_or_jump hc hm with ⟨h, e'⟩ | ⟨ℓ', hj, hj', rfl⟩
      · rw [e']
        have hs : (traceSide p j).2 = p.2 ∧ (traceSide p (!j)).2 = p.2 + 1 ∨
            (traceSide p j).2 = p.2 + 1 ∧ (traceSide p (!j)).2 = p.2 := by
          unfold traceSide
          cases j <;> rcases Nat.mod_two_eq_zero_or_one p.2 with hp | hp <;> simp [hp]
        obtain ⟨φ, r⟩ := p
        dsimp only [halfSeg, traceHalf]
        have hm' : R.mem ℓ (φ, (traceSide (φ, r) j).2) = true := hm
        have h' : R.mem ℓ (φ, (traceSide (φ, r) (!j)).2) = true := h
        rcases hs with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · simp only [e₁] at hm' ⊢
          simp only [e₂] at h' ⊢
          rw [hstraight ℓ φ r hc hm' h']
          by_cases hP : r < flagHeight N.point φ <;>
            simp [hP, add_assoc, CharTwo.add_self_eq_zero]
        · simp only [e₁] at hm' ⊢
          simp only [e₂] at h' ⊢
          rw [hstraight ℓ φ r hc h' hm']
          by_cases hP : r < flagHeight N.point φ <;>
            simp [hP, add_assoc, CharTwo.add_self_eq_zero]
      · rw [traceJoin_jump hc hj hj']
        show f (ℓ', traceSide (N.twin p) _) + (if (!decide _) = true then 1 else 0) =
          f (ℓ, traceSide p _) + (if (!decide _) = true then 1 else 0) + 1
        rw [hjump ℓ ℓ' p hc hj hj']
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
        generalize f (ℓ, traceSide p (presentSide (R.mem ℓ) p)) = z
        split_ifs <;> revert z <;> decide
  have key := apply_pathEnd_eq_add_one (involutive_flipInFace _ _) (involutive_turnInFace _ _)
    (flipInFace_ne _ _) h₁ h₂ (turnInFace_nodeHalf n)
  have key' : f (halfSeg (pathEnd (flipInFace R _ _) (turnInFace R _ _) (nodeHalf n)).1) +
      (if (pathEnd (flipInFace R _ _) (turnInFace R _ _) (nodeHalf n)).1.2.2.2 then 1 else 0) =
      f (R.nodeSeg n) + (if true = true then 1 else 0) + 1 := key
  rw [(exists_pathEnd_node n).choose_spec.2, if_pos rfl] at key'
  rw [he.eq_chordEnd, nodeSeg_chordEnd]
  exact add_right_cancel key' 

section Lift

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- A point of the lift moved by `k`. -/
def nodeTranslate (k : G) (n : (R.lift hκ).Node) : (R.lift hκ).Node :=
  ⟨(n.1.1, translate k n.1.2), by
    rw [show flagHeight (N.lift hκ).point (translate k n.1.2) =
      flagHeight (N.lift hκ).point n.1.2 from N.flagHeight_translate hκ k 2 n.1.2]
    exact n.2⟩

/-- A link of the lift lies over a link. -/
theorem Link.below {a b : Bool × CellFlag (liftCoordinates G x) × ℕ}
    (h : (R.lift hκ).Link a b) :
    R.Link (a.1, flagBelow a.2.1, a.2.2) (b.1, flagBelow b.2.1, b.2.2) := by
  rcases h with ⟨rfl, hc, hm, hm'⟩ | ⟨ha, rfl, hm⟩ | ⟨p, hc, hj, hj', ha, hb⟩
  · exact Or.inl ⟨rfl, (N.crossesSide_lift hκ 1 2 a.2.1 a.2.2).1 hc, hm, hm'⟩
  · exact Or.inr (Or.inl ⟨ha.trans (N.flagHeight_names_lift hκ 1 a.2.1), rfl, hm⟩)
  · have hc' : CrossesSide (flagBelow p.1) N.arc N.point p.2 :=
      (N.crossesSide_lift hκ 1 2 p.1 p.2).1 hc
    refine Or.inr (Or.inr ⟨(flagBelow p.1, p.2), hc', hj, ?_, ?_, ?_⟩)
    · rw [← N.twin_below hκ]
      exact hj'
    · rw [ha]
      rfl
    · rw [hb, ← N.twin_below hκ]
      rfl

/-- A translation moves links to links. -/
theorem Link.translate (k : G) {a b : Bool × CellFlag (liftCoordinates G x) × ℕ}
    (h : (R.lift hκ).Link a b) :
    (R.lift hκ).Link (a.1, translateRegion k a.2) (b.1, translateRegion k b.2) := by
  have hmem : ∀ ℓ q, (R.lift hκ).mem ℓ (translateRegion k q) = (R.lift hκ).mem ℓ q :=
    fun ℓ q => rfl
  have hcross : ∀ (φ : CellFlag (liftCoordinates G x)) (j : ℕ),
      CrossesSide φ (N.lift hκ).arc (N.lift hκ).point j →
      CrossesSide (Haken.translate k φ) (N.lift hκ).arc (N.lift hκ).point j := fun φ j hc => by
    have h₁ : flagHeight (N.lift hκ).arc (Haken.translate k φ) = flagHeight (N.lift hκ).arc φ :=
      N.flagHeight_translate hκ k 1 φ
    have h₂ : flagHeight (N.lift hκ).point (Haken.translate k φ) = flagHeight (N.lift hκ).point φ :=
      N.flagHeight_translate hκ k 2 φ
    simpa only [CrossesSide, h₁, h₂] using hc
  obtain ⟨ℓ, q⟩ := a
  obtain ⟨ℓ₁, q₁⟩ := b
  rcases h with ⟨e, hc, hm, hm'⟩ | ⟨ha, e, hm⟩ | ⟨p, hc, hj, hj', ha, hb⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inl ⟨rfl, hcross _ _ hc, (hmem _ q).trans hm, (hmem _ (q.1, q.2 + 1)).trans hm'⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr (Or.inl ⟨ha.trans (N.flagHeight_translate hκ k 1 q.1).symm,
      Prod.ext rfl (Prod.ext (eq_of_flagBelow rfl rfl) rfl), (hmem _ q).trans hm⟩)
  · have hside : ∀ (ℓ : Bool) (r : CellFlag (liftCoordinates G x) × ℕ),
        presentSide ((R.lift hκ).mem ℓ) (translateRegion k r) =
          presentSide ((R.lift hκ).mem ℓ) r := fun ℓ r => hmem ℓ (traceSide r true)
    have hjump : ∀ (ℓ : Bool) (r : CellFlag (liftCoordinates G x) × ℕ),
        jumpsIn ((R.lift hκ).mem ℓ) r → jumpsIn ((R.lift hκ).mem ℓ) (translateRegion k r) :=
      fun ℓ r hr => by
        unfold jumpsIn at hr ⊢
        rw [hmem ℓ r]
        exact fun e => hr (e.trans (hmem ℓ (r.1, r.2 + 1)))
    dsimp only at hj hj' ha hb
    refine Or.inr (Or.inr ⟨translateRegion k p, hcross _ _ hc, hjump _ _ hj, ?_, ?_, ?_⟩)
    · rw [N.twin_translate hκ]
      exact hjump _ _ hj'
    · dsimp only
      rw [hside, ha]
      rfl
    · dsimp only
      rw [N.twin_translate hκ, hside, hb]
      rfl

/-- **The pairing of the lift** lies over the pairing below and commutes with translations. -/
theorem IsPairing.exists_lift {e : Perm R.Node} (he : R.IsPairing e) :
    ∃ e' : Perm (R.lift hκ).Node, (R.lift hκ).IsPairing e' ∧
      (∀ n, R.nodeBelow hκ (e' n) = e (R.nodeBelow hκ n)) ∧
      ∀ k n, e' (nodeTranslate hκ k n) = nodeTranslate hκ k (e' n) := by
  obtain ⟨e', he'⟩ := exists_isPairing (R.lift hκ)
  have hseg : ∀ n : (R.lift hκ).Node, R.nodeSeg (R.nodeBelow hκ n) =
      (((R.lift hκ).nodeSeg n).1, flagBelow ((R.lift hκ).nodeSeg n).2.1,
        ((R.lift hκ).nodeSeg n).2.2) := fun n =>
    Prod.ext rfl (Prod.ext rfl (N.flagHeight_names_lift hκ 2 n.1.2).symm)
  have hseg' : ∀ k (n : (R.lift hκ).Node), (R.lift hκ).nodeSeg (nodeTranslate hκ k n) =
      (((R.lift hκ).nodeSeg n).1, translateRegion k ((R.lift hκ).nodeSeg n).2) := fun k n =>
    Prod.ext rfl (Prod.ext rfl (N.flagHeight_translate hκ k 2 n.1.2))
  refine ⟨e', he', fun n => ?_, fun k n => ?_⟩
  · have hdown : ∀ a b, (R.lift hκ).chordSetoid a b →
        R.chordSetoid (a.1, flagBelow a.2.1, a.2.2) (b.1, flagBelow b.2.1, b.2.2) := by
      intro a b h
      induction h with
      | rel a b h => exact Relation.EqvGen.rel _ _ (h.below hκ)
      | refl a => exact Setoid.refl' _ _
      | symm a b _ ih => exact Setoid.symm' _ ih
      | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
    refine (he.eq_or_eq _ _ ?_).resolve_left fun h => he'.ne n ?_
    · rw [hseg, hseg]
      exact hdown _ _ (he'.chord n)
    · refine Subtype.ext (Prod.ext (congrArg (fun m : R.Node => m.1.1) h :)
        (eq_of_flagBelow (congrArg (fun m : R.Node => m.1.2) h :) ?_))
      exact congrArg Prod.snd (IsPairing.face_eq (R.lift hκ) he' n).1
  · have hmove : ∀ a b, (R.lift hκ).chordSetoid a b → (R.lift hκ).chordSetoid
        (a.1, translateRegion k a.2) (b.1, translateRegion k b.2) := by
      intro a b h
      induction h with
      | rel a b h => exact Relation.EqvGen.rel _ _ (h.translate hκ k)
      | refl a => exact Setoid.refl' _ _
      | symm a b _ ih => exact Setoid.symm' _ ih
      | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
    refine ((he'.eq_or_eq (nodeTranslate hκ k n) (nodeTranslate hκ k (e' n)) ?_).resolve_left
      fun h => he'.ne n ?_).symm
    · rw [hseg', hseg']
      exact hmove _ _ (he'.chord n)
    · exact Subtype.ext (Prod.ext (congrArg (fun m : (R.lift hκ).Node => m.1.1) h :)
        (translate_injective k (congrArg (fun m : (R.lift hκ).Node => m.1.2) h :)))

end Lift

end NormalSurfaces.Haken.Naming.Regluing
