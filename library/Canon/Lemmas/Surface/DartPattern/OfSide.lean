import Mathlib.GroupTheory.OrderOfElement
import Canon.Lemmas.Surface.DartPattern.Loop
import Canon.Lemmas.Surface.IdealVertex

/-!
# The dart pattern of a labelling of the sides of triangles

A labelling `side : F → Fin 3 → E` of the sides of a family of triangles, in which no label is
used three times, gives a dart pattern on the set `F × Fin 3` of sides: the next dart of
`(f, k)` is `(f, k + 1)` and the twin of a dart is the other dart with the same label, if there
is one. The gluing of corners of `Surface.CornerGlued` is then the rotation of the pattern at
interior darts. If every class of corners contains an end of a boundary side, the pattern has
no interior vertex; if moreover every component of the dual graph carries two different
classes of corners, every component of the pattern has two boundary darts.
-/

namespace Surface

namespace DartPattern

variable {F E : Type*}

/-- A finite dart pattern: the fan that starts at the head of a boundary dart ends at a boundary
dart. -/
theorem exists_reach_nx_of_bdry {D : Type*} [Finite D] (P : DartPattern D) {b : D}
    (hb : P.tw b = b) : ∃ b' n, P.Reach n (P.nx b) b' := by
  classical
  let r : Equiv.Perm D := (Function.Involutive.toPerm P.tw P.tw_tw).trans P.nx
  have hr : ∀ d, r d = P.rot d := fun d => rfl
  have hiter : ∀ (n : ℕ) (d : D), (r ^ n) d = P.rot^[n] d := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih =>
      intro d
      rw [pow_succ, Equiv.Perm.mul_apply, ih, hr, Function.iterate_succ_apply]
  have hex : ∃ n, P.tw (P.rot^[n] (P.nx b)) = P.rot^[n] (P.nx b) := by
    by_contra hno
    push Not at hno
    have hpos : 0 < orderOf r := orderOf_pos r
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have h1 : P.rot^[m + 1] (P.nx b) = P.nx b := by
      rw [← hiter, ← Nat.succ_eq_add_one, ← hm, pow_orderOf_eq_one]
      rfl
    rw [Function.iterate_succ_apply'] at h1
    have h2 : P.tw (P.rot^[m] (P.nx b)) = b := P.nx.injective h1
    have h3 : P.rot^[m] (P.nx b) = b := by
      have := congrArg P.tw h2
      rwa [P.tw_tw, hb] at this
    exact hno m (by rw [h3, hb])
  have key : ∀ (n : ℕ) (d : D), (∀ j < n, P.tw (P.rot^[j] d) ≠ P.rot^[j] d) →
      P.tw (P.rot^[n] d) = P.rot^[n] d → P.Reach n d (P.rot^[n] d) := by
    intro n
    induction n with
    | zero =>
      intro d _ h
      exact Reach.base h
    | succ n ih =>
      intro d hlt h
      refine Reach.step (hlt 0 (Nat.succ_pos n)) ?_
      rw [Function.iterate_succ_apply]
      refine ih (P.rot d) (fun j hj => ?_) (by rwa [← Function.iterate_succ_apply])
      rw [← Function.iterate_succ_apply]
      exact hlt (j + 1) (Nat.succ_lt_succ hj)
  exact ⟨_, Nat.find hex, key _ _ (fun j hj => Nat.find_min hex hj) (Nat.find_spec hex)⟩


open Classical in
/-- The twin of a dart for a labelling of the sides: another dart with the same label if there
is one, and the dart itself otherwise. -/
noncomputable def sideTwin (side : F → Fin 3 → E) (d : F × Fin 3) : F × Fin 3 :=
  if h : ∃ e : F × Fin 3, e ≠ d ∧ side e.1 e.2 = side d.1 d.2 then Classical.choose h else d

/-- The twin of a dart has the label of the dart. -/
theorem side_sideTwin (side : F → Fin 3 → E) (d : F × Fin 3) :
    side (sideTwin side d).1 (sideTwin side d).2 = side d.1 d.2 := by
  unfold sideTwin
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · rfl

/-- When no label is used three times, the twin of a dart is any other dart with its label. -/
theorem sideTwin_eq_of (side : F → Fin 3 → E)
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) {d e : F × Fin 3} (hne : e ≠ d)
    (hs : side e.1 e.2 = side d.1 d.2) : sideTwin side d = e := by
  have h : ∃ e : F × Fin 3, e ≠ d ∧ side e.1 e.2 = side d.1 d.2 := ⟨e, hne, hs⟩
  have h1 : sideTwin side d = Classical.choose h := by
    unfold sideTwin
    rw [dif_pos h]
  obtain ⟨h2, h3⟩ := Classical.choose_spec h
  rw [h1]
  rcases h0 _ _ _ h3 hs.symm with h4 | h4 | h4
  · exact absurd h4 h2
  · exact absurd h4.symm hne
  · exact h4

/-- A dart is its own twin exactly when no other dart has its label. -/
theorem sideTwin_eq_self_iff (side : F → Fin 3 → E) (d : F × Fin 3) :
    sideTwin side d = d ↔ ∃! p : F × Fin 3, side p.1 p.2 = side d.1 d.2 := by
  constructor
  · intro h
    refine ⟨d, rfl, fun e he => ?_⟩
    by_contra hne
    have hex : ∃ e : F × Fin 3, e ≠ d ∧ side e.1 e.2 = side d.1 d.2 := ⟨e, hne, he⟩
    have h1 : sideTwin side d = Classical.choose hex := by
      unfold sideTwin
      rw [dif_pos hex]
    exact (Classical.choose_spec hex).1 (h1.symm.trans h)
  · rintro ⟨p, hp, huniq⟩
    have hd : d = p := huniq d rfl
    unfold sideTwin
    rw [dif_neg]
    rintro ⟨e, hne, he⟩
    exact hne ((huniq e he).trans hd.symm)

/-- When no label is used three times, taking the twin is an involution. -/
theorem sideTwin_sideTwin (side : F → Fin 3 → E)
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) (d : F × Fin 3) : sideTwin side (sideTwin side d) = d := by
  by_cases h : sideTwin side d = d
  · rw [h, h]
  · exact sideTwin_eq_of side h0 (Ne.symm h) (side_sideTwin side d).symm

/-- The dart pattern of a labelling of the sides of a family of triangles in which no label is
used three times: the darts are the sides, the next dart of the side `k` of a triangle is its
side `k + 1`, and the twin of a dart is the other dart with the same label. -/
noncomputable def ofSide (side : F → Fin 3 → E)
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) : DartPattern (F × Fin 3) where
  nx := Equiv.prodCongr (Equiv.refl F) (Equiv.addRight 1)
  tw := sideTwin side
  nx_cube := fun d => by
    obtain ⟨f, k⟩ := d
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
      Equiv.coe_addRight, Prod.mk.injEq, true_and]
    fin_cases k <;> rfl
  nx_ne := fun d => by
    obtain ⟨f, k⟩ := d
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
      Equiv.coe_addRight, ne_eq, Prod.mk.injEq, true_and]
    fin_cases k <;> decide
  tw_tw := sideTwin_sideTwin side h0

variable (side : F → Fin 3 → E)
  (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r)

/-- The next dart of the side `k` of a triangle is its side `k + 1`. -/
theorem ofSide_nx (d : F × Fin 3) : (ofSide side h0).nx d = (d.1, d.2 + 1) := rfl

/-- The twin of a dart of the pattern of a labelling. -/
theorem ofSide_tw (d : F × Fin 3) : (ofSide side h0).tw d = sideTwin side d := rfl

/-- The gluing of corners is the rotation of the dart pattern at interior darts. -/
theorem cornerGlued_iff_rot (p q : F × Fin 3) :
    CornerGlued side p q ↔ (ofSide side h0).tw p ≠ p ∧ q = (ofSide side h0).rot p := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : sideTwin side p = (q.1, q.2 + 2) := sideTwin_eq_of side h0 (Ne.symm h1) h2.symm
    refine ⟨?_, ?_⟩
    · rw [ofSide_tw, h3]
      exact Ne.symm h1
    · rw [rot, ofSide_tw, h3, ofSide_nx]
      exact Prod.ext rfl (fin_three_add_two_add_one' q.2).symm
  · rintro ⟨h1, rfl⟩
    rw [rot, ofSide_nx]
    refine ⟨?_, ?_⟩
    · simp only [fin_three_add_one_add_two]
      exact Ne.symm h1
    · simp only [fin_three_add_one_add_two]
      exact (side_sideTwin side p).symm

/-- A corner is joined to the end of its fan by the gluing of corners. -/
theorem eqvGen_cornerGlued_of_reach {n : ℕ} {d b : F × Fin 3}
    (h : (ofSide side h0).Reach n d b) : Relation.EqvGen (CornerGlued side) d b := by
  induction h with
  | base _ => exact Relation.EqvGen.refl _
  | step hd _ ih =>
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ ((cornerGlued_iff_rot side h0 _ _).mpr ⟨hd, rfl⟩)) ih

/-- The corners whose fan ends form a union of classes of glued corners. -/
theorem exists_reach_iff_of_eqvGen {c c' : F × Fin 3}
    (h : Relation.EqvGen (CornerGlued side) c c') :
    (∃ b n, (ofSide side h0).Reach n c b) ↔ ∃ b n, (ofSide side h0).Reach n c' b := by
  induction h with
  | rel p q hpq =>
    obtain ⟨h1, rfl⟩ := (cornerGlued_iff_rot side h0 p q).mp hpq
    constructor
    · rintro ⟨b, n, hr⟩
      cases hr with
      | base hb => exact absurd hb h1
      | step _ hr' => exact ⟨b, _, hr'⟩
    · rintro ⟨b, n, hr⟩
      exact ⟨b, n + 1, Reach.step h1 hr⟩
  | refl p => exact Iff.rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- If every class of glued corners contains an end of a boundary side, the dart pattern of the
labelling has no interior vertex. -/
theorem noPuncture_ofSide [Finite F]
    (h1 : ∀ c : F × Fin 3, ∃ (f : F) (k : Fin 3),
      (∃! p : F × Fin 3, side p.1 p.2 = side f k) ∧
      (Relation.EqvGen (CornerGlued side) (f, k) c ∨
        Relation.EqvGen (CornerGlued side) (f, k + 1) c)) :
    (ofSide side h0).NoPuncture := by
  intro c
  obtain ⟨f, k, hb, h | h⟩ := h1 c
  · refine (exists_reach_iff_of_eqvGen side h0 h).mp ⟨(f, k), 0, Reach.base ?_⟩
    exact (sideTwin_eq_self_iff side (f, k)).mpr hb
  · refine (exists_reach_iff_of_eqvGen side h0 h).mp ?_
    exact exists_reach_nx_of_bdry (ofSide side h0) (b := (f, k))
      ((sideTwin_eq_self_iff side (f, k)).mpr hb)

/-- Darts of the same triangle lie in one component of the pattern. -/
theorem conn_ofSide_same (f : F) (k l : Fin 3) : (ofSide side h0).Conn (f, k) (f, l) := by
  have h1 : ∀ m : Fin 3, (ofSide side h0).Conn (f, m) (f, m + 1) := fun m => conn_nx (f, m)
  have h2 : ∀ m : Fin 3, (ofSide side h0).Conn (f, m) (f, m + 1 + 1) := fun m =>
    (h1 m).trans (h1 (m + 1))
  have h3 : l = k ∨ l = k + 1 ∨ l = k + 1 + 1 := by
    fin_cases k <;> fin_cases l <;> decide
  rcases h3 with rfl | rfl | rfl
  · exact conn_refl _
  · exact h1 k
  · exact h2 k

/-- Darts of triangles joined by a chain of linked faces lie in one component of the pattern. -/
theorem conn_ofSide_of_faceLinked {f g : F}
    (h : Relation.ReflTransGen (FaceLinked side) f g) (k l : Fin 3) :
    (ofSide side h0).Conn (f, k) (g, l) := by
  induction h generalizing l with
  | refl => exact conn_ofSide_same side h0 f k l
  | @tail g₁ g₂ _ hstep ih =>
    obtain ⟨a, b, hab⟩ := hstep
    refine (ih a).trans (Conn.trans ?_ (conn_ofSide_same side h0 g₂ b l))
    by_cases hne : (g₁, a) = (g₂, b)
    · rw [hne]
      exact conn_refl _
    · have h2 : sideTwin side (g₁, a) = (g₂, b) :=
        sideTwin_eq_of side h0 (Ne.symm hne) hab.symm
      have h3 := conn_tw (P := ofSide side h0) (g₁, a)
      rwa [ofSide_tw, h2] at h3

/-- If moreover every face is joined by chains of linked faces to two corners in different
classes of glued corners, every component of the dart pattern has two boundary darts. -/
theorem twoBdry_ofSide (hP : (ofSide side h0).NoPuncture)
    (h2 : ∀ f : F, ∃ (g g' : F) (k l : Fin 3), Relation.ReflTransGen (FaceLinked side) f g ∧
      Relation.ReflTransGen (FaceLinked side) f g' ∧
      ¬ Relation.EqvGen (CornerGlued side) (g, k) (g', l)) :
    (ofSide side h0).TwoBdry := by
  intro d
  obtain ⟨g, g', k, l, hg, hg', hne⟩ := h2 d.1
  refine ⟨(ofSide side h0).out (g, k), (ofSide side h0).out (g', l), ?_, hP.tw_out _,
    hP.tw_out _, ?_, ?_⟩
  · intro heq
    refine hne (Relation.EqvGen.trans _ _ _
      (eqvGen_cornerGlued_of_reach side h0 (hP.reach (g, k))) ?_)
    rw [heq]
    exact Relation.EqvGen.symm _ _ (eqvGen_cornerGlued_of_reach side h0 (hP.reach (g', l)))
  · exact (conn_ofSide_of_faceLinked side h0 hg d.2 k).trans (hP.conn_out _)
  · exact (conn_ofSide_of_faceLinked side h0 hg' d.2 l).trans (hP.conn_out _)

end DartPattern

end Surface
