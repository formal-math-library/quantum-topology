import Canon.Lemmas.PlaneMap.Polygonal
import Canon.Lemmas.PlaneMap.Euler
import Canon.Lemmas.Reidemeister.GaussCodePD

/-!
# The diagram code read off closed polygons is planar

Signed Gauss data read off closed piecewise linear curves in space form a signed Gauss code.  This
file proves that this code is planar (`Reidemeister.GaussReadOff.planar_of_isPolygonal`), so that
it has a diagram code (`Reidemeister.GaussCode.toPD`): the shadows of the curves, cut at the
crossings and at the break points, form a map drawn in the plane with straight edges
(`PlaneMap.isDrawing_mark`), every integer flow on the arcs of the code extends to a weight on
this map, and the face function of that weight (`PlaneMap.IsDrawing.exists_potential`) restricts
to a face function of the flow, which is the criterion `Diagram.faceCount_eq_of_flows`.  The second
half is `Reidemeister.GaussCode.planar_of_isDrawing`, for any map drawn with straight edges.
-/

open Reidemeister

namespace PlaneMap

/-- A function given on part of a set extends along a permutation: the extension takes the same
value at a point outside that part and at the point before it. -/
theorem exists_extend_symm {Q P V : Type*} (s : Equiv.Perm Q) (e : P → Q)
    (he : Function.Injective e) (f : P → V) (v₀ : V) :
    ∃ w : Q → V, (∀ p, w (e p) = f p) ∧ ∀ q, q ∉ Set.range e → w q = w (s.symm q) := by
  classical
  let F : Q → V := Function.extend e f fun _ => v₀
  let w : Q → V := fun q =>
    if hq : ∃ k : ℕ, (s.symm ^ k) q ∈ Set.range e then F ((s.symm ^ Nat.find hq) q) else v₀
  have hw : ∀ q, w q =
      if hq : ∃ k : ℕ, (s.symm ^ k) q ∈ Set.range e then F ((s.symm ^ Nat.find hq) q) else v₀ :=
    fun q => rfl
  refine ⟨w, fun p => ?_, fun q hq => ?_⟩
  · have hp : ∃ k : ℕ, (s.symm ^ k) (e p) ∈ Set.range e := ⟨0, p, rfl⟩
    have h0 : Nat.find hp = 0 := (Nat.find_eq_zero hp).2 ⟨p, rfl⟩
    rw [hw, dif_pos hp, h0]
    exact he.extend_apply f _ p
  · by_cases h : ∃ k : ℕ, (s.symm ^ k) q ∈ Set.range e
    · have h' : ∃ k : ℕ, (s.symm ^ k) (s.symm q) ∈ Set.range e := by
        obtain ⟨k, hk⟩ := h
        rcases k with _ | k
        · exact absurd hk hq
        · exact ⟨k, by rwa [pow_succ, Equiv.Perm.mul_apply] at hk⟩
      have hfind : Nat.find h = Nat.find h' + 1 := by
        rw [Nat.find_eq_iff]
        refine ⟨?_, fun j hj hcon => ?_⟩
        · have := Nat.find_spec h'
          rwa [pow_succ, Equiv.Perm.mul_apply]
        · rcases j with _ | j
          · exact hq hcon
          · exact Nat.find_min h' (Nat.lt_of_succ_lt_succ hj)
              (by rwa [pow_succ, Equiv.Perm.mul_apply] at hcon)
      rw [hw, hw, dif_pos h, dif_pos h', hfind, pow_succ, Equiv.Perm.mul_apply]
    · have h' : ¬ ∃ k : ℕ, (s.symm ^ k) (s.symm q) ∈ Set.range e := fun ⟨k, hk⟩ =>
        h ⟨k + 1, by rwa [pow_succ, Equiv.Perm.mul_apply]⟩
      rw [hw, hw, dif_neg h, dif_neg h']

variable {κ B : Type*} {n : ℕ} {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)}
  {pt : Fin n → Bool → κ × ℝ} {brk : B → κ × ℝ}

/-- **From a passage to the next one.**  Walking from a passage along the marked points, one
meets break points only until the next passage is reached. -/
theorem exists_chain [Finite B] {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool}
    {loops : ℕ} (h : GaussReadOff T γ pt sgn nxt loops) (hP : IsPolygonal T γ brk)
    (hno : ∀ c o b, ¬ SamePoint T (pt c o) (brk b)) {s : Equiv.Perm (Marked n B)}
    (hs : ∀ q, IsNextPassage T (markPt pt brk) q (s q)) (p : Fin n × Bool) :
    ∃ m : ℕ, (s ^ (m + 1)) (Sum.inl p) = Sum.inl (nxt p) ∧
      ∀ j, 1 ≤ j → j ≤ m → ∃ b, (s ^ j) (Sum.inl p) = Sum.inr b := by
  obtain ⟨m, b, h1, h2, h3⟩ := exists_isNextPassage_comp (markPt_injective h hP hno) hs
    (Sum.inl : Fin n × Bool → Marked n B) p
  have hb : b = nxt p := IsNextPassage.unique (p := fun q : Fin n × Bool => pt q.1 q.2)
    (fun q q' hq => Prod.ext (h.inj _ _ _ _ hq).1 (h.inj _ _ _ _ hq).2) h3 (h.next p)
  refine ⟨m, by rw [h1, hb], fun j hj1 hj2 => ?_⟩
  have hj := h2 j hj1 hj2
  rcases hq : (s ^ j) (Sum.inl p) with x | b'
  · exact absurd ⟨x, hq.symm⟩ hj
  · exact ⟨b', rfl⟩

/-- The darts of the diagram code of a signed Gauss code among the darts of the plane map: the
dart at a passage that points along or against the strand. -/
def gaussDart (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) : Marked n B × Bool :=
  (Sum.inl (GaussCode.dartPassage d), G.dartOut d)

theorem gaussDart_outDart (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    gaussDart (B := B) G (G.outDart p) = (Sum.inl p, true) := by
  simp [gaussDart]

theorem gaussDart_inDart (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    gaussDart (B := B) G (G.inDart p) = (Sum.inl p, false) := by
  simp [gaussDart]

/-- The rotation of the plane map is the counterclockwise rotation of the darts at a crossing. -/
theorem gaussDart_rot (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) :
    gaussDart (B := B) G (d.1, d.2 + 1) = markSigma G.sgn (gaussDart G d) := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (sg : Bool) (i : ZMod 4),
      GaussCode.slotUpper (i + 1) = !GaussCode.slotUpper i ∧
        GaussCode.slotOut sg (i + 1) =
          xor (GaussCode.slotOut sg i) (xor (GaussCode.slotUpper i) sg) := by decide
  show (Sum.inl (c, GaussCode.slotUpper (i + 1)), GaussCode.slotOut (G.sgn c) (i + 1)) =
    markSigma G.sgn (Sum.inl (c, GaussCode.slotUpper i), GaussCode.slotOut (G.sgn c) i)
  rw [markSigma_inl, (key (G.sgn c) i).1, (key (G.sgn c) i).2]

/-- The four darts of a crossing are the two ends of its two passages. -/
theorem sum_slots (f : ZMod 4 → ℤ) (sg : Bool) :
    f (GaussCode.outSlot sg true) + f (GaussCode.inSlot sg true) +
      f (GaussCode.outSlot sg false) + f (GaussCode.inSlot sg false) = ∑ i, f i := by
  rw [show ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 from Fin.sum_univ_four f]
  cases sg <;> simp [GaussCode.outSlot, GaussCode.inSlot] <;> ring

end PlaneMap

namespace Reidemeister

open PlaneMap

variable {κ B : Type*} {n : ℕ} {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)}
  {pt : Fin n → Bool → κ × ℝ} {brk : B → κ × ℝ}

/-- **A signed Gauss code drawn with straight edges is planar.**  Let the passages of the signed
Gauss code `G` and finitely many break points follow each other by `s`, only break points being met
between a passage and the next one.  If the edges from one of these marked points to the next form a
map drawn in the plane with straight edges, then `G` is planar. -/
theorem GaussCode.planar_of_isDrawing [Finite B] {G : GaussCode (Fin n)}
    {s : Equiv.Perm (Marked n B)} {pos : Marked n B × Bool → ℝ × ℝ}
    (hdraw : IsDrawing (markSigma G.sgn) (markAlpha s) pos)
    (hs : ∀ p, ∃ m : ℕ, (s ^ (m + 1)) (Sum.inl p) = Sum.inl (G.nxt p) ∧
      ∀ j, 1 ≤ j → j ≤ m → ∃ b, (s ^ j) (Sum.inl p) = Sum.inr b) : G.Planar := by
  classical
  cases nonempty_fintype B
  refine ⟨Diagram.faceCount_eq_of_flows G.edge G.edge_edge G.edge_ne fun z hz hsum => ?_⟩
  -- the marked points between a passage and the next one are break points
  choose m hm1 hm2 using hs
  -- the weight of the edge after a marked point
  obtain ⟨w, hw1, hw2⟩ := exists_extend_symm s (Sum.inl : Fin n × Bool → Marked n B)
    Sum.inl_injective (fun p => z (G.outDart p)) 0
  have hw2' : ∀ b, w (Sum.inr b) = w (s.symm (Sum.inr b)) := fun b => hw2 _ (by simp)
  have hwchain : ∀ p j, j ≤ m p → w ((s ^ j) (Sum.inl p)) = z (G.outDart p) := by
    intro p j
    induction j with
    | zero =>
      intro _
      simpa using hw1 p
    | succ j ih =>
      intro hj
      obtain ⟨b, hb⟩ := hm2 p (j + 1) (by omega) hj
      rw [hb, hw2' b, ← hb, pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
      exact ih (by omega)
  have hwprev : ∀ p, w (s.symm (Sum.inl p)) = z (G.outDart (G.nxt.symm p)) := by
    intro p
    have h1 := hm1 (G.nxt.symm p)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1, pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    exact hwchain _ _ le_rfl
  -- the weight on the plane map
  let z' : Marked n B × Bool → ℤ := fun x => if x.2 then w x.1 else -w (s.symm x.1)
  have hz't : ∀ q, z' (q, true) = w q := fun q => rfl
  have hz'f : ∀ q, z' (q, false) = -w (s.symm q) := fun q => rfl
  have hz' : ∀ x, z' (markAlpha s x) = -z' x := by
    rintro ⟨q, _ | _⟩
    · rw [markAlpha_false, hz't, hz'f, neg_neg]
    · rw [markAlpha_true, hz't, hz'f, Equiv.symm_apply_apply]
  have hzout : ∀ p, z' (Sum.inl p, true) = z (G.outDart p) := fun p => by rw [hz't, hw1]
  have hzin : ∀ p, z' (Sum.inl p, false) = z (G.inDart p) := by
    intro p
    rw [hz'f, hwprev, ← G.edge_inDart]
    exact neg_eq_iff_eq_neg.2 (hz (G.inDart p))
  have hflow : ∀ u : Marked n B × Bool → ℤ, (∀ x, u (markSigma G.sgn x) = u x) →
      ∑ x, u x * z' x = 0 := by
    intro u hu
    have hbrk : ∀ b : B, u (Sum.inr b, true) * z' (Sum.inr b, true) +
        u (Sum.inr b, false) * z' (Sum.inr b, false) = 0 := by
      intro b
      have hub : u (Sum.inr b, true) = u (Sum.inr b, false) := hu (Sum.inr b, false)
      rw [hz't, hz'f, hub, ← hw2' b]
      ring
    have hcross : ∀ c : Fin n, ∑ o : Bool, (u (Sum.inl (c, o), true) * z' (Sum.inl (c, o), true) +
        u (Sum.inl (c, o), false) * z' (Sum.inl (c, o), false)) = 0 := by
      intro c
      have hu4 : ∀ o d, u (Sum.inl (c, o), d) = u (Sum.inl (c, true), true) := by
        have hflip : ∀ o d d', u (Sum.inl (c, o), d) = u (Sum.inl (c, o), d') := by
          intro o d d'
          by_cases hd : d = d'
          · rw [hd]
          · rw [Bool.eq_not_iff.2 hd, ← markSigma_sq_inl G.sgn, hu, hu]
        intro o d
        cases o
        · rw [← hu (Sum.inl (c, true), true)]
          exact hflip false _ _
        · exact hflip true _ _
      rw [Fintype.sum_bool]
      simp only [hu4, hzout, hzin]
      have h4 := sum_slots (fun i => z (c, i)) (G.sgn c)
      have h5 := hsum c
      have h6 : z (G.outDart (c, true)) + z (G.inDart (c, true)) + z (G.outDart (c, false)) +
          z (G.inDart (c, false)) = 0 := h4.trans h5
      linear_combination u (Sum.inl (c, true), true) * h6
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun b _ => hbrk b), add_zero,
      Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun c _ => hcross c
  obtain ⟨g', hg1, hg2⟩ := hdraw.exists_potential z' hz' hflow
  -- the face function is constant along the two sides of the edges between two passages
  have hfwd : ∀ p j, j ≤ m p → g' ((s ^ j) (Sum.inl p), true) = g' (Sum.inl p, true) := by
    intro p j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      obtain ⟨b, hb⟩ := hm2 p (j + 1) (by omega) hj
      have h1 := hg1 ((s ^ j) (Sum.inl p), true)
      rw [markAlpha_true, ← Equiv.Perm.mul_apply, ← pow_succ', hb, markSigma_inr] at h1
      rw [hb]
      exact h1.trans (ih (by omega))
  have hbwd : ∀ p j, j ≤ m p → g' ((s ^ (j + 1)) (Sum.inl p), false) =
      g' (s (Sum.inl p), false) := by
    intro p j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      obtain ⟨b, hb⟩ := hm2 p (j + 1) (by omega) hj
      have e : s.symm ((s ^ (j + 1 + 1)) (Sum.inl p)) = (s ^ (j + 1)) (Sum.inl p) := by
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
      have h1 := hg1 ((s ^ (j + 1 + 1)) (Sum.inl p), false)
      rw [markAlpha_false, e, hb, markSigma_inr] at h1
      have h2 := ih (by omega)
      rw [hb] at h2
      exact h1.symm.trans h2
  -- the three facts about the arc from a passage to the next one
  have F1 : ∀ p, z (G.outDart p) = g' (Sum.inl p, true) - g' (Sum.inl (G.nxt p), false) := by
    intro p
    have h1 := hg2 (Sum.inl p, true)
    rw [hzout, markAlpha_true, ← hbwd p (m p) le_rfl, hm1 p] at h1
    exact h1
  have F2 : ∀ p, g' (markSigma G.sgn (Sum.inl (G.nxt p), false)) = g' (Sum.inl p, true) := by
    intro p
    have h1 := hg1 ((s ^ m p) (Sum.inl p), true)
    rw [markAlpha_true, ← Equiv.Perm.mul_apply, ← pow_succ', hm1 p, hfwd p (m p) le_rfl] at h1
    exact h1
  have F3 : ∀ p, g' (markSigma G.sgn (Sum.inl p, true)) = g' (Sum.inl (G.nxt p), false) := by
    intro p
    have h1 := hg1 (s (Sum.inl p), false)
    rw [markAlpha_false, Equiv.symm_apply_apply, ← hbwd p (m p) le_rfl, hm1 p] at h1
    exact h1
  refine ⟨fun d => (g' (gaussDart G d) : ℚ), fun d => ?_, fun d => ?_⟩
  · show ((g' (gaussDart G ((G.edge d).1, (G.edge d).2 + 1)) : ℤ) : ℚ) = g' (gaussDart G d)
    rw [gaussDart_rot]
    cases hd : G.dartOut d
    · rw [← G.inDart_dartPassage d hd, G.edge_inDart, gaussDart_outDart, gaussDart_inDart, F3,
        Equiv.apply_symm_apply]
    · rw [← G.outDart_dartPassage d hd, G.edge_outDart, gaussDart_outDart, gaussDart_inDart, F2]
  · show ((z d : ℤ) : ℚ) = g' (gaussDart G d) - g' (gaussDart G (G.edge d))
    cases hd : G.dartOut d
    · have h1 := hz (G.inDart (GaussCode.dartPassage d))
      rw [G.edge_inDart] at h1
      have h2 := F1 (G.nxt.symm (GaussCode.dartPassage d))
      rw [Equiv.apply_symm_apply] at h2
      rw [← G.inDart_dartPassage d hd, G.edge_inDart, gaussDart_outDart, gaussDart_inDart,
        ← Int.cast_sub, Int.cast_inj]
      linarith
    · rw [← G.outDart_dartPassage d hd, G.edge_outDart, gaussDart_outDart, gaussDart_inDart,
        ← Int.cast_sub, Int.cast_inj]
      exact F1 _

/-- **The signed Gauss code read off closed polygons is planar.**  If the signed Gauss code `G` is
read off closed piecewise linear curves in space, with finitely many break points and no passage
at a break point, then `G` is planar. -/
theorem GaussReadOff.planar_of_isPolygonal [Finite B] {G : GaussCode (Fin n)}
    (h : GaussReadOff T γ pt G.sgn G.nxt G.loops) (hP : IsPolygonal T γ brk)
    (hno : ∀ c o b, ¬ SamePoint T (pt c o) (brk b)) : G.Planar := by
  obtain ⟨s, hs⟩ := exists_nextPerm (p := markPt pt brk) hP.period_pos (markPt_injective h hP hno)
  exact GaussCode.planar_of_isDrawing (isDrawing_mark h hP hno hs) (exists_chain h hP hno hs)

end Reidemeister
