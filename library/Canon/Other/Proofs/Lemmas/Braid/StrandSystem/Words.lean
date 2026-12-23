import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.DepthOrder
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.FrontOrdered
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands

/-!
# The links of closed-up braid words

A braid word is drawn as a track, one letter to each unit of time, the strand in position `p` at
radius `exp (-(p + 1))`; its closure sweeps out a link. Words of one braid give isotopic links,
and so do the two orders of a product.

## Main definitions

* `Canon.BraidWord.track`: the track of a word.
* `Canon.BraidWord.closedSystem`: its repetition.
* `Canon.BraidWord.closedLink`: the link of a closed-up word.
* `Canon.BraidWord.componentAt`: its component through a position at the top of the word.

## Main results

* `Canon.BraidWord.isIsotopicMatching_closedLink_of_frontOrdered`: words with one order
  of strands in depth may be exchanged inside a word.
* `Canon.BraidWord.isIsotopic_closedLink_of_ofWord_eq`: words of one braid give isotopic links.
* `Canon.BraidWord.isIsotopic_closedLink_conj`: so do words of conjugate braids.
* `Canon.BraidWord.isIsotopicMatching_closedLink_conj`: the components follow the conjugation.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.BraidWord

open BraidGroup StrandSystem

variable {n : ℕ}

lemma contDiff_strandX (w : BraidWord n) (p : Fin n) : ContDiff ℝ ∞ (strandX w p) :=
  funext (Layer.x_ofWord w p) ▸ Layer.contDiff_x (Layer.ofWord w) p

lemma contDiff_strandY (w : BraidWord n) (p : Fin n) : ContDiff ℝ ∞ (strandY w p) :=
  funext (Layer.y_ofWord w p) ▸ Layer.contDiff_y (Layer.ofWord w) p

/-- The track of a word: one letter to each unit of time, the second coordinate towards the
front. -/
def track (w : BraidWord n) : Track n where
  perm := (toPerm (ofWord w))⁻¹
  len := w.length
  point p t := (strandX w p t, -strandY w p t)
  len_nonneg := Nat.cast_nonneg _
  contDiff p := (contDiff_strandX w p).prodMk (contDiff_strandY w p).neg
  injective t p q h := by
    simp only [Prod.mk.injEq, neg_inj] at h
    exact strandXY_injective w h.1 h.2
  before p t ht := by simp [base, strandX_above w p ht, strandY_above w p ht]
  after p t ht := by simp [base, strandX_below w p ht, strandY_below w p ht]

/-- The track of a product is that of the first word followed by that of the second. -/
lemma track_append_point (v w : BraidWord n) (p : Fin n) (t : ℝ) :
    (track (v ++ w)).point p t =
      ((track v).appendAt (track w) v.length le_rfl).point p t := by
  have hl : Layer.ofWord (v ++ w) = Layer.ofWord v ++ Layer.ofWord w := List.map_append
  have hlen : (Layer.ofWord v).length = v.length := List.length_map _
  refine Prod.ext ?_ ?_
  · simp only [track, Track.appendAt, ← Layer.x_ofWord, hl, Layer.x_append, Layer.bottom_ofWord,
      hlen, base, Prod.fst_add, Prod.fst_sub]
  · simp only [track, Track.appendAt, ← Layer.y_ofWord, hl, Layer.y_append, Layer.bottom_ofWord,
      hlen, base, Prod.snd_add, Prod.snd_sub]
    ring

lemma track_append_perm (v w : BraidWord n) :
    (track (v ++ w)).perm = (track w).perm * (track v).perm := by
  simp [track, mul_inv_rev]

lemma length_le_succ (w : BraidWord n) : (track w).len ≤ (w.length : ℝ) + 1 :=
  (lt_add_one (w.length : ℝ)).le

lemma succ_length_pos (w : BraidWord n) : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity

/-- The strand system of a closed-up word. -/
def closedSystem (w : BraidWord n) : StrandSystem n :=
  (track w).close (w.length + 1) w.length_le_succ w.succ_length_pos

/-- The link swept out by a closed-up word: the strands turn anticlockwise about the vertical
axis, the first position outermost. -/
def closedLink (w : BraidWord n) : Link := (closedSystem w).toLink

/-- The component of the closed link through a position at the top of the word. -/
def componentAt (w : BraidWord n) (p : Fin n) : Fin w.closedLink.numComponents :=
  (closedSystem w).componentOf p

/-- A track drawn like a word closes to an isotopic link, whatever the period, the component
through each position kept. -/
lemma isIsotopicMatching_closedLink_close (w : BraidWord n) {T : Track n}
    (hp : T.perm = (track w).perm) (hpt : ∀ p t, T.point p t = (track w).point p t) {L : ℝ}
    (hTL : T.len ≤ L) (hwL : (track w).len ≤ L) (hL : 0 < L) :
    w.closedLink.IsIsotopicMatching (T.close L hTL hL).toLink w.componentAt
      (T.close L hTL hL).componentOf := by
  rw [Track.close_congr hp hpt hTL hwL hL]
  exact (track w).isIsotopicMatching_close w.length_le_succ w.succ_length_pos hwL hL

/-- A track drawn like a word closes to an isotopic link, whatever the period. -/
lemma isIsotopic_closedLink_close (w : BraidWord n) {T : Track n} (hp : T.perm = (track w).perm)
    (hpt : ∀ p t, T.point p t = (track w).point p t) {L : ℝ} (hTL : T.len ≤ L)
    (hwL : (track w).len ≤ L) (hL : 0 < L) :
    w.closedLink.IsIsotopic (T.close L hTL hL).toLink :=
  (w.isIsotopicMatching_closedLink_close hp hpt hTL hwL hL).isIsotopic

variable {u v : BraidWord n}

/-- The track of an ordered word is ordered in depth, larger ranks lower. -/
lemma isDepthOrdered_track {w : BraidWord n} {r : Fin n → ℤ} (hw : FrontOrdered w r) :
    (track w).IsDepthOrdered fun p => -r p := by
  intro t p q hne h
  have := hw.depth (p := p) (q := q) (u := t) (by simpa [track] using h) hne
  simp only [track]
  push_cast
  nlinarith

/-- Inside a word, a piece may be exchanged for one with the same permutation whose strands have
the same order in depth. -/
theorem isIsotopicMatching_closedLink_of_frontOrdered (x y : BraidWord n) {r : Fin n → ℤ}
    (hr : Injective r) (hu : FrontOrdered u r) (hv : FrontOrdered v r)
    (hperm : toPerm (ofWord u) = toPerm (ofWord v)) :
    (closedLink (x ++ u ++ y)).IsIsotopicMatching (closedLink (x ++ v ++ y))
      (componentAt (x ++ u ++ y)) (componentAt (x ++ v ++ y)) := by
  set E : ℝ := (u.length : ℝ) + v.length + 1 with hE
  have hu₀ : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  have hv₀ : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
  have hx₀ : (0 : ℝ) ≤ x.length := Nat.cast_nonneg _
  have hy₀ : (0 : ℝ) ≤ y.length := Nat.cast_nonneg _
  set M : ℝ := (x.length : ℝ) + E + y.length + 1
  have hpt : ∀ (w : BraidWord n) (p : Fin n) (t : ℝ), (((track x).appendAt (track w) x.length
      le_rfl).appendAt (track y) ((x.length : ℝ) + w.length) le_rfl).point p t =
        (track (x ++ w ++ y)).point p t := by
    intro w p t
    rw [track_append_point]
    simp only [Track.appendAt, track_append_point, track_append_perm, List.length_append,
      Nat.cast_add]
  have hdraw : ∀ w : BraidWord n, (w.length : ℝ) + x.length + y.length < M →
      ∀ hM : ((x.length : ℝ) + w.length) + y.length ≤ M, ∀ hM₀ : 0 < M,
      (closedLink (x ++ w ++ y)).IsIsotopicMatching
        ((((track x).appendAt (track w) x.length le_rfl).appendAt (track y)
          ((x.length : ℝ) + w.length) le_rfl).close M hM hM₀).toLink (componentAt (x ++ w ++ y))
        ((((track x).appendAt (track w) x.length le_rfl).appendAt (track y)
          ((x.length : ℝ) + w.length) le_rfl).close M hM hM₀).componentOf := fun w hw hM hM₀ =>
    isIsotopicMatching_closedLink_close _ (by simp [Track.appendAt, track_append_perm, mul_assoc])
      (hpt w) _ (by simp only [track, List.length_append, Nat.cast_add]; linarith) hM₀
  have hmove : ∀ w : BraidWord n, (w.length : ℝ) ≤ E →
      ∀ hM : ((x.length : ℝ) + w.length) + y.length ≤ M, ∀ hM₀ : 0 < M,
      ∀ hM' : ((x.length : ℝ) + E) + y.length ≤ M, ∀ hd,
      ((((track x).appendAt (track w) x.length le_rfl).appendAt (track y)
          ((x.length : ℝ) + w.length) le_rfl).close M hM hM₀).toLink.IsIsotopicMatching
        ((((track x).appendAt (track w) x.length le_rfl).appendAt (track y)
          ((x.length : ℝ) + E) hd).close M hM' hM₀).toLink
        ((((track x).appendAt (track w) x.length le_rfl).appendAt (track y)
          ((x.length : ℝ) + w.length) le_rfl).close M hM hM₀).componentOf
        ((((track x).appendAt (track w) x.length le_rfl).appendAt (track y)
          ((x.length : ℝ) + E) hd).close M hM' hM₀).componentOf := fun w hw hM hM₀ hM' hd =>
    Track.isIsotopicMatching_close_replace (track x) (track y) le_rfl le_rfl
      (show (track w).len ≤ E from hw)
      hM hM₀ hM' hM₀ rfl (fun _ => (track w).point)
      (fun p => ((track w).contDiff p).comp contDiff_snd) (fun _ _ => (track w).before)
      (fun s hs p t ht => (track w).after p t (by
        show (w.length : ℝ) ≤ t
        change (1 - s) * (w.length : ℝ) + s * E ≤ t at ht
        nlinarith [hs.1, hs.2]))
      (fun _ _ => (track w).injective) (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨H, hH, hb, ha, hinj, h₀, h₁⟩ := Track.exists_family_of_isDepthOrdered
    (r := fun p => -r p) (neg_injective.comp hr) (isDepthOrdered_track hu)
    (isDepthOrdered_track hv) (by simp [track, hperm]) (show 0 < E by positivity)
    (show (u.length : ℝ) ≤ E by linarith) (show (v.length : ℝ) ≤ E by linarith)
  have hMu : ((x.length : ℝ) + u.length) + y.length ≤ M := by linarith
  have hMv : ((x.length : ℝ) + v.length) + y.length ≤ M := by linarith
  have hME : ((x.length : ℝ) + E) + y.length ≤ M := by linarith
  have hM₀ : 0 < M := by positivity
  refine (hdraw u (by linarith) hMu hM₀).trans ((hmove u (by linarith) hMu hM₀ hME
    (by show (x.length : ℝ) + u.length ≤ _; linarith)).trans ?_)
  refine Link.IsIsotopicMatching.trans ?_ ((hmove v (by linarith) hMv hM₀ hME
    (by show (x.length : ℝ) + v.length ≤ _; linarith)).symm.trans
      (hdraw v (by linarith) hMv hM₀).symm)
  exact Track.isIsotopicMatching_close_replace (track x) (track y) le_rfl
    (show (track u).len ≤ E by show (u.length : ℝ) ≤ E; linarith)
    (show (track v).len ≤ E by show (v.length : ℝ) ≤ E; linarith) hME hM₀ hME hM₀
    (by simp [track, hperm]) H hH hb (fun s hs p t ht => ha s hs p t (by nlinarith)) hinj h₀ h₁

/-- A cancelling pair of letters may be removed. -/
theorem isIsotopicMatching_closedLink_cancel (x y : BraidWord n) (i : Fin (n - 1)) (b : Bool) :
    (closedLink (x ++ [(i, b), (i, !b)] ++ y)).IsIsotopicMatching (closedLink (x ++ [] ++ y))
      (componentAt (x ++ [(i, b), (i, !b)] ++ y)) (componentAt (x ++ [] ++ y)) :=
  isIsotopicMatching_closedLink_of_frontOrdered x y (r := fun p => (if b then -1 else 1) * (p : ℤ))
    (fun p q e => by cases b <;> simpa [Fin.val_inj] using e)
    (by cases b <;> simp [FrontOrdered, left, right]) trivial
    (by cases b <;> simp [ofWord])

/-- Two letters far apart may be exchanged. -/
theorem isIsotopicMatching_closedLink_far (x y : BraidWord n) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j) : (closedLink (x ++ [(i, false), (j, false)] ++ y)).IsIsotopicMatching
      (closedLink (x ++ [(j, false), (i, false)] ++ y))
      (componentAt (x ++ [(i, false), (j, false)] ++ y))
      (componentAt (x ++ [(j, false), (i, false)] ++ y)) := by
  have hne : left i ≠ left j ∧ left i ≠ right j ∧ right i ≠ left j ∧ right i ≠ right j := by
    simp [left, right, Fin.ext_iff]; omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hne
  refine isIsotopicMatching_closedLink_of_frontOrdered x y (r := fun p => (p : ℤ))
    (fun p q e => by simpa [Fin.val_inj] using e)
    (by simp [FrontOrdered, Equiv.swap_apply_of_ne_of_ne, h₁.symm, h₂.symm, h₃.symm, h₄.symm]
        simp [left, right])
    (by simp [FrontOrdered, Equiv.swap_apply_of_ne_of_ne, h₁, h₂, h₃, h₄]
        simp [left, right]) ?_
  simp only [ofWord_cons, ofWord_nil, mul_one, cond_false, ← mul_inv_rev, σ_comm h]

/-- The braid relation may be applied. -/
theorem isIsotopicMatching_closedLink_braid (x y : BraidWord n) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j) :
    (closedLink (x ++ [(i, false), (j, false), (i, false)] ++ y)).IsIsotopicMatching
      (closedLink (x ++ [(j, false), (i, false), (j, false)] ++ y))
      (componentAt (x ++ [(i, false), (j, false), (i, false)] ++ y))
      (componentAt (x ++ [(j, false), (i, false), (j, false)] ++ y)) := by
  have hj : left j = right i := Fin.ext (by simp [left, right, ← h])
  have h₁ : left i ≠ right i ∧ right i ≠ right j ∧ left i ≠ right j := by
    simp [left, right, Fin.ext_iff]; omega
  refine isIsotopicMatching_closedLink_of_frontOrdered x y (r := fun p => (p : ℤ))
    (fun p q e => by simpa [Fin.val_inj] using e)
    (by simp [FrontOrdered, hj, Equiv.swap_apply_of_ne_of_ne, h₁.1, h₁.2.2, h₁.2.1.symm,
          h₁.2.2.symm]
        simp [left, right, ← h])
    (by simp [FrontOrdered, hj, Equiv.swap_apply_of_ne_of_ne, h₁.1, h₁.2.2, h₁.2.1.symm,
          h₁.2.2.symm]
        simp [left, right, ← h]) ?_
  simp only [ofWord_cons, ofWord_nil, mul_one, cond_false, ← mul_inv_rev, mul_assoc]
  exact congrArg (fun β => toPerm β⁻¹) (σ_braid h)

/-- Two words give isotopic links in every context on the left, position by position. -/
def closedSetoid (n : ℕ) : Setoid (BraidWord n) where
  r w w' := ∀ x, (closedLink (x ++ w)).IsIsotopicMatching (closedLink (x ++ w'))
    (componentAt (x ++ w)) (componentAt (x ++ w'))
  iseqv := ⟨fun _ _ => Link.isIsotopicMatching_refl _ _, fun h x => (h x).symm,
    fun h h' x => (h x).trans (h' x)⟩

private lemma matching_congr {u u' v v' : BraidWord n}
    (h : (closedLink u).IsIsotopicMatching (closedLink v) (componentAt u) (componentAt v))
    (hu : u = u') (hv : v = v') :
    (closedLink u').IsIsotopicMatching (closedLink v') (componentAt u') (componentAt v') := by
  subst hu hv
  exact h

/-- A letter put in front, on words up to isotopy of their closures. -/
def consClosed (a : Fin (n - 1) × Bool) :
    Quotient (closedSetoid n) → Quotient (closedSetoid n) :=
  Quotient.map (fun w => a :: w) fun _ _ h x =>
    matching_congr (h (x ++ [a])) (List.append_assoc ..) (List.append_assoc ..)

/-- A generator acting on words up to isotopy of their closures. -/
def closedGen (i : Fin (n - 1)) : Equiv.Perm (Quotient (closedSetoid n)) where
  toFun := consClosed (i, true)
  invFun := consClosed (i, false)
  left_inv q := Quotient.inductionOn q fun w => Quotient.sound fun x => by
    exact matching_congr (isIsotopicMatching_closedLink_cancel x w i false) (by simp) (by simp)
  right_inv q := Quotient.inductionOn q fun w => Quotient.sound fun x => by
    exact matching_congr (isIsotopicMatching_closedLink_cancel x w i true) (by simp) (by simp)

/-- The braid group acting on words up to isotopy of their closures. -/
def closedAction : BraidGroup n →* Equiv.Perm (Quotient (closedSetoid n)) :=
  lift closedGen
    (fun i j h => inv_injective <| by
      rw [mul_inv_rev, mul_inv_rev]
      exact Equiv.ext fun q => Quotient.inductionOn q fun w => Quotient.sound fun x => by
        exact matching_congr (isIsotopicMatching_closedLink_far x w h).symm (by simp) (by simp))
    (fun i j h => inv_injective <| by
      simp only [mul_inv_rev, ← mul_assoc]
      exact Equiv.ext fun q => Quotient.inductionOn q fun w => Quotient.sound fun x => by
        exact matching_congr (isIsotopicMatching_closedLink_braid x w h) (by simp) (by simp))

lemma closedAction_ofWord (w : BraidWord n) :
    closedAction (ofWord w) (Quotient.mk _ []) = Quotient.mk _ w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨i, o⟩ := a
    rw [ofWord_cons, map_mul, Equiv.Perm.mul_apply, ih]
    cases o <;> simp [closedAction, closedGen, consClosed] <;> rfl

/-- Words of one braid close to isotopic links, position by position. -/
theorem isIsotopicMatching_closedLink_of_ofWord_eq {w w' : BraidWord n}
    (h : ofWord w = ofWord w') :
    w.closedLink.IsIsotopicMatching w'.closedLink w.componentAt w'.componentAt := by
  have : Quotient.mk (closedSetoid n) w = Quotient.mk _ w' := by
    rw [← closedAction_ofWord w, ← closedAction_ofWord w', h]
  exact Quotient.exact this []

/-- Words of one braid close to isotopic links. -/
theorem isIsotopic_closedLink_of_ofWord_eq {w w' : BraidWord n} (h : ofWord w = ofWord w') :
    w.closedLink.IsIsotopic w'.closedLink :=
  (isIsotopicMatching_closedLink_of_ofWord_eq h).isIsotopic

/-- The two orders of a product close to isotopic links: the component through a position at the
top of the second word goes to the component through that position. -/
theorem isIsotopicMatching_closedLink_rotate (v w : BraidWord n) :
    (closedLink (v ++ w)).IsIsotopicMatching (closedLink (w ++ v))
      (componentAt (v ++ w) ∘ toPerm (ofWord v)) (componentAt (w ++ v)) := by
  have hlen : ∀ a b : BraidWord n, (track (a ++ b)).len = (a.length : ℝ) + b.length := fun a b =>
    by simp [track]
  have hb : (track w).len ≤ (w.length : ℝ) + 1 := w.length_le_succ
  have hv₀ : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
  have hw₀ : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hab : (0 : ℝ) < v.length + ((w.length : ℝ) + 1) := by positivity
  refine ((isIsotopicMatching_closedLink_close (v ++ w)
    (T := (track v).appendAt (track w) v.length le_rfl)
    (track_append_perm v w).symm (fun p t => (track_append_point v w p t).symm)
    (add_le_add le_rfl hb) (by rw [hlen]; linarith) hab).comp (toPerm (ofWord v))).trans ?_
  refine (Track.isIsotopicMatching_close_rotate (track v) (track w) le_rfl hb hab).trans ?_
  have hw' : ((track w).appendAt (track v) w.length le_rfl).len ≤
      v.length + ((w.length : ℝ) + 1) := by
    show (w.length : ℝ) + v.length ≤ _
    linarith
  refine Link.IsIsotopicMatching.trans ?_ (isIsotopicMatching_closedLink_close (w ++ v)
    (T := (track w).appendAt (track v) w.length le_rfl) (track_append_perm w v).symm
    (fun p t => (track_append_point w v p t).symm) hw' (by rw [hlen]; linarith) hab).symm
  have hnil : (track ([] : BraidWord n)).perm = 1 := by simp [track]
  have hnilp : ∀ p t, (track ([] : BraidWord n)).point p t = base p := fun p t => by
    simp [track, strandX, strandY, base]
  have hperm : ∀ {a : ℝ} (ha : (track w).len ≤ a) {d : ℝ} (hd),
      (((track w).appendAt (track []) a ha).appendAt (track v) d hd).perm =
        (track v).perm * (track w).perm := fun ha _ hd => by simp [Track.appendAt, hnil]
  have hpoint : ∀ {a : ℝ} (ha : (track w).len ≤ a) {d : ℝ} (hd) (p t),
      (((track w).appendAt (track []) a ha).appendAt (track v) d hd).point p t =
        (track w).point p t + ((track v).point ((track w).perm p) (t - d) -
          base ((track w).perm p)) := fun ha _ hd p t => by simp [Track.appendAt, hnil, hnilp]
  have h1 : (track ([] : BraidWord n)).len ≤ 1 := by simp [track]
  have h0 : (track ([] : BraidWord n)).len ≤ 0 := by simp [track]
  have h := Track.isIsotopicMatching_close_replace (track w) (track v)
    (U := track []) (U' := track [])
    (a := (w.length : ℝ)) (e := 1) (e' := 0) le_rfl h1 h0
    (M := v.length + ((w.length : ℝ) + 1)) (by show (w.length : ℝ) + 1 + v.length ≤ _; linarith)
    hab (M' := v.length + ((w.length : ℝ) + 1))
    (by show (w.length : ℝ) + 0 + v.length ≤ _; linarith) hab rfl (fun _ => (track []).point)
    (fun p => ((track []).contDiff p).comp contDiff_snd) (fun _ _ => (track []).before)
    (fun s hs p t ht => (track []).after p t (by
      show ((List.length ([] : BraidWord n) : ℕ) : ℝ) ≤ t
      simp only [List.length_nil, Nat.cast_zero]; nlinarith [hs.1, hs.2]))
    (fun _ _ => (track []).injective) (fun _ _ => rfl) (fun _ _ => rfl)
  have hd₁ : ((track w).appendAt (track []) w.length le_rfl).len ≤ (w.length : ℝ) + 1 :=
    add_le_add le_rfl h1
  have hd₀ : ((track w).appendAt (track []) w.length le_rfl).len ≤ (w.length : ℝ) + 0 :=
    add_le_add le_rfl h0
  have e₁ := Track.close_congr
    (T := ((track w).appendAt (track []) w.length le_rfl).appendAt (track v) _ hd₁)
    (S := (track w).appendAt (track v) ((w.length : ℝ) + 1) hb)
    (hperm le_rfl hd₁) (hpoint le_rfl hd₁) (L := v.length + ((w.length : ℝ) + 1))
    (by show (w.length : ℝ) + 1 + v.length ≤ _; linarith)
    (by show (w.length : ℝ) + 1 + v.length ≤ _; linarith) hab
  have e₀ := Track.close_congr
    (T := ((track w).appendAt (track []) w.length le_rfl).appendAt (track v) _ hd₀)
    (S := (track w).appendAt (track v) (w.length : ℝ) le_rfl)
    (hperm le_rfl hd₀) (fun p t => (hpoint le_rfl hd₀ p t).trans (by simp [Track.appendAt]))
    (L := v.length + ((w.length : ℝ) + 1))
    (by show (w.length : ℝ) + 0 + v.length ≤ _; linarith) hw' hab
  rw [e₁, e₀] at h
  exact h

/-- Words of conjugate braids close to isotopic links, the components following the conjugation. -/
theorem isIsotopicMatching_closedLink_conj {w w' : BraidWord n} (α : BraidGroup n)
    (h : ofWord w' = α⁻¹ * ofWord w * α) :
    w.closedLink.IsIsotopicMatching w'.closedLink (w.componentAt ∘ toPerm α) w'.componentAt := by
  obtain ⟨a, rfl⟩ := ofWord_surjective α
  obtain ⟨b, hb⟩ := ofWord_surjective (ofWord a)⁻¹
  refine ((isIsotopicMatching_closedLink_of_ofWord_eq (w' := a ++ (b ++ w)) ?_).comp _).trans
    ((isIsotopicMatching_closedLink_rotate _ _).trans
      (isIsotopicMatching_closedLink_of_ofWord_eq ?_))
  · simp [hb]
  · simp [hb, h, mul_assoc]

/-- Words of conjugate braids close to isotopic links. -/
theorem isIsotopic_closedLink_conj {w w' : BraidWord n} (α : BraidGroup n)
    (h : ofWord w' = α⁻¹ * ofWord w * α) : w.closedLink.IsIsotopic w'.closedLink :=
  (isIsotopicMatching_closedLink_conj α h).isIsotopic

end Canon.BraidWord
