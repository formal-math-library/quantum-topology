import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Cancellation

/-!
# Alternating sums over layers with double points

A function on lists of layers with coefficients `±1` that lets a layer cancel its inverse across
blank layers, and whose alternating sums over more than `n` double points vanish, does not see an
iterated commutator of `n + 1` clasps.
-/

noncomputable section

namespace Canon.BraidWord.Layer

variable {m : ℕ} {A : Type*} [AddCommGroup A]

/-- The same layer with another coefficient. -/
def withCoeff : Layer m → ℝ → Layer m
  | none, _ => none
  | some (i, _), c => some (i, c)

/-- The alternating sum over the resolutions of the layers with coefficient zero. -/
def altSum : (List (Layer m) → A) → List (Layer m) → A
  | f, [] => f []
  | f, l :: w => if coeff l = 0
      then altSum (fun v => f (withCoeff l 1 :: v)) w -
        altSum (fun v => f (withCoeff l (-1) :: v)) w
      else altSum (fun v => f (l :: v)) w

/-- All coefficients are `±1`. -/
def IsSigned (w : List (Layer m)) : Prop := ∀ l ∈ w, |coeff l| = 1

/-- All coefficients are `±1` or zero. -/
def IsValid (w : List (Layer m)) : Prop := ∀ l ∈ w, |coeff l| = 1 ∨ coeff l = 0

/-- The number of double points. -/
def zeros (w : List (Layer m)) : ℕ := w.countP fun l => coeff l = 0

/-- The inverse layers. -/
def inv (w : List (Layer m)) : List (Layer m) :=
  (w.map fun l => withCoeff l (-coeff l)).reverse

lemma IsSigned.isValid {w : List (Layer m)} (h : IsSigned w) : IsValid w := fun l hl =>
  Or.inl (h l hl)

lemma coeff_withCoeff {l : Layer m} (h : coeff l = 0) (c : ℝ) : coeff (withCoeff l c) = c := by
  rcases l with _ | ⟨i, d⟩
  · simp [coeff] at h
  · rfl

lemma altSum_sub (f g : List (Layer m) → A) (w : List (Layer m)) :
    altSum (fun v => f v - g v) w = altSum f w - altSum g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons l w ih =>
    simp only [altSum]
    split_ifs
    · rw [ih, ih]; abel
    · rw [ih]

lemma altSum_append (f : List (Layer m) → A) (a b : List (Layer m)) :
    altSum f (a ++ b) = altSum (fun v => altSum (fun u => f (v ++ u)) b) a := by
  induction a generalizing f with
  | nil => rfl
  | cons l a ih =>
    simp only [List.cons_append, altSum]
    split_ifs <;> simp [ih]

lemma altSum_of_isSigned (f : List (Layer m) → A) {w : List (Layer m)} (h : IsSigned w) :
    altSum f w = f w := by
  induction w generalizing f with
  | nil => rfl
  | cons l w ih =>
    have hl : coeff l ≠ 0 := fun e => by simpa [e] using h l List.mem_cons_self
    rw [altSum, if_neg hl, ih _ fun l hl => h l (List.mem_cons_of_mem _ hl)]

lemma altSum_congr {f g : List (Layer m) → A} {w : List (Layer m)} (hw : IsValid w)
    (h : ∀ v, IsSigned v → bottom v = bottom w → f v = g v) : altSum f w = altSum g w := by
  induction w generalizing f g with
  | nil => exact h [] (by simp [IsSigned]) rfl
  | cons l w ih =>
    have hw' : IsValid w := fun l hl => hw l (List.mem_cons_of_mem _ hl)
    have key : ∀ l', |coeff l'| = 1 → l'.perm = l.perm →
        altSum (fun v => f (l' :: v)) w = altSum (fun v => g (l' :: v)) w := fun l' hl hp =>
      ih hw' fun v hv hb => h _ (by simpa [IsSigned, hl] using hv) (by simp [bottom, hb, hp])
    simp only [altSum]
    split_ifs with hl
    · have hp : ∀ c, (withCoeff l c).perm = l.perm := fun c => by rcases l with _ | ⟨i, d⟩ <;> rfl
      rw [key _ (by simp [coeff_withCoeff hl]) (hp 1), key _ (by simp [coeff_withCoeff hl]) (hp _)]
    · exact key l ((hw l List.mem_cons_self).resolve_right hl) rfl

/-- A function that lets a layer cancel its inverse across blank layers. -/
def CancelsInverses (f : List (Layer m) → A) : Prop :=
  ∀ (pre post : List (Layer m)) i c k, IsSigned pre → IsSigned post → |c| = 1 →
    f (pre ++ cancelling i c k ++ post) = f (pre ++ List.replicate (k + 2) none ++ post)

/-- The alternating sums over more than `n` double points vanish. -/
def HasOrder (n : ℕ) (f : List (Layer m) → A) : Prop :=
  ∀ w, IsValid w → n < zeros w → altSum f w = 0

lemma isSigned_replicate (k : ℕ) : IsSigned (List.replicate k (none : Layer m)) := fun l hl => by
  simp [List.eq_of_mem_replicate hl, coeff]

lemma IsSigned.append {v w : List (Layer m)} (hv : IsSigned v) (hw : IsSigned w) :
    IsSigned (v ++ w) := fun l hl => (List.mem_append.1 hl).elim (hv l) (hw l)

lemma IsValid.append {v w : List (Layer m)} (hv : IsValid v) (hw : IsValid w) :
    IsValid (v ++ w) := fun l hl => (List.mem_append.1 hl).elim (hv l) (hw l)

lemma zeros_append (v w : List (Layer m)) : zeros (v ++ w) = zeros v + zeros w := List.countP_append

/-- Without double points in the middle the sum runs over the two sides. -/
lemma altSum_middle (f : List (Layer m) → A) {pre y post : List (Layer m)} (hy : IsSigned y) :
    altSum f (pre ++ y ++ post) = altSum (fun v => altSum (fun u => f (v ++ y ++ u)) post) pre := by
  rw [List.append_assoc, altSum_append]
  congr 1
  funext v
  rw [altSum_append, altSum_of_isSigned _ hy]
  simp

variable {f : List (Layer m) → A} {n : ℕ} (hc : CancelsInverses f) (hn : HasOrder n f)
  {pre post : List (Layer m)}

include hc in
lemma altSum_cancelling (hpre : IsValid pre) (hpost : IsValid post) (i : Fin (m - 1)) {c : ℝ}
    (hc1 : |c| = 1) (k : ℕ) :
    altSum f (pre ++ cancelling i c k ++ post) =
      altSum f (pre ++ List.replicate (k + 2) none ++ post) := by
  have hy : IsSigned (cancelling i c k) := by
    intro l hl
    simp only [cancelling, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl
    · simpa [coeff] using hc1
    · simp [List.eq_of_mem_replicate hl, coeff]
    · simpa [coeff] using hc1
  rw [altSum_middle f hy, altSum_middle f (isSigned_replicate _)]
  exact altSum_congr hpre fun v hv _ => altSum_congr hpost fun u hu _ => hc v u i c k hv hu hc1

lemma inv_cons (l : Layer m) (w : List (Layer m)) :
    inv (l :: w) = inv w ++ [withCoeff l (-coeff l)] := by simp [inv]

lemma inv_append (v w : List (Layer m)) : inv (v ++ w) = inv w ++ inv v := by simp [inv]

lemma inv_inv (w : List (Layer m)) : inv (inv w) = w := by
  simp only [inv, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  refine List.map_congr_left fun l _ => ?_
  rcases l with _ | ⟨i, c⟩ <;> simp [withCoeff, coeff]

lemma length_inv (w : List (Layer m)) : (inv w).length = w.length := by simp [inv]

lemma IsSigned.inv {w : List (Layer m)} (h : IsSigned w) : IsSigned (inv w) := by
  intro l hl
  simp only [Layer.inv, List.mem_reverse, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  rcases l' with _ | ⟨i, c⟩
  · simp [withCoeff, coeff]
  · simpa [withCoeff, coeff] using h _ hl'

include hc in
/-- Layers and their inverse cancel around blank ones. -/
lemma altSum_nested {y : List (Layer m)} (hy : IsSigned y) (hpre : IsValid pre)
    (hpost : IsValid post) (k : ℕ) :
    altSum f (pre ++ (y ++ List.replicate k none ++ inv y) ++ post) =
      altSum f (pre ++ List.replicate (2 * y.length + k) none ++ post) := by
  induction y generalizing pre post k with
  | nil => simp [inv]
  | cons l y ih =>
    have hl := hy l List.mem_cons_self
    have hl' : |coeff (withCoeff l (-coeff l))| = 1 := by
      rcases l with _ | ⟨i, c⟩ <;> simp_all [withCoeff, coeff]
    have h := ih (fun a ha => hy a (List.mem_cons_of_mem _ ha)) (pre := pre ++ [l])
      (post := withCoeff l (-coeff l) :: post)
      (hpre.append fun a ha => Or.inl (by simp at ha; subst ha; exact hl))
      (fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inl hl'
        · exact hpost a ha) k
    simp only [inv_cons, List.cons_append, List.append_assoc, List.nil_append] at h ⊢
    rw [h]
    rcases l with _ | ⟨i, c⟩
    · simp only [withCoeff, List.length_cons]
      rw [show 2 * (y.length + 1) + k = 1 + ((2 * y.length + k) + 1) by ring,
        List.replicate_add, List.replicate_add]
      have sw : List.replicate (2 * y.length + k) (none : Layer m) ++ none :: post =
          none :: (List.replicate (2 * y.length + k) none ++ post) := by
        rw [← List.singleton_append (x := none) (l := post), ← List.append_assoc,
          ← List.replicate_one, List.replicate_append_replicate,
          Nat.add_comm _ 1, List.replicate_add]
        simp
      simp [List.replicate_succ, sw]
    · have e := altSum_cancelling hc hpre hpost i (c := c) (by simpa [coeff] using hl)
        (2 * y.length + k)
      simp only [cancelling, List.cons_append, List.append_assoc, List.nil_append] at e
      simp only [withCoeff, coeff, List.length_cons]
      rw [e]
      rw [show 2 * y.length + k + 2 = 2 * (y.length + 1) + k by ring]

/-- Layers that look trivial in every context with enough double points to make `n + 1` with
`d` more. -/
def IsTrivialUpTo (n d : ℕ) (f : List (Layer m) → A) (y : List (Layer m)) : Prop :=
  ∀ pre post, IsValid pre → IsValid post → n < zeros pre + zeros post + d →
    altSum f (pre ++ y ++ post) = altSum f (pre ++ List.replicate y.length none ++ post)

/-- Two equal crossings of two neighbouring strands. -/
def clasp (i : Fin (m - 1)) (c : ℝ) : List (Layer m) := [some (i, c), some (i, c)]

lemma isSigned_clasp (i : Fin (m - 1)) {c : ℝ} (h : |c| = 1) : IsSigned (clasp i c) := by
  simp [IsSigned, clasp, coeff, h]

lemma inv_clasp (i : Fin (m - 1)) (c : ℝ) : inv (clasp i c) = clasp i (-c) := by
  simp [inv, clasp, withCoeff, coeff]

/-- A double point is the difference of its two resolutions. -/
lemma altSum_double (f : List (Layer m) → A) (a b : List (Layer m)) (i : Fin (m - 1)) :
    altSum f (a ++ some (i, 0) :: b) =
      altSum f (a ++ some (i, 1) :: b) - altSum f (a ++ some (i, -1) :: b) := by
  simp only [altSum_append f a, ← altSum_sub]
  congr 1
  funext v
  simp [altSum, withCoeff, coeff]

include hc in
/-- Changing the first crossing of a clasp makes it blank. -/
lemma altSum_changed (hpre : IsValid pre) (hpost : IsValid post) (i : Fin (m - 1)) {c : ℝ}
    (h : |c| = 1) : altSum f (pre ++ [some (i, -c), some (i, c)] ++ post) =
      altSum f (pre ++ [none, none] ++ post) := by
  simpa [cancelling] using
    altSum_cancelling hc hpre hpost i (c := -c) (by rwa [abs_neg]) 0

include hc hn in
/-- A clasp is trivial up to one double point. -/
lemma isTrivialUpTo_clasp (i : Fin (m - 1)) {c : ℝ} (h : |c| = 1) :
    IsTrivialUpTo n 1 f (clasp i c) := by
  intro pre post hpre hpost hd
  have hv : IsValid (pre ++ some (i, (0 : ℝ)) :: some (i, c) :: post) :=
    hpre.append fun l hl => by
      rcases List.mem_cons.1 hl with rfl | hl
      · exact Or.inr rfl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact Or.inl h
      · exact hpost l hl
  have h0 := hn _ hv (by
    have hc0 : c ≠ 0 := fun e => by simp [e] at h
    simp only [zeros, List.countP_append, List.countP_cons, coeff] at hd ⊢
    simp [hc0]; omega)
  rw [altSum_double, sub_eq_zero] at h0
  have hchg := altSum_changed hc hpre hpost i h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hchg
  simp only [clasp, List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil, List.replicate_succ, List.replicate_zero]
  rcases abs_eq_abs.1 (show |c| = |(1 : ℝ)| by simpa using h) with rfl | rfl
  · rw [h0, hchg]
  · rw [← h0]
    simpa using hchg

include hc in
/-- A conjugated clasp between layers that are trivial up to `d` and their inverse is, up to
`d + 1`, that conjugated clasp between blank layers. -/
lemma altSum_conjugate {x u : List (Layer m)} {d : ℕ} (hx : IsSigned x) (hu : IsSigned u)
    (h₁ : IsTrivialUpTo n d f x) (h₂ : IsTrivialUpTo n d f (inv x)) (i : Fin (m - 1)) {c : ℝ}
    (h : |c| = 1) (hpre : IsValid pre) (hpost : IsValid post)
    (hd : n < zeros pre + zeros post + (d + 1)) :
    altSum f (pre ++ (x ++ (u ++ clasp i c ++ inv u) ++ inv x) ++ post) =
      altSum f (pre ++ (List.replicate x.length none ++ (u ++ clasp i c ++ inv u) ++
        List.replicate x.length none) ++ post) := by
  set R : List (Layer m) := List.replicate x.length none with hR
  set M : ℝ → List (Layer m) := fun e => u ++ [some (i, e), some (i, c)] ++ inv u with hM
  have hRs : IsSigned R := isSigned_replicate _
  have hc0 : c ≠ 0 := fun e => by simp [e] at h
  have hsum : ∀ a b : List (Layer m),
      altSum f (pre ++ (a ++ M 0 ++ b) ++ post) =
        altSum f (pre ++ (a ++ M 1 ++ b) ++ post) -
          altSum f (pre ++ (a ++ M (-1) ++ b) ++ post) := fun a b => by
    simpa [hM] using altSum_double f (pre ++ a ++ u) (some (i, c) :: (inv u ++ (b ++ post))) i
  have hM0 : IsValid (M 0) := by
    refine (hu.isValid.append fun l hl => ?_).append hu.inv.isValid
    simp at hl
    rcases hl with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl h
  have hz : zeros (M 0) = 1 := by
    have hs : ∀ {w : List (Layer m)}, IsSigned w → zeros w = 0 := fun hw =>
      List.countP_eq_zero.2 fun l hl => by simpa using fun e => by simpa [e] using hw l hl
    rw [hM, zeros_append, zeros_append, hs hu, hs hu.inv]
    simp [zeros, coeff, hc0]
  have e0 : altSum f (pre ++ (x ++ M 0 ++ inv x) ++ post) =
      altSum f (pre ++ (R ++ M 0 ++ R) ++ post) := by
    have e₁ := h₁ pre (M 0 ++ (inv x ++ post)) hpre (hM0.append (hx.inv.isValid.append hpost)) (by
      simp only [zeros_append] at hd hz ⊢; omega)
    have e₂ := h₂ (pre ++ (R ++ M 0)) post (hpre.append (hRs.isValid.append hM0)) hpost (by
      simp only [zeros_append] at hd hz ⊢; omega)
    simp only [length_inv, List.append_assoc, ← hR] at e₁ e₂ ⊢
    rw [e₁, e₂]
  have hflip : altSum f (pre ++ (x ++ M (-c) ++ inv x) ++ post) =
      altSum f (pre ++ (R ++ M (-c) ++ R) ++ post) := by
    have e₁ := altSum_changed hc ((hpre.append hx.isValid).append hu.isValid)
      (hu.inv.isValid.append (hx.inv.isValid.append hpost)) i h
    have e₂ := altSum_changed hc ((hpre.append hRs.isValid).append hu.isValid)
      (hu.inv.isValid.append (hRs.isValid.append hpost)) i h
    have e₃ := altSum_nested hc hu (hpre.append hx.isValid) (hx.inv.isValid.append hpost) 2
    have e₄ := altSum_nested hc hu (hpre.append hRs.isValid) (hRs.isValid.append hpost) 2
    have e₅ := altSum_nested hc hx hpre hpost (2 * u.length + 2)
    simp only [hM, List.append_assoc] at e₁ e₂ e₃ e₄ e₅ ⊢
    rw [show ([none, none] : List (Layer m)) = List.replicate 2 none from rfl] at e₁ e₂
    rw [e₁, e₃, e₂, e₄, e₅, hR, show 2 * x.length + (2 * u.length + 2) =
      x.length + ((2 * u.length + 2) + x.length) by ring, List.replicate_add,
      List.replicate_add]
    simp only [List.append_assoc]
  rw [hsum, hsum] at e0
  have hclasp : u ++ clasp i c ++ inv u = M c := rfl
  rw [hclasp]
  rcases abs_eq_abs.1 (show |c| = |(1 : ℝ)| by simpa using h) with rfl | rfl
  · rwa [hflip, sub_left_inj] at e0
  · rw [neg_neg] at hflip
    rwa [hflip, sub_right_inj] at e0

include hc in
/-- The commutator with a conjugated clasp gains a double point, and so does its inverse. -/
theorem isTrivialUpTo_commutator {x u : List (Layer m)} {d : ℕ} (hx : IsSigned x) (hu : IsSigned u)
    (h₁ : IsTrivialUpTo n d f x) (h₂ : IsTrivialUpTo n d f (inv x)) (i : Fin (m - 1)) {c : ℝ}
    (h : |c| = 1) :
    IsTrivialUpTo n (d + 1) f
        (x ++ (u ++ clasp i c ++ inv u) ++ inv x ++ inv (u ++ clasp i c ++ inv u)) ∧
      IsTrivialUpTo n (d + 1) f
        (inv (x ++ (u ++ clasp i c ++ inv u) ++ inv x ++ inv (u ++ clasp i c ++ inv u))) := by
  have hc' : |(-c)| = 1 := by rwa [abs_neg]
  have hK : ∀ {e : ℝ}, |e| = 1 → IsSigned (u ++ clasp i e ++ inv u) := fun he =>
    (hu.append (isSigned_clasp i he)).append hu.inv
  have hKinv : ∀ e : ℝ, inv (u ++ clasp i e ++ inv u) = u ++ clasp i (-e) ++ inv u := fun e => by
    simp [inv_append, inv_inv, inv_clasp]
  have hs : ∀ {w : List (Layer m)}, IsSigned w → zeros w = 0 := fun hw =>
    List.countP_eq_zero.2 fun l hl => by simpa using fun e => by simpa [e] using hw l hl
  constructor <;> intro pre post hpre hpost hd
  · have e₁ := altSum_conjugate hc hx hu h₁ h₂ i h hpre
      ((hK hc').isValid.append hpost) (by
        rw [zeros_append, hs (hK hc')]
        omega)
    have e₂ := altSum_nested hc (hK h)
      (hpre.append (isSigned_replicate x.length).isValid) hpost x.length
    rw [hKinv] at e₂ ⊢
    simp only [List.append_assoc, List.length_append, length_inv] at e₁ e₂ ⊢
    rw [e₁, e₂, ← List.append_assoc (List.replicate x.length none), List.replicate_append_replicate]
    congr 3
    simp [clasp]
    ring
  · have e₁ := altSum_conjugate hc hx hu h₁ h₂ i hc'
      (hpre.append (hK h).isValid) hpost (by
        rw [zeros_append, hs (hK h)]
        omega)
    have e₂ := altSum_nested hc (hK h) hpre
      ((isSigned_replicate x.length).isValid.append hpost) x.length
    rw [hKinv] at e₂
    rw [hKinv, inv_append, inv_append _ (inv x), inv_append x, inv_inv, hKinv, hKinv, neg_neg]
    simp only [List.append_assoc, List.length_append, length_inv] at e₁ e₂ ⊢
    rw [e₁, e₂, ← List.append_assoc (List.replicate _ none), List.replicate_append_replicate]
    congr 3
    simp [clasp]
    ring

/-- A word on more strands. -/
def widen {k : ℕ} (h : k ≤ m) (w : BraidWord k) : List (Layer m) :=
  ofWord (w.map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2))

lemma isSigned_ofWord (w : BraidWord m) : IsSigned (ofWord w) := by
  intro l hl
  simp only [ofWord, List.mem_map] at hl
  obtain ⟨⟨i, b⟩, -, rfl⟩ := hl
  cases b <;> simp [coeff]

lemma ofWord_invWord (w : BraidWord m) : ofWord (invWord w) = inv (ofWord w) := by
  simp only [ofWord, invWord, inv, List.map_reverse, List.map_map]
  congr 2
  funext l
  obtain ⟨i, b⟩ := l
  cases b <;> simp [withCoeff, coeff]

lemma widen_brunnianWord_succ {k : ℕ} (h : k + 1 + 2 ≤ m) :
    widen h (brunnianWord (k + 1)) =
      widen (by omega : k + 2 ≤ m) (brunnianWord k) ++ clasp ⟨k + 1, by omega⟩ 1 ++
        inv (widen (by omega : k + 2 ≤ m) (brunnianWord k)) ++ inv (clasp ⟨k + 1, by omega⟩ 1) := by
  rw [widen, brunnianWord]
  simp only [List.map_append, ofWord, List.map_append, invWord, inv, List.map_reverse,
    List.map_map, widen, clasp]
  simp [Function.comp_def, withCoeff, coeff]

include hc hn in
/-- The braid of the Brunnian tangle `Bₖ` is trivial up to `k + 1` double points. -/
theorem isTrivialUpTo_brunnian : ∀ (k : ℕ) (h : k + 2 ≤ m),
    IsTrivialUpTo n (k + 1) f (widen h (brunnianWord k)) ∧
      IsTrivialUpTo n (k + 1) f (inv (widen h (brunnianWord k)))
  | 0, h => by
    set i : Fin (m - 1) := ⟨0, by omega⟩
    have e : widen h (brunnianWord 0) = clasp i 1 := by
      simp [widen, brunnianWord, ofWord, clasp, i]
    rw [e, inv_clasp]
    exact ⟨isTrivialUpTo_clasp hc hn i (by simp), isTrivialUpTo_clasp hc hn i (by simp)⟩
  | k + 1, h => by
    obtain ⟨h₁, h₂⟩ := isTrivialUpTo_brunnian k (by omega)
    set i : Fin (m - 1) := ⟨k + 1, by omega⟩
    rw [widen_brunnianWord_succ h]
    have hs : IsSigned (widen (by omega : k + 2 ≤ m) (brunnianWord k)) := isSigned_ofWord _
    have := isTrivialUpTo_commutator hc (u := []) hs (fun _ hl => absurd hl List.not_mem_nil)
      h₁ h₂ i (by simp : |(1 : ℝ)| = 1)
    simpa only [List.nil_append, show inv ([] : List (Layer m)) = [] from rfl, List.append_nil]
      using this

end Canon.BraidWord.Layer
