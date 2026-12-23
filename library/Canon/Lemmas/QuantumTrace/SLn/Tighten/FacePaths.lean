/-
Paths of a triangulated surface through the faces, up to homotopy, and their reduction.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Paths through the faces of an ideal triangulation

A step `(f, a, b)` stands for the segment of the face `f` from the midpoint of the side `a` to the
midpoint of the side `b`.  A route is a list of steps each of which ends on the edge point at
which the next starts.  A closed route is conjugate either to the constant path or to a route
without turning steps, that is with `a ≠ b` in every step, which also closes up without turning.

## Main definitions

* `Surface.IdealTriangulation.sideMid`, `segClass`: the midpoint of a side in the surface and the
  homotopy class of the segment between two of them in a face.
* `Surface.IdealTriangulation.IsRoute`: a list of steps with a homotopy class of paths.

## Main statements

* `Surface.IdealTriangulation.faceClass_eq`: two paths of one face with the same ends have the
  same class.
* `Surface.IdealTriangulation.IsRoute.exists_reduced`: the reduction of a closed route.
-/

open Set unitInterval

noncomputable section

namespace Surface

/-- Two paths of the ideal triangle with the same ends are homotopic, because it is convex. -/
theorem homotopic_idealTriangle {x y : idealTriangle} (p q : Path x y) : p.Homotopic q := by
  have hmem : ∀ z : I × I, (1 - (z.1 : ℝ)) • (p z.2 : Fin 3 → ℝ) + (z.1 : ℝ) • (q z.2 : Fin 3 → ℝ)
      ∈ idealTriangle := fun z =>
    convex_idealTriangle (p z.2).2 (q z.2).2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)
  refine ⟨⟨⟨⟨fun z => ⟨_, hmem z⟩, ?_⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · exact Continuous.subtype_mk (by fun_prop) hmem
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · rcases ht with rfl | ht
    · exact Subtype.ext (by simp [← add_smul])
    · rw [mem_singleton_iff] at ht
      subst ht
      exact Subtype.ext (by simp [← add_smul])

/-- The ideal triangle is path connected along segments. -/
def trianglePath (x y : idealTriangle) : Path x y where
  toFun t := ⟨(1 - (t : ℝ)) • (x : Fin 3 → ℝ) + (t : ℝ) • (y : Fin 3 → ℝ),
    convex_idealTriangle x.2 y.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The midpoint of the side `k` of the ideal triangle. -/
def triangleMid (k : Fin 3) : idealTriangle :=
  ⟨sideAt k (1 / 2), sideAt_mem k (by norm_num) (by norm_num)⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)

/-- The characteristic map of a face as a continuous map. -/
def faceC (f : F) : C(idealTriangle, S) :=
  ⟨lam.faceMap f, lam.continuous_faceMap f⟩

/-- The class of the image in the face `f` of the segment between two points of the triangle. -/
def faceClass (f : F) (x y : idealTriangle) :
    Path.Homotopic.Quotient (lam.faceMap f x) (lam.faceMap f y) :=
  .mk ((trianglePath x y).map (lam.continuous_faceMap f))

/-- A path in the face `f` has the class of the segment between its ends. -/
theorem faceClass_eq (f : F) {x y : idealTriangle} (p : Path x y) :
    Path.Homotopic.Quotient.mk (p.map (lam.continuous_faceMap f)) = lam.faceClass f x y :=
  Path.Homotopic.Quotient.eq.2 ((homotopic_idealTriangle p (trianglePath x y)).map (lam.faceC f))

/-- The segment from a point to itself is the constant path. -/
theorem faceClass_self (f : F) (x : idealTriangle) :
    lam.faceClass f x x = Path.Homotopic.Quotient.refl _ := by
  rw [← faceClass_eq lam f (Path.refl x), ← Path.Homotopic.Quotient.mk_refl]
  congr 1

/-- Two segments of one face which follow each other make the segment between the outer ends. -/
theorem faceClass_trans (f : F) (x y z : idealTriangle) :
    (lam.faceClass f x y).trans (lam.faceClass f y z) = lam.faceClass f x z := by
  rw [faceClass, faceClass, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans, faceClass_eq]

/-- The midpoint of the side `s.2` of the face `s.1`, as a point of the surface. -/
def sideMid (s : F × Fin 3) : S :=
  lam.faceMap s.1 (triangleMid s.2)

/-- Two different sides on one edge have the same midpoint. -/
theorem sideMid_eq {s s' : F × Fin 3} (hne : s ≠ s')
    (h : lam.side s.1 s.2 = lam.side s'.1 s'.2) : lam.sideMid s = lam.sideMid s' := by
  refine lam.faceMap_eq_faceMap_iff.2
    (Or.inr ⟨s.2, s'.2, hne, h, sideAt_add_two _ _, sideAt_add_two _ _, ?_, ?_⟩)
  · show sideAt s'.2 (1 / 2) s'.2 = sideAt s.2 (1 / 2) (s.2 + 1)
    rw [sideAt_self, sideAt_add_one]
    norm_num
  · show sideAt s'.2 (1 / 2) (s'.2 + 1) = sideAt s.2 (1 / 2) s.2
    rw [sideAt_self, sideAt_add_one]
    norm_num

/-- The class of the segment of the step `(f, a, b)`. -/
def segClass (f : F) (a b : Fin 3) :
    Path.Homotopic.Quotient (lam.sideMid (f, a)) (lam.sideMid (f, b)) :=
  lam.faceClass f (triangleMid a) (triangleMid b)

/-- The side on which a step starts. -/
def entry (s : F × Fin 3 × Fin 3) : F × Fin 3 :=
  (s.1, s.2.1)

/-- The side on which a step ends. -/
def exit (s : F × Fin 3 × Fin 3) : F × Fin 3 :=
  (s.1, s.2.2)

/-- The sides `q` and `q'` are glued to each other: they are different and lie on one edge. -/
def IsMate (q q' : F × Fin 3) : Prop :=
  q ≠ q' ∧ lam.side q.1 q.2 = lam.side q'.1 q'.2

variable {lam} in
/-- A side is glued to one side at most. -/
theorem IsMate.unique {q q' q'' : F × Fin 3} (h : lam.IsMate q q') (h' : lam.IsMate q q'') :
    q' = q'' := by
  rcases lam.side_le_two q' q q'' h.2.symm h'.2 with h1 | h1 | h1
  · exact absurd h1.symm h.1
  · exact absurd h1 h'.1
  · exact h1

variable {lam} in
/-- Gluing of sides is symmetric. -/
theorem IsMate.symm {q q' : F × Fin 3} (h : lam.IsMate q q') : lam.IsMate q' q :=
  ⟨h.1.symm, h.2.symm⟩

/-- `l` is a *route* from `x` to `y` of the class `φ`: its steps follow each other across edges,
`x` and `y` are the midpoints at its ends and `φ` is the class of the product of its segments. -/
inductive IsRoute : ∀ x y : S, List (F × Fin 3 × Fin 3) → Path.Homotopic.Quotient x y → Prop
  /-- The empty route. -/
  | nil (x : S) : IsRoute x x [] (Path.Homotopic.Quotient.refl x)
  /-- A step followed by a route. -/
  | cons (f : F) (a b : Fin 3) {y : S} {l : List (F × Fin 3 × Fin 3)}
      {φ : Path.Homotopic.Quotient (lam.sideMid (f, b)) y}
      (hl : ∀ s ∈ l.head?, lam.IsMate (f, b) (entry s))
      (h : IsRoute (lam.sideMid (f, b)) y l φ) :
      IsRoute (lam.sideMid (f, a)) y ((f, a, b) :: l) ((lam.segClass f a b).trans φ)

namespace IsRoute

variable {lam}
variable {x y z : S} {l l' : List (F × Fin 3 × Fin 3)} {φ : Path.Homotopic.Quotient x y}

/-- A route starts at the midpoint of the side on which its first step starts. -/
theorem start_eq (h : lam.IsRoute x y l φ) {s : F × Fin 3 × Fin 3} (hs : s ∈ l.head?) :
    x = lam.sideMid (entry s) := by
  cases h with
  | nil => simp at hs
  | cons f a b hl h =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
    subst hs
    rfl

/-- The empty route has equal ends. -/
theorem eq_of_nil (h : lam.IsRoute x y l φ) : l = [] → x = y := by
  cases h with
  | nil => exact fun _ => rfl
  | cons f a b hl h => simp

/-- The class of the empty route is the constant path. -/
theorem class_of_nil {φ : Path.Homotopic.Quotient x x} (h : lam.IsRoute x x [] φ) :
    φ = Path.Homotopic.Quotient.refl x := by
  cases h
  rfl

/-- A route ends at the midpoint of the side on which its last step ends. -/
theorem end_eq (h : lam.IsRoute x y l φ) :
    ∀ s ∈ l.getLast?, y = lam.sideMid (exit s) := by
  induction h with
  | nil => simp
  | cons f a b hl h ih =>
    rename_i y l φ
    intro s hs
    rcases l.eq_nil_or_concat' with rfl | ⟨L, c, rfl⟩
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hs
      subst hs
      exact (h.eq_of_nil rfl).symm
    · apply ih
      rw [Option.mem_def] at hs ⊢
      rw [← hs]
      simp [List.getLast?_cons]

/-- Routes are joined where the last step of the first and the first step of the second are
glued. -/
theorem append (h : lam.IsRoute x y l φ) {ψ : Path.Homotopic.Quotient y z}
    (h' : lam.IsRoute y z l' ψ)
    (hj : ∀ s ∈ l.getLast?, ∀ s' ∈ l'.head?, lam.IsMate (exit s) (entry s')) :
    lam.IsRoute x z (l ++ l') (φ.trans ψ) := by
  induction h with
  | nil => simpa using h'
  | cons f a b hl h ih =>
    rename_i y l φ
    rw [Path.Homotopic.Quotient.trans_assoc, List.cons_append]
    refine IsRoute.cons f a b ?_ (ih h' ?_)
    · intro s hs
      cases l with
      | nil => exact hj (f, a, b) (by simp) s (by simpa using hs)
      | cons s₀ l₀ => exact hl s (by simpa using hs)
    · intro s hs s' hs'
      cases l with
      | nil => simp at hs
      | cons s₀ l₀ => exact hj s (by simpa using hs) s' hs'

/-- A route is split at any place. -/
theorem split (l : List (F × Fin 3 × Fin 3)) : ∀ {x : S} {φ : Path.Homotopic.Quotient x z},
    lam.IsRoute x z (l ++ l') φ → ∃ (y : S) (φ₁ : Path.Homotopic.Quotient x y)
      (φ₂ : Path.Homotopic.Quotient y z), lam.IsRoute x y l φ₁ ∧ lam.IsRoute y z l' φ₂ ∧
        φ = φ₁.trans φ₂ := by
  induction l with
  | nil => exact fun {x φ} h => ⟨x, _, φ, .nil x, h, (Path.Homotopic.Quotient.refl_trans φ).symm⟩
  | cons s l ih =>
    intro x φ h
    rw [List.cons_append] at h
    cases h with
    | cons f a b hl h =>
      rename_i ψ
      obtain ⟨y, φ₁, φ₂, h1, h2, rfl⟩ := ih h
      refine ⟨y, (lam.segClass f a b).trans φ₁, φ₂, .cons f a b (fun s hs => hl s ?_) h1, h2,
        (Path.Homotopic.Quotient.trans_assoc _ _ _).symm⟩
      cases l with
      | nil => simp at hs
      | cons s₀ l₀ => simpa using hs

end IsRoute

/-- The steps `l` *close up*: the last step ends on the side glued to that on which the first
starts. -/
def ClosesUp (l : List (F × Fin 3 × Fin 3)) : Prop :=
  ∀ s ∈ l.getLast?, ∀ s' ∈ l.head?, lam.IsMate (exit s) (entry s')

variable {lam}

/-- The inverse of a product of two classes. -/
private theorem symm_trans_eq {x y z : S} (c : Path.Homotopic.Quotient x y)
    (d : Path.Homotopic.Quotient y z) : (c.trans d).symm = d.symm.trans c.symm := by
  induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
  induction d using Path.Homotopic.Quotient.ind with | mk d => ?_
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]

/-- A loop conjugated twice is conjugated by the product. -/
private theorem conj_trans {x y z : S} (c : Path.Homotopic.Quotient x y)
    (d : Path.Homotopic.Quotient y z) (ψ : Path.Homotopic.Quotient z z) :
    c.trans ((d.trans (ψ.trans d.symm)).trans c.symm) =
      (c.trans d).trans (ψ.trans (c.trans d).symm) := by
  rw [symm_trans_eq]
  simp only [Path.Homotopic.Quotient.trans_assoc]

omit [TopologicalSpace S] in
/-- The last element of a list with a non-empty end is that of the end. -/
private theorem getLast?_append_cons {α : Type*} (l : List α) (a : α) (l' : List α) :
    (l ++ a :: l').getLast? = (a :: l').getLast? := by
  simp [List.getLast?_append, List.getLast?_cons]

/-- Consecutive steps of a route are glued. -/
theorem IsRoute.mate_of_adjacent {x y : S} {l : List (F × Fin 3 × Fin 3)}
    {φ : Path.Homotopic.Quotient x y} (h : lam.IsRoute x y l φ) :
    ∀ (L : List (F × Fin 3 × Fin 3)) (s s' : F × Fin 3 × Fin 3) (L' : List (F × Fin 3 × Fin 3)),
      l = L ++ s :: s' :: L' → lam.IsMate (exit s) (entry s') := by
  induction h with
  | nil => simp
  | cons f a b hl h ih =>
    intro L s s' L' hL
    cases L with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hL
      exact hl s' rfl
    | cons t L => exact ih L s s' L' (List.cons.inj hL).2

/-- A closed route whose first step starts and whose last step ends on the side glued to the side
`(f, a)` is trivial or conjugate to a shorter route which closes up. -/
private theorem IsRoute.merge {x : S} {R : List (F × Fin 3 × Fin 3)}
    {θ : Path.Homotopic.Quotient x x} (hR : lam.IsRoute x x R θ) (hne : R ≠ []) {q : F × Fin 3}
    (hhead : ∀ s ∈ R.head?, lam.IsMate q (entry s))
    (hlast : ∀ s ∈ R.getLast?, lam.IsMate (exit s) q) :
    θ = Path.Homotopic.Quotient.refl x ∨
      ∃ (y : S) (c : Path.Homotopic.Quotient x y) (l : List (F × Fin 3 × Fin 3))
        (ψ : Path.Homotopic.Quotient y y), l ≠ [] ∧ l.length < R.length ∧ lam.ClosesUp l ∧
        lam.IsRoute y y l ψ ∧ θ = c.trans (ψ.trans c.symm) := by
  have hadj := hR.mate_of_adjacent
  cases hR with
  | nil => exact absurd rfl hne
  | cons g ua ub hgl hR =>
  rename_i R χ
  rcases R.eq_nil_or_concat' with rfl | ⟨M, ⟨g₂, va, vb⟩, rfl⟩
  · -- the only step turns
    left
    have h1 : (g, ub) = (g, ua) := (hlast (g, ua, ub) rfl).symm.unique (hhead _ rfl)
    simp only [Prod.mk.injEq, true_and] at h1
    subst h1
    rw [show ∀ k, lam.segClass g k k = .refl _ from fun _ => lam.faceClass_self g _,
      Path.Homotopic.Quotient.refl_trans]
    exact hR.class_of_nil
  -- the last and the first step lie in one face and are merged
  have h1 : (g₂, vb) = (g, ua) := (hlast (g₂, va, vb)
    (by simp [List.getLast?_cons, List.getLast?_append])).symm.unique (hhead _ rfl)
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨x₂, χ₁, χ₂, hM, hv, rfl⟩ := IsRoute.split M hR
  generalize hL : [(g₂, va, vb)] = L at hv
  cases hv with
  | nil => simp at hL
  | cons g' a' b' hvl hv =>
  obtain ⟨hL1, rfl⟩ := List.cons.inj hL
  simp only [Prod.mk.injEq] at hL1
  obtain ⟨rfl, rfl, rfl⟩ := hL1
  rename_i χ₀
  obtain rfl := hv.class_of_nil
  have e2 : (lam.segClass g₂ vb va).symm = lam.segClass g₂ va vb := by
    refine (Path.Homotopic.Quotient.mk_symm _).symm.trans ?_
    exact lam.faceClass_eq g₂ (trianglePath (triangleMid vb) (triangleMid va)).symm
  have e1 : lam.segClass g₂ vb ub = (lam.segClass g₂ vb va).trans (lam.segClass g₂ va ub) :=
    (lam.faceClass_trans g₂ _ _ _).symm
  right
  refine ⟨_, lam.segClass g₂ vb va, (g₂, va, ub) :: M, (lam.segClass g₂ va ub).trans χ₁,
    List.cons_ne_nil _ _, by simp, ?_, IsRoute.cons g₂ va ub (fun s hs => hgl s ?_) hM, ?_⟩
  · intro s hs s' hs'
    obtain rfl : s' = (g₂, va, ub) := by simpa using hs'.symm
    rcases M.eq_nil_or_concat' with rfl | ⟨M', m, rfl⟩
    · obtain rfl : s = (g₂, va, ub) := by simpa using hs.symm
      exact hgl (g₂, va, vb) rfl
    · obtain rfl : s = m := by
        simpa [List.getLast?_cons, List.getLast?_append, eq_comm] using hs
      exact hadj ((g₂, vb, ub) :: M') s (g₂, va, vb) [] (by simp)
  · cases M <;> simp_all
  · rw [e1, e2, Path.Homotopic.Quotient.trans_refl]
    simp only [Path.Homotopic.Quotient.trans_assoc]

/-- **Reduction of a closed route.**  A closed route is the conjugate of the constant path or of a
closed route without a turning step. -/
theorem IsRoute.exists_reduced {l : List (F × Fin 3 × Fin 3)} (hne : l ≠ [])
    (hc : lam.ClosesUp l) {x : S} {φ : Path.Homotopic.Quotient x x} (h : lam.IsRoute x x l φ) :
    φ = Path.Homotopic.Quotient.refl x ∨
      ∃ (y : S) (c : Path.Homotopic.Quotient x y) (l' : List (F × Fin 3 × Fin 3))
        (ψ : Path.Homotopic.Quotient y y), l' ≠ [] ∧ lam.ClosesUp l' ∧
        (∀ s ∈ l', s.2.1 ≠ s.2.2) ∧ lam.IsRoute y y l' ψ ∧ φ = c.trans (ψ.trans c.symm) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l x with
  | _ n ih =>
  subst hn
  by_cases hr : ∀ s ∈ l, s.2.1 ≠ s.2.2
  · refine Or.inr ⟨x, .refl x, l, φ, hne, hc, hr, h, ?_⟩
    rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
      ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
  push Not at hr
  obtain ⟨⟨f, a, b⟩, hmem, rfl : a = b⟩ := hr
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
  have hadj := h.mate_of_adjacent
  obtain ⟨x₁, φ₁, φ₂, h₁, h₂, rfl⟩ := IsRoute.split pre h
  generalize hL : (f, a, a) :: post = L at h₂
  cases h₂ with
  | nil => simp at hL
  | cons g a' b' hl h₂ =>
  simp only [List.cons.injEq, Prod.mk.injEq] at hL
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hL
  rename_i ψ
  rw [show lam.segClass f a a = .refl _ from lam.faceClass_self f _,
    Path.Homotopic.Quotient.refl_trans]
  -- what follows the turning step up to what precedes it
  have hj : ∀ s ∈ post.getLast?, ∀ s' ∈ pre.head?, lam.IsMate (exit s) (entry s') := by
    intro s hs s' hs'
    refine hc s ?_ s' ?_
    · cases post with
      | nil => simp at hs
      | cons q Q => rwa [getLast?_append_cons, List.getLast?_cons_cons]
    · cases pre with
      | nil => simp at hs'
      | cons p P => simpa using hs'
  have hR := h₂.append h₁ hj
  have hrot : φ₁.trans ψ = φ₁.trans ((ψ.trans φ₁).trans φ₁.symm) := by
    rw [Path.Homotopic.Quotient.trans_assoc ψ, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  -- the sides next to the turning step
  have hhead : ∀ s ∈ (post ++ pre).head?, lam.IsMate (f, a) (entry s) := by
    intro s hs
    cases post with
    | nil =>
      cases pre with
      | nil => simp at hs
      | cons p P =>
        exact hc (f, a, a) (by rw [getLast?_append_cons]; rfl) s (by simpa using hs)
    | cons q Q => exact hl s (by simpa using hs)
  have hlast : ∀ s ∈ (post ++ pre).getLast?, lam.IsMate (exit s) (f, a) := by
    intro s hs
    rcases pre.eq_nil_or_concat' with rfl | ⟨P, p, rfl⟩
    · rw [List.append_nil] at hs
      refine hc s ?_ (f, a, a) (by simp)
      cases post with
      | nil => simp at hs
      | cons q Q => rwa [getLast?_append_cons, List.getLast?_cons_cons]
    · obtain rfl : s = p := by simpa [← List.append_assoc, eq_comm] using hs
      exact hadj P s (f, a, a) post (by simp)
  have hR0 : post ++ pre ≠ [] := by
    intro h0
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h0
    exact absurd rfl ((hc (f, a, a) rfl (f, a, a) rfl).1)
  rcases hR.merge hR0 hhead hlast with h0 | ⟨y, c, l', θ, hne', hlen, hc', hr', hθ⟩
  · left
    rw [hrot, h0, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  · rcases ih _ (by simp at hlen ⊢; omega) hne' hc' hr' rfl with
      h0 | ⟨z, d, l'', θ', h1, h2, h3, h4, h5⟩
    · left
      rw [hrot, hθ, h0, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
    · right
      refine ⟨z, (φ₁.trans c).trans d, l'', θ', h1, h2, h3, h4, ?_⟩
      rw [hrot, hθ, h5, conj_trans, conj_trans]

end IdealTriangulation

end Surface
