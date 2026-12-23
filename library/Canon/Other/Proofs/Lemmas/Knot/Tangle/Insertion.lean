import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls

/-!
# Putting a curl on a colour of a closed word

In a colour-connected closed word all places of one colour give isotopic words when a curl is put
there: the places are joined by sliding the curl along the strands. So the curl can be put outside
any given window.
-/

namespace Canon

universe u u'

namespace SlicedTangle

variable {κ : Type u}

/-- Plain isotopy keeps a word colour-connected. -/
theorem ColourConnected.of_plainIsotopic {w w' : List (Slice κ (NoCoupon κ))}
    (hc : ColourConnected w) (e : PlainIsotopic [] [] w w') : ColourConnected w' := by
  suffices ∀ d d' : SlicedTangle κ (NoCoupon κ) [] [], LocallyEquivalent PlainMove d d' →
      (ColourConnected d.slices ↔ ColourConnected d'.slices) by
    obtain ⟨h, h', e⟩ := e
    exact (this _ _ e).1 hc
  have step : ∀ {u u' b a v v' : List (Slice κ (NoCoupon κ))} {l r s t : List (TangleEnd κ)},
      IsPath [] b (l ++ (s ++ r)) → u = b ++ (v.map (Slice.whisker · l r) ++ a) →
      u' = b ++ (v'.map (Slice.whisker · l r) ++ a) → IsPath s v t →
      (∀ {κ₁ : Type u} (f : κ₁ → κ) {s₁ t₁ : List (TangleEnd κ₁)}
        {v₁ : List (Slice κ₁ (NoCoupon κ₁))}, s₁.map (Prod.map f _root_.id) = s →
        IsPath s₁ v₁ t₁ → recolour f v₁ = v' →
        ∃ v₂, recolour f v₂ = v ∧ IsPath s₁ v₂ t₁ ∧ ColoursFrom s₁ t₁ v₁) →
      IsPath s v' t → ColourConnected u → ColourConnected u' := by
    intro u u' b a v v' l r s t hb hu hu' hv lift hv' hcu κ₁ f p hp hrec
    rw [hu'] at hrec
    obtain ⟨pb, prest, rfl, hpb, hrest⟩ := List.map_eq_append_iff.1 hrec
    obtain ⟨pw, pa, rfl, hpw, hpa⟩ := List.map_eq_append_iff.1 hrest
    obtain ⟨S, hS, hS'⟩ := isPath_append_iff.1 hp
    obtain ⟨T, hW, hA⟩ := isPath_append_iff.1 hS'
    have hSb := IsPath.colourStrands (Coupon := NoCoupon κ) f hS
    rw [List.map_nil, show pb.map (Slice.colourStrands (Coupon := NoCoupon κ) f) = b from hpb]
      at hSb
    obtain ⟨l₁, S', rfl, hl, hS''⟩ := List.map_eq_append_iff.1 (hSb.tgt_unique hb)
    obtain ⟨s₁, r₁, rfl, hs, hr⟩ := List.map_eq_append_iff.1 hS''
    obtain ⟨v₁, t₁, hp₁, hrv, rfl, rfl⟩ := exists_lift_whisker hv' l r hW hpw rfl hl hs hr
    obtain ⟨v₂, hr₂, hp₂, hcol⟩ := lift f hs hp₁ hrv
    set q := pb ++ (v₂.map (Slice.whisker · l₁ r₁) ++ pa) with hq
    have hqp : IsPath [] q [] := hS.append ((hp₂.whisker l₁ r₁).append hA)
    have hqr : recolour f q = u := by
      rw [hu, hq, recolour, List.map_append, List.map_append, hpb, hpa, List.map_map, ← hr₂,
        recolour, List.map_map]
      congr 2
      exact List.map_congr_left fun x _ => by simp [Slice.colourStrands_whisker, hl, hr]
    have key := hcu f q hqp hqr
    -- every colour of the lift of `u'` is a colour of the lift of `u`
    have hline : ∀ c : κ₁, (∃ z ∈ l₁ ++ (s₁ ++ r₁), z.1 = c) ∨
        (∃ z ∈ l₁ ++ (t₁ ++ r₁), z.1 = c) → ∃ y ∈ q, ∃ z ∈ y.tgt, z.1 = c := by
      rintro c (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · rcases IsPath.eq_or_exists_tgt hS with e | ⟨y, hy, e⟩
        · rw [e] at hz; simp at hz
        · exact ⟨y, by simp [hq, hy], z, e ▸ hz, rfl⟩
      · rcases IsPath.eq_or_exists_tgt (hS.append (hp₂.whisker l₁ r₁)) with e | ⟨y, hy, e⟩
        · rw [e] at hz; simp at hz
        · refine ⟨y, ?_, z, e ▸ hz, rfl⟩
          simp only [hq, List.mem_append] at hy ⊢
          tauto
    have hsub : ∀ y ∈ pb ++ (v₁.map (Slice.whisker · l₁ r₁) ++ pa), ∀ z ∈ y.tgt,
        ∃ y' ∈ q, ∃ z' ∈ y'.tgt, z'.1 = z.1 := by
      intro y hy z hz
      simp only [List.mem_append] at hy
      rcases hy with hy | hy | hy
      · exact ⟨y, by simp [hq, hy], z, hz, rfl⟩
      · obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.1 hy
        rw [Slice.tgt_whisker] at hz
        simp only [List.mem_append] at hz
        refine hline _ ?_
        rcases hz with hz | hz | hz
        · exact Or.inl ⟨z, by simp [hz], rfl⟩
        · obtain ⟨z', hz', e⟩ := List.mem_map.1 (hcol y₀ hy₀ z hz)
          rcases List.mem_append.1 hz' with hz' | hz'
          · exact Or.inl ⟨z', by simp [hz'], e⟩
          · exact Or.inr ⟨z', by simp [hz'], e⟩
        · exact Or.inl ⟨z, by simp [hz], rfl⟩
      · exact ⟨y, by simp [hq, hy], z, hz, rfl⟩
    intro x hx z hz x' hx' z' hz' ef
    obtain ⟨y, hy, w₁, hw₁, e₁⟩ := hsub x hx z hz
    obtain ⟨y', hy', w₂, hw₂, e₂⟩ := hsub x' hx' z' hz'
    rw [← e₁, ← e₂] at ef ⊢
    exact key y hy w₁ hw₁ y' hy' w₂ hw₂ ef
  intro d d' h
  induction h with
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'
  | rel x y hxy =>
    obtain ⟨b, a, v, v', l, r, m, hx, hy⟩ := hxy
    have hpx := x.isPath
    have hpy := y.isPath
    rw [hx] at hpx
    rw [hy] at hpy
    obtain ⟨S, hb, hx'⟩ := isPath_append_iff.1 hpx
    obtain ⟨T, hvw, ha⟩ := isPath_append_iff.1 hx'
    obtain ⟨S', hb', hy'⟩ := isPath_append_iff.1 hpy
    obtain ⟨T', hvw', ha'⟩ := isPath_append_iff.1 hy'
    obtain rfl := hb.tgt_unique hb'
    obtain ⟨s, t, hv, hv', rfl, rfl⟩ := plainMove_window m hvw hvw'
    constructor
    · refine step hb hx hy hv (fun f _ _ _ hs hp e => ?_) hv'
      obtain ⟨v₂, e₂, hp₂, m'⟩ := (exists_lift_plainMove m hv hv' hs hp).2 e
      exact ⟨v₂, e₂, hp₂, fun z hz =>
        coloursFrom_of_plainMove m' hp₂ z (List.mem_append_right _ hz)⟩
    · refine step hb hy hx hv' (fun f _ _ _ hs hp e => ?_) hv
      obtain ⟨v₂, e₂, hp₂, m'⟩ := (exists_lift_plainMove m hv hv' hs hp).1 e
      exact ⟨v₂, e₂, hp₂, fun z hz =>
        coloursFrom_of_plainMove m' hp z (List.mem_append_left _ hz)⟩

/-- The word with a curl on the end `a` of the line `l ++ a :: r` between `x` and `y`. -/
abbrev insertAt (x : List (Slice κ (NoCoupon κ))) (l : List (TangleEnd κ)) (a : TangleEnd κ)
    (r : List (TangleEnd κ)) (y : List (Slice κ (NoCoupon κ))) (p : Bool) :
    List (Slice κ (NoCoupon κ)) :=
  x ++ ((curlWord a p).map (Slice.whisker · l r) ++ y)

/-- `u'` is the closed word `u` with a curl put on a strand of colour `k`, the left strand on top
at its crossing when `p` holds. -/
def IsInsertion (k : κ) (p : Bool) (u u' : List (Slice κ (NoCoupon κ))) : Prop :=
  ∃ (x y : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) (a : TangleEnd κ),
    u = x ++ y ∧ IsPath [] x (l ++ a :: r) ∧ IsPath (l ++ a :: r) y [] ∧ a.1 = k ∧
      u' = insertAt x l a r y p

/-- An isotopy of a window inside a closed word. -/
theorem WordIsotopic.window {x y w w' : List (Slice κ (NoCoupon κ))}
    {l r s t : List (TangleEnd κ)} (e : WordIsotopic s t w w')
    (hx : IsPath [] x (l ++ (s ++ r))) (hy : IsPath (l ++ (t ++ r)) y []) :
    WordIsotopic [] [] (x ++ (w.map (Slice.whisker · l r) ++ y))
      (x ++ (w'.map (Slice.whisker · l r) ++ y)) :=
  ((e.whisker l r).appendRight hy).appendLeft hx

/-- A curl on a strand beside a slice, on its left, slides past the slice. -/
theorem wordIsotopic_insertAt_left {x y : List (Slice κ (NoCoupon κ))}
    {g : Generator κ (NoCoupon κ)} {pre q R : List (TangleEnd κ)} (a : TangleEnd κ) (p : Bool)
    (hx : IsPath [] x (pre ++ a :: (q ++ (g.src ++ R))))
    (hy : IsPath (pre ++ a :: (q ++ (g.tgt ++ R))) y []) :
    WordIsotopic [] [] (insertAt x pre a (q ++ (g.src ++ R)) (⟨pre ++ a :: q, g, R⟩ :: y) p)
      (insertAt (x ++ [⟨pre ++ a :: q, g, R⟩]) pre a (q ++ (g.tgt ++ R)) y p) := by
  have h := (wordIsotopic_comm (isPath_curlWord (Coupon := NoCoupon κ) a p)
    (v := [⟨q, g, R⟩]) (s' := q ++ (g.src ++ R)) (t' := q ++ (g.tgt ++ R))
    ⟨rfl, rfl⟩ []).window (x := x) (y := y) (l := pre) (r := [])
    (by simpa using hx) (by simpa using hy)
  simpa [insertAt, Slice.whisker, List.append_assoc] using h

/-- A curl on a strand beside a slice, on its right, slides past the slice. -/
theorem wordIsotopic_insertAt_right {x y : List (Slice κ (NoCoupon κ))}
    {g : Generator κ (NoCoupon κ)} {L q post : List (TangleEnd κ)} (a : TangleEnd κ) (p : Bool)
    (hx : IsPath [] x ((L ++ (g.src ++ q)) ++ a :: post))
    (hy : IsPath ((L ++ (g.tgt ++ q)) ++ a :: post) y []) :
    WordIsotopic [] [] (insertAt x (L ++ (g.src ++ q)) a post (⟨L, g, q ++ a :: post⟩ :: y) p)
      (insertAt (x ++ [⟨L, g, q ++ a :: post⟩]) (L ++ (g.tgt ++ q)) a post y p) := by
  have h := (wordIsotopic_comm (w := [⟨L, g, q⟩]) (s := L ++ (g.src ++ q))
    (t := L ++ (g.tgt ++ q)) ⟨rfl, rfl⟩ (isPath_curlWord (Coupon := NoCoupon κ) a p)
    []).window (x := x) (y := y) (l := []) (r := post)
    (by simpa using hx) (by simpa using hy)
  refine WordIsotopic.symm ?_
  simpa [insertAt, Slice.whisker, List.append_assoc] using h

/-- The colour and mark of an end. -/
abbrev markEnd (P : List (TangleEnd κ) → TangleEnd κ → List (TangleEnd κ) → Bool)
    (pre : List (TangleEnd κ)) (a : TangleEnd κ) (post : List (TangleEnd κ)) :
    TangleEnd (κ × Bool) :=
  ((a.1, P pre a post), a.2)

/-- The part `A` of the line `pre ++ A ++ post` with a mark on each end. -/
def markPart (P : List (TangleEnd κ) → TangleEnd κ → List (TangleEnd κ) → Bool) :
    List (TangleEnd κ) → List (TangleEnd κ) → List (TangleEnd κ) → List (TangleEnd (κ × Bool))
  | _, [], _ => []
  | pre, a :: A, post => markEnd P pre a (A ++ post) :: markPart P (pre ++ [a]) A post

theorem markPart_append (P : List (TangleEnd κ) → TangleEnd κ → List (TangleEnd κ) → Bool) :
    ∀ pre A B post, markPart P pre (A ++ B) post =
      markPart P pre A (B ++ post) ++ markPart P (pre ++ A) B post
  | pre, [], B, post => by simp [markPart]
  | pre, a :: A, B, post => by
    simp [markPart, markPart_append P (pre ++ [a]) A B post]

theorem map_markPart (P : List (TangleEnd κ) → TangleEnd κ → List (TangleEnd κ) → Bool) :
    ∀ pre A post, (markPart P pre A post).map (Prod.map Prod.fst _root_.id) = A
  | _, [], _ => rfl
  | pre, a :: A, post => by simp [markPart, map_markPart P (pre ++ [a]) A post]

theorem mem_markPart {P : List (TangleEnd κ) → TangleEnd κ → List (TangleEnd κ) → Bool}
    {pre A post l r : List (TangleEnd κ)} {a : TangleEnd κ} (h : A = l ++ a :: r) :
    markEnd P (pre ++ l) a (r ++ post) ∈ markPart P pre A post := by
  subst h
  simp [markPart_append, markPart]

theorem markPart_congr {P Q : List (TangleEnd κ) → TangleEnd κ → List (TangleEnd κ) → Bool} :
    ∀ {pre pre' A post post' : List (TangleEnd κ)},
      (∀ l a r, A = l ++ a :: r → P (pre ++ l) a (r ++ post) = Q (pre' ++ l) a (r ++ post')) →
        markPart P pre A post = markPart Q pre' A post'
  | _, _, [], _, _, _ => rfl
  | pre, pre', a :: A, post, post', h => by
    have h₀ := h [] a A rfl
    simp only [List.append_nil] at h₀
    simp only [markPart, markEnd, h₀]
    congr 1
    exact markPart_congr fun l b r e => by simpa using h (a :: l) b r (by rw [e]; rfl)

section Marks

variable (M : List (Slice κ (NoCoupon κ)) → List (Slice κ (NoCoupon κ)) → List (TangleEnd κ) →
  TangleEnd κ → List (TangleEnd κ) → Bool)

/-- A slice between `x` and `y` with the marks of its lower line, of its upper one for a
minimum. -/
def markSlice (x : List (Slice κ (NoCoupon κ))) :
    Slice κ (NoCoupon κ) → List (Slice κ (NoCoupon κ)) → Slice (κ × Bool) (NoCoupon (κ × Bool))
  | z, y =>
    let B := M x (z :: y)
    ⟨markPart B [] z.left (z.gen.src ++ z.right),
      match z.gen with
      | .crossing a b o =>
        .crossing (markEnd B z.left a (b :: z.right)) (markEnd B (z.left ++ [a]) b z.right) o
      | .cup a => .cup (markEnd (M (x ++ [z]) y) z.left a (a.flip :: z.right))
      | .cap a => .cap (markEnd B z.left a (a.flip :: z.right))
      | .coupon box => (nomatch box),
      markPart B (z.left ++ z.gen.src) z.right []⟩

/-- The word `y` above `x` with its marks. -/
def markWord : List (Slice κ (NoCoupon κ)) → List (Slice κ (NoCoupon κ)) →
    List (Slice (κ × Bool) (NoCoupon (κ × Bool)))
  | _, [] => []
  | x, z :: y => markSlice M x z y :: markWord (x ++ [z]) y

theorem recolour_markWord : ∀ x y, recolour Prod.fst (markWord M x y) = y
  | _, [] => rfl
  | x, ⟨l, g, r⟩ :: y => by
    have ih := recolour_markWord (x ++ [⟨l, g, r⟩]) y
    simp only [markWord, recolour, List.map_cons] at ih ⊢
    rw [ih]
    cases g with
    | coupon box => exact nomatch box
    | _ => simp [markSlice, Slice.colourStrands, Generator.colourStrands, map_markPart]

theorem markWord_append : ∀ x y y', markWord M x (y ++ y') =
    (markWord (fun x' z => M x' (z ++ y')) x y) ++ markWord M (x ++ y) y'
  | x, [], y' => by simp [markWord]
  | x, ⟨l, g, r⟩ :: y, y' => by
    simp [markWord, markWord_append (x ++ [⟨l, g, r⟩]) y y', markSlice]

/-- The marks agree on the strands that a slice joins. -/
def IsInvariantMarking : Prop :=
  (∀ (x y : List (Slice κ (NoCoupon κ))) (g : Generator κ (NoCoupon κ))
      (pre q R : List (TangleEnd κ)) (a : TangleEnd κ),
    IsPath [] x (pre ++ a :: (q ++ (g.src ++ R))) →
    IsPath (pre ++ a :: (q ++ (g.tgt ++ R))) y [] →
    M x (⟨pre ++ a :: q, g, R⟩ :: y) pre a (q ++ (g.src ++ R)) =
      M (x ++ [⟨pre ++ a :: q, g, R⟩]) y pre a (q ++ (g.tgt ++ R))) ∧
  (∀ (x y : List (Slice κ (NoCoupon κ))) (g : Generator κ (NoCoupon κ))
      (L q post : List (TangleEnd κ)) (a : TangleEnd κ),
    IsPath [] x ((L ++ (g.src ++ q)) ++ a :: post) →
    IsPath ((L ++ (g.tgt ++ q)) ++ a :: post) y [] →
    M x (⟨L, g, q ++ a :: post⟩ :: y) (L ++ (g.src ++ q)) a post =
      M (x ++ [⟨L, g, q ++ a :: post⟩]) y (L ++ (g.tgt ++ q)) a post) ∧
  (∀ (x y : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) (a b : TangleEnd κ)
      (o : Bool),
    IsPath [] x (l ++ a :: b :: r) → IsPath (l ++ b :: a :: r) y [] →
    M x (⟨l, .crossing a b o, r⟩ :: y) l a (b :: r) =
        M (x ++ [⟨l, .crossing a b o, r⟩]) y (l ++ [b]) a r ∧
      M x (⟨l, .crossing a b o, r⟩ :: y) (l ++ [a]) b r =
        M (x ++ [⟨l, .crossing a b o, r⟩]) y l b (a :: r)) ∧
  (∀ (x y : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) (a : TangleEnd κ),
    IsPath [] x (l ++ r) → IsPath (l ++ a :: a.flip :: r) y [] →
    M (x ++ [⟨l, .cup a, r⟩]) y l a (a.flip :: r) =
      M (x ++ [⟨l, .cup a, r⟩]) y (l ++ [a]) a.flip r) ∧
  ∀ (x y : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) (a : TangleEnd κ),
    IsPath [] x (l ++ a :: a.flip :: r) → IsPath (l ++ r) y [] →
    M x (⟨l, .cap a, r⟩ :: y) l a (a.flip :: r) =
      M x (⟨l, .cap a, r⟩ :: y) (l ++ [a]) a.flip r

variable {M}

/-- An invariant marking lifts the word. -/
theorem isPath_markWord (hM : IsInvariantMarking M) :
    ∀ (y x : List (Slice κ (NoCoupon κ))) (L : List (TangleEnd κ)),
      IsPath [] x L → IsPath L y [] → IsPath (markPart (M x y) [] L []) (markWord M x y) []
  | [], x, L, _, hy => by
    obtain rfl : L = [] := hy
    rfl
  | ⟨l, g, r⟩ :: y, x, L, hx, hy => by
    obtain ⟨rfl, hy⟩ := hy
    simp only [Slice.src, Slice.tgt] at hx hy
    obtain ⟨hl, hr, hX, hU, hA⟩ := hM
    set z : Slice κ (NoCoupon κ) := ⟨l, g, r⟩ with hz
    have ih := isPath_markWord ⟨hl, hr, hX, hU, hA⟩ y (x ++ [z]) _
      (hx.append (show IsPath (l ++ (g.src ++ r)) [z] (l ++ (g.tgt ++ r)) from ⟨rfl, rfl⟩)) hy
    have eL : markPart (M x (z :: y)) [] l (g.src ++ r) =
        markPart (M (x ++ [z]) y) [] l (g.tgt ++ r) := markPart_congr fun pre a q e => by
      subst e
      simp only [List.nil_append]
      exact hl x y g pre q r a (by simpa using hx) (by simpa using hy)
    have eR : markPart (M x (z :: y)) (l ++ g.src) r [] =
        markPart (M (x ++ [z]) y) (l ++ g.tgt) r [] := markPart_congr fun q a post e => by
      subst e
      simp only [List.append_nil, List.append_assoc]
      exact hr x y g l q post a (by simpa using hx) (by simpa using hy)
    refine ⟨?_, ?_⟩
    · change (markSlice M x z y).src = markPart (M x (z :: y)) [] (l ++ (g.src ++ r)) []
      rw [markPart_append, markPart_append]
      cases g with
      | coupon box => exact nomatch box
      | crossing a b o =>
        simp [markSlice, hz, Slice.src, Generator.src, markPart]
      | cup a => simp [markSlice, hz, Slice.src, Generator.src, markPart]
      | cap a =>
        have h := hA x y l r a (by simpa [Generator.src] using hx)
          (by simpa [Generator.tgt] using hy)
        simp [markSlice, hz, Slice.src, Generator.src, markPart, markEnd,
          TangleEnd.flip] at h ⊢
        exact h
    · refine (?_ :
        (markSlice M x z y).tgt = markPart (M (x ++ [z]) y) [] (l ++ (g.tgt ++ r)) []) ▸ ih
      rw [markPart_append, markPart_append]
      simp only [List.append_nil, List.nil_append, ← eL, ← eR]
      cases g with
      | coupon box => exact nomatch box
      | crossing a b o =>
        have h := hX x y l r a b o (by simpa [Generator.src] using hx)
          (by simpa [Generator.tgt] using hy)
        simp [markSlice, hz, Slice.tgt, Generator.src, Generator.tgt, markPart, markEnd] at h ⊢
        simp [h.1, h.2]
      | cup a =>
        have h := hU x y l r a (by simpa [Generator.src] using hx)
          (by simpa [Generator.tgt] using hy)
        simp [markSlice, hz, Slice.tgt, Generator.src, Generator.tgt, markPart, markEnd,
          TangleEnd.flip] at h ⊢
        exact h
      | cap a => simp [markSlice, hz, Slice.tgt, Generator.src, Generator.tgt, markPart]

/-- In a colour-connected word an invariant marking marks all ends of one colour alike. -/
theorem ColourConnected.mark_eq {u : List (Slice κ (NoCoupon κ))} (hc : ColourConnected u)
    (hM : IsInvariantMarking M) {x y x' y' : List (Slice κ (NoCoupon κ))}
    {l r l' r' : List (TangleEnd κ)} {a a' : TangleEnd κ} (hu : u = x ++ y) (hu' : u = x' ++ y')
    (hx : IsPath [] x (l ++ a :: r)) (hy : IsPath (l ++ a :: r) y [])
    (hx' : IsPath [] x' (l' ++ a' :: r')) (hy' : IsPath (l' ++ a' :: r') y' [])
    (e : a.1 = a'.1) : M x y l a r = M x' y' l' a' r' := by
  have hp : IsPath [] u [] := hu ▸ hx.append hy
  have hv := isPath_markWord hM u [] [] rfl hp
  have occ : ∀ {x y : List (Slice κ (NoCoupon κ))} {l r : List (TangleEnd κ)} {a : TangleEnd κ},
      u = x ++ y → IsPath [] x (l ++ a :: r) → IsPath (l ++ a :: r) y [] →
      ∃ z ∈ markWord M [] u, ∃ b ∈ z.tgt, b.1 = (a.1, M x y l a r) := by
    intro x y l r a hu hx hy
    have hv' := hv
    rw [hu, markWord_append, List.nil_append] at hv' ⊢
    obtain ⟨L, h₁, h₂⟩ := isPath_append_iff.1 hv'
    have hline : markPart (M x y) [] (l ++ a :: r) [] = L := by
      have h₃ := isPath_markWord hM y x _ hx hy
      cases y with
      | nil => exact absurd (show l ++ a :: r = [] from hy) (by simp)
      | cons z y => exact h₃.1.symm.trans h₂.1
    have hm := mem_markPart (P := M x y) (pre := []) (post := []) (l := l) (a := a) (r := r) rfl
    rw [hline, List.append_nil, List.nil_append] at hm
    rcases IsPath.eq_or_exists_tgt h₁ with e | ⟨z, hz, e⟩
    · exact absurd (e ▸ hm) (by simp [markPart])
    · exact ⟨z, List.mem_append_left _ hz, _, e ▸ hm, rfl⟩
  obtain ⟨z, hz, b, hb, eb⟩ := occ hu hx hy
  obtain ⟨z', hz', b', hb', eb'⟩ := occ hu' hx' hy'
  have h := hc Prod.fst (markWord M [] u) hv (recolour_markWord M [] u) z hz b hb z' hz' b' hb'
    (by rw [eb, eb']; exact e)
  exact congrArg Prod.snd ((eb.symm.trans h).trans eb')

end Marks

open Classical in
/-- In a colour-connected word any two places of one colour give isotopic words when the same
curl is put there. -/
theorem IsInsertion.wordIsotopic {u u₁ u₂ : List (Slice κ (NoCoupon κ))} {k : κ} {p : Bool}
    (hc : ColourConnected u) (h₁ : IsInsertion k p u u₁) (h₂ : IsInsertion k p u u₂) :
    WordIsotopic [] [] u₁ u₂ := by
  obtain ⟨x, y, l, r, a, hu, hx, hy, ha, rfl⟩ := h₁
  obtain ⟨x', y', l', r', a', hu', hx', hy', ha', rfl⟩ := h₂
  let M := fun x₀ y₀ l₀ a₀ r₀ =>
    decide (WordIsotopic [] [] (insertAt x₀ l₀ a₀ r₀ y₀ p) (insertAt x l a r y p))
  have of : ∀ {w w' : List (Slice κ (NoCoupon κ))}, WordIsotopic [] [] w w' →
      decide (WordIsotopic [] [] w (insertAt x l a r y p)) =
        decide (WordIsotopic [] [] w' (insertAt x l a r y p)) := fun e =>
    decide_eq_decide.2 ⟨fun h => e.symm.trans h, fun h => e.trans h⟩
  have hM : IsInvariantMarking M := by
    refine ⟨fun x y g pre q R b hx hy => of (wordIsotopic_insertAt_left b p hx hy),
      fun x y g L q post b hx hy => of (wordIsotopic_insertAt_right b p hx hy),
      fun x y l r c d o hx hy => ⟨of ?_, of ?_⟩, fun x y l r c hx hy => of ?_,
      fun x y l r c hx hy => of ?_⟩
    · have h := (wordIsotopic_curlWord_crossing_left (Coupon := NoCoupon κ) c d o p).window
        (x := x) (y := y) (l := l) (r := r) (by simpa using hx) (by simpa using hy)
      simpa [insertAt, Slice.whisker, List.append_assoc] using h
    · have h := (wordIsotopic_curlWord_crossing_right (Coupon := NoCoupon κ) c d o p).window
        (x := x) (y := y) (l := l) (r := r) (by simpa using hx) (by simpa using hy)
      simpa [insertAt, Slice.whisker, List.append_assoc] using h
    · have h := (wordIsotopic_cup_curlWord (Coupon := NoCoupon κ) c p).window
        (x := x) (y := y) (l := l) (r := r) (by simpa using hx) (by simpa using hy)
      simpa [insertAt, Slice.whisker, List.append_assoc] using h
    · have h := (wordIsotopic_curlWord_cap (Coupon := NoCoupon κ) c p).window
        (x := x) (y := y) (l := l) (r := r) (by simpa using hx) (by simpa using hy)
      simpa [insertAt, Slice.whisker, List.append_assoc] using h
  have e := hc.mark_eq hM hu hu' hx hy hx' hy' (ha.trans ha'.symm)
  have hrefl : M x y l a r = true := decide_eq_true (.refl (hx.append
    ((show IsPath (l ++ a :: r) _ (l ++ a :: r) from
      (isPath_curlWord (Coupon := NoCoupon κ) a p).whisker l r).append hy)))
  rw [e] at hrefl
  exact (of_decide_eq_true hrefl).symm

end SlicedTangle

end Canon
