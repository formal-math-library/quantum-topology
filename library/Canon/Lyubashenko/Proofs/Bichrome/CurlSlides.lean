import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveColours

/-!
# Curls that slide out of a word

A curl put on a strand of a colour slides along the strand. When the colour is on no coupon, a
curl slides to the bottom line of a word without minima, to the top line of one without maxima,
and off any whiskered word.

## Main definitions

* `Lyubashenko.Bichrome.curlAt`: a word with a curl on a strand.
* `Lyubashenko.Bichrome.Avoids`: a colour is on no coupon of a word.
* `Lyubashenko.Bichrome.SlidesOut`: every curl on the colour slides to an end of the word.

## Main results

* `Lyubashenko.Bichrome.exists_slide_down`, `Lyubashenko.Bichrome.exists_slide_up`: one slice.
* `Lyubashenko.Bichrome.slidesOut_of_no_cup`, `Lyubashenko.Bichrome.slidesOut_of_no_cap`.
* `Lyubashenko.Bichrome.SlidesOut.whisker`.
-/

open Canon Canon.SlicedTangle

namespace Lyubashenko.Bichrome

universe v u

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t : List (TangleEnd κ)} {c : κ} {p : Bool}

/-- The word `x ++ y` with a curl on the end `a` of the line `l ++ a :: r` between the parts. -/
abbrev curlAt (x : List (Slice κ Coupon)) (l : List (TangleEnd κ)) (a : TangleEnd κ)
    (r : List (TangleEnd κ)) (y : List (Slice κ Coupon)) (p : Bool) : List (Slice κ Coupon) :=
  x ++ ((curlWord a p).map (Slice.whisker · l r) ++ y)

/-- `u'` is the word `u` with a curl on a strand of colour `c`. -/
def IsCurled (c : κ) (p : Bool) (s t : List (TangleEnd κ)) (u u' : List (Slice κ Coupon)) : Prop :=
  ∃ (x y : List (Slice κ Coupon)) (l r : List (TangleEnd κ)) (a : TangleEnd κ),
    u = x ++ y ∧ IsPath s x (l ++ a :: r) ∧ IsPath (l ++ a :: r) y t ∧ a.1 = c ∧
      u' = curlAt x l a r y p

/-- `u'` is the word `u` with a curl on a strand of colour `c` on one of its ends. -/
def IsCurledAtEnd (c : κ) (p : Bool) (s t : List (TangleEnd κ))
    (u u' : List (Slice κ Coupon)) : Prop :=
  ∃ (l r : List (TangleEnd κ)) (a : TangleEnd κ), a.1 = c ∧
    ((s = l ++ a :: r ∧ u' = curlAt [] l a r u p) ∨ (t = l ++ a :: r ∧ u' = curlAt u l a r [] p))

/-- Every curl on a strand of colour `c` slides to an end of the word. -/
def SlidesOut (c : κ) (p : Bool) (s t : List (TangleEnd κ)) (u : List (Slice κ Coupon)) : Prop :=
  ∀ u', IsCurled c p s t u u' → ∃ u'', IsCurledAtEnd c p s t u u'' ∧ WordIsotopic s t u' u''

/-- An elementary tangle avoids a colour when it is no coupon with an end of that colour. -/
def GenAvoids (c : κ) : Generator κ Coupon → Prop
  | @Generator.coupon _ _ σ τ _ => ∀ a ∈ σ ++ τ, a.1 ≠ c
  | _ => True

/-- No coupon of the word has an end of the colour. -/
def Avoids (c : κ) (u : List (Slice κ Coupon)) : Prop := ∀ z ∈ u, GenAvoids c z.gen

/-- An isotopy of a window keeps the word around it. -/
theorem window {x y w w' : List (Slice κ Coupon)} {l r σ τ : List (TangleEnd κ)}
    (e : WordIsotopic σ τ w w') (hx : IsPath s x (l ++ (σ ++ r)))
    (hy : IsPath (l ++ (τ ++ r)) y t) :
    WordIsotopic s t (x ++ (w.map (Slice.whisker · l r) ++ y))
      (x ++ (w'.map (Slice.whisker · l r) ++ y)) :=
  ((e.whisker l r).appendRight hy).appendLeft hx

section Slice

variable {x y : List (Slice κ Coupon)}

/-- A curl on a strand left of a slice slides past it. -/
theorem slide_left {g : Generator κ Coupon} {pre q R : List (TangleEnd κ)} (a : TangleEnd κ)
    (hx : IsPath s x (pre ++ a :: (q ++ (g.src ++ R))))
    (hy : IsPath (pre ++ a :: (q ++ (g.tgt ++ R))) y t) :
    WordIsotopic s t (curlAt x pre a (q ++ (g.src ++ R)) (⟨pre ++ a :: q, g, R⟩ :: y) p)
      (curlAt (x ++ [⟨pre ++ a :: q, g, R⟩]) pre a (q ++ (g.tgt ++ R)) y p) := by
  have h := window (x := x) (y := y) (l := pre) (r := [])
    (wordIsotopic_comm (isPath_curlWord (Coupon := Coupon) a p) (v := [⟨q, g, R⟩])
      (s' := q ++ (g.src ++ R)) (t' := q ++ (g.tgt ++ R)) ⟨rfl, rfl⟩ [])
    (s := s) (t := t) (by simpa using hx) (by simpa using hy)
  simpa [curlAt, Slice.whisker, List.append_assoc] using h

/-- A curl on a strand right of a slice slides past it. -/
theorem slide_right {g : Generator κ Coupon} {L q post : List (TangleEnd κ)} (a : TangleEnd κ)
    (hx : IsPath s x ((L ++ (g.src ++ q)) ++ a :: post))
    (hy : IsPath ((L ++ (g.tgt ++ q)) ++ a :: post) y t) :
    WordIsotopic s t (curlAt x (L ++ (g.src ++ q)) a post (⟨L, g, q ++ a :: post⟩ :: y) p)
      (curlAt (x ++ [⟨L, g, q ++ a :: post⟩]) (L ++ (g.tgt ++ q)) a post y p) := by
  have h := window (x := x) (y := y) (l := []) (r := post)
    (wordIsotopic_comm (w := [⟨L, g, q⟩]) (s := L ++ (g.src ++ q)) (t := L ++ (g.tgt ++ q))
      ⟨rfl, rfl⟩ (isPath_curlWord (Coupon := Coupon) a p) [])
    (s := s) (t := t) (by simpa using hx) (by simpa using hy)
  refine WordIsotopic.symm ?_
  simpa [curlAt, Slice.whisker, List.append_assoc] using h

variable {l r : List (TangleEnd κ)} (a b : TangleEnd κ) (o : Bool)

/-- A curl slides through a crossing from the lower left. -/
theorem slide_crossing_left (hx : IsPath s x (l ++ a :: b :: r))
    (hy : IsPath (l ++ b :: a :: r) y t) :
    WordIsotopic s t (curlAt x l a (b :: r) (⟨l, .crossing a b o, r⟩ :: y) p)
      (curlAt (x ++ [⟨l, .crossing a b o, r⟩]) (l ++ [b]) a r y p) := by
  have h := window (x := x) (y := y) (l := l) (r := r)
    (wordIsotopic_curlWord_crossing_left (Coupon := Coupon) a b o p) (s := s) (t := t)
    (by simpa using hx) (by simpa using hy)
  simpa [curlAt, Slice.whisker, List.append_assoc] using h

/-- A curl slides through a crossing from the lower right. -/
theorem slide_crossing_right (hx : IsPath s x (l ++ a :: b :: r))
    (hy : IsPath (l ++ b :: a :: r) y t) :
    WordIsotopic s t (curlAt x (l ++ [a]) b r (⟨l, .crossing a b o, r⟩ :: y) p)
      (curlAt (x ++ [⟨l, .crossing a b o, r⟩]) l b (a :: r) y p) := by
  have h := window (x := x) (y := y) (l := l) (r := r)
    (wordIsotopic_curlWord_crossing_right (Coupon := Coupon) a b o p) (s := s) (t := t)
    (by simpa using hx) (by simpa using hy)
  simpa [curlAt, Slice.whisker, List.append_assoc] using h

/-- A curl slides round a minimum. -/
theorem slide_cup (hx : IsPath s x (l ++ r)) (hy : IsPath (l ++ a :: a.flip :: r) y t) :
    WordIsotopic s t (curlAt (x ++ [⟨l, .cup a, r⟩]) l a (a.flip :: r) y p)
      (curlAt (x ++ [⟨l, .cup a, r⟩]) (l ++ [a]) a.flip r y p) := by
  have h := window (x := x) (y := y) (l := l) (r := r)
    (wordIsotopic_cup_curlWord (Coupon := Coupon) a p) (s := s) (t := t)
    (by simpa using hx) (by simpa using hy)
  simpa [curlAt, Slice.whisker, List.append_assoc] using h

/-- A curl slides round a maximum. -/
theorem slide_cap (hx : IsPath s x (l ++ a :: a.flip :: r)) (hy : IsPath (l ++ r) y t) :
    WordIsotopic s t (curlAt x l a (a.flip :: r) (⟨l, .cap a, r⟩ :: y) p)
      (curlAt x (l ++ [a]) a.flip r (⟨l, .cap a, r⟩ :: y) p) := by
  have h := window (x := x) (y := y) (l := l) (r := r)
    (wordIsotopic_curlWord_cap (Coupon := Coupon) a p) (s := s) (t := t)
    (by simpa using hx) (by simpa using hy)
  simpa [curlAt, Slice.whisker, List.append_assoc] using h

end Slice

/-- A place in a part of a line is in the first piece or in the second. -/
theorem eq_append_cons_cases {A B l r : List (TangleEnd κ)} {a : TangleEnd κ}
    (h : A ++ B = l ++ a :: r) :
    (∃ q, A = l ++ a :: q ∧ r = q ++ B) ∨ ∃ q, l = A ++ q ∧ B = q ++ a :: r := by
  rcases List.append_eq_append_iff.1 h with ⟨q, rfl, e⟩ | ⟨q, rfl, e⟩
  · exact .inr ⟨q, rfl, e⟩
  · rcases q with _ | ⟨b, q⟩
    · exact .inr ⟨[], by simp, by simpa using e.symm⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact .inl ⟨q, rfl, rfl⟩

/-- A curl on the top line of a slice that is no minimum slides to its bottom line. -/
theorem exists_slide_down {x y : List (Slice κ Coupon)} {z : Slice κ Coupon}
    (hz : GenAvoids c z.gen) (hcup : ∀ a, z.gen ≠ .cup a) {l r : List (TangleEnd κ)}
    {a : TangleEnd κ} (hla : z.tgt = l ++ a :: r) (hac : a.1 = c) (hx : IsPath s x z.src)
    (hy : IsPath z.tgt y t) :
    ∃ (l' r' : List (TangleEnd κ)) (a' : TangleEnd κ), z.src = l' ++ a' :: r' ∧ a'.1 = c ∧
      WordIsotopic s t (curlAt (x ++ [z]) l a r y p) (curlAt x l' a' r' (z :: y) p) := by
  obtain ⟨L, g, R⟩ := z
  rcases eq_append_cons_cases hla with ⟨q, rfl, rfl⟩ | ⟨q, rfl, e⟩
  · refine ⟨l, q ++ (g.src ++ R), a, by simp [Slice.src], hac, (slide_left a ?_ ?_).symm⟩
    · simpa [Slice.src] using hx
    · simpa [Slice.tgt] using hy
  rcases eq_append_cons_cases e with ⟨w, hw, rfl⟩ | ⟨w, rfl, rfl⟩
  swap
  · refine ⟨L ++ (g.src ++ w), r, a, by simp [Slice.src], hac, (slide_right a ?_ ?_).symm⟩
    · simpa [Slice.src] using hx
    · simpa [Slice.tgt] using hy
  match g, hz, hcup, hw with
  | .cup b, _, hcup, _ => exact absurd rfl (hcup b)
  | .cap b, _, _, hw => simp [Generator.tgt] at hw
  | @Generator.coupon _ _ σ τ box, hz, _, hw =>
    simp only [Generator.tgt] at hw
    exact absurd hac (hz a (by simp [hw]))
  | .crossing b₁ b₂ o, _, _, hw =>
    simp only [Generator.tgt] at hw
    have hx' : IsPath s x (L ++ b₁ :: b₂ :: R) := by simpa [Slice.src, Generator.src] using hx
    have hy' : IsPath (L ++ b₂ :: b₁ :: R) y t := by simpa [Slice.tgt, Generator.tgt] using hy
    rcases q with _ | ⟨b, q⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      exact ⟨L ++ [b₁], R, b₂, by simp [Slice.src, Generator.src], hac,
        by simpa using (slide_crossing_right b₁ b₂ o hx' hy').symm⟩
    · obtain ⟨rfl, hw⟩ := List.cons.inj hw
      rcases q with _ | ⟨b, q⟩
      · obtain ⟨rfl, rfl⟩ : a = b₁ ∧ w = [] := by simpa [eq_comm] using hw
        exact ⟨L, b₂ :: R, a, by simp [Slice.src, Generator.src], hac,
          by simpa using (slide_crossing_left a b₂ o hx' hy').symm⟩
      · simp at hw

/-- A curl on the bottom line of a slice that is no maximum slides to its top line. -/
theorem exists_slide_up {x y : List (Slice κ Coupon)} {z : Slice κ Coupon}
    (hz : GenAvoids c z.gen) (hcap : ∀ a, z.gen ≠ .cap a) {l r : List (TangleEnd κ)}
    {a : TangleEnd κ} (hla : z.src = l ++ a :: r) (hac : a.1 = c) (hx : IsPath s x z.src)
    (hy : IsPath z.tgt y t) :
    ∃ (l' r' : List (TangleEnd κ)) (a' : TangleEnd κ), z.tgt = l' ++ a' :: r' ∧ a'.1 = c ∧
      WordIsotopic s t (curlAt x l a r (z :: y) p) (curlAt (x ++ [z]) l' a' r' y p) := by
  obtain ⟨L, g, R⟩ := z
  rcases eq_append_cons_cases hla with ⟨q, rfl, rfl⟩ | ⟨q, rfl, e⟩
  · refine ⟨l, q ++ (g.tgt ++ R), a, by simp [Slice.tgt], hac, slide_left a ?_ ?_⟩
    · simpa [Slice.src] using hx
    · simpa [Slice.tgt] using hy
  rcases eq_append_cons_cases e with ⟨w, hw, rfl⟩ | ⟨w, rfl, rfl⟩
  swap
  · refine ⟨L ++ (g.tgt ++ w), r, a, by simp [Slice.tgt], hac, slide_right a ?_ ?_⟩
    · simpa [Slice.src] using hx
    · simpa [Slice.tgt] using hy
  match g, hz, hcap, hw with
  | .cap b, _, hcap, _ => exact absurd rfl (hcap b)
  | .cup b, _, _, hw => simp [Generator.src] at hw
  | @Generator.coupon _ _ σ τ box, hz, _, hw =>
    simp only [Generator.src] at hw
    exact absurd hac (hz a (by simp [hw]))
  | .crossing b₁ b₂ o, _, _, hw =>
    simp only [Generator.src] at hw
    have hx' : IsPath s x (L ++ b₁ :: b₂ :: R) := by simpa [Slice.src, Generator.src] using hx
    have hy' : IsPath (L ++ b₂ :: b₁ :: R) y t := by simpa [Slice.tgt, Generator.tgt] using hy
    rcases q with _ | ⟨b, q⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      exact ⟨L ++ [b₂], R, b₁, by simp [Slice.tgt, Generator.tgt], hac,
        by simpa using slide_crossing_left b₁ b₂ o hx' hy'⟩
    · obtain ⟨rfl, hw⟩ := List.cons.inj hw
      rcases q with _ | ⟨b, q⟩
      · obtain ⟨rfl, rfl⟩ : a = b₂ ∧ w = [] := by simpa [eq_comm] using hw
        exact ⟨L, b₁ :: R, a, by simp [Slice.tgt, Generator.tgt], hac,
          by simpa using slide_crossing_right b₁ a o hx' hy'⟩
      · simp at hw

/-- In a part without minima a curl slides to the bottom line. -/
theorem exists_slide_to_bottom : ∀ (x : List (Slice κ Coupon)),
    (∀ z ∈ x, GenAvoids c z.gen) → (∀ z ∈ x, ∀ a, z.gen ≠ .cup a) →
    ∀ {y : List (Slice κ Coupon)} {l r : List (TangleEnd κ)} {a : TangleEnd κ},
      a.1 = c → IsPath s x (l ++ a :: r) → IsPath (l ++ a :: r) y t →
      ∃ (l' r' : List (TangleEnd κ)) (a' : TangleEnd κ), a'.1 = c ∧ s = l' ++ a' :: r' ∧
        WordIsotopic s t (curlAt x l a r y p) (curlAt [] l' a' r' (x ++ y) p) := by
  intro x
  induction x using List.reverseRecOn with
  | nil =>
    intro _ _ y l r a hac hx hy
    obtain rfl : s = l ++ a :: r := hx
    exact ⟨l, r, a, hac, rfl, .refl (((isPath_curlWord a p).whisker l r).append hy)⟩
  | append_singleton x z ih =>
    intro hav hcup y l r a hac hx hy
    obtain ⟨S, hx', hz⟩ := isPath_append_iff.1 hx
    obtain ⟨rfl, htgt⟩ := hz
    obtain htgt : z.tgt = l ++ a :: r := htgt
    obtain ⟨l₁, r₁, a₁, hsrc, hc₁, e₁⟩ := exists_slide_down (hav z (by simp))
      (hcup z (by simp)) htgt hac hx' (htgt ▸ hy) (p := p) (y := y)
    obtain ⟨l₂, r₂, a₂, hc₂, hs, e₂⟩ := ih (fun w hw => hav w (by simp [hw]))
      (fun w hw => hcup w (by simp [hw])) hc₁ (y := z :: y) (hsrc ▸ hx')
      ⟨hsrc, htgt ▸ hy⟩
    exact ⟨l₂, r₂, a₂, hc₂, hs, by simpa using e₁.trans e₂⟩

/-- In a part without maxima a curl slides to the top line. -/
theorem exists_slide_to_top : ∀ (y : List (Slice κ Coupon)),
    (∀ z ∈ y, GenAvoids c z.gen) → (∀ z ∈ y, ∀ a, z.gen ≠ .cap a) →
    ∀ {x : List (Slice κ Coupon)} {l r : List (TangleEnd κ)} {a : TangleEnd κ},
      a.1 = c → IsPath s x (l ++ a :: r) → IsPath (l ++ a :: r) y t →
      ∃ (l' r' : List (TangleEnd κ)) (a' : TangleEnd κ), a'.1 = c ∧ t = l' ++ a' :: r' ∧
        WordIsotopic s t (curlAt x l a r y p) (curlAt (x ++ y) l' a' r' [] p) := by
  intro y
  induction y with
  | nil =>
    intro _ _ x l r a hac hx hy
    obtain rfl : l ++ a :: r = t := hy
    refine ⟨l, r, a, hac, rfl, ?_⟩
    rw [List.append_nil]
    exact .refl (hx.append (((isPath_curlWord a p).whisker l r).append rfl))
  | cons z y ih =>
    intro hav hcap x l r a hac hx hy
    obtain ⟨hsrc, hy'⟩ := hy
    obtain ⟨l₁, r₁, a₁, htgt, hc₁, e₁⟩ := exists_slide_up (hav z (by simp))
      (hcap z (by simp)) hsrc hac (hsrc ▸ hx) hy' (p := p)
    obtain ⟨l₂, r₂, a₂, hc₂, ht, e₂⟩ := ih (fun w hw => hav w (by simp [hw]))
      (fun w hw => hcap w (by simp [hw])) hc₁ (x := x ++ [z])
      ((hsrc ▸ hx).append ⟨rfl, htgt⟩) (htgt ▸ hy')
    exact ⟨l₂, r₂, a₂, hc₂, ht, by simpa using e₁.trans e₂⟩

/-- Every curl slides to an end of a word without minima. -/
theorem slidesOut_of_no_cup {u : List (Slice κ Coupon)} (hav : Avoids c u)
    (hcup : ∀ z ∈ u, ∀ a, z.gen ≠ .cup a) : SlidesOut c p s t u := by
  rintro _ ⟨x, y, l, r, a, rfl, hx, hy, hac, rfl⟩
  obtain ⟨l', r', a', hc', hs, e⟩ := exists_slide_to_bottom x (fun z hz => hav z (by simp [hz]))
    (fun z hz => hcup z (by simp [hz])) hac hx hy
  exact ⟨_, ⟨l', r', a', hc', .inl ⟨hs, rfl⟩⟩, e⟩

/-- Every curl slides to an end of a word without maxima. -/
theorem slidesOut_of_no_cap {u : List (Slice κ Coupon)} (hav : Avoids c u)
    (hcap : ∀ z ∈ u, ∀ a, z.gen ≠ .cap a) : SlidesOut c p s t u := by
  rintro _ ⟨x, y, l, r, a, rfl, hx, hy, hac, rfl⟩
  obtain ⟨l', r', a', hc', ht, e⟩ := exists_slide_to_top y (fun z hz => hav z (by simp [hz]))
    (fun z hz => hcap z (by simp [hz])) hac hx hy
  exact ⟨_, ⟨l', r', a', hc', .inr ⟨ht, rfl⟩⟩, e⟩

/-- Outer strands carry their curls past a word. -/
theorem SlidesOut.whisker {u : List (Slice κ Coupon)} (hu : SlidesOut c p s t u)
    (hp : IsPath s u t) (L R : List (TangleEnd κ)) :
    SlidesOut c p (L ++ (s ++ R)) (L ++ (t ++ R)) (u.map (Slice.whisker · L R)) := by
  rintro _ ⟨_, _, l, r, a, e, hx, hy, hac, rfl⟩
  obtain ⟨x, y, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
  obtain ⟨m, hpx, hpy⟩ := isPath_append_iff.1 hp
  have hline : l ++ a :: r = L ++ (m ++ R) := hx.tgt_unique (hpx.whisker L R)
  rcases eq_append_cons_cases hline.symm with ⟨q, rfl, rfl⟩ | ⟨q, rfl, e'⟩
  · -- the strand is left of the word
    refine ⟨_, ⟨l, q ++ (s ++ R), a, hac, .inl ⟨by simp, rfl⟩⟩, ?_⟩
    have h := window (w := (curlWord a p).map (Slice.whisker · [] (q ++ (s ++ R))) ++
        x.map (Slice.whisker · (a :: q) R)) (l := l) (r := []) (x := ([] : List (Slice κ Coupon)))
      (σ := a :: (q ++ (s ++ R))) (τ := a :: (q ++ (m ++ R)))
      (w' := x.map (Slice.whisker · (a :: q) R) ++
        (curlWord a p).map (Slice.whisker · [] (q ++ (m ++ R))))
      (by simpa [Function.comp_def, Slice.whisker_whisker] using
        (wordIsotopic_comm (isPath_curlWord (Coupon := Coupon) a p) (hpx.whisker q R) []))
      (s := l ++ a :: (q ++ (s ++ R))) (t := l ++ a :: (q ++ (t ++ R)))
      (y := y.map (Slice.whisker · (l ++ a :: q) R)) (by simp [IsPath])
      (by simpa using hpy.whisker (l ++ a :: q) R)
    simpa [curlAt, List.append_assoc, Function.comp_def, Slice.whisker_whisker] using h.symm
  rcases eq_append_cons_cases e' with ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
  · -- the strand is in the word
    obtain ⟨u'', ⟨l', r', a', hc', hu''⟩, he⟩ :=
      hu _ ⟨x, y, q, w, a, rfl, hpx, hpy, hac, rfl⟩
    refine ⟨u''.map (Slice.whisker · L R), ⟨L ++ l', r' ++ R, a', hc', ?_⟩, ?_⟩
    · rcases hu'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨by simp, by simp [curlAt, Slice.whisker_whisker]⟩
      · exact .inr ⟨by simp, by simp [curlAt, Slice.whisker_whisker]⟩
    · simpa [curlAt, Function.comp_def, Slice.whisker_whisker] using he.whisker L R
  · -- the strand is right of the word
    refine ⟨_, ⟨L ++ (s ++ w), r, a, hac, .inl ⟨by simp, rfl⟩⟩, ?_⟩
    have h := window (w := x.map (Slice.whisker · L (w ++ [a])) ++
        (curlWord a p).map (Slice.whisker · (L ++ (m ++ w)) [])) (l := []) (r := r)
      (x := ([] : List (Slice κ Coupon)))
      (by simpa [Function.comp_def, Slice.whisker_whisker] using
        (wordIsotopic_comm (hpx.whisker L w) (isPath_curlWord (Coupon := Coupon) a p) []))
      (s := L ++ (s ++ (w ++ a :: r))) (t := L ++ (t ++ (w ++ a :: r)))
      (y := y.map (Slice.whisker · L (w ++ a :: r))) (by simp [IsPath])
      (by simpa using hpy.whisker L (w ++ a :: r))
    simpa [curlAt, List.append_assoc, Function.comp_def, Slice.whisker_whisker] using h

end Lyubashenko.Bichrome
