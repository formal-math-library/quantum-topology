import Canon.Lyubashenko.Proofs.Bichrome.CurlTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# A curl on a circle round a bundle

A circle round a bundle has one arc.  So every curl on it is, up to isotopy, the curl on its
upward arm under its maximum, also in a diagram without other strands of its colour.

## Main definitions

* `Lyubashenko.Bichrome.circleWord`: the circle, as a strand beside the bundle that is closed up.
* `Lyubashenko.Bichrome.kinkedCircleWord`: that circle with a curl.

## Main results

* `Lyubashenko.Bichrome.wordIsotopic_kinkedCircleWord`: every curl on the circle gives this word.
* `Lyubashenko.Bichrome.exists_kinked_of_equivalent`: a curl carried to a circle round a bundle.
-/

open Canon Canon.SlicedTangle

namespace Lyubashenko.Bichrome

universe v u

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t : List (TangleEnd κ)} {c : κ} {p : Bool}

/-- The two passages of the closed strand round the bundle. -/
abbrev circlePassages (o : Bool) (s : List (TangleEnd κ)) (c : κ) : List (Slice κ Coupon) :=
  (braidWord o s [(c, true)]).map (Slice.whisker · [] [(c, false)]) ++
    (braidWord o [(c, true)] s).map (Slice.whisker · [] [(c, false)])

/-- A circle of colour `c` round the bundle `s`, closed up on the right. -/
def circleWord (o : Bool) (s : List (TangleEnd κ)) (c : κ) : List (Slice κ Coupon) :=
  ⟨s, .cup (c, true), []⟩ :: (circlePassages o s c ++ [⟨s, .cap (c, true), []⟩])

/-- The circle with a curl on its upward arm. -/
def kinkedCircleWord (o : Bool) (s : List (TangleEnd κ)) (c : κ) (p : Bool) :
    List (Slice κ Coupon) :=
  curlAt (⟨s, .cup (c, true), []⟩ :: circlePassages o s c) s (c, true) [(c, false)]
    [⟨s, .cap (c, true), []⟩] p

theorem isPath_circlePassages (o : Bool) (s : List (TangleEnd κ)) (c : κ) :
    IsPath (Coupon := Coupon) (s ++ [(c, true), (c, false)]) (circlePassages o s c)
      (s ++ [(c, true), (c, false)]) := by
  refine IsPath.append (t := (c, true) :: (s ++ [(c, false)])) ?_ ?_
  · simpa using (isPath_braidWord (Coupon := Coupon) o s [(c, true)]).whisker [] [(c, false)]
  · simpa using (isPath_braidWord (Coupon := Coupon) o [(c, true)] s).whisker [] [(c, false)]

theorem isPath_circleWord (o : Bool) (s : List (TangleEnd κ)) (c : κ) :
    IsPath (Coupon := Coupon) s (circleWord o s c) s := by
  refine ⟨by simp [Slice.src, Generator.src], IsPath.append (t := s ++ [(c, true), (c, false)])
    ?_ ?_⟩
  · simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using isPath_circlePassages o s c
  · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

/-- The passages are crossings. -/
theorem exists_crossing_circlePassages (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    {z : Slice κ Coupon} (hz : z ∈ circlePassages o s c) : ∃ a b q, z.gen = .crossing a b q := by
  have h : ∀ (o : Bool) (s t : List (TangleEnd κ)) (z : Slice κ Coupon), z ∈ braidWord o s t →
      ∃ a b, z.gen = .crossing a b o := by
    intro o s
    induction s with
    | nil => simp [braidWord]
    | cons a s ih =>
      intro t z hz
      simp only [braidWord, List.mem_append, List.mem_map] at hz
      rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ih t y hy
      · exact exists_crossing_passRight a o t y hy
  simp only [List.mem_append, List.mem_map] at hz
  rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
  · obtain ⟨a, b, e⟩ := h _ _ _ y hy
    exact ⟨a, b, o, e⟩

/-- The circle is isotopic to the circle drawn by its two arms. -/
theorem wordIsotopic_circleWord (o : Bool) (s : List (TangleEnd κ)) (c : κ) :
    WordIsotopic (Coupon := Coupon) s s (encirclingWord o s c) (circleWord o s c) := by
  simpa [circleWord, circlePassages] using wordIsotopic_encirclingWord (Coupon := Coupon) o s c

/-- Every curl on the circle is isotopic to the curl on its upward arm. -/
theorem wordIsotopic_kinkedCircleWord {o : Bool} {u : List (Slice κ Coupon)}
    (hs : ∀ a ∈ s, a.1 ≠ c) (hu : IsCurled c p s s (circleWord o s c) u) :
    WordIsotopic s s u (kinkedCircleWord o s c p) := by
  obtain ⟨x, y, l, r, a, e, hx, hy, hac, rfl⟩ := hu
  rcases x with _ | ⟨z, x⟩
  · exact absurd hac (hs a (by rw [show s = l ++ a :: r from hx]; simp))
  obtain ⟨rfl, e₁⟩ := List.cons.inj (e : (⟨s, .cup (c, true), []⟩ :: (circlePassages o s c ++
    [(⟨s, .cap (c, true), []⟩ : Slice κ Coupon)]) : List (Slice κ Coupon)) = z :: (x ++ y))
  rcases List.append_eq_append_iff.1 e₁ with ⟨q, rfl, e'⟩ | ⟨q, e', rfl⟩
  · rcases q with _ | ⟨z, q⟩
    · obtain rfl : y = [⟨s, .cap (c, true), []⟩] := by simpa using e'.symm
      simp only [List.append_nil] at hx hy ⊢
      -- under the maximum
      have hl : s ++ [(c, true), (c, false)] = l ++ a :: r := by
        simpa [Slice.src, Generator.src, TangleEnd.flip] using hy.1
      rcases eq_append_cons_cases hl with ⟨q, rfl, rfl⟩ | ⟨q, rfl, eq⟩
      · exact absurd hac (hs a (by simp))
      rcases q with _ | ⟨b, _ | ⟨b', q⟩⟩
      · obtain ⟨rfl, rfl⟩ : a = (c, true) ∧ r = [(c, false)] := by simpa [eq_comm] using eq
        simp only [List.append_nil] at hx hy ⊢
        exact .refl ((hx.append (((isPath_curlWord (c, true) p).whisker s [(c, false)]).append
          hy)))
      · obtain ⟨rfl, rfl, rfl⟩ : b = (c, true) ∧ a = (c, false) ∧ r = [] := by
          simpa [eq_comm] using eq
        have h := slide_cap (Coupon := Coupon) (l := s) (r := []) (c, true) (p := p)
          (x := ⟨s, .cup (c, true), []⟩ :: circlePassages o s c) (y := []) (s := s) (t := s)
          (by simpa [TangleEnd.flip] using hx) (by simp [IsPath])
        exact (by simpa [kinkedCircleWord, TangleEnd.flip] using h.symm)
      · simp at eq
    · obtain ⟨rfl, e'⟩ := List.cons.inj e'
      obtain ⟨rfl, rfl⟩ : q = [] ∧ y = [] := by simpa using e'.symm
      obtain rfl : l ++ a :: r = s := hy
      exact absurd hac (hs a (by simp))
  · -- among the passages
    obtain ⟨S, hq, hcap⟩ := isPath_append_iff.1 hy
    have hS : S = s ++ [(c, true), (c, false)] := by
      simpa [Slice.src, Generator.src, TangleEnd.flip] using hcap.1.symm
    subst hS
    have hP : ∀ z ∈ q, ∃ a b o', z.gen = .crossing a b o' := fun z hz =>
      exists_crossing_circlePassages o s c (e' ▸ List.mem_append_right _ hz)
    obtain ⟨l', r', a', hc', ht, h⟩ := exists_slide_to_top (c := c) (p := p) q
      (fun z hz => by obtain ⟨_, _, _, e⟩ := hP z hz; simp [GenAvoids, e])
      (fun z hz b => by obtain ⟨_, _, _, e⟩ := hP z hz; simp [e]) hac hx hq
    have h₁ := h.appendRight hcap
    have hxq : IsPath s (⟨s, .cup (c, true), []⟩ :: (x ++ q)) (s ++ [(c, true), (c, false)]) :=
      hx.append hq
    rcases eq_append_cons_cases ht with ⟨w, rfl, -⟩ | ⟨w, rfl, ew⟩
    · exact absurd hc' (hs a' (by simp))
    rcases w with _ | ⟨b, _ | ⟨b', w⟩⟩
    · obtain ⟨rfl, rfl⟩ : a' = (c, true) ∧ r' = [(c, false)] := by simpa [eq_comm] using ew
      simpa [kinkedCircleWord, curlAt, e', List.append_assoc] using h₁
    · obtain ⟨rfl, rfl, rfl⟩ : b = (c, true) ∧ a' = (c, false) ∧ r' = [] := by
        simpa [eq_comm] using ew
      have h₂ := slide_cap (Coupon := Coupon) (l := s) (r := []) (c, true) (p := p)
        (x := ⟨s, .cup (c, true), []⟩ :: (x ++ q)) (y := []) (s := s) (t := s)
        (by simpa [TangleEnd.flip] using hxq) (by simp [IsPath])
      refine WordIsotopic.trans (w' := curlAt (⟨s, .cup (c, true), []⟩ :: (x ++ q)) (s ++ [(c, true)])
        (c, false) [] [⟨s, .cap (c, true), []⟩] p) ?_ ?_
      · simpa [curlAt, List.append_assoc] using h₁
      · simpa [kinkedCircleWord, e', TangleEnd.flip] using h₂.symm
    · simp at ew

/-- A curl on a colour of the circle alone slides, in any surroundings, to the upward arm of the
circle. -/
theorem wordIsotopic_kinkedCircleWord_in {o : Bool} {u : List (Slice κ Coupon)}
    {L R σ : List (TangleEnd κ)} {b f : List (Slice κ Coupon)}
    (hb : IsPath s b (L ++ (σ ++ R))) (hf : IsPath (L ++ (σ ++ R)) f t)
    (hσ : ∀ a ∈ L ++ (σ ++ R), a.1 ≠ c) (hbf : ∀ z ∈ b ++ f, ∀ a ∈ z.src ++ z.tgt, a.1 ≠ c)
    (hu : IsCurled c p s t (b ++ ((circleWord o σ c).map (Slice.whisker · L R) ++ f)) u) :
    WordIsotopic s t u (b ++ ((kinkedCircleWord o σ c p).map (Slice.whisker · L R) ++ f)) := by
  obtain ⟨x, y, l, r, a, e, hx, hy, hac, rfl⟩ := hu
  have ha : ∀ {S : List (TangleEnd κ)}, (∀ a ∈ S, a.1 ≠ c) → l ++ a :: r = S → False :=
    fun hS eS => hS a (by simp [← eS]) hac
  rcases List.append_eq_append_iff.1 e with ⟨q, rfl, e'⟩ | ⟨q, rfl, rfl⟩
  rotate_left
  · -- below the circle
    exfalso
    obtain ⟨M, hxM, hq⟩ := isPath_append_iff.1 hb
    obtain rfl := hxM.tgt_unique hx
    rcases q with _ | ⟨z, q⟩
    · exact ha hσ hq
    · exact ha (S := z.src) (fun a h => hbf z (by simp) a (List.mem_append_left _ h)) hq.1.symm
  obtain ⟨M, hbM, hq⟩ := isPath_append_iff.1 hx
  obtain rfl := hbM.tgt_unique hb
  rcases List.append_eq_append_iff.1 e' with ⟨q', rfl, rfl⟩ | ⟨q', he₂, rfl⟩
  · -- above the circle
    exfalso
    obtain ⟨M, hwM, hq'⟩ := isPath_append_iff.1 hq
    obtain rfl := hwM.tgt_unique ((isPath_circleWord o σ c).whisker L R)
    rcases IsPath.eq_or_exists_tgt hq' with h | ⟨z, hz, h⟩
    · exact ha hσ h
    · exact ha (fun a h' => hbf z (by simp [hz]) a (List.mem_append_right _ h')) h.symm
  · -- on the circle
    obtain ⟨x', y', ew, rfl, rfl⟩ := List.map_eq_append_iff.1 he₂
    obtain ⟨m, hpx, hpy⟩ := isPath_append_iff.1 (ew ▸ isPath_circleWord o σ c)
    have hline : l ++ a :: r = L ++ (m ++ R) := hq.tgt_unique (hpx.whisker L R)
    rcases eq_append_cons_cases hline.symm with ⟨w, rfl, -⟩ | ⟨w, rfl, ew'⟩
    · exact absurd hac (hσ a (by simp))
    rcases eq_append_cons_cases ew' with ⟨w', rfl, rfl⟩ | ⟨w', rfl, rfl⟩
    swap
    · exact absurd hac (hσ a (by simp))
    have h := (wordIsotopic_kinkedCircleWord (fun a ha => hσ a (by simp [ha]))
      (⟨x', y', w, w', a, ew, hpx, hpy, hac, rfl⟩ : IsCurled c p σ σ _ _)).whisker L R
    simpa [curlAt, Function.comp_def, Slice.whisker_whisker, List.append_assoc] using
      (h.appendRight hf).appendLeft hb

/-- **A curl carried to a circle round a bundle.** If a closed diagram is isotopic to one that
shows a circle round a bundle, of a colour that occurs nowhere else, then the diagram with a curl
on that colour is isotopic to the one with the kinked circle. -/
theorem exists_kinked_of_equivalent {d d' : SlicedTangle κ Coupon [] []}
    (h : Equivalent d d') (hav : Avoids c d.slices) {o : Bool}
    {L R σ : List (TangleEnd κ)} {b f : List (Slice κ Coupon)}
    (hd' : d'.slices = b ++ ((encirclingWord o σ c).map (Slice.whisker · L R) ++ f))
    (hb : IsPath [] b (L ++ (σ ++ R))) (hf : IsPath (L ++ (σ ++ R)) f [])
    (hσ : ∀ a ∈ L ++ (σ ++ R), a.1 ≠ c) (hbf : ∀ z ∈ b ++ f, ∀ a ∈ z.src ++ z.tgt, a.1 ≠ c)
    {u : List (Slice κ Coupon)} (hu : IsCurled c p [] [] d.slices u) :
    WordIsotopic [] [] u (b ++ ((kinkedCircleWord o σ c p).map (Slice.whisker · L R) ++ f)) := by
  have e := ((wordIsotopic_circleWord (Coupon := Coupon) o σ c).whisker L R |>.appendRight hf
    |>.appendLeft hb)
  rw [← hd'] at e
  obtain ⟨p', q', e'⟩ := e
  obtain ⟨u', hu', h'⟩ := exists_isCurled_of_equivalent
    (d' := ⟨_, q'⟩) (Relation.EqvGen.trans _ _ _ h e') hav hu
  exact h'.trans (wordIsotopic_kinkedCircleWord_in hb hf hσ hbf hu')

end Lyubashenko.Bichrome
