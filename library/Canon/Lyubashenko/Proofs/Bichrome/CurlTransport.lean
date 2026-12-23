import Canon.Lyubashenko.Proofs.Bichrome.CurlSlides
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning

/-!
# Transport of a curl along isotopies of diagrams with coupons

A colour that is on no coupon of a diagram stays off the coupons along isotopies, and a curl on a
strand of that colour goes along: in the window of a move the curl first slides to the boundary.

## Main results

* `Lyubashenko.Bichrome.slidesOut_of_isotopyMove`: curls slide out of the words of a move.
* `Lyubashenko.Bichrome.exists_isCurled_of_equivalent`: curls go along isotopies.
-/

open Canon Canon.SlicedTangle

namespace Lyubashenko.Bichrome

universe v u

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t : List (TangleEnd κ)} {c : κ} {p : Bool}

theorem Avoids.append_iff {u u' : List (Slice κ Coupon)} :
    Avoids c (u ++ u') ↔ Avoids c u ∧ Avoids c u' := by
  simp only [Avoids, List.mem_append, or_imp, forall_and]

theorem avoids_map_whisker {u : List (Slice κ Coupon)} {L R : List (TangleEnd κ)} :
    Avoids c (u.map (Slice.whisker · L R)) ↔ Avoids c u := by
  simp [Avoids, Slice.whisker]

/-- The slices of nested minima, of nested maxima and of a passage have no coupons. -/
theorem avoids_cupsWord : ∀ u : List (TangleEnd κ), Avoids (Coupon := Coupon) c (cupsWord u)
  | [] => by simp [cupsWord, Avoids]
  | a :: u => fun z hz => by
    simp only [cupsWord, List.mem_cons] at hz
    rcases hz with rfl | hz
    · trivial
    · exact avoids_map_whisker.2 (avoids_cupsWord u) z hz

theorem avoids_capsWord : ∀ u : List (TangleEnd κ), Avoids (Coupon := Coupon) c (capsWord u)
  | [] => by simp [capsWord, Avoids]
  | a :: u => by
    refine Avoids.append_iff.2 ⟨avoids_map_whisker.2 (avoids_capsWord u), fun z hz => ?_⟩
    rw [List.mem_singleton.1 hz]
    trivial

theorem exists_crossing_passRight (x : TangleEnd κ) (o : Bool) :
    ∀ (u : List (TangleEnd κ)), ∀ z ∈ passRight (Coupon := Coupon) x o u,
      ∃ a b, z.gen = .crossing a b o
  | [] => by simp [passRight]
  | b :: u => fun z hz => by
    simp only [passRight, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨y, hy, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact exists_crossing_passRight x o u y hy

theorem avoids_passRight (x : TangleEnd κ) (o : Bool) (u : List (TangleEnd κ)) :
    Avoids (Coupon := Coupon) c (passRight x o u) := fun z hz => by
  obtain ⟨a, b, e⟩ := exists_crossing_passRight x o u z hz
  rw [e]
  trivial

/-- The two words of a move avoid the same colours. -/
theorem avoids_iff_of_isotopyMove {w w' : List (Slice κ Coupon)} (m : IsotopyMove w w') :
    Avoids c w ↔ Avoids c w' := by
  rcases m with m | m
  · cases m <;> simp [Avoids, GenAvoids]; tauto
  · obtain ⟨σ, τ, box, x, o, rfl, rfl⟩ | ⟨σ, τ, box, rfl, rfl⟩ := m
    · have h₁ := avoids_passRight (Coupon := Coupon) (c := c) x o σ
      have h₂ := avoids_passRight (Coupon := Coupon) (c := c) x o τ
      simp only [Avoids, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_imp,
        forall_and, forall_eq] at h₁ h₂ ⊢
      tauto
    · have h₁ := avoids_cupsWord (Coupon := Coupon) (c := c) σ
      have h₂ := avoids_cupsWord (Coupon := Coupon) (c := c) (dualEnds σ)
      have h₃ := avoids_capsWord (Coupon := Coupon) (c := c) (dualEnds τ)
      have h₄ := avoids_capsWord (Coupon := Coupon) (c := c) τ
      rw [← avoids_map_whisker (L := dualEnds τ) (R := [])] at h₁
      rw [← avoids_map_whisker (L := []) (R := dualEnds τ)] at h₂
      rw [← avoids_map_whisker (L := []) (R := dualEnds σ)] at h₃
      rw [← avoids_map_whisker (L := dualEnds σ) (R := [])] at h₄
      simp only [Avoids, List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq] at h₁ h₂ h₃ h₄ ⊢
      tauto

/-- The word of a coupon turned half round runs between the duals of its ends. -/
theorem isPath_turnWord (σ τ : List (TangleEnd κ)) (box : Coupon σ τ) :
    IsPath (dualEnds τ) ((cupsWord σ).map (Slice.whisker · (dualEnds τ) []) ++
      ⟨dualEnds τ, .coupon box, dualEnds σ⟩ ::
        (capsWord (dualEnds τ)).map (Slice.whisker · [] (dualEnds σ))) (dualEnds σ) := by
  refine IsPath.append (t := dualEnds τ ++ (σ ++ dualEnds σ)) ?_ ⟨?_, ?_⟩
  · simpa using (isPath_cupsWord (Coupon := Coupon) σ).whisker (dualEnds τ) []
  · simp [Slice.src, Generator.src]
  · simpa [Slice.tgt, Generator.tgt, dualEnds_dualEnds] using
      (isPath_capsWord (Coupon := Coupon) (dualEnds τ)).whisker [] (dualEnds σ)

/-- The lines of the word of a coupon turned half round. -/
theorem turnWord_ends {σ τ : List (TangleEnd κ)} {box : Coupon σ τ}
    (h : IsPath s ((cupsWord σ).map (Slice.whisker · (dualEnds τ) []) ++
      ⟨dualEnds τ, .coupon box, dualEnds σ⟩ ::
        (capsWord (dualEnds τ)).map (Slice.whisker · [] (dualEnds σ))) t) :
    s = dualEnds τ ∧ t = dualEnds σ := by
  have h' := isPath_turnWord σ τ box
  have hs : dualEnds τ = s := by
    cases hc : (cupsWord σ).map (Slice.whisker (κ := κ) (Coupon := Coupon) ·
        (dualEnds τ) []) with
    | nil => rw [hc] at h h'; exact h'.1.symm.trans h.1
    | cons z l => rw [hc] at h h'; exact h'.1.symm.trans h.1
  subst hs
  exact ⟨rfl, (h'.tgt_unique h).symm⟩

/-- The second word of a move runs between the lines of the first. -/
theorem isPath_of_isotopyMove {w w' : List (Slice κ Coupon)} (m : IsotopyMove w w')
    (h : IsPath s w t) : IsPath s w' t := by
  rcases m with m | m
  · cases m
    case interchange g k q =>
      obtain ⟨rfl, -, rfl⟩ := h
      simp [IsPath, Slice.src, Slice.tgt]
    all_goals
      simp only [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
        List.cons_append, List.append_nil, TangleEnd.flip_flip] at h ⊢
      obtain ⟨rfl, h⟩ := h
      simp_all
  · obtain ⟨σ, τ, box, x, o, rfl, rfl⟩ | ⟨σ, τ, box, rfl, rfl⟩ := m
    · have hp : IsPath (x :: σ) (⟨[x], .coupon box, []⟩ :: passRight x o τ) (τ ++ [x]) :=
        ⟨by simp [Slice.src, Generator.src], by
          simpa [Slice.tgt, Generator.tgt] using isPath_passRight (Coupon := Coupon) x o τ⟩
      obtain rfl : x :: σ = s := hp.1.symm.trans h.1
      obtain rfl := hp.tgt_unique h
      exact (isPath_passRight (Coupon := Coupon) x o σ).append
        ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
    · obtain ⟨rfl, rfl⟩ := turnWord_ends h
      refine IsPath.append (t := dualEnds σ ++ (σ ++ dualEnds τ)) ?_ ⟨?_, ?_⟩
      · simpa using (isPath_cupsWord (Coupon := Coupon) (dualEnds σ)).whisker [] (dualEnds τ)
      · simp [Slice.src, Generator.src]
      · simpa [Slice.tgt, Generator.tgt] using
          (isPath_capsWord (Coupon := Coupon) τ).whisker (dualEnds σ) []

/-- A word whose strands have the colours of its ends has no curl on a colour absent from them. -/
theorem slidesOut_of_coloursFrom {u : List (Slice κ Coupon)} (hu : ColoursFrom s t u)
    (h : c ∉ (s ++ t).map Prod.fst) : SlidesOut c p s t u := by
  rintro _ ⟨x, y, l, r, a, rfl, hx, hy, hac, rfl⟩
  refine absurd ?_ h
  rcases IsPath.eq_or_exists_tgt hx with e | ⟨z, hz, e⟩
  · exact List.mem_map.2 ⟨a, by simp [← e], hac⟩
  · exact hac ▸ hu z (List.mem_append_left _ hz) a (e ▸ by simp)

/-- Curls slide out of a pair of slices when they do so from the line between them. -/
theorem slidesOut_pair {z z' : Slice κ Coupon} (h : IsPath s [z, z'] t)
    (hmid : ∀ l a r, z.tgt = l ++ a :: r → a.1 = c →
      ∃ u'', IsCurledAtEnd c p s t [z, z'] u'' ∧ WordIsotopic s t (curlAt [z] l a r [z'] p) u'') :
    SlidesOut c p s t [z, z'] := by
  rintro _ ⟨x, y, l, r, a, e, hx, hy, hac, rfl⟩
  rcases x with _ | ⟨x₁, x⟩
  · obtain rfl : y = [z, z'] := by simpa using e.symm
    exact ⟨_, ⟨l, r, a, hac, .inl ⟨hx, rfl⟩⟩,
      .refl (((isPath_curlWord a p).whisker l r).append hy |> fun q => hx ▸ q)⟩
  obtain ⟨rfl, e'⟩ : x₁ = z ∧ x ++ y = [z'] := by simpa using e.symm
  rcases x with _ | ⟨x₂, x⟩
  · obtain rfl : y = [z'] := e'
    exact hmid l a r hx.2 hac
  · obtain ⟨rfl, rfl, rfl⟩ : x₂ = z' ∧ x = [] ∧ y = [] := by simpa using e'
    exact ⟨_, ⟨l, r, a, hac, .inr ⟨hy.symm, rfl⟩⟩,
      .refl (hx.append (((isPath_curlWord a p).whisker l r).append hy))⟩

/-- Curls slide out of two distant slices. -/
theorem slidesOut_interchange {g k : Generator κ Coupon} {m : List (TangleEnd κ)}
    (h : IsPath s [⟨[], g, m ++ k.src⟩, ⟨g.tgt ++ m, k, []⟩] t) :
    SlidesOut c p s t [⟨[], g, m ++ k.src⟩, ⟨g.tgt ++ m, k, []⟩] := by
  obtain ⟨hs, -, ht⟩ := h
  obtain rfl : g.src ++ (m ++ k.src) = s := by simpa [Slice.src] using hs
  obtain rfl : g.tgt ++ (m ++ k.tgt) = t := by simpa [IsPath, Slice.tgt] using ht
  refine slidesOut_pair (by simp [IsPath, Slice.src, Slice.tgt]) fun l a r hl hac => ?_
  simp only [Slice.tgt, List.nil_append] at hl
  rcases eq_append_cons_cases hl with ⟨q, hq, rfl⟩ | ⟨q, rfl, e⟩
  · refine ⟨_, ⟨l, q ++ (m ++ k.tgt), a, hac, .inr ⟨by simp [hq], rfl⟩⟩, ?_⟩
    have := slide_left (g := k) (pre := l) (q := q ++ m) (R := ([] : List (TangleEnd κ))) a
      (x := [⟨[], g, m ++ k.src⟩]) (y := ([] : List (Slice κ Coupon)))
      (s := g.src ++ (m ++ k.src)) (t := g.tgt ++ (m ++ k.tgt)) (p := p)
      (by simp [IsPath, Slice.src, Slice.tgt, hq]) (by simp [IsPath, hq])
    simpa [hq, curlAt] using this
  · refine ⟨_, ⟨g.src ++ q, r, a, hac, .inl ⟨by simp [e], rfl⟩⟩, ?_⟩
    have := slide_right (g := g) (L := ([] : List (TangleEnd κ))) (q := q) (post := r) a
      (x := ([] : List (Slice κ Coupon))) (y := [⟨g.tgt ++ m, k, []⟩])
      (s := g.src ++ (m ++ k.src)) (t := g.tgt ++ (m ++ k.tgt)) (p := p)
      (by simp [IsPath, e]) (by simp [IsPath, Slice.src, Slice.tgt, e.symm])
    simpa [e, curlAt] using this.symm

/-- Curls slide out of the second word of two distant slices. -/
theorem slidesOut_interchange' {g k : Generator κ Coupon} {m : List (TangleEnd κ)}
    (h : IsPath s [⟨g.src ++ m, k, []⟩, ⟨[], g, m ++ k.tgt⟩] t) :
    SlidesOut c p s t [⟨g.src ++ m, k, []⟩, ⟨[], g, m ++ k.tgt⟩] := by
  obtain ⟨hs, -, ht⟩ := h
  obtain rfl : g.src ++ (m ++ k.src) = s := by simpa [Slice.src] using hs
  obtain rfl : g.tgt ++ (m ++ k.tgt) = t := by simpa [IsPath, Slice.tgt] using ht
  refine slidesOut_pair (by simp [IsPath, Slice.src, Slice.tgt]) fun l a r hl hac => ?_
  simp only [Slice.tgt, List.append_nil, List.append_assoc] at hl
  rcases eq_append_cons_cases hl with ⟨q, hq, rfl⟩ | ⟨q, rfl, e⟩
  · refine ⟨_, ⟨l, q ++ (m ++ k.src), a, hac, .inl ⟨by simp [hq], rfl⟩⟩, ?_⟩
    have := slide_left (g := k) (pre := l) (q := q ++ m) (R := ([] : List (TangleEnd κ))) a
      (x := ([] : List (Slice κ Coupon))) (y := [⟨[], g, m ++ k.tgt⟩])
      (s := g.src ++ (m ++ k.src)) (t := g.tgt ++ (m ++ k.tgt)) (p := p)
      (by simp [IsPath, hq]) (by simp [IsPath, Slice.src, Slice.tgt, hq])
    simpa [hq, curlAt] using this.symm
  · refine ⟨_, ⟨g.tgt ++ q, r, a, hac, .inr ⟨by simp [e], rfl⟩⟩, ?_⟩
    have := slide_right (g := g) (L := ([] : List (TangleEnd κ))) (q := q) (post := r) a
      (x := [⟨g.src ++ m, k, []⟩]) (y := ([] : List (Slice κ Coupon)))
      (s := g.src ++ (m ++ k.src)) (t := g.tgt ++ (m ++ k.tgt)) (p := p)
      (by simp [IsPath, Slice.src, Slice.tgt, e]) (by simp [IsPath, e.symm])
    simpa [e, curlAt] using this

/-- Curls slide out of a straightened strand with the maximum on the left. -/
theorem slidesOut_zigzagLeft (a : TangleEnd κ) :
    SlidesOut (Coupon := Coupon) c p [a] [a]
      [⟨[a], .cup a.flip, []⟩, ⟨[], .cap a, [a]⟩] := by
  have hp : IsPath (Coupon := Coupon) [a] [⟨[a], .cup a.flip, []⟩, ⟨[], .cap a, [a]⟩] [a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  refine slidesOut_pair hp fun l b r hl hac => ?_
  have hl' : [a, a.flip, a] = l ++ b :: r := by
    simpa [Slice.tgt, Generator.tgt] using hl
  have up : WordIsotopic [a] [a]
      (curlAt [⟨[a], .cup a.flip, []⟩] [a, a.flip] a [] [(⟨[], .cap a, [a]⟩ : Slice κ Coupon)] p)
      (curlAt [⟨[a], .cup a.flip, []⟩, ⟨[], .cap a, [a]⟩] [] a [] [] p) := by
    simpa [Generator.src, Generator.tgt] using
      slide_right (g := Generator.cap (Coupon := Coupon) a) (L := []) (q := []) (post := []) a
        (x := [⟨[a], .cup a.flip, []⟩]) (y := []) (s := [a]) (t := [a]) (p := p)
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [IsPath, Generator.tgt])
  rcases l with _ | ⟨b₁, l⟩
  · obtain ⟨rfl, rfl⟩ : b = a ∧ r = [a.flip, a] := by simpa [eq_comm] using hl'
    refine ⟨_, ⟨[], [], b, hac, .inl ⟨rfl, rfl⟩⟩, WordIsotopic.symm ?_⟩
    simpa [Generator.src, Generator.tgt] using
      slide_left (g := Generator.cup (Coupon := Coupon) b.flip) (pre := []) (q := []) (R := []) b
        (x := []) (y := [⟨[], .cap b, [b]⟩]) (s := [b]) (t := [b]) (p := p)
        (by simp [IsPath, Generator.src])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  rcases l with _ | ⟨b₂, l⟩
  · obtain ⟨rfl, rfl, rfl⟩ : b₁ = a ∧ b = a.flip ∧ r = [a] := by simpa [eq_comm] using hl'
    refine ⟨_, ⟨[], [], b₁, hac, .inr ⟨rfl, rfl⟩⟩, WordIsotopic.trans ?_ up⟩
    simpa using
      slide_cup (l := [b₁]) (r := []) b₁.flip (x := ([] : List (Slice κ Coupon)))
        (y := [⟨[], .cap b₁, [b₁]⟩]) (s := [b₁]) (t := [b₁]) (p := p) (by simp [IsPath])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  rcases l with _ | ⟨b₃, l⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : b₁ = a ∧ b₂ = a.flip ∧ b = a ∧ r = [] := by
      simpa [eq_comm] using hl'
    exact ⟨_, ⟨[], [], b, hac, .inr ⟨rfl, rfl⟩⟩, up⟩
  · simp at hl'

/-- Curls slide out of a straightened strand with the maximum on the right. -/
theorem slidesOut_zigzagRight (a : TangleEnd κ) :
    SlidesOut (Coupon := Coupon) c p [a] [a]
      [⟨[], .cup a, [a]⟩, ⟨[a], .cap a.flip, []⟩] := by
  have hp : IsPath (Coupon := Coupon) [a] [⟨[], .cup a, [a]⟩, ⟨[a], .cap a.flip, []⟩] [a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  refine slidesOut_pair hp fun l b r hl hac => ?_
  have hl' : [a, a.flip, a] = l ++ b :: r := by
    simpa [Slice.tgt, Generator.tgt] using hl
  have up : WordIsotopic [a] [a]
      (curlAt [⟨[], .cup a, [a]⟩] [] a [a.flip, a] [(⟨[a], .cap a.flip, []⟩ : Slice κ Coupon)] p)
      (curlAt [⟨[], .cup a, [a]⟩, ⟨[a], .cap a.flip, []⟩] [] a [] [] p) := by
    simpa [Generator.src, Generator.tgt] using
      slide_left (g := Generator.cap (Coupon := Coupon) a.flip) (pre := []) (q := []) (R := []) a
        (x := [⟨[], .cup a, [a]⟩]) (y := []) (s := [a]) (t := [a]) (p := p)
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [IsPath, Generator.tgt])
  rcases l with _ | ⟨b₁, l⟩
  · obtain ⟨rfl, rfl⟩ : b = a ∧ r = [a.flip, a] := by simpa [eq_comm] using hl'
    exact ⟨_, ⟨[], [], b, hac, .inr ⟨rfl, rfl⟩⟩, up⟩
  rcases l with _ | ⟨b₂, l⟩
  · obtain ⟨rfl, rfl, rfl⟩ : b₁ = a ∧ b = a.flip ∧ r = [a] := by simpa [eq_comm] using hl'
    refine ⟨_, ⟨[], [], b₁, hac, .inr ⟨rfl, rfl⟩⟩, WordIsotopic.trans ?_ up⟩
    refine WordIsotopic.symm ?_
    simpa using
      slide_cup (l := []) (r := [b₁]) b₁ (x := ([] : List (Slice κ Coupon)))
        (y := [⟨[b₁], .cap b₁.flip, []⟩]) (s := [b₁]) (t := [b₁]) (p := p) (by simp [IsPath])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  rcases l with _ | ⟨b₃, l⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : b₁ = a ∧ b₂ = a.flip ∧ b = a ∧ r = [] := by
      simpa [eq_comm] using hl'
    refine ⟨_, ⟨[], [], b, hac, .inl ⟨rfl, rfl⟩⟩, WordIsotopic.symm ?_⟩
    simpa [Generator.src, Generator.tgt] using
      slide_right (g := Generator.cup (Coupon := Coupon) b) (L := []) (q := []) (post := []) b
        (x := []) (y := [⟨[b], .cap b.flip, []⟩]) (s := [b]) (t := [b]) (p := p)
        (by simp [IsPath, Generator.src])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  · simp at hl'

/-- The places on one colour of a line of three ends. -/
theorem eq_three {a₁ a₂ a₃ b : TangleEnd κ} {l r : List (TangleEnd κ)}
    (h : [a₁, a₂, a₃] = l ++ b :: r) :
    (l = [] ∧ b = a₁ ∧ r = [a₂, a₃]) ∨ (l = [a₁] ∧ b = a₂ ∧ r = [a₃]) ∨
      (l = [a₁, a₂] ∧ b = a₃ ∧ r = []) := by
  rcases l with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, l⟩⟩⟩ <;> simp at h <;> simp [h]

/-- Curls slide out of a curl drawn on the right. -/
theorem slidesOut_curlWord (a : TangleEnd κ) (o : Bool) :
    SlidesOut (Coupon := Coupon) c p [a] [a] (curlWord a o) := by
  let z₁ : Slice κ Coupon := ⟨[a], .cup a, []⟩
  let z₂ : Slice κ Coupon := ⟨[], .crossing a a o, [a.flip]⟩
  let z₃ : Slice κ Coupon := ⟨[a], .cap a, []⟩
  have top : WordIsotopic [a] [a] (curlAt [z₁, z₂] [] a [a, a.flip] [z₃] p)
      (curlAt [z₁, z₂, z₃] [] a [] [] p) := by
    simpa [z₁, z₂, z₃, Generator.src, Generator.tgt] using
      slide_left (g := Generator.cap (Coupon := Coupon) a) (pre := []) (q := []) (R := []) a
        (x := [z₁, z₂]) (y := []) (s := [a]) (t := [a]) (p := p)
        (by simp [z₁, z₂, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [IsPath, Generator.tgt])
  have bot : WordIsotopic [a] [a] (curlAt [z₁] [] a [a, a.flip] [z₂, z₃] p)
      (curlAt [] [] a [] [z₁, z₂, z₃] p) := by
    refine WordIsotopic.symm ?_
    simpa [z₁, z₂, z₃, Generator.src, Generator.tgt] using
      slide_left (g := Generator.cup (Coupon := Coupon) a) (pre := []) (q := []) (R := []) a
        (x := []) (y := [z₂, z₃]) (s := [a]) (t := [a]) (p := p)
        (by simp [IsPath, Generator.src])
        (by simp [z₂, z₃, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have c₁ : WordIsotopic [a] [a] (curlAt [z₁] [a] a [a.flip] [z₂, z₃] p)
      (curlAt [z₁, z₂] [] a [a, a.flip] [z₃] p) := by
    simpa [z₁, z₂, z₃] using
      slide_crossing_right (l := []) (r := [a.flip]) a a o (x := [z₁]) (y := [z₃]) (s := [a])
        (t := [a]) (p := p) (by simp [z₁, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [z₃, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have c₂ : WordIsotopic [a] [a] (curlAt [z₁] [] a [a, a.flip] [z₂, z₃] p)
      (curlAt [z₁, z₂] [a] a [a.flip] [z₃] p) := by
    simpa [z₁, z₂, z₃] using
      slide_crossing_left (l := []) (r := [a.flip]) a a o (x := [z₁]) (y := [z₃]) (s := [a])
        (t := [a]) (p := p) (by simp [z₁, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [z₃, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have u₁ : WordIsotopic [a] [a] (curlAt [z₁] [a] a [a.flip] [z₂, z₃] p)
      (curlAt [z₁] [a, a] a.flip [] [z₂, z₃] p) := by
    simpa [z₁, z₂, z₃] using
      slide_cup (l := [a]) (r := []) a (x := []) (y := [z₂, z₃]) (s := [a]) (t := [a]) (p := p)
        (by simp [IsPath])
        (by simp [z₂, z₃, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have u₂ : WordIsotopic [a] [a] (curlAt [z₁, z₂] [a] a [a.flip] [z₃] p)
      (curlAt [z₁, z₂] [a, a] a.flip [] [z₃] p) := by
    simpa [z₁, z₂, z₃] using
      slide_cap (l := [a]) (r := []) a (x := [z₁, z₂]) (y := []) (s := [a]) (t := [a]) (p := p)
        (by simp [z₁, z₂, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [IsPath])
  rintro _ ⟨x, y, l, r, b, e, hx, hy, hac, rfl⟩
  rcases x with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, x⟩⟩⟩
  · obtain rfl : y = curlWord a o := by simpa using e.symm
    exact ⟨_, ⟨l, r, b, hac, .inl ⟨hx, rfl⟩⟩,
      .refl (((isPath_curlWord b p).whisker l r).append hy |> fun q => hx ▸ q)⟩
  · obtain ⟨rfl, rfl⟩ : x₁ = z₁ ∧ y = [z₂, z₃] := by simpa [z₁, z₂, z₃, eq_comm] using e
    have hl : [a, a, a.flip] = l ++ b :: r := by
      simpa [z₁, IsPath, Slice.tgt, Generator.tgt] using hx.2
    rcases eq_three hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, ⟨[], [], b, hac, .inl ⟨rfl, rfl⟩⟩, bot⟩
    · exact ⟨_, ⟨[], [], b, hac, .inr ⟨rfl, rfl⟩⟩, c₁.trans top⟩
    · exact ⟨_, ⟨[], [], a, hac, .inr ⟨rfl, rfl⟩⟩, u₁.symm.trans (c₁.trans top)⟩
  · obtain ⟨rfl, rfl, rfl⟩ : x₁ = z₁ ∧ x₂ = z₂ ∧ y = [z₃] := by
      simpa [z₁, z₂, z₃, eq_comm] using e
    have hl : [a, a, a.flip] = l ++ b :: r := by
      simpa [z₂, IsPath, Slice.tgt, Generator.tgt] using hx.2.2
    rcases eq_three hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, ⟨[], [], b, hac, .inr ⟨rfl, rfl⟩⟩, top⟩
    · exact ⟨_, ⟨[], [], b, hac, .inl ⟨rfl, rfl⟩⟩, c₂.symm.trans bot⟩
    · exact ⟨_, ⟨[], [], a, hac, .inl ⟨rfl, rfl⟩⟩, u₂.symm.trans (c₂.symm.trans bot)⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : x₁ = z₁ ∧ x₂ = z₂ ∧ x₃ = z₃ ∧ x = [] ∧ y = [] := by
      simpa [z₁, z₂, z₃, eq_comm] using e
    exact ⟨_, ⟨l, r, b, hac, .inr ⟨hy.symm, rfl⟩⟩,
      .refl (hx.append (((isPath_curlWord b p).whisker l r).append hy))⟩

/-- Curls slide out of a curl drawn on the left. -/
theorem slidesOut_curlLeft (a : TangleEnd κ) (o : Bool) :
    SlidesOut (Coupon := Coupon) c p [a] [a]
      [⟨[], .cup a.flip, [a]⟩, ⟨[a.flip], .crossing a a o, []⟩, ⟨[], .cap a.flip, [a]⟩] := by
  let z₁ : Slice κ Coupon := ⟨[], .cup a.flip, [a]⟩
  let z₂ : Slice κ Coupon := ⟨[a.flip], .crossing a a o, []⟩
  let z₃ : Slice κ Coupon := ⟨[], .cap a.flip, [a]⟩
  have top : WordIsotopic [a] [a] (curlAt [z₁, z₂] [a.flip, a] a [] [z₃] p)
      (curlAt [z₁, z₂, z₃] [] a [] [] p) := by
    simpa [z₁, z₂, z₃, Generator.src, Generator.tgt] using
      slide_right (g := Generator.cap (Coupon := Coupon) a.flip) (L := []) (q := []) (post := []) a
        (x := [z₁, z₂]) (y := []) (s := [a]) (t := [a]) (p := p)
        (by simp [z₁, z₂, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [IsPath, Generator.tgt])
  have bot : WordIsotopic [a] [a] (curlAt [z₁] [a.flip, a] a [] [z₂, z₃] p)
      (curlAt [] [] a [] [z₁, z₂, z₃] p) := by
    refine WordIsotopic.symm ?_
    simpa [z₁, z₂, z₃, Generator.src, Generator.tgt] using
      slide_right (g := Generator.cup (Coupon := Coupon) a.flip) (L := []) (q := []) (post := []) a
        (x := []) (y := [z₂, z₃]) (s := [a]) (t := [a]) (p := p)
        (by simp [IsPath, Generator.src])
        (by simp [z₂, z₃, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have c₁ : WordIsotopic [a] [a] (curlAt [z₁] [a.flip] a [a] [z₂, z₃] p)
      (curlAt [z₁, z₂] [a.flip, a] a [] [z₃] p) := by
    simpa [z₁, z₂, z₃] using
      slide_crossing_left (l := [a.flip]) (r := []) a a o (x := [z₁]) (y := [z₃]) (s := [a])
        (t := [a]) (p := p)
        (by simp [z₁, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [z₃, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have c₂ : WordIsotopic [a] [a] (curlAt [z₁] [a.flip, a] a [] [z₂, z₃] p)
      (curlAt [z₁, z₂] [a.flip] a [a] [z₃] p) := by
    simpa [z₁, z₂, z₃] using
      slide_crossing_right (l := [a.flip]) (r := []) a a o (x := [z₁]) (y := [z₃]) (s := [a])
        (t := [a]) (p := p)
        (by simp [z₁, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [z₃, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have u₁ : WordIsotopic [a] [a] (curlAt [z₁] [] a.flip [a, a] [z₂, z₃] p)
      (curlAt [z₁] [a.flip] a [a] [z₂, z₃] p) := by
    simpa [z₁, z₂, z₃] using
      slide_cup (l := []) (r := [a]) a.flip (x := []) (y := [z₂, z₃]) (s := [a]) (t := [a]) (p := p)
        (by simp [IsPath])
        (by simp [z₂, z₃, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have u₂ : WordIsotopic [a] [a] (curlAt [z₁, z₂] [] a.flip [a, a] [z₃] p)
      (curlAt [z₁, z₂] [a.flip] a [a] [z₃] p) := by
    simpa [z₁, z₂, z₃] using
      slide_cap (l := []) (r := [a]) a.flip (x := [z₁, z₂]) (y := []) (s := [a]) (t := [a]) (p := p)
        (by simp [z₁, z₂, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
        (by simp [IsPath])
  rintro _ ⟨x, y, l, r, b, e, hx, hy, hac, rfl⟩
  rcases x with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, x⟩⟩⟩
  · obtain rfl : y = [z₁, z₂, z₃] := by simpa [z₁, z₂, z₃] using e.symm
    exact ⟨_, ⟨l, r, b, hac, .inl ⟨hx, rfl⟩⟩,
      .refl (((isPath_curlWord b p).whisker l r).append hy |> fun q => hx ▸ q)⟩
  · obtain ⟨rfl, rfl⟩ : x₁ = z₁ ∧ y = [z₂, z₃] := by simpa [z₁, z₂, z₃, eq_comm] using e
    have hl : [a.flip, a, a] = l ++ b :: r := by
      simpa [z₁, IsPath, Slice.tgt, Generator.tgt] using hx.2
    rcases eq_three hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, ⟨[], [], a, hac, .inr ⟨rfl, rfl⟩⟩, u₁.trans (c₁.trans top)⟩
    · exact ⟨_, ⟨[], [], b, hac, .inr ⟨rfl, rfl⟩⟩, c₁.trans top⟩
    · exact ⟨_, ⟨[], [], b, hac, .inl ⟨rfl, rfl⟩⟩, bot⟩
  · obtain ⟨rfl, rfl, rfl⟩ : x₁ = z₁ ∧ x₂ = z₂ ∧ y = [z₃] := by
      simpa [z₁, z₂, z₃, eq_comm] using e
    have hl : [a.flip, a, a] = l ++ b :: r := by
      simpa [z₂, IsPath, Slice.tgt, Generator.tgt] using hx.2.2
    rcases eq_three hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, ⟨[], [], a, hac, .inl ⟨rfl, rfl⟩⟩, u₂.trans (c₂.symm.trans bot)⟩
    · exact ⟨_, ⟨[], [], b, hac, .inl ⟨rfl, rfl⟩⟩, c₂.symm.trans bot⟩
    · exact ⟨_, ⟨[], [], b, hac, .inr ⟨rfl, rfl⟩⟩, top⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : x₁ = z₁ ∧ x₂ = z₂ ∧ x₃ = z₃ ∧ x = [] ∧ y = [] := by
      simpa [z₁, z₂, z₃, eq_comm] using e
    exact ⟨_, ⟨l, r, b, hac, .inr ⟨hy.symm, rfl⟩⟩,
      .refl (hx.append (((isPath_curlWord b p).whisker l r).append hy))⟩

theorem ne_cup_passRight (x : TangleEnd κ) (o : Bool) (u : List (TangleEnd κ))
    {z : Slice κ Coupon} (hz : z ∈ passRight x o u) (a : TangleEnd κ) : z.gen ≠ .cup a := by
  obtain ⟨a', b', e⟩ := exists_crossing_passRight x o u z hz
  simp [e]

/-- On the colours of a move that avoids a colour, curls of that colour slide out of both
words. -/
theorem slidesOut_of_isotopyMove {w w' : List (Slice κ Coupon)} (m : IsotopyMove w w')
    (h : IsPath s w t) (hw : Avoids c w) : SlidesOut c p s t w ∧ SlidesOut c p s t w' := by
  have h' := isPath_of_isotopyMove m h
  have hw' := (avoids_iff_of_isotopyMove m).1 hw
  rcases m with m | m
  · cases m
    case interchange g k q => exact ⟨slidesOut_interchange h, slidesOut_interchange' h'⟩
    case curl a o =>
      obtain rfl : [a] = s := h.1
      obtain rfl := (isPath_curlWord a o).tgt_unique h
      exact ⟨slidesOut_curlWord a o, slidesOut_curlLeft a o⟩
    case zigzagLeft a =>
      obtain rfl : s = t := h'
      obtain rfl : [a] = s := by simpa [Slice.src, Generator.src] using h.1
      exact ⟨slidesOut_zigzagLeft a, slidesOut_of_no_cup hw' (by simp)⟩
    case zigzagRight a =>
      obtain rfl : s = t := h'
      obtain rfl : [a] = s := by simpa [Slice.src, Generator.src] using h.1
      exact ⟨slidesOut_zigzagRight a, slidesOut_of_no_cup hw' (by simp)⟩
    case slideCup x a o =>
      exact ⟨slidesOut_of_no_cap hw (by simp), slidesOut_of_no_cap hw' (by simp)⟩
    all_goals exact ⟨slidesOut_of_no_cup hw (by simp), slidesOut_of_no_cup hw' (by simp)⟩
  · obtain ⟨σ, τ, box, x, o, rfl, rfl⟩ | ⟨σ, τ, box, rfl, rfl⟩ := m
    · refine ⟨slidesOut_of_no_cup hw fun z hz a => ?_, slidesOut_of_no_cup hw' fun z hz a => ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · simp
        · exact ne_cup_passRight x o τ hz a
      · rcases List.mem_append.1 hz with hz | hz
        · exact ne_cup_passRight x o σ hz a
        · simp [List.mem_singleton.1 hz]
    · have hu := coloursFrom_of_isotopyMove (Or.inr (CouponRule.turn box)) h
      have hbox : ∀ a ∈ σ ++ τ, a.1 ≠ c :=
        hw ⟨dualEnds τ, .coupon box, dualEnds σ⟩ (by simp)
      obtain ⟨rfl, rfl⟩ := turnWord_ends h
      have hst : c ∉ (dualEnds τ ++ dualEnds σ).map Prod.fst := fun hc => by
        obtain ⟨a, ha, e⟩ := List.mem_map.1 hc
        rcases List.mem_append.1 ha with ha | ha
        all_goals
          obtain ⟨b, hb, eb⟩ := List.mem_map.1 (mem_dualEnds_fst ha)
          exact hbox b (by simp [hb]) (eb.trans e)
      exact ⟨slidesOut_of_coloursFrom (fun z hz => hu z (List.mem_append_left _ hz)) hst,
        slidesOut_of_coloursFrom (fun z hz => hu z (List.mem_append_right _ hz)) hst⟩

/-- A whiskered word that is a path is a path between lines inside. -/
theorem exists_isPath_unwhisker {L R : List (TangleEnd κ)} :
    ∀ {v : List (Slice κ Coupon)}, v ≠ [] → ∀ {S T : List (TangleEnd κ)},
      IsPath S (v.map (Slice.whisker · L R)) T →
        ∃ σ τ, IsPath σ v τ ∧ S = L ++ (σ ++ R) ∧ T = L ++ (τ ++ R)
  | [z], _, S, T, h => by
    obtain ⟨rfl, h⟩ := h
    obtain rfl : (z.whisker L R).tgt = T := h
    exact ⟨z.src, z.tgt, ⟨rfl, rfl⟩, Slice.src_whisker z L R, Slice.tgt_whisker z L R⟩
  | z :: z' :: v, _, S, T, h => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨σ, τ, hp, hs, ht⟩ := exists_isPath_unwhisker (List.cons_ne_nil z' v) h
    rw [Slice.tgt_whisker] at hs
    obtain rfl : z.tgt = σ := List.append_cancel_right (List.append_cancel_left hs)
    exact ⟨z.src, τ, ⟨rfl, hp⟩, Slice.src_whisker z L R, ht⟩

theorem ne_nil_of_isotopyMove {w w' : List (Slice κ Coupon)} (m : IsotopyMove w w') : w ≠ [] := by
  rcases m with m | m
  · cases m <;> simp
  · obtain ⟨σ, τ, box, x, o, rfl, -⟩ | ⟨σ, τ, box, rfl, -⟩ := m <;> simp

/-- A curl goes along the replacement of a word by an isotopic one out of which curls slide. -/
theorem exists_isCurled_replace {σ τ l r : List (TangleEnd κ)}
    {b f w w' : List (Slice κ Coupon)} (e : WordIsotopic σ τ w w') (hsl : SlidesOut c p σ τ w)
    (hb : IsPath s b (l ++ (σ ++ r))) (hf : IsPath (l ++ (τ ++ r)) f t)
    {u : List (Slice κ Coupon)}
    (hu : IsCurled c p s t (b ++ (w.map (Slice.whisker · l r) ++ f)) u) :
    ∃ u', IsCurled c p s t (b ++ (w'.map (Slice.whisker · l r) ++ f)) u' ∧
      WordIsotopic s t u u' := by
  obtain ⟨x, y, L, R, a, he, hx, hy, hac, rfl⟩ := hu
  have hw := e.isPath_left.whisker l r
  have hw' := e.isPath_right.whisker l r
  have hcurl := (isPath_curlWord (Coupon := Coupon) a p).whisker L R
  rcases List.append_eq_append_iff.1 he with ⟨q, rfl, he'⟩ | ⟨q, rfl, rfl⟩
  rotate_left
  · -- below the window
    obtain ⟨M, hxM, hq⟩ := isPath_append_iff.1 hb
    obtain rfl := hxM.tgt_unique hx
    refine ⟨_, ⟨x, q ++ (w'.map (Slice.whisker · l r) ++ f), L, R, a, by simp, hx,
      hq.append (hw'.append hf), hac, rfl⟩, ?_⟩
    have h := window (x := x ++ ((curlWord a p).map (Slice.whisker · L R) ++ q)) (y := f) e
      (hx.append (hcurl.append hq)) hf
    simpa [curlAt, List.append_assoc] using h
  obtain ⟨M, hbM, hq⟩ := isPath_append_iff.1 hx
  obtain rfl := hbM.tgt_unique hb
  rcases List.append_eq_append_iff.1 he' with ⟨q', rfl, rfl⟩ | ⟨q', he₂, rfl⟩
  · -- above the window
    obtain ⟨M, hwM, hq'⟩ := isPath_append_iff.1 hq
    obtain rfl := hwM.tgt_unique hw
    refine ⟨_, ⟨b ++ (w'.map (Slice.whisker · l r) ++ q'), y, L, R, a, by simp,
      hb.append (hw'.append hq'), hy, hac, rfl⟩, ?_⟩
    have h := window (x := b) (y := q' ++ ((curlWord a p).map (Slice.whisker · L R) ++ y)) e hb
      (hq'.append (hcurl.append hy))
    simpa [curlAt, List.append_assoc] using h
  · -- in the window
    obtain ⟨M, hq'M, hf'⟩ := isPath_append_iff.1 hy
    have hq' : IsPath (L ++ a :: R) q' (l ++ (τ ++ r)) := by
      have h := (hq.append hq'M).tgt_unique (by rw [← he₂]; exact hw)
      exact h ▸ hq'M
    obtain ⟨u₁, ⟨L', R', a', hc', hu₁⟩, h₁⟩ :=
      hsl.whisker e.isPath_left l r _ ⟨q, q', L, R, a, he₂, hq, hq', hac, rfl⟩
    have h₁' : WordIsotopic s t (curlAt (b ++ q) L a R (q' ++ f) p) (b ++ (u₁ ++ f)) := by
      simpa [curlAt, List.append_assoc] using (h₁.appendRight hf).appendLeft hb
    rcases hu₁ with ⟨hL, rfl⟩ | ⟨hR, rfl⟩
    · refine ⟨_, ⟨b, w'.map (Slice.whisker · l r) ++ f, L', R', a', rfl, hL ▸ hb,
        hL ▸ hw'.append hf, hc', rfl⟩, h₁'.trans ?_⟩
      have h := window (x := b ++ (curlWord a' p).map (Slice.whisker · L' R')) (y := f) e
        (IsPath.append hb (by rw [hL]; exact (isPath_curlWord a' p).whisker L' R')) hf
      simpa [curlAt, List.append_assoc] using h
    · refine ⟨_, ⟨b ++ w'.map (Slice.whisker · l r), f, L', R', a', by simp,
        hR ▸ hb.append hw', hR ▸ hf, hc', rfl⟩, h₁'.trans ?_⟩
      have h := window (x := b) (y := (curlWord a' p).map (Slice.whisker · L' R') ++ f) e hb
        (IsPath.append (by rw [hR]; exact (isPath_curlWord a' p).whisker L' R') hf)
      simpa [curlAt, List.append_assoc] using h

/-- A step of isotopy keeps the coupons off a colour and carries curls of that colour both
ways. -/
theorem exists_isCurled_of_step {d d' : SlicedTangle κ Coupon s t}
    (h : Step IsotopyMove d d') :
    (Avoids c d.slices ↔ Avoids c d'.slices) ∧ (Avoids c d.slices →
      (∀ u, IsCurled c p s t d.slices u →
        ∃ u', IsCurled c p s t d'.slices u' ∧ WordIsotopic s t u u') ∧
      ∀ u, IsCurled c p s t d'.slices u →
        ∃ u', IsCurled c p s t d.slices u' ∧ WordIsotopic s t u u') := by
  obtain ⟨b, f, w, w', l, r, m, hd, hd'⟩ := h
  refine ⟨by simp only [hd, hd', Avoids.append_iff, avoids_map_whisker,
    avoids_iff_of_isotopyMove m], fun hav => ?_⟩
  have hp := d.isPath
  rw [hd] at hp
  obtain ⟨S, hb, hp⟩ := isPath_append_iff.1 hp
  obtain ⟨T, hW, hf⟩ := isPath_append_iff.1 hp
  obtain ⟨σ, τ, hw, rfl, rfl⟩ := exists_isPath_unwhisker (ne_nil_of_isotopyMove m) hW
  rw [hd, Avoids.append_iff, Avoids.append_iff, avoids_map_whisker] at hav
  obtain ⟨h₁, h₂⟩ := slidesOut_of_isotopyMove (p := p) m hw hav.2.1
  have e := WordIsotopic.of_move m hw (isPath_of_isotopyMove m hw)
  rw [hd, hd']
  exact ⟨fun u hu => exists_isCurled_replace e h₁ hb hf hu,
    fun u hu => exists_isCurled_replace e.symm h₂ hb hf hu⟩

/-- **Curls go along isotopies.** If a colour is on no coupon of a diagram, then a curl on a
strand of that colour goes along every isotopy of the diagram. -/
theorem exists_isCurled_of_equivalent {d d' : SlicedTangle κ Coupon s t}
    (h : Equivalent d d') (hav : Avoids c d.slices) {u : List (Slice κ Coupon)}
    (hu : IsCurled c p s t d.slices u) :
    ∃ u', IsCurled c p s t d'.slices u' ∧ WordIsotopic s t u u' := by
  suffices H : (Avoids c d.slices ↔ Avoids c d'.slices) ∧ (Avoids c d.slices →
      (∀ u, IsCurled c p s t d.slices u →
        ∃ u', IsCurled c p s t d'.slices u' ∧ WordIsotopic s t u u') ∧
      ∀ u, IsCurled c p s t d'.slices u →
        ∃ u', IsCurled c p s t d.slices u' ∧ WordIsotopic s t u u') from (H.2 hav).1 u hu
  clear hu hav
  induction h with
  | rel d d' h => exact exists_isCurled_of_step h
  | refl d =>
    refine ⟨Iff.rfl, fun _ => ⟨?_, ?_⟩⟩ <;>
    · rintro u ⟨x, y, l, r, a, he, hx, hy, hac, rfl⟩
      exact ⟨_, ⟨x, y, l, r, a, he, hx, hy, hac, rfl⟩,
        .refl (hx.append (((isPath_curlWord a p).whisker l r).append hy))⟩
  | symm d d' _ ih => exact ⟨ih.1.symm, fun hav => (ih.2 (ih.1.2 hav)).symm⟩
  | trans d₁ d₂ d₃ _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun hav => ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨u₂, h₂, e₂⟩ := (ih₁.2 hav).1 u hu
      obtain ⟨u₃, h₃, e₃⟩ := (ih₂.2 (ih₁.1.1 hav)).1 u₂ h₂
      exact ⟨u₃, h₃, e₂.trans e₃⟩
    · obtain ⟨u₂, h₂, e₂⟩ := (ih₂.2 (ih₁.1.1 hav)).2 u hu
      obtain ⟨u₁, h₁, e₁⟩ := (ih₁.2 hav).2 u₂ h₂
      exact ⟨u₁, h₁, e₂.trans e₁⟩

end Lyubashenko.Bichrome
