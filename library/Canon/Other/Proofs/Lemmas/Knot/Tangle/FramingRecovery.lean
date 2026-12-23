import Canon.Other.Proofs.Lemmas.Knot.Tangle.Insertion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWrithe
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic

/-!
# The framing recovered from plain isotopy and self-writhes

Along a chain of moves of plain isotopy from a colour-connected closed word only curls are lost or
won. Putting curls on colours commutes and is undone by the opposite curls, so when the
self-writhes at the two ends agree the curls cancel and the ends are isotopic as framed diagrams.

## Main result

* `Canon.SlicedTangle.wordIsotopic_of_plainIsotopic`
-/

namespace Canon

universe u

namespace SlicedTangle

variable {κ : Type u} {k j : κ} {p q : Bool}
  {u u' u₁ u₂ : List (Slice κ (NoCoupon κ))}

/-- The colour `k` occurs on a line of the word. -/
def Occurs (k : κ) (u : List (Slice κ (NoCoupon κ))) : Prop :=
  ∃ z ∈ u, ∃ a ∈ z.tgt, a.1 = k

/-- A word with an insertion is closed. -/
theorem IsInsertion.isPath (h : IsInsertion k p u u') : IsPath [] u' [] := by
  obtain ⟨x, y, l, r, a, -, hx, hy, -, rfl⟩ := h
  exact hx.append ((show IsPath (l ++ a :: r) _ (l ++ a :: r) from
    (isPath_curlWord a p).whisker l r).append hy)

/-- An insertion keeps the plain diagram. -/
theorem IsInsertion.plainIsotopic (h : IsInsertion k p u u') : PlainIsotopic [] [] u' u := by
  obtain ⟨x, y, l, r, a, rfl, hx, hy, -, rfl⟩ := h
  have h := (PlainIsotopic.refl hx).append
    (((PlainIsotopic.uncurl a p).whisker l r).append (PlainIsotopic.refl hy))
  exact h

/-- An insertion keeps a word colour-connected. -/
theorem IsInsertion.colourConnected (h : IsInsertion k p u u') (hc : ColourConnected u) :
    ColourConnected u' :=
  hc.of_plainIsotopic h.plainIsotopic.symm

/-- A colour that occurs can be given a curl. -/
theorem exists_isInsertion (hu : IsPath [] u []) (h : Occurs k u) (p : Bool) :
    ∃ u', IsInsertion k p u u' := by
  obtain ⟨z, hz, a, ha, rfl⟩ := h
  obtain ⟨x, y, rfl⟩ := List.append_of_mem hz
  obtain ⟨L, hx, hy⟩ := isPath_append_iff.1 hu
  obtain ⟨l, r, hlr⟩ := List.append_of_mem ha
  obtain ⟨hs, hy⟩ := hy
  rw [hlr] at hy
  exact ⟨_, x ++ [z], y, l, r, a, by simp, hx.append ⟨hs, hlr⟩, hy, rfl, rfl⟩

/-- An insertion brings no new colour. -/
theorem IsInsertion.occurs (h : IsInsertion k p u u') (hj : Occurs j u') : Occurs j u := by
  obtain ⟨x, y, l, r, a, rfl, hx, -, -, rfl⟩ := h
  obtain ⟨z, hz, b, hb, rfl⟩ := hj
  simp only [insertAt, List.mem_append] at hz
  rcases hz with hz | hz | hz
  · exact ⟨z, by simp [hz], b, hb, rfl⟩
  · obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
    have : ∃ b' ∈ l ++ a :: r, b'.1 = b.1 := by
      simp only [curlWord, List.mem_cons, List.not_mem_nil, or_false] at hz₀
      rw [Slice.tgt_whisker] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact ⟨b, by simp [hb], rfl⟩
      rcases List.mem_append.1 hb with hb | hb
      · refine ⟨a, by simp, ?_⟩
        rcases hz₀ with rfl | rfl | rfl <;>
          simp [Slice.tgt, Generator.tgt, TangleEnd.flip] at hb <;>
          rcases hb with rfl | rfl <;> rfl
      · exact ⟨b, by simp [hb], rfl⟩
    obtain ⟨b', hb', e⟩ := this
    rcases IsPath.eq_or_exists_tgt hx with h | ⟨w, hw, h⟩
    · simp at h
    · exact ⟨w, by simp [hw], b', h ▸ hb', e⟩
  · exact ⟨z, by simp [hz], b, hb, rfl⟩

/-- The colour of an insertion occurs. -/
theorem IsInsertion.occurs_self (h : IsInsertion k p u u') : Occurs k u := by
  obtain ⟨x, y, l, r, a, rfl, hx, -, rfl, -⟩ := h
  rcases IsPath.eq_or_exists_tgt hx with e | ⟨w, hw, e⟩
  · simp at e
  · exact ⟨w, by simp [hw], a, e.symm ▸ by simp, rfl⟩

/-- Outside the window of a move every colour that occurs can be given a curl. -/
theorem exists_insertion_outside {b c v v' : List (Slice κ (NoCoupon κ))}
    {l r s t : List (TangleEnd κ)} (hb : IsPath [] b (l ++ (s ++ r))) (hv : IsPath s v t)
    (hv' : IsPath s v' t) (hc : IsPath (l ++ (t ++ r)) c []) (hcol : ColoursFrom s t v)
    (hk : Occurs k (b ++ (v.map (Slice.whisker · l r) ++ c))) (p : Bool) :
    ∃ b₁ c₁, IsPath [] b₁ (l ++ (s ++ r)) ∧ IsPath (l ++ (t ++ r)) c₁ [] ∧
      IsInsertion k p (b ++ (v.map (Slice.whisker · l r) ++ c))
        (b₁ ++ (v.map (Slice.whisker · l r) ++ c₁)) ∧
      IsInsertion k p (b ++ (v'.map (Slice.whisker · l r) ++ c))
        (b₁ ++ (v'.map (Slice.whisker · l r) ++ c₁)) := by
  have hV := hv.whisker l r
  have hV' := hv'.whisker l r
  suffices aux : ∀ G : Prop, G = (∃ b₁ c₁, IsPath [] b₁ (l ++ (s ++ r)) ∧
      IsPath (l ++ (t ++ r)) c₁ [] ∧
      IsInsertion k p (b ++ (v.map (Slice.whisker · l r) ++ c))
        (b₁ ++ (v.map (Slice.whisker · l r) ++ c₁)) ∧
      IsInsertion k p (b ++ (v'.map (Slice.whisker · l r) ++ c))
        (b₁ ++ (v'.map (Slice.whisker · l r) ++ c₁))) → G from aux _ rfl
  intro G hG
  -- a place in `b`
  have below : (∃ z ∈ b, ∃ a ∈ z.tgt, a.1 = k) → G := fun ⟨z, hz, a, ha, e⟩ => hG ▸ by
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hz
    obtain ⟨L, hx, hy⟩ := isPath_append_iff.1 hb
    obtain ⟨lz, rz, hlr⟩ := List.append_of_mem ha
    obtain ⟨hs, hy⟩ := hy
    rw [hlr] at hy
    have hx' : IsPath [] (x ++ [z]) (lz ++ a :: rz) := hx.append ⟨hs, hlr⟩
    refine ⟨(x ++ [z]) ++ ((curlWord a p).map (Slice.whisker · lz rz) ++ y), c, ?_, hc,
      ⟨x ++ [z], y ++ (v.map (Slice.whisker · l r) ++ c), lz, rz, a, by simp, hx',
        hy.append (hV.append hc), e, by simp [insertAt]⟩,
      ⟨x ++ [z], y ++ (v'.map (Slice.whisker · l r) ++ c), lz, rz, a, by simp, hx',
        hy.append (hV'.append hc), e, by simp [insertAt]⟩⟩
    exact hx'.append ((show IsPath (lz ++ a :: rz) _ (lz ++ a :: rz) from
      (isPath_curlWord a p).whisker lz rz).append hy)
  -- a place on the line below the window
  have lower : (∃ a ∈ l ++ (s ++ r), a.1 = k) → G := fun ⟨a, ha, e⟩ => by
    rcases IsPath.eq_or_exists_tgt hb with h | ⟨z, hz, h⟩
    · rw [h] at ha; simp at ha
    · exact below ⟨z, hz, a, h ▸ ha, e⟩
  -- a place on the line above the window
  have upper : (∃ a ∈ l ++ (t ++ r), a.1 = k) → G := fun ⟨a, ha, e⟩ => hG ▸ by
    obtain ⟨lz, rz, hlr⟩ := List.append_of_mem ha
    have hc' : IsPath (lz ++ a :: rz) c [] := hlr ▸ hc
    refine ⟨b, (curlWord a p).map (Slice.whisker · lz rz) ++ c, hb, ?_,
      ⟨b ++ v.map (Slice.whisker · l r), c, lz, rz, a, by simp, hlr ▸ hb.append hV, hc', e,
        by simp [insertAt]⟩,
      ⟨b ++ v'.map (Slice.whisker · l r), c, lz, rz, a, by simp, hlr ▸ hb.append hV', hc', e,
        by simp [insertAt]⟩⟩
    rw [hlr]
    exact (show IsPath (lz ++ a :: rz) _ (lz ++ a :: rz) from
      (isPath_curlWord a p).whisker lz rz).append hc'
  obtain ⟨z, hz, a, ha, e⟩ := hk
  simp only [List.mem_append] at hz
  rcases hz with hz | hz | hz
  · exact below ⟨z, hz, a, ha, e⟩
  · obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
    rw [Slice.tgt_whisker, List.mem_append, List.mem_append] at ha
    rcases ha with ha | ha | ha
    · exact lower ⟨a, by simp [ha], e⟩
    · obtain ⟨a', ha', e'⟩ := List.mem_map.1 (hcol z₀ hz₀ a ha)
      rcases List.mem_append.1 ha' with ha' | ha'
      · exact lower ⟨a', by simp [ha'], e'.trans e⟩
      · exact upper ⟨a', by simp [ha'], e'.trans e⟩
    · exact lower ⟨a, by simp [ha], e⟩
  · subst hG
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hz
    obtain ⟨L, hx, hy⟩ := isPath_append_iff.1 hc
    obtain ⟨lz, rz, hlr⟩ := List.append_of_mem ha
    obtain ⟨hs, hy⟩ := hy
    rw [hlr] at hy
    have hx' : IsPath (l ++ (t ++ r)) (x ++ [z]) (lz ++ a :: rz) := hx.append ⟨hs, hlr⟩
    refine ⟨b, (x ++ [z]) ++ ((curlWord a p).map (Slice.whisker · lz rz) ++ y), hb, ?_,
      ⟨b ++ (v.map (Slice.whisker · l r) ++ (x ++ [z])), y, lz, rz, a, by simp,
        hb.append (hV.append hx'), hy, e, by simp [insertAt]⟩,
      ⟨b ++ (v'.map (Slice.whisker · l r) ++ (x ++ [z])), y, lz, rz, a, by simp,
        hb.append (hV'.append hx'), hy, e, by simp [insertAt]⟩⟩
    exact hx'.append ((show IsPath (lz ++ a :: rz) _ (lz ++ a :: rz) from
      (isPath_curlWord a p).whisker lz rz).append hy)

/-- Isotopic colour-connected words keep isotopic insertions. -/
theorem IsInsertion.exists_of_wordIsotopic (h : IsInsertion k p u u₁) (hc : ColourConnected u)
    (e : WordIsotopic [] [] u u') : ∃ u₁', IsInsertion k p u' u₁' ∧ WordIsotopic [] [] u₁ u₁' := by
  suffices ∀ d d' : SlicedTangle κ (NoCoupon κ) [] [], Equivalent d d' →
      (ColourConnected d.slices → ∀ w, IsInsertion k p d.slices w →
        ∃ w', IsInsertion k p d'.slices w' ∧ WordIsotopic [] [] w w') ∧
      (ColourConnected d'.slices → ∀ w, IsInsertion k p d'.slices w →
        ∃ w', IsInsertion k p d.slices w' ∧ WordIsotopic [] [] w w') by
    obtain ⟨h₁, h₂, e⟩ := e
    exact (this ⟨u, h₁⟩ ⟨u', h₂⟩ e).1 hc u₁ h
  intro d d' e
  induction e with
  | refl x => exact ⟨fun _ w hw => ⟨w, hw, .refl hw.isPath⟩, fun _ w hw => ⟨w, hw, .refl hw.isPath⟩⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z e₁ e₂ ih ih' =>
    have hxy : WordIsotopic [] [] x.slices y.slices := ⟨x.isPath, y.isPath, e₁⟩
    have hyz : WordIsotopic [] [] y.slices z.slices := ⟨y.isPath, z.isPath, e₂⟩
    refine ⟨fun hc w hw => ?_, fun hc w hw => ?_⟩
    · obtain ⟨w', hw', e'⟩ := ih.1 hc w hw
      obtain ⟨w'', hw'', e''⟩ := ih'.1 (hc.of_plainIsotopic hxy.plain) w' hw'
      exact ⟨w'', hw'', e'.trans e''⟩
    · obtain ⟨w', hw', e'⟩ := ih'.2 hc w hw
      obtain ⟨w'', hw'', e''⟩ := ih.2 (hc.of_plainIsotopic hyz.symm.plain) w' hw'
      exact ⟨w'', hw'', e'.trans e''⟩
  | rel x y hxy =>
    obtain ⟨b, c, v, v', l, r, m, hx, hy⟩ := hxy
    rcases m with m | m
    swap
    · obtain ⟨_, _, box, _⟩ | ⟨_, _, box, _⟩ := m <;> exact box.elim
    have hpx := x.isPath
    have hpy := y.isPath
    rw [hx] at hpx
    rw [hy] at hpy
    obtain ⟨S, hb, hx'⟩ := isPath_append_iff.1 hpx
    obtain ⟨T, hvw, hcp⟩ := isPath_append_iff.1 hx'
    obtain ⟨S', hb', hy'⟩ := isPath_append_iff.1 hpy
    obtain ⟨T', hvw', -⟩ := isPath_append_iff.1 hy'
    obtain rfl := hb.tgt_unique hb'
    obtain ⟨s, t, hv, hv', rfl, rfl⟩ := plainMove_window (.turaev m) hvw hvw'
    have hmv : WordIsotopic s t v v' := .of_move (Or.inl m) hv hv'
    have hcol := coloursFrom_of_move m hv
    rw [hx, hy]
    constructor <;> intro hc w hw <;> have hk := hw.occurs_self
    · obtain ⟨b₁, c₁, hb₁, hc₁, i₁, i₂⟩ := exists_insertion_outside hb hv hv' hcp
        (fun z hz => hcol z (List.mem_append_left _ hz)) hk p
      exact ⟨_, i₂, (hw.wordIsotopic hc i₁).trans (hmv.window hb₁ hc₁)⟩
    · obtain ⟨b₁, c₁, hb₁, hc₁, i₁, i₂⟩ := exists_insertion_outside hb hv' hv hcp
        (fun z hz => hcol z (List.mem_append_right _ hz)) hk p
      exact ⟨_, i₂, (hw.wordIsotopic hc i₁).trans (hmv.symm.window hb₁ hc₁)⟩

/-- Insertions on two colours commute. -/
theorem IsInsertion.exists_swap (h₁ : IsInsertion k p u u₁) (h₂ : IsInsertion j q u₁ u₂)
    (hc : ColourConnected u) :
    ∃ v₁ v₂, IsInsertion j q u v₁ ∧ IsInsertion k p v₁ v₂ ∧ WordIsotopic [] [] u₂ v₂ := by
  have hpu : IsPath [] u [] := by
    obtain ⟨x, y, l, r, a, rfl, hx, hy, -, -⟩ := h₁
    exact hx.append hy
  obtain ⟨v₁, h₃⟩ := exists_isInsertion hpu (h₁.occurs h₂.occurs_self) q
  have hc₁ := h₁.colourConnected hc
  obtain ⟨x, y, l, r, a, rfl, hx, hy, ha, rfl⟩ := h₁
  obtain ⟨x', y', l', r', a', hu, hx', hy', ha', rfl⟩ := h₃
  have pa : IsPath (l ++ a :: r) ((curlWord a p).map (Slice.whisker · l r)) (l ++ a :: r) :=
    (isPath_curlWord (Coupon := NoCoupon κ) a p).whisker l r
  have pa' : IsPath (l' ++ a' :: r') ((curlWord a' q).map (Slice.whisker · l' r'))
      (l' ++ a' :: r') := (isPath_curlWord (Coupon := NoCoupon κ) a' q).whisker l' r'
  rcases List.append_eq_append_iff.1 hu with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · -- the place of `k` is below that of `j`
    obtain ⟨L, hxz, hz⟩ := isPath_append_iff.1 hx'
    obtain rfl := hx.tgt_unique hxz
    have i₂ : IsInsertion j q (insertAt x l a r (z ++ y') p)
        (x ++ ((curlWord a p).map (Slice.whisker · l r) ++
          (z ++ ((curlWord a' q).map (Slice.whisker · l' r') ++ y')))) :=
      ⟨x ++ ((curlWord a p).map (Slice.whisker · l r) ++ z), y', l', r', a', by simp [insertAt],
        hx.append (pa.append hz), hy', ha', by simp [insertAt]⟩
    have i₁ : IsInsertion k p (insertAt (x ++ z) l' a' r' y' q)
        (x ++ ((curlWord a p).map (Slice.whisker · l r) ++
          (z ++ ((curlWord a' q).map (Slice.whisker · l' r') ++ y')))) :=
      ⟨x, z ++ ((curlWord a' q).map (Slice.whisker · l' r') ++ y'), l, r, a, by simp [insertAt],
        hx, hz.append (pa'.append hy'), ha, rfl⟩
    exact ⟨_, _, ⟨x ++ z, y', l', r', a', by simp, hx', hy', ha', rfl⟩, i₁,
      h₂.wordIsotopic hc₁ i₂⟩
  · -- the place of `j` is below that of `k`
    obtain ⟨L, hxz, hz⟩ := isPath_append_iff.1 hx
    obtain rfl := hx'.tgt_unique hxz
    have i₂ : IsInsertion j q (insertAt (x' ++ z) l a r y p)
        (x' ++ ((curlWord a' q).map (Slice.whisker · l' r') ++
          (z ++ ((curlWord a p).map (Slice.whisker · l r) ++ y)))) :=
      ⟨x', z ++ ((curlWord a p).map (Slice.whisker · l r) ++ y), l', r', a', by simp [insertAt],
        hx', hz.append (pa.append hy), ha', rfl⟩
    have i₁ : IsInsertion k p (insertAt x' l' a' r' (z ++ y) q)
        (x' ++ ((curlWord a' q).map (Slice.whisker · l' r') ++
          (z ++ ((curlWord a p).map (Slice.whisker · l r) ++ y)))) :=
      ⟨x' ++ ((curlWord a' q).map (Slice.whisker · l' r') ++ z), y, l, r, a, by simp [insertAt],
        hx'.append (pa'.append hz), hy, ha, by simp [insertAt]⟩
    exact ⟨_, _, ⟨x', z ++ y, l', r', a', by simp, hx', hy', ha', rfl⟩, i₁,
      h₂.wordIsotopic hc₁ i₂⟩

/-- An insertion is undone by the opposite one. -/
theorem IsInsertion.exists_undo (h : IsInsertion k p u u') :
    ∃ v, IsInsertion k (!p) u' v ∧ WordIsotopic [] [] v u := by
  obtain ⟨x, y, l, r, a, rfl, hx, hy, ha, rfl⟩ := h
  have pa : IsPath (l ++ a :: r) ((curlWord a p).map (Slice.whisker · l r)) (l ++ a :: r) :=
    (isPath_curlWord (Coupon := NoCoupon κ) a p).whisker l r
  refine ⟨_, ⟨x ++ (curlWord a p).map (Slice.whisker · l r), y, l, r, a, by simp [insertAt],
    hx.append pa, hy, ha, rfl⟩, ?_⟩
  simpa [insertAt] using (wordIsotopic_curlWord_cancel a p).window (x := x) (y := y) (l := l)
    (r := r) (by simpa using hx) (by simpa using hy)

/-- `u'` is isotopic to `u` with the curls `L` put on it. -/
def Charged : List (κ × Bool) → List (Slice κ (NoCoupon κ)) → List (Slice κ (NoCoupon κ)) → Prop
  | [], u, u' => WordIsotopic [] [] u u'
  | e :: L, u, u' => ∃ u₁, IsInsertion e.1 e.2 u u₁ ∧ Charged L u₁ u'

namespace Charged

variable {L M : List (κ × Bool)}

theorem congr_left : ∀ {L : List (κ × Bool)} {u v u' : List (Slice κ (NoCoupon κ))},
    Charged L v u' → ColourConnected v → WordIsotopic [] [] v u → Charged L u u'
  | [], _, _, _, h, _, e => e.symm.trans h
  | _ :: _, _, _, _, ⟨v₁, hi, h⟩, hc, e => by
    obtain ⟨u₁, hi', e'⟩ := hi.exists_of_wordIsotopic hc e
    exact ⟨u₁, hi', congr_left h (hi.colourConnected hc) e'⟩

theorem colourConnected : ∀ {L : List (κ × Bool)} {u u' : List (Slice κ (NoCoupon κ))},
    Charged L u u' → ColourConnected u → ColourConnected u'
  | [], _, _, h, hc => hc.of_plainIsotopic h.plain
  | _ :: _, _, _, ⟨_, hi, h⟩, hc => colourConnected h (hi.colourConnected hc)

theorem trans : ∀ {L : List (κ × Bool)} {u v w : List (Slice κ (NoCoupon κ))},
    Charged L u v → ColourConnected u → Charged M v w → Charged (L ++ M) u w
  | [], _, _, _, h, hc, h' => congr_left h' (hc.of_plainIsotopic h.plain) h.symm
  | _ :: _, _, _, _, ⟨u₁, hi, h⟩, hc, h' => ⟨u₁, hi, trans h (hi.colourConnected hc) h'⟩

theorem symm : ∀ {L : List (κ × Bool)} {u u' : List (Slice κ (NoCoupon κ))},
    Charged L u u' → ColourConnected u → ∃ L', Charged L' u' u
  | [], _, _, h, _ => ⟨[], WordIsotopic.symm h⟩
  | e :: _, _, _, ⟨u₁, hi, h⟩, hc => by
    obtain ⟨L', h'⟩ := symm h (hi.colourConnected hc)
    obtain ⟨v, hi', e'⟩ := hi.exists_undo
    exact ⟨L' ++ [(e.1, !e.2)], trans h' (colourConnected h (hi.colourConnected hc)) ⟨v, hi', e'⟩⟩

theorem perm (hLM : L.Perm M) : ∀ {u u' : List (Slice κ (NoCoupon κ))},
    Charged L u u' → ColourConnected u → Charged M u u' := by
  induction hLM with
  | nil => exact fun h _ => h
  | cons e _ ih =>
    rintro u u' ⟨u₁, hi, h⟩ hc
    exact ⟨u₁, hi, ih h (hi.colourConnected hc)⟩
  | swap e e' L =>
    rintro u u' ⟨u₁, hi, u₂, hi', h⟩ hc
    obtain ⟨v₁, v₂, hj, hj', ev⟩ := hi.exists_swap hi' hc
    exact ⟨v₁, hj, v₂, hj', congr_left h (hi'.colourConnected (hi.colourConnected hc)) ev⟩
  | trans _ _ ih ih' => exact fun h hc => ih' (ih h hc) hc

theorem cancel (h : Charged ((k, p) :: (k, !p) :: L) u u') (hc : ColourConnected u) :
    Charged L u u' := by
  obtain ⟨u₁, hi, u₂, hi', h⟩ := h
  obtain ⟨v, hv, e⟩ := hi.exists_undo
  have hc₁ := hi.colourConnected hc
  exact congr_left h (hi'.colourConnected hc₁) ((hi'.wordIsotopic hc₁ hv).trans e)

/-- The signed number of curls of the colour `k`. -/
def charge [DecidableEq κ] (k : κ) (L : List (κ × Bool)) : ℤ :=
  (L.map fun e => if e.1 = k then (if e.2 then (1 : ℤ) else -1) else 0).sum

theorem selfWrithe_eq [DecidableEq κ] (k : κ) : ∀ {L : List (κ × Bool)}
    {u u' : List (Slice κ (NoCoupon κ))}, Charged L u u' →
      selfWrithe k u' = selfWrithe k u + charge k L
  | [], _, _, h => by simp [charge, WordIsotopic.selfWrithe_eq k h]
  | e :: L, _, _, ⟨u₁, hi, h⟩ => by
    obtain ⟨x, y, l, r, a, rfl, -, -, ha, rfl⟩ := hi
    rw [selfWrithe_eq k h, insertAt, selfWrithe_append, selfWrithe_append, selfWrithe_whisker,
      selfWrithe_curlWord, selfWrithe_append, ha]
    simp only [charge, List.map_cons, List.sum_cons]
    ring

/-- Curls of total charge zero on every colour cancel. -/
theorem wordIsotopic [DecidableEq κ] : ∀ (n : ℕ) {L : List (κ × Bool)}
    {u u' : List (Slice κ (NoCoupon κ))}, L.length = n → Charged L u u' → ColourConnected u →
      (∀ k, charge k L = 0) → WordIsotopic [] [] u u' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro (_ | ⟨⟨k, p⟩, L⟩) u u' hn h hc h0
    · exact h
    have hmem : (k, !p) ∈ L := by
      by_contra hne
      have h0k := h0 k
      simp only [charge, List.map_cons, List.sum_cons, if_true] at h0k
      have hsign : ∀ e ∈ L, e.1 = k → e.2 = p := fun e he ek => by
        rcases Bool.eq_or_eq_not e.2 p with h | h
        · exact h
        · exact absurd (show (k, !p) ∈ L by rw [← ek, ← h]; exact he) hne
      cases p
      · have := List.sum_le_sum (l := L)
          (f := fun e => if e.1 = k then (if e.2 then (1 : ℤ) else -1) else 0) (g := fun _ => 0)
          fun e he => by by_cases ek : e.1 = k <;> simp [ek, hsign e he]
        simp at h0k this
        omega
      · have := List.sum_le_sum (l := L) (f := fun _ => 0)
          (g := fun e => if e.1 = k then (if e.2 then (1 : ℤ) else -1) else 0)
          fun e he => by by_cases ek : e.1 = k <;> simp [ek, hsign e he]
        simp at h0k this
        omega
    obtain ⟨M, hM⟩ : ∃ M, L.Perm ((k, !p) :: M) := by
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
      exact ⟨A ++ B, List.perm_middle⟩
    have h' := (h.perm (hM.cons _) hc).cancel hc
    refine ih M.length ?_ rfl h' hc fun j => ?_
    · have := hM.length_eq
      simp at hn this
      omega
    · have e := h0 j
      simp only [charge, List.map_cons, List.sum_cons] at e
      rw [(hM.map _).sum_eq, List.map_cons, List.sum_cons] at e
      simp only [charge]
      by_cases ek : k = j <;> cases p <;> simp [ek] at e ⊢ <;> omega

end Charged

/-- A plain isotopy from a colour-connected word is an isotopy up to curls. -/
theorem exists_charged (e : PlainIsotopic [] [] u u') (hc : ColourConnected u) :
    ∃ L, Charged L u u' := by
  suffices ∀ d d' : SlicedTangle κ (NoCoupon κ) [] [], LocallyEquivalent PlainMove d d' →
      ColourConnected d.slices → ∃ L, Charged L d.slices d'.slices by
    obtain ⟨h, h', e⟩ := e
    exact this ⟨u, h⟩ ⟨u', h'⟩ e hc
  intro d d' h
  induction h with
  | refl x => exact fun _ => ⟨[], .refl x.isPath⟩
  | symm x y hxy ih =>
    intro hc
    have hx := hc.of_plainIsotopic
      (PlainIsotopic.symm ⟨x.isPath, y.isPath, hxy⟩)
    obtain ⟨L, hL⟩ := ih hx
    exact hL.symm hx
  | trans x y z hxy _ ih ih' =>
    intro hc
    obtain ⟨L, hL⟩ := ih hc
    obtain ⟨M, hM⟩ := ih' (hc.of_plainIsotopic ⟨x.isPath, y.isPath, hxy⟩)
    exact ⟨L ++ M, hL.trans hc hM⟩
  | rel x y hxy =>
    intro hc
    obtain ⟨b, c, v, v', l, r, m, hx, hy⟩ := hxy
    have hpx := x.isPath
    have hpy := y.isPath
    rw [hx] at hpx hc ⊢
    rw [hy] at hpy ⊢
    obtain ⟨S, hb, hx'⟩ := isPath_append_iff.1 hpx
    obtain ⟨T, hvw, hcp⟩ := isPath_append_iff.1 hx'
    obtain ⟨S', hb', hy'⟩ := isPath_append_iff.1 hpy
    obtain ⟨T', hvw', -⟩ := isPath_append_iff.1 hy'
    obtain rfl := hb.tgt_unique hb'
    obtain ⟨s, t, hv, hv', rfl, rfl⟩ := plainMove_window m hvw hvw'
    cases m with
    | turaev m =>
      exact ⟨[], (WordIsotopic.of_move (Or.inl m) hv hv').window hb hcp⟩
    | uncurl a o =>
      obtain ⟨rfl, -, -, rfl⟩ := hv
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.append_nil,
        List.cons_append, List.nil_append] at hb hcp
      have hi : IsInsertion a.1 o (b ++ c) (insertAt b l a r c o) :=
        ⟨b, c, l, r, a, rfl, hb, hcp, rfl, rfl⟩
      obtain ⟨w, hw, e⟩ := hi.exists_undo
      exact ⟨[(a.1, !o)], w, hw, show WordIsotopic [] [] w (b ++ c) from e⟩

variable [DecidableEq κ]

/-- Colour-connected closed words of one plain diagram with the same self-writhes are isotopic as
framed diagrams. -/
theorem wordIsotopic_of_plainIsotopic (e : PlainIsotopic [] [] u u') (hc : ColourConnected u)
    (h : ∀ k, selfWrithe k u = selfWrithe k u') : WordIsotopic [] [] u u' := by
  obtain ⟨L, hL⟩ := exists_charged e hc
  exact hL.wordIsotopic L.length rfl hc fun k => by
    have := hL.selfWrithe_eq k
    have := h k
    omega

end SlicedTangle

end Canon
