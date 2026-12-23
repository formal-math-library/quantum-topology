/-
Comparing two layerings segment by segment.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Fronts

/-!
# Segments of layerings

Two layerings over one polygon are matched for a relation of tetrahedra when exposed sides with the
same triangle have related owners, and related tetrahedra have related neighbours unless they stay
exposed.  Matchings compose along segments.  Two segments between the same triangulations are
matched when every triangle that both touch is touched once by each, as the two ways around a
pentagon.

## Main definitions

* `SpineCalculus.PolygonFlips.Touches`, `IsMatched`.

## Main results

* `SpineCalculus.PolygonFlips.IsMatched.trans`: matchings compose.
* `SpineCalculus.PolygonFlips.IsLaid.isMatched`: segments with the same vertex sets are matched.
* `SpineCalculus.PolygonFlips.IsLaid.isMatched_of_once`: segments that touch common triangles once.
-/

open Finset Function

namespace SpineCalculus.PolygonFlips

variable {Λ Λ' ι : Type*} [DecidableEq ι] {vert : Λ → Fin 4 → ι}
  {nb : Λ × Fin 4 → Λ × Fin 4} {vert' : Λ' → Fin 4 → ι} {nb' : Λ' × Fin 4 → Λ' × Fin 4}
  {F : Finset ι} {B : Set Λ} {B' : Set Λ'} {X Z Y : Set (Λ × Fin 4)}
  {X' Z' Y' : Set (Λ' × Fin 4)}

/-- A member of the list has the triangle among its vertices. -/
def Touches (vert : Λ → Fin 4 → ι) (l : List Λ) (t : Finset ι) : Prop :=
  ∃ L ∈ l, t ⊆ tetVerts vert L

/-- The triangle is among the vertices of one member of the list at most. -/
def TouchesOnce (vert : Λ → Fin 4 → ι) (l : List Λ) (t : Finset ι) : Prop :=
  ∀ L ∈ l, ∀ M ∈ l, t ⊆ tetVerts vert L → t ⊆ tetVerts vert M → L = M

/-- Two layerings, from `X` to `Y` and from `X'` to `Y'`, are matched for the relation `R` along
the pairs `Q` of their members. -/
structure IsMatched (vert : Λ → Fin 4 → ι) (nb : Λ × Fin 4 → Λ × Fin 4)
    (vert' : Λ' → Fin 4 → ι) (nb' : Λ' × Fin 4 → Λ' × Fin 4) (R Q : Λ → Λ' → Prop)
    (X Y : Set (Λ × Fin 4)) (X' Y' : Set (Λ' × Fin 4)) : Prop where
  member : ∀ L L', Q L L' → ∀ b b', sideVerts vert (L, b) = sideVerts vert' (L', b') →
    R (nb (L, b)).1 (nb' (L', b')).1 ∨ ((L, b) ∈ Y ∧ (L', b') ∈ Y')
  exposed : ∀ s ∈ X, ∀ s' ∈ X', sideVerts vert s = sideVerts vert' s' →
    R (nb s).1 (nb' s').1 ∨ (s ∈ Y ∧ s' ∈ Y')
  last : ∀ s ∈ Y, ∀ s' ∈ Y', sideVerts vert s = sideVerts vert' s' → R s.1 s'.1

/-- Matchings compose. -/
theorem IsMatched.trans {R Q Q' : Λ → Λ' → Prop}
    (h : IsMatched vert nb vert' nb' R Q X Z X' Z')
    (h' : IsMatched vert nb vert' nb' R Q' Z Y Z' Y') :
    IsMatched vert nb vert' nb' R (fun L L' => Q L L' ∨ Q' L L') X Y X' Y' where
  member L L' hQ b b' he := by
    obtain hQ | hQ := hQ
    · obtain hR | ⟨hs, hs'⟩ := h.member L L' hQ b b' he
      exacts [.inl hR, h'.exposed _ hs _ hs' he]
    · exact h'.member L L' hQ b b' he
  exposed s hs s' hs' he := by
    obtain hR | ⟨hsZ, hsZ'⟩ := h.exposed s hs s' hs' he
    exacts [.inl hR, h'.exposed _ hsZ _ hsZ' he]
  last := h'.last

namespace IsLaid

/-- A layering splits at every place. -/
theorem append_iff {l₁ l₂ : List Λ} : IsLaid vert nb F X (l₁ ++ l₂) Y ↔
    ∃ Z, IsLaid vert nb F X l₁ Z ∧ IsLaid vert nb F Z l₂ Y := by
  induction l₁ generalizing X with
  | nil => exact ⟨fun h => ⟨X, .nil X, h⟩, fun ⟨Z, h, h'⟩ => by cases h; exact h'⟩
  | cons L l₁ ih =>
    constructor
    · intro h
      cases h with
      | cons hs hs' haa hF h =>
        obtain ⟨Z, h1, h2⟩ := ih.1 h
        exact ⟨Z, .cons hs hs' haa hF h1, h2⟩
    · rintro ⟨Z, h, h'⟩
      cases h with
      | cons hs hs' haa hF h => exact .cons hs hs' haa hF (ih.2 ⟨Z, h, h'⟩)

/-- A side exposed at the end was exposed at the start or is a side of a member. -/
theorem mem_start_or_mem {l : List Λ} (hl : IsLaid vert nb F X l Y) :
    ∀ y ∈ Y, y ∈ X ∨ y.1 ∈ l := by
  induction hl with
  | nil => exact fun y hy => .inl hy
  | cons _ _ _ _ _ ih =>
    intro y hy
    obtain (⟨h, -⟩ | ⟨rfl, -⟩) | h := ih y hy
    exacts [.inl h, .inr List.mem_cons_self, .inr (List.mem_cons_of_mem _ h)]

/-- An exposed side whose triangle is not touched stays exposed. -/
theorem mem_of_not_touches {l : List Λ} (hP : IsPairing vert nb) (hl : IsLaid vert nb F X l Y)
    {s : Λ × Fin 4} (hs : s ∈ X) (hno : ¬ Touches vert l (sideVerts vert s)) : s ∈ Y := by
  induction hl with
  | nil => exact hs
  | @cons X Y L l a a' _ _ _ _ _ ih =>
    refine ih (.inl ⟨hs, ?_⟩) fun ⟨M, hM, hsub⟩ => hno ⟨M, List.mem_cons_of_mem _ hM, hsub⟩
    rintro (rfl | rfl) <;>
      exact hno ⟨L, List.mem_cons_self, (hP.verts_nb _).trans_subset
        (image_subset_image (erase_subset _ _))⟩

/-- Where one member only touches a triangle, its side there is glued to the side exposed at the
start, if that triangle is present then, and is exposed at the end otherwise. -/
theorem of_touchesOnce {l : List Λ} (hP : IsPairing vert nb) (hl : IsLaid vert nb F X l Y)
    {e : ℕ → ι} {n : ℕ} (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {o : ℕ}
    (ht : o + t.leaves ≤ n) (hX : IsFront vert nb F B X (t.tris e o)) {L : Λ} {b : Fin 4}
    (hL : L ∈ l) (honce : TouchesOnce vert l (sideVerts vert (L, b))) :
    (sideVerts vert (L, b) ∈ t.tris e o → nb (L, b) ∈ X) ∧
      (sideVerts vert (L, b) ∉ t.tris e o → (L, b) ∈ Y) := by
  induction hl generalizing B t with
  | nil => simp at hL
  | @cons X Y M l a a' hs hs' haa hF hrest ih =>
    have hflip : ∀ s ∈ t.tris e o, ∀ u ∈ t.tris e o, s ≠ u → 2 ≤ #(s ∩ u) →
        IsFlip (t.tris e o) (flipPair (t.tris e o) s u) := fun s hs u hu hne hc => by
      obtain ⟨t', hr, htt⟩ := exists_rot_of_flipPair he ht hs hu hne hc
      exact htt ▸ hr.isFlip he ht
    obtain ⟨hMB, hnew, hfl, hY⟩ := hX.step hP haa hs hs' hF hflip
    obtain ⟨t', hr, htt⟩ := exists_rot_of_isFlip he ht hfl
    rw [← htt] at hY
    obtain ⟨hnd, hnB, -⟩ := hrest.exists_front hP he (hr.leaves_eq ▸ ht) hY
    obtain rfl | hL' := List.mem_cons.1 hL
    · have hLl : L ∉ l := fun h => hnB L h (.inl rfl)
      refine ⟨fun hA => ?_, fun hA => ?_⟩
      · obtain rfl | rfl := hX.eq_or_eq hP haa hs hs' hF hflip hA <;> assumption
      · refine hrest.mem_of_not_touches hP
          (.inr ⟨rfl, fun (h : b = a) => hA (by rw [h]; exact hX.mem_of_nb_mem hP hs),
            fun (h : b = a') => hA (by rw [h]; exact hX.mem_of_nb_mem hP hs')⟩) ?_
        rintro ⟨M, hM, hsub⟩
        exact hLl (honce L hL M (List.mem_cons_of_mem _ hM)
          (image_subset_image (erase_subset _ _)) hsub ▸ hM)
    · have hne : ∀ d, sideVerts vert (M, d) ≠ sideVerts vert (L, b) := fun d hd => by
        refine hnB L hL' (.inl ?_)
        exact honce L hL M List.mem_cons_self (image_subset_image (erase_subset _ _))
          (hd ▸ image_subset_image (erase_subset _ _))
      obtain ⟨h1, h2⟩ := ih (hr.leaves_eq ▸ ht) hY hL' fun P hP' Q hQ' =>
        honce P (List.mem_cons_of_mem _ hP') Q (List.mem_cons_of_mem _ hQ')
      have hmem : sideVerts vert (L, b) ∈ t'.tris e o ↔ sideVerts vert (L, b) ∈ t.tris e o := by
        have hQ : sideVerts vert (L, b) ∉ (tetVerts vert M).powersetCard 3 := fun h => by
          obtain ⟨d, hd⟩ := (mem_powersetCard_tetVerts (hP.injective M)).1 h
          exact hne d hd
        simp [htt, flipAcross, hQ]
      refine ⟨fun hA => ?_, fun hA => h2 fun h => hA (hmem.1 h)⟩
      obtain ⟨h, -⟩ | ⟨h, -⟩ := h1 (hmem.2 hA)
      · exact h
      · refine absurd ?_ (hne (nb (L, b)).2)
        rw [← hP.verts_nb (L, b)]
        exact congrArg (sideVerts vert) (Prod.ext h.symm rfl)

/-- An exposed side whose triangle is touched once is covered. -/
theorem nb_mem_of_touchesOnce {l : List Λ} (hP : IsPairing vert nb) (hl : IsLaid vert nb F X l Y)
    {e : ℕ → ι} {n : ℕ} (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {o : ℕ}
    (ht : o + t.leaves ≤ n) (hX : IsFront vert nb F B X (t.tris e o)) {s : Λ × Fin 4}
    (hs : s ∈ X) (hto : Touches vert l (sideVerts vert s))
    (honce : TouchesOnce vert l (sideVerts vert s)) : (nb s).1 ∈ l ∧ s ∉ Y := by
  obtain ⟨L, hL, hsub⟩ := hto
  obtain ⟨b, hb⟩ := (mem_powersetCard_tetVerts (hP.injective L)).1
    (mem_powersetCard.2 ⟨hsub, card_sideVerts (hP.injective s.1)⟩)
  have hA : sideVerts vert (L, b) ∈ t.tris e o := by
    rw [hb, ← mem_coe, ← hX.image_eq]
    exact Set.mem_image_of_mem _ hs
  have honce' : TouchesOnce vert l (sideVerts vert (L, b)) := by rw [hb]; exact honce
  have hsnb : s = nb (L, b) := hX.injOn hs ((hl.of_touchesOnce hP he ht hX hL honce').1 hA)
    (by rw [hP.verts_nb, hb])
  have h1 : (nb s).1 = L := by rw [hsnb, hP.nb_nb]
  obtain ⟨-, -, -, u, -, -, hY⟩ := hl.exists_front hP he ht hX
  exact ⟨h1 ▸ hL, fun hsY => hY.nb_notMem s hsY (.inr (h1.symm ▸ hL))⟩

variable {e : ℕ → ι} {n o : ℕ} {t : PolygonTree} {R : Λ → Λ' → Prop} {l : List Λ} {l' : List Λ'}
  (hP : IsPairing vert nb) (hP' : IsPairing vert' nb') (hl : IsLaid vert nb F X l Y)
  (hl' : IsLaid vert' nb' F X' l' Y') (he : Set.InjOn e (Set.Iic n)) (ht : o + t.leaves ≤ n)
  (hX : IsFront vert nb F B X (t.tris e o)) (hX' : IsFront vert' nb' F B' X' (t.tris e o))
  (hstart : ∀ s ∈ X, ∀ s' ∈ X', sideVerts vert s = sideVerts vert' s' → R s.1 s'.1)
include hP hP' hl hl' he ht hX hX' hstart

/-- Segments with the same vertex sets are matched. -/
theorem isMatched (hsame : l.map (tetVerts vert) = l'.map (tetVerts vert'))
    (hR : ∀ p ∈ l.zip l', R p.1 p.2) :
    IsMatched vert nb vert' nb' R (fun L L' => (L, L') ∈ l.zip l') X Y X' Y' := by
  obtain ⟨h1, h2, h3⟩ := hl.matched hP hP' R hl' he ht hX hX' hsame hstart hR
  exact ⟨fun L L' h b b' he => h1 (L, L') h b b' he, h2, h3⟩

/-- Segments are matched along all pairs of members when, of the triangles present at the start,
they touch the same ones, and a triangle that both touch is touched once by each. -/
theorem isMatched_of_once (hR : ∀ L ∈ l, ∀ L' ∈ l', R L L')
    (hsync : ∀ T ∈ t.tris e o, Touches vert l T ↔ Touches vert' l' T)
    (honce : ∀ T, #(T) = 3 → Touches vert l T → Touches vert' l' T →
      TouchesOnce vert l T ∧ TouchesOnce vert' l' T) :
    IsMatched vert nb vert' nb' R (fun L L' => L ∈ l ∧ L' ∈ l') X Y X' Y' where
  member L L' hQ b b' heq := by
    obtain ⟨ho, ho'⟩ := honce _ (card_sideVerts (s := (L, b)) (hP.injective L))
      ⟨L, hQ.1, image_subset_image (erase_subset _ _)⟩
      ⟨L', hQ.2, heq ▸ image_subset_image (erase_subset _ _)⟩
    obtain ⟨h1, h2⟩ := hl.of_touchesOnce hP he ht hX hQ.1 ho
    obtain ⟨h1', h2'⟩ := hl'.of_touchesOnce hP' he ht hX' hQ.2 (heq ▸ ho')
    by_cases hA : sideVerts vert (L, b) ∈ t.tris e o
    · exact .inl (hstart _ (h1 hA) _ (h1' (heq ▸ hA))
        (by rw [hP.verts_nb, hP'.verts_nb, heq]))
    · exact .inr ⟨h2 hA, h2' (heq ▸ hA)⟩
  exposed s hs s' hs' heq := by
    have hA : sideVerts vert s ∈ t.tris e o := by
      rw [← mem_coe, ← hX.image_eq]
      exact Set.mem_image_of_mem _ hs
    by_cases hto : Touches vert l (sideVerts vert s)
    · have hto' := (hsync _ hA).1 hto
      obtain ⟨ho, ho'⟩ := honce _ (card_sideVerts (s := s) (hP.injective _)) hto hto'
      exact .inl (hR _ (hl.nb_mem_of_touchesOnce hP he ht hX hs hto ho).1 _
        (hl'.nb_mem_of_touchesOnce hP' he ht hX' hs' (heq ▸ hto') (heq ▸ ho')).1)
    · exact .inr ⟨hl.mem_of_not_touches hP hs hto,
        hl'.mem_of_not_touches hP' hs' fun h => hto ((hsync _ hA).2 (heq.symm ▸ h))⟩
  last y hy y' hy' heq := by
    obtain hyX | hyl := hl.mem_start_or_mem y hy <;>
      obtain hyX' | hyl' := hl'.mem_start_or_mem y' hy'
    · exact hstart y hyX y' hyX' heq
    · have hA : sideVerts vert y ∈ t.tris e o := by
        rw [← mem_coe, ← hX.image_eq]
        exact Set.mem_image_of_mem _ hyX
      have hto' : Touches vert' l' (sideVerts vert y) :=
        ⟨y'.1, hyl', heq ▸ image_subset_image (erase_subset _ _)⟩
      have hto := (hsync _ hA).2 hto'
      exact absurd hy (hl.nb_mem_of_touchesOnce hP he ht hX hyX hto
        (honce _ (card_sideVerts (s := y) (hP.injective _)) hto hto').1).2
    · have hA : sideVerts vert y ∈ t.tris e o := by
        rw [heq, ← mem_coe, ← hX'.image_eq]
        exact Set.mem_image_of_mem _ hyX'
      have hto : Touches vert l (sideVerts vert y) :=
        ⟨y.1, hyl, image_subset_image (erase_subset _ _)⟩
      have hto' := (hsync _ hA).1 hto
      exact absurd hy' (hl'.nb_mem_of_touchesOnce hP' he ht hX' hyX' (heq ▸ hto')
        (heq ▸ (honce _ (card_sideVerts (s := y) (hP.injective _)) hto hto').2)).2
    · exact hR _ hyl _ hyl'

end IsLaid

end SpineCalculus.PolygonFlips
