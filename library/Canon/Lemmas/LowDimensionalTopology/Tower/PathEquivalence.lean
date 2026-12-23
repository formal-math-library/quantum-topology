/-
Maps given by walks that are equivalences of edge path groupoids.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkShortcuts

/-!
# Equivalences of edge paths

A map given by walks is an equivalence of edge paths when a closed path with null image is null,
every path between images is up to moves an image, and every vertex of the target is joined to an
image.  Then it is one to one on paths up to moves.  Equivalences compose, a map with a left
inverse equivalence is one, and so is a map that differs from one by tracks.

## Main definitions

* `LowDimensionalTopology.Tower.IsPathEquivalence`: equivalences of edge paths.

## Main results

* `LowDimensionalTopology.Tower.IsPathEquivalence.injective`: paths with equivalent images are equivalent.
* `LowDimensionalTopology.Tower.IsPathEquivalence.comp`: composition.
* `LowDimensionalTopology.Tower.IsPathEquivalence.of_leftInverse`: maps with a left inverse.
* `LowDimensionalTopology.Tower.IsPathEquivalence.of_tracks`: maps moved along tracks.
* `LowDimensionalTopology.Tower.IsWalkMap.of_tracks`: a map moved along tracks.
-/

namespace LowDimensionalTopology.Tower

variable {U V W : Type*} {G : U → U → U → Prop} {F : V → V → V → Prop} {H : W → W → W → Prop}
  {L A L' A' : ℕ} {f : U → V} {π : U → U → List V}

/-- A map given by walks is an equivalence of edge paths. -/
structure IsPathEquivalence (G : U → U → U → Prop) (F : V → V → V → Prop) (f : U → V)
    (π : U → U → List V) : Prop where
  maps_vertex : ∀ a, G a a a → F (f a) (f a) (f a)
  null : ∀ a B (w : List U), IsTrack G B w a a →
    (∃ n, MovesWithin F n (walkImage f π w) [f a]) → ∃ n, MovesWithin G n w [a]
  preimage : ∀ a b B (v : List V), G a a a → G b b b → IsTrack F B v (f a) (f b) →
    ∃ B' w, IsTrack G B' w a b ∧ ∃ n, MovesWithin F n (walkImage f π w) v
  path_to : ∀ y, F y y y → ∃ a B v, G a a a ∧ IsTrack F B v (f a) y

/-- The edges of a track are edges. -/
theorem IsTrack.edges {B : ℕ} {w : List U} {a b : U} (hG : IsFaceRel G)
    (h : IsTrack G B w a b) : w.IsChain fun x y => G x x y :=
  h.chain.imp fun _ _ e => hG.rot e.1

/-- A path along edges is a track. -/
theorem IsTrack.of_edges {w : List U} {a b : U} (hG : IsFaceRel G) (ha : w.head? = some a)
    (hb : w.getLast? = some b) (hc : w.IsChain fun x y => G x x y) :
    IsTrack G w.length w a b :=
  ⟨ha, hb, hc.imp fun _ _ e => IsWalkMap.track_step hG e, le_rfl⟩

/-- The image of a track is a track. -/
theorem IsTrack.image {B : ℕ} {w : List U} {a b : U} (hG : IsFaceRel G) (hF : IsFaceRel F)
    (h : IsWalkMap G F L A f π) (hw : IsTrack G B w a b) :
    IsTrack F (L * B + 1) (walkImage f π w) (f a) (f b) :=
  h.isTrack_walkImage hF hw.head hw.last (hw.edges hG) hw.length_le

/-- Paths are conjugated in a row. -/
theorem MovesWithin.conjugate_join {B : ℕ} {p q r P Q : List V} {b b' : V}
    (hq : IsTrack F B q b' b) (hP : P.getLast? = some b) (hQ : Q.head? = some b) :
    MovesWithin F (2 * B + 3) ((p ++ P ++ q.reverse) ++ (q ++ Q ++ r.reverse).tail)
      (p ++ (P ++ Q.tail) ++ r.reverse) := by
  obtain ⟨P, rfl⟩ := exists_eq_concat hP
  obtain ⟨Q, rfl⟩ := exists_eq_cons hQ
  obtain ⟨t, ht⟩ := exists_eq_cons hq.head
  have e₁ : MovesWithin F 1 ((p ++ (P ++ [b]) ++ q.reverse) ++ (q ++ b :: Q ++ r.reverse).tail)
      ((p ++ (P ++ [b])) ++ (q.reverse ++ q) ++ (b :: Q ++ r.reverse)) := by
    have h := MovesWithin.repeat_join (F := F) (w := p ++ (P ++ [b]) ++ q.reverse) (b := b')
      (by rw [List.getLast?_append, hq.reverse.last]; rfl) (t ++ (b :: Q ++ r.reverse))
    simpa [ht, List.append_assoc] using h
  have e₂ : MovesWithin F (2 * B) ((p ++ (P ++ [b])) ++ (q.reverse ++ q) ++ (b :: Q ++ r.reverse))
      ((p ++ (P ++ [b])) ++ [b] ++ (b :: Q ++ r.reverse)) :=
    hq.moves_reverse_append.congr _ _
  have e₃ : MovesWithin F 2 ((p ++ (P ++ [b])) ++ [b] ++ (b :: Q ++ r.reverse))
      (p ++ (P ++ [b] ++ Q) ++ r.reverse) := by
    have h₁ := MovesWithin.of_move
      (PathMove.repeated (F := F) (p ++ P) (b :: (Q ++ r.reverse)) b)
    have h₂ := MovesWithin.of_move (PathMove.repeated (F := F) (p ++ P) (Q ++ r.reverse) b)
    simpa [List.append_assoc] using h₁.trans h₂
  exact ((e₁.trans e₂).trans e₃).mono (by omega)

/-- **Moving along tracks.**  Walks near the conjugates of the walks of a map along tracks give a
map. -/
theorem IsWalkMap.of_tracks (hG : IsFaceRel G) (h : IsWalkMap G F L A f π) {f' : U → V}
    {τ : U → List V} {π' : U → U → List V} {B K : ℕ}
    (hτ : ∀ a, IsTrack F B (τ a) (f' a) (f a)) (hself : ∀ a, π' a a = [f' a])
    (hends : ∀ a b, (π' a b).head? = some (f' a) ∧ (π' a b).getLast? = some (f' b))
    (hwalk : ∀ a b, G a a b → (π' a b).IsChain (fun x y => F x x y) ∧ (π' a b).length ≤ L' + 1)
    (hnear : ∀ a b, G a a b → MovesWithin F K (π' a b) (τ a ++ π a b ++ (τ b).reverse)) :
    IsWalkMap G F L' (A + 3 * K + 2 * B + 3) f' π' := by
  refine ⟨hself, hends, hwalk, fun a b c habc => ?_⟩
  have hab := hG.dup habc
  have hbc := hG.dup (hG.rot (hG.swap habc))
  have hac := hG.dup (hG.rot habc)
  obtain ⟨P, hP⟩ := exists_eq_concat (hends a b).2
  obtain ⟨Q, hQ⟩ := exists_eq_cons (hends b c).1
  obtain ⟨R, hR⟩ := exists_eq_cons (hτ b).head
  have e₁ : MovesWithin F (2 * K) (π' a b ++ (π' b c).tail)
      ((τ a ++ π a b ++ (τ b).reverse) ++ (τ b ++ π b c ++ (τ c).reverse).tail) := by
    obtain ⟨S, hS⟩ := exists_eq_concat (w := τ a ++ π a b ++ (τ b).reverse) (a := f' b)
      (by rw [List.getLast?_append, (hτ b).reverse.last]; rfl)
    obtain ⟨T, hT⟩ := exists_eq_cons (w := τ b ++ π b c ++ (τ c).reverse) (a := f' b)
      (by simp [List.head?_append, (hτ b).head])
    have h₁ := (hnear a b hab).append_right Q
    have h₂ := (hnear b c hbc).congr S []
    rw [hQ, hS] at *
    rw [hT] at h₂ ⊢
    simp only [List.tail_cons, List.append_assoc, List.append_nil, List.singleton_append] at h₁ h₂ ⊢
    exact (h₁.trans h₂).mono (by omega)
  have e₂ := (MovesWithin.conjugate_join (F := F) (p := τ a) (r := τ c) (P := π a b) (Q := π b c)
    (hτ b) (h.ends a b).2 (h.ends b c).1)
  have e₃ := ((h.face a b c habc).congr (τ a) (τ c).reverse).trans (hnear a c hac).symm
  exact ((e₁.trans e₂).trans e₃).mono (by omega)

/-- A map moved along tracks takes paths to the conjugated paths. -/
theorem IsWalkMap.image_of_tracks (hG : IsFaceRel G) (h : IsWalkMap G F L A f π) {f' : U → V}
    {τ : U → List V} {π' : U → U → List V} {B K : ℕ} (h' : IsWalkMap G F L' A' f' π')
    (hτ : ∀ a, IsTrack F B (τ a) (f' a) (f a))
    (hnear : ∀ a b, G a a b → MovesWithin F K (π' a b) (τ a ++ π a b ++ (τ b).reverse)) :
    ∀ {C : ℕ} {w : List U} {a b : U}, IsTrack G C w a b →
      ∃ n, MovesWithin F n (walkImage f' π' w) (τ a ++ walkImage f π w ++ (τ b).reverse)
  | _, [], _, _, hw => by simpa using hw.head
  | _, [x], a, b, hw => by
    obtain rfl : x = a := by simpa using hw.head
    obtain rfl : x = b := by simpa using hw.last
    refine ⟨2 * B + 1, ?_⟩
    simp only [walkImage]
    have h₁ := (hτ x).moves_append_reverse.symm
    have h₂ := MovesWithin.repeat_join (F := F) (hτ x).last (τ x).reverse
    simpa [List.append_assoc] using h₁.trans h₂
  | C, x :: y :: w, a, b, hw => by
    obtain rfl : x = a := by simpa using hw.head
    obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.1 hw.chain
    obtain ⟨n, hn⟩ := image_of_tracks hG h h' hτ hnear (C := C) (w := y :: w) (a := y) (b := b)
      ⟨rfl, by simpa [List.getLast?_cons_cons] using hw.last, hc,
        (Nat.le_succ _).trans hw.length_le⟩
    obtain ⟨p, hp⟩ := exists_eq_cons (h'.head?_walkImage y w)
    obtain ⟨S, hS⟩ := exists_eq_concat (w := τ x ++ π x y ++ (τ y).reverse) (a := f' y)
      (by rw [List.getLast?_append, (hτ y).reverse.last]; rfl)
    obtain ⟨R, hR⟩ := exists_eq_cons (hτ y).head
    have e₁ := (hnear x y (hG.rot hxy.1)).append_right p
    have e₂ := hn.congr S []
    have e₃ := (MovesWithin.conjugate_join (F := F) (p := τ x) (r := τ b) (P := π x y)
      (Q := walkImage f π (y :: w)) (hτ y) (h.ends x y).2 (h.head?_walkImage y w))
    refine ⟨K + n + (2 * B + 3), ?_⟩
    rw [walkImage, hp, List.tail_cons, walkImage]
    rw [hp] at e₂
    rw [hS] at e₁ e₃
    rw [hR] at e₂ e₃
    simp only [List.cons_append, List.tail_cons, List.append_assoc, List.append_nil] at e₁ e₂ e₃ ⊢
    exact (e₁.trans e₂).trans e₃

/-- The image under a composed map. -/
theorem IsWalkMap.walkImage_comp (h : IsWalkMap G F L A f π) {g : V → W} {ρ : V → V → List W}
    (h' : IsWalkMap F H L' A' g ρ) : ∀ w : List U,
      walkImage (g ∘ f) (fun a b => walkImage g ρ (π a b)) w = walkImage g ρ (walkImage f π w)
  | [] => rfl
  | [a] => rfl
  | a :: b :: w => by
    obtain ⟨p, hp⟩ := exists_eq_concat (h.ends a b).2
    obtain ⟨t, ht⟩ := exists_eq_cons (h.head?_walkImage b w)
    rw [walkImage, walkImage_comp h h' (b :: w), walkImage, ht, hp, List.tail_cons,
      List.append_assoc, List.singleton_append, h'.walkImage_append p (f b) t]

/-- Walks on edges that move to the edges give images that move to the paths. -/
theorem exists_movesWithin_walkImage_id {σ : U → U → List U} {g : U → U}
    (hg : ∀ a, G a a a → g a = a)
    (hσ : ∀ a b, G a a b → ∃ n, MovesWithin G n (σ a b) [a, b]) (hG : IsFaceRel G) :
    ∀ {C : ℕ} {w : List U} {a b : U}, G a a a → IsTrack G C w a b →
      ∃ n, MovesWithin G n (walkImage g σ w) w
  | _, [], _, _, _, hw => by simpa using hw.head
  | _, [x], a, b, ha, hw => by
    obtain rfl : x = a := by simpa using hw.head
    exact ⟨0, by rw [walkImage, hg x ha]; exact .refl _ _⟩
  | C, x :: y :: w, a, b, ha, hw => by
    obtain rfl : x = a := by simpa using hw.head
    obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.1 hw.chain
    obtain ⟨n, hn⟩ := exists_movesWithin_walkImage_id hg hσ hG (C := C) (w := y :: w) (a := y)
      (b := b) (hG.dup (hG.dup (hG.swap hxy.1)))
      ⟨rfl, by simpa [List.getLast?_cons_cons] using hw.last, hc,
        (Nat.le_succ _).trans hw.length_le⟩
    obtain ⟨m, hm⟩ := hσ x y (hG.rot hxy.1)
    obtain ⟨p, hp⟩ := exists_eq_cons (hn.head?_eq.trans (rfl : (y :: w).head? = some y))
    refine ⟨m + n, ?_⟩
    rw [walkImage, hp, List.tail_cons]
    rw [hp] at hn
    have e₂ := hn.congr [x] []
    simp only [List.singleton_append, List.append_nil] at e₂
    exact (by simpa using hm.append_right p : MovesWithin G m (σ x y ++ p) (x :: y :: p)).trans e₂

namespace IsPathEquivalence

variable (hG : IsFaceRel G) (hF : IsFaceRel F)
include hG hF

omit hG hF in
/-- **Paths with equivalent images are equivalent.** -/
theorem injective (e : IsPathEquivalence G F f π) (h : IsWalkMap G F L A f π) {B B' : ℕ}
    {u v : List U} {a b : U} (hb : G b b b) (hu : IsTrack G B u a b) (hv : IsTrack G B' v a b)
    (hm : ∃ n, MovesWithin F n (walkImage f π u) (walkImage f π v)) :
    ∃ n, MovesWithin G n u v := by
  obtain ⟨n, hn⟩ := hm
  have hjoin : ∀ {C : ℕ} {z : List U}, IsTrack G C z a b → walkImage f π (z ++ v.reverse) =
      walkImage f π z ++ (walkImage f π v.reverse).tail := fun hz => by
    rw [h.walkImage_join hz.last hv.reverse.head, h.self]
    rfl
  obtain ⟨k, hk⟩ := e.null a _ _ (hu.append hv.reverse hb)
    ⟨n + 2 * B' * A, by
      have h₂ := h.movesWithin hv.moves_append_reverse
      rw [hjoin hv] at h₂
      rw [hjoin hu]
      exact (hn.append_right _).trans h₂⟩
  obtain ⟨t, ht⟩ := exists_eq_cons hv.head
  have h₁ := MovesWithin.repeat_last (F := G) hu.last
  have h₂ := (hv.moves_reverse_append.symm).congr u []
  have h₃ := hk.append_right v
  have h₄ : MovesWithin G 1 ([a] ++ v) v := by
    rw [ht]
    exact MovesWithin.of_move (.repeated [] t a)
  simp only [List.append_nil, List.append_assoc] at h₂ h₃
  exact ⟨_, ((h₁.trans h₂).trans h₃).trans h₄⟩

/-- **Equivalences compose.** -/
theorem comp (hH : IsFaceRel H) (e : IsPathEquivalence G F f π) (h : IsWalkMap G F L A f π)
    {g : V → W} {ρ : V → V → List W} (e' : IsPathEquivalence F H g ρ)
    (h' : IsWalkMap F H L' A' g ρ) :
    IsPathEquivalence G H (g ∘ f) fun a b => walkImage g ρ (π a b) := by
  refine ⟨fun a ha => e'.maps_vertex _ (e.maps_vertex a ha), fun a B w hw hn => ?_,
    fun a b B v ha hb hv => ?_, fun y hy => ?_⟩
  · rw [h.walkImage_comp h' w] at hn
    exact e.null a B w hw (e'.null _ _ _ (hw.image hG hF h) hn)
  · obtain ⟨B₁, u, hu, m, hm⟩ := e'.preimage _ _ B v (e.maps_vertex a ha) (e.maps_vertex b hb) hv
    obtain ⟨B₂, w, hw, k, hk⟩ := e.preimage a b B₁ u ha hb hu
    exact ⟨B₂, w, hw, k * A' + m, by rw [h.walkImage_comp h' w]; exact (h'.movesWithin hk).trans hm⟩
  · obtain ⟨b, B, v, hb, hv⟩ := e'.path_to y hy
    obtain ⟨a, B₁, u, ha, hu⟩ := e.path_to b hb
    exact ⟨a, _, _, ha, (hu.image hF hH h').append hv (e'.maps_vertex b hb)⟩

/-- **A map with a left inverse equivalence is an equivalence.** -/
theorem of_leftInverse {g : V → U} {ρ : V → V → List U} (h : IsWalkMap G F L A f π)
    (e : IsPathEquivalence F G g ρ) (h' : IsWalkMap F G L' A' g ρ)
    (hmaps : ∀ a, G a a a → F (f a) (f a) (f a)) (hid : ∀ a, G a a a → g (f a) = a)
    (hedge : ∀ a b, G a a b → ∃ n, MovesWithin G n (walkImage g ρ (π a b)) [a, b]) :
    IsPathEquivalence G F f π := by
  have hback : ∀ {C : ℕ} {w : List U} {a b : U}, G a a a → IsTrack G C w a b →
      ∃ n, MovesWithin G n (walkImage g ρ (walkImage f π w)) w := fun ha hw => by
    rw [← h.walkImage_comp h']
    exact exists_movesWithin_walkImage_id hid hedge hG ha hw
  refine ⟨hmaps, fun a B w hw ⟨n, hn⟩ => ?_, fun a b B v ha hb hv => ?_, fun y hy => ?_⟩
  · cases w with
    | nil => simpa using hw.head
    | cons x w =>
      obtain rfl : x = a := by simpa using hw.head
      cases w with
      | nil => exact ⟨0, .refl _ _⟩
      | cons z w =>
        have ha : G x x x := by
          have hz := hG.rot (List.isChain_cons_cons.1 hw.chain).1.1
          exact hG.dup hz
        obtain ⟨m, hm⟩ := hback ha hw
        have h₂ := h'.movesWithin hn
        rw [walkImage, hid x ha] at h₂
        exact ⟨_, hm.symm.trans h₂⟩
  · have hu := hv.image hF hG h'
    rw [hid a ha, hid b hb] at hu
    obtain ⟨m, hm⟩ := hback ha hu
    exact ⟨_, _, hu, e.injective h' (hmaps b hb) (hu.image hG hF h) hv ⟨m, hm⟩⟩
  · have hgy := e.maps_vertex y hy
    have hpath : IsTrack G 1 [g y] (g (f (g y))) (g y) := by
      rw [hid _ hgy]
      exact IsTrack.refl _
    obtain ⟨B, w, hw, -⟩ := e.preimage (f (g y)) y 1 [g y] (hmaps _ hgy) hy hpath
    exact ⟨g y, B, w, hgy, hw⟩

/-- **A map that differs from an equivalence by tracks is one.** -/
theorem of_tracks (e : IsPathEquivalence G F f π) (h : IsWalkMap G F L A f π) {f' : U → V}
    {τ : U → List V} {π' : U → U → List V} {B K : ℕ} (h' : IsWalkMap G F L' A' f' π')
    (hτ : ∀ a, IsTrack F B (τ a) (f' a) (f a)) (hmaps : ∀ a, G a a a → F (f' a) (f' a) (f' a))
    (hnear : ∀ a b, G a a b → MovesWithin F K (π' a b) (τ a ++ π a b ++ (τ b).reverse)) :
    IsPathEquivalence G F f' π' := by
  have himage := fun {C : ℕ} {w : List U} {a b : U} (hw : IsTrack G C w a b) =>
    IsWalkMap.image_of_tracks hG h h' hτ hnear hw
  refine ⟨hmaps, fun a C w hw ⟨n, hn⟩ => ?_, fun a b C v ha hb hv => ?_, fun y hy => ?_⟩
  · obtain ⟨m, hm⟩ := himage hw
    refine e.null a C w hw ⟨m + n + 6 * B + 3, ?_⟩
    obtain ⟨p, hp⟩ := exists_eq_cons (hw.image hG hF h).head
    obtain ⟨t, ht⟩ := exists_eq_cons (hτ a).head
    have h₁ : MovesWithin F 1 (walkImage f π w)
        ([f a] ++ walkImage f π w) := by
      rw [hp]
      exact (MovesWithin.of_move (PathMove.repeated (F := F) [] p (f a))).symm
    have h₁' : MovesWithin F 1 ([f a] ++ walkImage f π w)
        ([f a] ++ walkImage f π w ++ [f a]) := by
      refine MovesWithin.repeat_last ?_
      rw [List.getLast?_append, (hw.image hG hF h).last]
      rfl
    have h₂ := ((hτ a).moves_reverse_append.symm).append_right (walkImage f π w ++ [f a])
    have h₃ := ((hτ a).moves_reverse_append.symm).append_left
      ((τ a).reverse ++ τ a ++ walkImage f π w)
    have h₄ := (hm.symm.trans hn).congr (τ a).reverse (τ a)
    have h₅ : MovesWithin F 1 ((τ a).reverse ++ [f' a] ++ τ a) ((τ a).reverse ++ τ a) := by
      rw [ht]
      simpa [List.append_assoc] using MovesWithin.of_move
        (PathMove.repeated (F := F) ((f' a :: t).reverse) t (f' a))
    have h₆ := (hτ a).moves_reverse_append
    simp only [List.append_assoc] at h₁' h₂ h₃ h₄ h₅ h₆
    have h₇ := h₁.trans h₁'
    have h₈ := h₇.trans h₂
    have h₉ := (h₈.trans h₃).trans h₄
    exact ((h₉.trans h₅).trans h₆).mono (by omega)
  · obtain ⟨C', w, hw, m, hm⟩ := e.preimage a b _ _ ha hb
      (((hτ a).reverse.append hv (hmaps a ha)).append (hτ b) (hmaps b hb))
    obtain ⟨k, hk⟩ := himage hw
    refine ⟨C', w, hw, k + (m + (2 * B + (2 * B + (1 + 1)))), hk.trans ?_⟩
    obtain ⟨p, hp⟩ := exists_eq_cons hv.head
    have h₁ := hm.congr (τ a) (τ b).reverse
    have h₂ := (hτ a).moves_append_reverse.congr [] (v ++ (τ b ++ (τ b).reverse))
    have h₃ := (hτ b).moves_append_reverse.congr ([f' a] ++ v) []
    have h₄ : MovesWithin F 1 ([f' a] ++ v ++ [f' b]) (v ++ [f' b]) := by
      rw [hp]
      exact MovesWithin.of_move (.repeated [] (p ++ [f' b]) (f' a))
    have h₅ : MovesWithin F 1 (v ++ [f' b]) v := (MovesWithin.repeat_last hv.last).symm
    simp only [List.append_assoc, List.nil_append, List.append_nil] at h₁ h₂ h₃ h₄ h₅ ⊢
    exact (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))).mono (by omega)
  · obtain ⟨a, C, v, ha, hv⟩ := e.path_to y hy
    exact ⟨a, _, _, ha, (hτ a).append hv (e.maps_vertex a ha)⟩

end IsPathEquivalence

end LowDimensionalTopology.Tower
