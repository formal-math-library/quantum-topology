/-
Walk maps through a retraction of vertices and off standing faces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.MoveClasses
import Canon.Lemmas.LowDimensionalTopology.Tower.PathEquivalence
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitMap
import Canon.Lemmas.LowDimensionalTopology.Tower.StillFaces

/-!
# Retracted faces

When the faces are those triples whose retractions are faces, a map by walks and an equivalence
of edge paths are read through the retraction.  A path of standing faces from a used vertex is
one of faces.

## Main results

* `LowDimensionalTopology.Tower.IsPathEquivalence.of_retract`: maps through a retraction.
* `LowDimensionalTopology.Tower.IsTrack.of_stillFaces`, `LowDimensionalTopology.Tower.IsWalkMap.of_stillFaces`,
  `LowDimensionalTopology.Tower.IsWalkMap.of_stillFaces_off`: standing faces forgotten.
* `LowDimensionalTopology.Tower.IsWalkMap.moves_of_clique`: images of walks in a filled set.

This file contains auxiliary lemmas only.
-/

namespace LowDimensionalTopology.Tower

variable {U V : Type*} {G G' : U → U → U → Prop} {F : V → V → V → Prop} {X : V → V → Prop}
  {L A B : ℕ} {f : U → V} {π : U → U → List V}

/-- A path of standing faces from a used vertex is one of faces. -/
theorem IsFaceRel.chain_of_stillFaces (hF : IsFaceRel F) :
    ∀ {w : List V} {a : V}, w.head? = some a → F a a a →
      (w.IsChain fun x y => stillFaces F x x y) →
      w.IsChain (fun x y => F x x y) ∧ ∀ y ∈ w, F y y y
  | [], _, ha, _, _ => by simp at ha
  | [x], a, ha, hused, _ => by
    obtain rfl : x = a := by simpa using ha
    exact ⟨List.isChain_singleton _, by simpa using hused⟩
  | x :: y :: w, a, ha, hused, hw => by
    obtain rfl : x = a := by simpa using ha
    obtain ⟨hxy, hyw⟩ := List.isChain_cons_cons.1 hw
    have hxy' : F x x y := hxy.elim id fun e => e.2 ▸ hused
    obtain ⟨h₁, h₂⟩ := IsFaceRel.chain_of_stillFaces hF (w := y :: w) rfl
      (hF.dup (hF.dup (hF.swap (hF.rot hxy')))) hyw
    exact ⟨List.isChain_cons_cons.2 ⟨hxy', h₁⟩, List.forall_mem_cons.2 ⟨hused, h₂⟩⟩

/-- The image of a path through a map of vertices. -/
theorem walkImage_map (r : U → U) : ∀ w : List U,
    walkImage (f ∘ r) (fun a b => π (r a) (r b)) w = walkImage f π (w.map r)
  | [] => rfl
  | [a] => rfl
  | a :: b :: w => by
    show π (r a) (r b) ++ (walkImage _ _ (b :: w)).tail = _
    rw [walkImage_map r (b :: w)]
    rfl

/-- **Maps through a retraction.**  If the faces are the triples whose retractions are faces, an
equivalence of edge paths is one through the retraction. -/
theorem IsPathEquivalence.of_retract (hG' : IsFaceRel G')
    (e : IsPathEquivalence G' F f π) (h : IsWalkMap G' F L A f π) {r : U → U}
    (hr : ∀ a b c, G a b c ↔ G' (r a) (r b) (r c)) (hidem : ∀ a, r (r a) = r a)
    (hfix : ∀ a, G' a a a → r a = a) :
    IsWalkMap G F L A (f ∘ r) (fun a b => π (r a) (r b)) ∧
      IsPathEquivalence G F (f ∘ r) fun a b => π (r a) (r b) := by
  have hwalk : IsWalkMap G F L A (f ∘ r) fun a b => π (r a) (r b) :=
    ⟨fun a => h.self _, fun a b => h.ends _ _, fun a b hab => h.walk _ _ ((hr _ _ _).1 hab),
      fun a b c habc => h.face _ _ _ ((hr _ _ _).1 habc)⟩
  -- the faces of the retraction are faces
  have hused : ∀ {a b c}, G' a b c → G' a a a ∧ G' b b b ∧ G' c c c := fun {a b c} habc =>
    ⟨hG'.dup (hG'.dup habc), hG'.dup (hG'.dup (hG'.swap habc)),
      hG'.dup (hG'.dup (hG'.swap (hG'.rot habc)))⟩
  have hsub : ∀ a b c, G' a b c → G a b c := fun a b c habc => by
    obtain ⟨ha, hb, hc⟩ := hused habc
    rw [hr, hfix a ha, hfix b hb, hfix c hc]
    exact habc
  have hmoves : ∀ {n : ℕ} {w w' : List U}, MovesWithin G' n w w' → MovesWithin G n w w' :=
    fun hm => by simpa using MovesWithin.map (g := id) hsub hm
  -- a path slides onto its retraction
  have hslide : ∀ (w : List U) (a b : U), (a :: w).getLast? = some b →
      (a :: w).IsChain (fun x y => G x y x ∧ G y x y) →
      ∃ n, MovesWithin G n (r a :: a :: w) ((a :: w).map r ++ [b]) := by
    intro w
    induction w with
    | nil =>
      intro a b hb _
      obtain rfl : a = b := by simpa using hb
      exact ⟨0, .refl _ _⟩
    | cons c w ih =>
      intro a b hb hc
      obtain ⟨⟨hac, -⟩, hcw⟩ := List.isChain_cons_cons.1 hc
      obtain ⟨n, hn⟩ := ih c b (by simpa [List.getLast?_cons_cons] using hb) hcw
      have hG'ac : G' (r a) (r a) (r c) := hG'.rot ((hr _ _ _).1 hac)
      have h₁ : MovesWithin G 1 (r a :: a :: c :: w) (r a :: c :: w) :=
        .of_move (PathMove.face [] w (r a) a c (by rwa [hr, hidem]))
      have h₂ : MovesWithin G 1 (r a :: r c :: c :: w) (r a :: c :: w) :=
        .of_move (PathMove.face [] w (r a) (r c) c (by
          rw [hr, hidem, hidem]
          exact hG'.swap (hG'.rot (hG'.dup (hG'.swap (hG'.rot hG'ac))))))
      have h₃ := hn.congr [r a] []
      simp only [List.singleton_append, List.append_nil] at h₃
      exact ⟨1 + 1 + n, (h₁.trans h₂.symm).trans (by simpa using h₃)⟩
  refine ⟨hwalk, fun a ha => e.maps_vertex _ ((hr _ _ _).1 ha), fun a C w hw hn => ?_,
    fun a b C v ha hb hv => ?_, fun y hy => ?_⟩
  · match w, hw with
    | [], hw => simpa using hw.head
    | [x], hw =>
      obtain rfl : x = a := by simpa using hw.head
      exact ⟨0, .refl _ _⟩
    | x :: y :: t, hw =>
      obtain rfl : x = a := by simpa using hw.head
      have hxy : G' (r x) (r y) (r x) := (hr _ _ _).1 (List.isChain_cons_cons.1 hw.chain).1.1
      have hx : G' (r x) (r x) (r x) := (hused hxy).1
      have hxr : G x (r x) x := by rwa [hr, hidem]
      obtain ⟨m, hm⟩ := hslide (y :: t) x x hw.last hw.chain
      have htrack : IsTrack G' C ((x :: y :: t).map r) (r x) (r x) :=
        ⟨rfl, by rw [List.getLast?_map, hw.last]; rfl,
          (List.isChain_map r).2 (hw.chain.imp fun u v huv =>
            ⟨(hr _ _ _).1 huv.1, (hr _ _ _).1 huv.2⟩), by simpa using hw.length_le⟩
      rw [walkImage_map] at hn
      obtain ⟨k, hk⟩ := e.null (r x) C _ htrack hn
      have h₁ : MovesWithin G 2 (x :: y :: t) (x :: r x :: x :: y :: t) :=
        (MovesWithin.of_move (PathMove.repeated (F := G) [] (y :: t) x)).symm.trans
          (MovesWithin.of_move (PathMove.face [] (y :: t) x (r x) x hxr)).symm
      have h₂ := hm.congr [x] []
      have h₃ := (hmoves hk).congr [x] [x]
      have h₄ : MovesWithin G 2 [x, r x, x] [x] :=
        (MovesWithin.of_move (PathMove.face [] [] x (r x) x hxr)).trans
          (MovesWithin.of_move (PathMove.repeated (F := G) [] [] x))
      simp only [List.append_nil, List.append_assoc, List.cons_append] at h₂ h₃
      exact ⟨_, (h₁.trans (h₂.trans h₃)).trans h₄⟩
  · have ha' := (hr _ _ _).1 ha
    have hb' := (hr _ _ _).1 hb
    obtain ⟨C', w, hw, n, hn⟩ := e.preimage (r a) (r b) C v ha' hb' hv
    have hwfix : ∀ u ∈ w, r u = u := fun u hu => hfix u
      ((hG'.chain_of_stillFaces hw.head ha'
        (hw.chain.imp fun x y e => Or.inl (hG'.rot e.1))).2 u hu)
    have hends : ∀ x, G' (r x) (r x) (r x) →
        IsTrack G 2 [x, r x] x (r x) ∧ IsTrack G 2 [r x, x] (r x) x := fun x hx => by
      constructor <;>
        exact ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨⟨by rwa [hr, hidem], by rwa [hr, hidem]⟩,
          List.isChain_singleton _⟩, le_rfl⟩
    have hwG : IsTrack G C' w (r a) (r b) :=
      ⟨hw.head, hw.last, hw.chain.imp fun _ _ e => ⟨hsub _ _ _ e.1, hsub _ _ _ e.2⟩, hw.length_le⟩
    refine ⟨_, _, ((hends a ha').1.append hwG (hsub _ _ _ ha')).append (hends b hb').2
      (hsub _ _ _ hb'), ?_⟩
    obtain ⟨t, ht⟩ := exists_eq_cons hw.head
    obtain ⟨t', ht'⟩ := exists_eq_concat hw.last
    have h₁ : MovesWithin G' 2 ([r a, r a] ++ w) w := by
      rw [ht]
      exact (MovesWithin.of_move (PathMove.repeated (F := G') [] (r a :: t) (r a))).trans
        (MovesWithin.of_move (PathMove.repeated (F := G') [] t (r a)))
    have h₂ : MovesWithin G' 2 (w ++ [r b, r b]) w := by
      rw [ht']
      have e₁ := MovesWithin.of_move (PathMove.repeated (F := G') t' [r b] (r b))
      have e₂ := MovesWithin.of_move (PathMove.repeated (F := G') t' [] (r b))
      simpa [List.append_assoc] using e₁.trans e₂
    have h₁' := h₁.congr [] [r b, r b]
    simp only [List.nil_append] at h₁'
    refine ⟨4 * A + n, (MovesWithin.trans ?_ hn)⟩
    rw [walkImage_map, List.map_append, List.map_append,
      show w.map r = w from (List.map_congr_left hwfix).trans (List.map_id w),
      show List.map r [a, r a] = [r a, r a] by simp [hidem],
      show List.map r [r b, b] = [r b, r b] by simp [hidem]]
    exact h.movesWithin (h₁'.trans h₂)
  · obtain ⟨a, C, v, ha, hv⟩ := e.path_to y hy
    exact ⟨a, C, v, hsub _ _ _ ha, by rwa [Function.comp_apply, hfix a ha]⟩

/-- **A track of standing faces with a used end is a track.** -/
theorem IsTrack.of_stillFaces (hF : IsFaceRel F) {w : List V} {a b : V}
    (hw : IsTrack (stillFaces F) B w a b) (hused : F a a a ∨ F b b b) :
    IsTrack F B w a b ∧ F a a a ∧ F b b b := by
  suffices key : ∀ {w : List V} {a b : V}, IsTrack (LowDimensionalTopology.Tower.stillFaces F) B w a b →
      F a a a → IsTrack F B w a b ∧ F a a a ∧ F b b b by
    refine hused.elim (key hw) fun hb => ?_
    obtain ⟨h₁, h₂, h₃⟩ := key hw.reverse hb
    exact ⟨by simpa using h₁.reverse, h₃, h₂⟩
  intro w a b hw ha
  have hchain : w.IsChain fun x y => LowDimensionalTopology.Tower.stillFaces F x x y :=
    hw.chain.imp fun x y hxy => hxy.1.imp hF.rot fun e => ⟨rfl, e.1⟩
  obtain ⟨h₁, h₂⟩ := hF.chain_of_stillFaces hw.head ha hchain
  exact ⟨⟨hw.head, hw.last, h₁.imp fun _ _ e => IsWalkMap.track_step hF e, hw.length_le⟩, ha,
    h₂ b (List.mem_of_getLast? hw.last)⟩

/-- **Standing faces off a surface are forgotten** by a map by walks from used vertices. -/
theorem IsWalkMap.of_stillFaces_off (hX : IsMarking F X) (hG : IsFaceRel G)
    (h : IsWalkMap G (offFaces (LowDimensionalTopology.Tower.stillFaces F) X) L A f π)
    (hused : ∀ a, G a a a → F (f a) (f a) (f a)) :
    IsWalkMap G (offFaces F X) L A f π := by
  refine ⟨h.self, h.ends, fun a b hab => ⟨?_, (h.walk a b hab).2⟩,
    fun a b c e => (movesWithin_offFaces_stillFaces_iff hX).1 (h.face a b c e)⟩
  have hchain := (h.walk a b hab).1
  rw [List.isChain_iff_getElem]
  intro i hi
  exact ⟨List.isChain_iff_getElem.1 (hX.isFaceRel.chain_of_stillFaces (h.ends a b).1
    (hused a (hG.dup hab)) (hchain.imp fun _ _ e => e.1)).1 i hi,
    (List.isChain_iff_getElem.1 hchain i hi).2⟩

/-- **Standing faces are forgotten** by a map by walks from used vertices. -/
theorem IsWalkMap.of_stillFaces (hG : IsFaceRel G) (hF : IsFaceRel F)
    (h : IsWalkMap G (LowDimensionalTopology.Tower.stillFaces F) L A f π)
    (hused : ∀ a, G a a a → F (f a) (f a) (f a)) :
    IsWalkMap G F L A f π :=
  ⟨h.self, h.ends, fun a b hab => ⟨(hF.chain_of_stillFaces (h.ends a b).1 (hused a (hG.dup hab))
    (h.walk a b hab).1).1, (h.walk a b hab).2⟩,
    fun a b c e => movesWithin_stillFaces_iff.1 (h.face a b c e)⟩

/-- **The image of a walk in a filled set** moves to the walk of its ends. -/
theorem IsWalkMap.moves_of_clique {W : Type*} {H : W → W → W → Prop} {g : W → V}
    {ρ : W → W → List V} (h : IsWalkMap H F L A g ρ) {S : Set W}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, H a b c) {w : List W} {a b : W} (ha : w.head? = some a)
    (hb : w.getLast? = some b) (hw : ∀ x ∈ w, x ∈ S) :
    MovesWithin F ((w.length + 1) * (A + 1)) (walkImage g ρ w) (ρ a b) := by
  have := (h.movesWithin (MovesWithin.of_filled hS hw ha hb)).mono
    (show w.length * A ≤ (w.length + 1) * (A + 1) by gcongr <;> omega)
  simpa [walkImage] using this

end LowDimensionalTopology.Tower
