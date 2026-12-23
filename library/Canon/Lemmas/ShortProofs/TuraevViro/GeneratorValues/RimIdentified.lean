/-
Two subdivided rims of one band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedRow

/-!
# Two rims of one band

A band has one word from a side.  Two subdivided trees on it, both pairing the sides through the
opposite darts, pair them in the same way, list the discs in the same order and have the same
sides on their arcs: of the two sides of an edge, the one on an arc comes first in the word.  So
a tree value found with one rim is read in the row of the other.

## Main results

* `IsSubdividedRim.pair_eq`, `IsSubdividedRim.discs_eq`, `IsSubdividedRim.mem_arcs_iff`: **the
  same pairs, discs and sides of arcs.**
* `IsBandTreeValue.rim_identified`: **a value with the circles first and the signs of the other
  rim.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet

section Lists

variable {X : Type*}

/-- The heads of nonempty segments are among them in their order. -/
theorem map_headD_sublist (x₀ : X) : ∀ {l : List (List X)}, (∀ A ∈ l, A ≠ []) →
    (l.map fun A => A.headD x₀).Sublist l.flatten
  | [], _ => List.Sublist.refl _
  | A :: l, h => by
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h A List.mem_cons_self)
    exact List.Sublist.cons_cons x
      ((map_headD_sublist x₀ fun B hB => h B (List.mem_cons_of_mem _ hB)).trans
        (List.sublist_append_right t _))

/-- Two sublists of a list without repetitions with the same elements are equal. -/
theorem eq_of_sublist_of_mem_iff : ∀ {L l l' : List X}, L.Nodup → l.Sublist L → l'.Sublist L →
    (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], l, l', _, h, h', _ => by rw [List.sublist_nil.1 h, List.sublist_nil.1 h']
  | a :: L, l, l', hn, h, h', hm => by
    obtain ⟨ha, hn⟩ := List.nodup_cons.1 hn
    cases h with
    | cons _ h =>
      cases h' with
      | cons _ h' => exact eq_of_sublist_of_mem_iff hn h h' hm
      | cons_cons _ h' => exact absurd (h.subset ((hm a).2 List.mem_cons_self)) ha
    | cons_cons _ h =>
      cases h' with
      | cons _ h' => exact absurd (h'.subset ((hm a).1 List.mem_cons_self)) ha
      | cons_cons _ h' =>
        refine congrArg (List.cons a) (eq_of_sublist_of_mem_iff hn h h' fun x => ?_)
        rcases eq_or_ne x a with rfl | hxa
        · exact ⟨fun hx => absurd (h.subset hx) ha, fun hx => absurd (h'.subset hx) ha⟩
        · simpa [hxa] using hm x

/-- In a list without repetitions two elements occur in one order. -/
theorem not_sublist_swap : ∀ {L : List X} {x y : X}, L.Nodup → [x, y].Sublist L →
    ¬[y, x].Sublist L
  | [], _, _, _, h => by simp at h
  | a :: L, x, y, hn, h => by
    obtain ⟨ha, hn⟩ := List.nodup_cons.1 hn
    intro h'
    cases h with
    | cons _ h =>
      cases h' with
      | cons _ h' => exact not_sublist_swap hn h h'
      | cons_cons _ h' => exact ha (h.subset (by simp))
    | cons_cons _ h =>
      cases h' with
      | cons _ h' => exact ha (h'.subset (by simp))
      | cons_cons _ h' => exact ha (h.subset (by simp))

end Lists

namespace TreeShape

variable {X : Type t} {back : X → X} {T : TreeShape} {w as cs : List X}

/-- The circles come in their order. -/
theorem IsSegmentWord.circles_sublist (h : IsSegmentWord back T w as cs) : cs.Sublist w := by
  induction h with
  | nil => exact List.Sublist.refl _
  | leaf _ ih => exact ih.cons_cons _
  | spike _ _ ih ih' => exact (ih.append (ih'.cons _)).cons _

/-- Each arc comes before its reverse. -/
theorem IsSegmentWord.arc_sublist (h : IsSegmentWord back T w as cs) :
    ∀ A ∈ as, [A, back A].Sublist w := by
  induction h with
  | nil => simp
  | leaf _ ih => exact fun A hA => (ih A hA).cons _
  | spike _ _ ih ih' =>
    intro A hA
    rcases List.mem_cons.1 hA with rfl | hA
    · exact (List.singleton_sublist.2 (by simp)).cons_cons _
    rcases List.mem_append.1 hA with hA | hA
    · exact ((ih A hA).trans (List.sublist_append_left _ _)).cons _
    · exact (((ih' A hA).cons _).trans (List.sublist_append_right _ _)).cons _

end TreeShape

namespace IsSubdividedRim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {pair pair' : Rm → Rm} {b₀ : Rm} {T T' : TreeShape}
  {arcs arcs' segs segs' : List (List Rm)} {cs cs' : List κ}
  (h : IsSubdividedRim S pair b₀ T arcs cs segs)
  (h' : IsSubdividedRim S pair' b₀ T' arcs' cs' segs')

include h

/-- The word has no repetitions. -/
private theorem nodup_word : segs.flatten.Nodup :=
  (h.segWord.perm.flatten).nodup_iff.2 h.nodup

/-- A side without a partner is on a disc. -/
theorem exists_disc_of_pair_eq {b : Rm} (hb : pair b = b) : ∃ c, b ∈ S.side c := by
  obtain ⟨A, hA, hbA⟩ := List.mem_flatten.1 (h.cover b)
  rcases List.mem_append.1 (h.segWord.perm.mem_iff.1 hA) with hA | hA
  · rcases h.arc_or_circle hA with ⟨-, hne⟩ | ⟨-, c, hc⟩
    · exact absurd hb (hne b hbA).1
    · exact ⟨c, hc ▸ List.mem_reverse.2 hbA⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hbA)
    obtain ⟨hne, hinv⟩ := ((h.arc_or_circle (List.mem_append_left _ hB)).resolve_right
      fun hc => h.notMem_map_pair (List.mem_append_left _ hB) hx
        (hc.1 x hx ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨B, hB, hx⟩))).2 x hx
    exact absurd (hb.symm.trans hinv) hne

/-- A side with a partner is on an arc or is the partner of one. -/
theorem mem_arcs_of_pair_ne {b : Rm} (hb : pair b ≠ b) :
    b ∈ arcs.flatten ∨ pair b ∈ arcs.flatten := by
  obtain ⟨A, hA, hbA⟩ := List.mem_flatten.1 (h.cover b)
  rcases List.mem_append.1 (h.segWord.perm.mem_iff.1 hA) with hA | hA
  · rcases h.arc_or_circle hA with ⟨hA', -⟩ | ⟨hc, -⟩
    · exact Or.inl (List.mem_flatten.2 ⟨A, hA', hbA⟩)
    · exact absurd (hc b hbA) hb
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hbA)
    have hx' : x ∈ arcs.flatten := List.mem_flatten.2 ⟨B, hB, hx⟩
    exact Or.inr ((h.pair_arc x hx').symm ▸ hx')

/-- A side of an arc has a partner. -/
theorem pair_ne_of_mem_arcs {b : Rm} (hb : b ∈ arcs.flatten) : pair b ≠ b := fun e => by
  obtain ⟨A, hA, hbA⟩ := List.mem_flatten.1 hb
  exact h.notMem_map_pair (List.mem_append_left _ hA) hbA (e ▸ List.mem_map_of_mem hb)

/-- A side of an arc comes before its partner in the word. -/
theorem arc_sublist {b : Rm} (hb : b ∈ arcs.flatten) : [b, pair b].Sublist segs.flatten := by
  obtain ⟨A, hA, hbA⟩ := List.mem_flatten.1 hb
  have hs := (h.segWord.arc_sublist A hA).flatten
  refine List.Sublist.trans ?_ hs
  rw [List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact (List.singleton_sublist.2 hbA).append
    (List.singleton_sublist.2 (List.mem_reverse.2 (List.mem_map_of_mem hbA)))

include h'

/-- **The same pairs.** -/
theorem pair_eq {D : Type*} {j : Rm → D} (hj : Function.Injective j) {flip : D → D}
    (hp : ∀ b, pair b ≠ b → flip (j b) = j (pair b))
    (hp' : ∀ b, pair' b ≠ b → flip (j b) = j (pair' b)) : pair' = pair := by
  funext b
  by_cases hb : pair b = b
  · obtain ⟨c, hc⟩ := h.exists_disc_of_pair_eq hb
    exact (h'.pair_circle c b hc).trans hb.symm
  · refine hj ?_
    rw [← hp b hb, hp' b fun e => hb ?_]
    obtain ⟨c, hc⟩ := h'.exists_disc_of_pair_eq e
    exact h.pair_circle c b hc

/-- **The discs in the same order.** -/
theorem discs_eq : cs' = cs := by
  have hinj : Function.Injective fun c => (S.side c).reverse.headD b₀ := fun c c' e => by
    have hm : ∀ c, (S.side c).reverse ∈ rimPaths S arcs cs := fun c =>
      List.mem_append_right _ (List.mem_map.2 ⟨c, h.covered c, rfl⟩)
    obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil (h.ne_nil _ (h.mem_segs.1 _ (hm c)))
    obtain ⟨y, t', hy⟩ := List.exists_cons_of_ne_nil (h.ne_nil _ (h.mem_segs.1 _ (hm c')))
    simp only [hx, hy, List.headD_cons] at e
    exact List.inj_on_of_nodup_map h.nodup_circles (h.covered c) (h.covered c')
      (h.eq_of_mem (hm c) (hm c') (x := x) (by simp [hx]) (by simp [hy, e]))
  refine List.map_injective_iff.2 hinj (eq_of_sublist_of_mem_iff h.nodup_word ?_ ?_ fun x => ?_)
  · have hs := ((h'.segWord.circles_sublist).map fun A => A.headD b₀).trans
      (map_headD_sublist b₀ h'.ne_nil)
    rw [List.map_map, h'.word.symm.trans h.word] at hs
    exact hs
  · have hs := ((h.segWord.circles_sublist).map fun A => A.headD b₀).trans
      (map_headD_sublist b₀ h.ne_nil)
    rw [List.map_map] at hs
    exact hs
  · simp only [List.mem_map, h.covered, h'.covered, true_and]

/-- **The same sides on the arcs.** -/
theorem mem_arcs_iff {D : Type*} {j : Rm → D} (hj : Function.Injective j) {flip : D → D}
    (hp : ∀ b, pair b ≠ b → flip (j b) = j (pair b))
    (hp' : ∀ b, pair' b ≠ b → flip (j b) = j (pair' b)) (b : Rm) :
    b ∈ arcs'.flatten ↔ b ∈ arcs.flatten := by
  obtain rfl := h.pair_eq h' hj hp hp'
  have hw : segs'.flatten = segs.flatten := h'.word.symm.trans h.word
  have key : ∀ {x}, x ∈ arcs.flatten → pair' x ∉ arcs'.flatten := fun {x} hx hx' =>
    not_sublist_swap h.nodup_word (h.arc_sublist hx) (by
      have hs := h'.arc_sublist hx'
      rw [h.pair_arc x hx] at hs
      exact hw ▸ hs)
  constructor <;> intro hb
  · refine (h.mem_arcs_of_pair_ne (h'.pair_ne_of_mem_arcs hb)).resolve_right fun hx => ?_
    refine key hx ?_
    rwa [h'.pair_arc b hb]
  · exact (h'.mem_arcs_of_pair_ne (h.pair_ne_of_mem_arcs hb)).resolve_right (key hb)

end IsSubdividedRim

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {Rm κ : Type t} [Finite Rm] [Fintype κ]
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {S : BandShape C Rm κ} {pair pair' : Rm → Rm} {b₀ : Rm} {T T' TG : TreeShape}
  {arcs arcs' segs segs' Ps : List (List Rm)} {cs cs' : List κ} {sgn : Rm → Bool}
  {σ p : Rm → Rm} {d : Rm → κ}
  {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
  {B : Center C} {G : 𝟙_ C ⟶ B.1}

open Classical in
/-- **A value read on another rim of the band**: a value on the paths of one rim, with false
signs on them, is a value with the circles of the other rim first and its signs, over leaves with
its discs in their order. -/
theorem IsBandTreeValue.rim_identified [Nonempty κ]
    (hrim : IsSubdividedRim S pair b₀ T arcs cs segs)
    (hrim' : IsSubdividedRim S pair' b₀ T' arcs' cs' segs')
    {D : Type*} {j : Rm → D} (hj : Function.Injective j) {flip : D → D}
    (hp : ∀ b, pair b ≠ b → flip (j b) = j (pair b))
    (hp' : ∀ b, pair' b ≠ b → flip (j b) = j (pair' b))
    (hPs : Ps.Perm (rimPaths S arcs cs))
    (hS : IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ TG σ p d)
    (hsgn : ∀ a ∈ pathSides Ps, sgn a = false) (hd : (TG.leaves σ b₀).map d = cs)
    (hG : IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) TG Φ B G) :
    ∃ a : List Rm, (∀ b ∈ a, pair' (S.next b) ≠ S.next b) ∧
      IsTreePathShape { S with sign := rimSign pair' arcs' } pair'
        (((cs'.map fun c => (S.side c).reverse).map fun A => A.tail.reverse).flatten ++ a) b₀ TG
        σ p d ∧
      IsBandTreeValue k r w S pair' b₀ (rimSign pair' arcs')
        (((cs'.map fun c => (S.side c).reverse).map fun A => A.tail.reverse).flatten ++ a) TG Φ B
        G ∧
      (TG.leaves σ b₀).map d = cs' := by
  obtain rfl := hrim.discs_eq hrim'
  obtain rfl := hrim.pair_eq hrim' hj hp hp'
  obtain ⟨a, ha, hSa, hga⟩ := hG.circles_first hrim hPs hS hsgn (List.Perm.refl _)
  rw [← rimSign_congr pair' (hrim.mem_arcs_iff hrim' hj hp hp')] at hSa hga
  exact ⟨a, ha, hSa, hga, hd⟩

end ShortProofs.TuraevViroExtended

end
