/-
Subdivided rims with their paths listed in another order, and as cycles through a circle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SubdividedRim

/-!
# Orders of the paths of a rim

The shape of a subdivided tree does not depend on the order in which the paths are listed, as long
as each path is listed from its far end, nor on signs that agree along the paths.  Read round from
any disc, the rim is one cycle.

## Main results

* `IsTreePathShape.reorder`, `IsTreePathShape.congr_sign`: other lists, other signs.
* `IsSubdividedRim.exists_treePathShape_perm`: **the paths in any order.**
* `IsSubdividedRim.cycle_at`: the rim read round from a disc.
* `IsSubdividedRim.isKeptSide_ends`, `IsSubdividedRim.sign_eq_rimSign`: ends of paths, orientations
  along the paths.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

/-- A list followed round by a relation is followed round by it from every place. -/
theorem isChain_close_of_isRotated {X : Type*} {R : X → X → Prop} {L L' : List X}
    (hr : L'.IsRotated L) (hc : L.IsChain R)
    (hl : ∀ x ∈ L.getLast?, ∀ y ∈ L.head?, R x y) :
    L'.IsChain R ∧ ∀ x ∈ L'.getLast?, ∀ y ∈ L'.head?, R x y := by
  obtain ⟨n, rfl⟩ := hr.symm
  rw [← List.rotate_mod]
  rcases eq_or_ne L [] with rfl | hL
  · simp
  rw [List.rotate_eq_drop_append_take (Nat.mod_lt _ (List.length_pos_of_ne_nil hL)).le]
  set m := n % L.length
  rw [← List.take_append_drop m L, List.isChain_append] at hc
  obtain ⟨hA, hB, hAB⟩ := hc
  rcases eq_or_ne (L.take m) [] with e | e
  · have e₂ := List.take_append_drop m L
    rw [e, List.nil_append] at e₂
    rw [e, e₂, List.append_nil]
    exact ⟨e₂ ▸ hB, hl⟩
  rcases eq_or_ne (L.drop m) [] with e' | e'
  · have e₂ := List.take_append_drop m L
    rw [e', List.append_nil] at e₂
    rw [e', e₂, List.nil_append]
    exact ⟨e₂ ▸ hA, hl⟩
  refine ⟨List.isChain_append.2 ⟨hB, hA, fun x hx y hy => hl x ?_ y ?_⟩, fun x hx y hy => ?_⟩
  · rw [← List.take_append_drop m L, List.getLast?_append_of_ne_nil _ e']
    exact hx
  · rw [← List.take_append_drop m L, List.head?_append_of_ne_nil _ e]
    exact hy
  · rw [List.getLast?_append_of_ne_nil _ e] at hx
    rw [List.head?_append_of_ne_nil _ e'] at hy
    exact hAB x hx y hy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}

/-- Kept sides depend on the set of listed sides alone. -/
theorem isKeptSide_iff_of_perm {l l' : List Rm} (h : l'.Perm l) (b : Rm) :
    IsKeptSide S pair l' b ↔ IsKeptSide S pair l b := by
  simp only [IsKeptSide, h.mem_iff]

/-- **The listed sides in another order**, each after the listed side that leads to it. -/
theorem IsTreePathShape.reorder {l l' : List Rm} {σ p : Rm → Rm} {d : Rm → κ}
    (h : IsTreePathShape S pair l b₀ T σ p d) (hl : l'.Perm l)
    (hord : ∀ u a v, l' = u ++ a :: v → ∀ a' ∈ l, S.next a' = a → a' ∈ u) :
    IsTreePathShape S pair l' b₀ T σ p d := by
  have hm : ∀ a, a ∈ l' ↔ a ∈ l := fun a => hl.mem_iff
  have hk : ∀ b, IsKeptSide S pair l' b ↔ IsKeptSide S pair l b := isKeptSide_iff_of_perm hl
  classical
  refine ⟨fun a ha => h.valency a ((hm a).1 ha), fun a ha => h.ne_rot a ((hm a).1 ha),
    fun a ha => h.sign_eq a ((hm a).1 ha), ⟨hl.nodup_iff.2 h.nodup.1,
      fun a ha a' ha' => h.nodup.2 a ((hm a).1 ha) a' ((hm a').1 ha')⟩,
    fun i a ha => h.head_ne i a ((hm a).1 ha), (hk b₀).2 h.root_kept, fun u a v e => ?_, ?_,
    h.paired, fun b hb => ?_, fun b hb => ?_, h.covered⟩
  · by_cases hq : ∃ a' ∈ l, S.next a' = a
    · obtain ⟨a', ha', e'⟩ := hq
      exact Or.inl ⟨a', hord u a v e a' ha' e', e'⟩
    · push Not at hq
      obtain ⟨u', v', e'⟩ := List.append_of_mem ((hm a).1 (e ▸ by simp))
      rcases h.path u' a v' e' with ⟨a', ha', h'⟩ | ⟨-, h'⟩
      · exact absurd h' (hq a' (e' ▸ List.mem_append_left _ ha'))
      · exact Or.inr ⟨fun a' ha' => hq a' ((hm a').1 ha'), fun hne he => h' hne ((hm _).1 he)⟩
  · refine Eq.trans (List.filter_congr fun b _ => ?_) h.word
    exact decide_eq_decide.2 (hk b)
  · obtain ⟨hne, n, hn, hn'⟩ := h.spike b hb
    exact ⟨hne, n, hn, fun m hm' e => hn' m hm' ((hk _).1 e)⟩
  · obtain ⟨x, rest, hs, hr, n, hn, hn'⟩ := h.leaf b hb
    exact ⟨x, rest, hs, fun y hy => (hr y hy).imp fun a ha => ⟨(hm a).2 ha.1, ha.2⟩, n, hn,
      fun m hm' e => hn' m hm' ((hk _).1 e)⟩

/-- **Other signs that agree along the listed sides.** -/
theorem IsTreePathShape.congr_sign {l : List Rm} {σ p : Rm → Rm} {d : Rm → κ} {sgn sgn' : Rm → Bool}
    (h : IsTreePathShape { S with sign := sgn } pair l b₀ T σ p d)
    (hs : ∀ a ∈ l, sgn' (S.next a) = sgn' a) :
    IsTreePathShape { S with sign := sgn' } pair l b₀ T σ p d :=
  ⟨h.valency, h.ne_rot, hs, h.nodup, h.head_ne, h.root_kept, h.path, h.word, h.paired, h.spike,
    h.leaf, h.covered⟩

namespace IsSubdividedRim

variable {arcs segs : List (List Rm)} {cs : List κ}
  (h : IsSubdividedRim S pair b₀ T arcs cs segs)

include h

open Classical in
/-- **The paths in any order**, with one successor and one reading of the leaves for all orders. -/
theorem exists_treePathShape_forall_perm [Nonempty κ] :
    ∃ (σ p : Rm → Rm) (d : Rm → κ),
      (∀ Ps : List (List Rm), Ps.Perm (rimPaths S arcs cs) →
        IsTreePathShape { S with sign := rimSign pair arcs } pair
          (Ps.map fun A => A.tail.reverse).flatten b₀ T σ p d) ∧
      (T.leaves σ b₀).map d = cs ∧
      List.iterate σ b₀ (T.len 0) = segs.map fun A => A.headD b₀ := by
  obtain ⟨σ, p, d, hS, hd⟩ := h.exists_treePathShape
  refine ⟨σ, p, d, fun Ps hPs => ?_, hd, ?_⟩
  · have hperm : (Ps.map fun A => A.tail.reverse).flatten.Perm (rimSides S arcs cs) :=
      (hPs.map _).flatten
    refine hS.reorder hperm fun u a v e a' ha' hn => ?_
    have ha : a ∈ rimSides S arcs cs := hperm.mem_iff.1 (e ▸ by simp)
    obtain ⟨A, hA, x, y, hAe⟩ := h.exists_of_mem_sides ha'
    change S.next a' = a at hn
    rw [hn] at hAe
    obtain ⟨B, hB, x', y', hBe⟩ := h.exists_of_mem_sides ha
    obtain rfl := h.eq_of_mem hA hB (x := a) (by simp [hAe]) (by simp [hBe])
    have hnd := h.nodup_seg (h.mem_segs.1 _ hA)
    rw [hAe] at hnd hBe
    rcases x with _ | ⟨c, x⟩
    · rcases x' with _ | ⟨c', x'⟩
      · obtain ⟨e₁, e₂⟩ := List.cons.inj hBe
        exact absurd ((List.cons.inj e₂).1 ▸ List.mem_cons_self) (List.nodup_cons.1 hnd).1
      · obtain ⟨rfl, e₂⟩ := List.cons.inj hBe
        exact absurd (e₂ ▸ by simp) (List.nodup_cons.1 hnd).1
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem (hPs.mem_iff.2 hA)
    refine mem_of_append_eq_append_cons_cons (a' := a')
      (P := (P.map fun A => A.tail.reverse).flatten ++ y.reverse)
      (Q := x.reverse ++ (Q.map fun A => A.tail.reverse).flatten) ?_
      (by rw [← e]; exact hperm.nodup_iff.2 h.nodup_sides)
    rw [← e]
    simp [hAe]
  · rw [← hS.word]
    change (List.iterate (⇑S.next⁻¹) b₀ (Function.minimalPeriod (⇑S.next⁻¹) b₀)).filter _ = _
    rw [h.word]
    exact h.filter_kept

/-- **The paths in any order.** -/
theorem exists_treePathShape_perm [Nonempty κ] {Ps : List (List Rm)}
    (hPs : Ps.Perm (rimPaths S arcs cs)) :
    ∃ (σ p : Rm → Rm) (d : Rm → κ),
      IsTreePathShape { S with sign := rimSign pair arcs } pair
        (Ps.map fun A => A.tail.reverse).flatten b₀ T σ p d ∧
      (T.leaves σ b₀).map d = cs := by
  obtain ⟨σ, p, d, hS, hd, -⟩ := h.exists_treePathShape_forall_perm
  exact ⟨σ, p, d, hS Ps hPs, hd⟩

/-- Round the rim each side leads to the one before it. -/
theorem isChain_flatten [Finite Rm] :
    segs.flatten.IsChain (fun x y => S.next y = x) ∧
      ∀ x ∈ segs.flatten.getLast?, ∀ y ∈ segs.flatten.head?, S.next y = x := by
  rw [← h.word]
  set f := ⇑S.next⁻¹
  set N := Function.minimalPeriod f b₀
  have hpos : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts
    (S.next⁻¹.injective.mem_periodicPts _)
  have hf : ∀ x, S.next (f x) = x := fun x => S.next.apply_symm_apply x
  refine ⟨List.isChain_iff_getElem.2 fun m hm => ?_, fun x hx y hy => ?_⟩
  · simp only [List.getElem_iterate, Function.iterate_succ_apply', hf]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega),
      List.getElem_iterate, List.length_iterate] at hx
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega),
      List.getElem_iterate] at hy
    simp only [Option.mem_def, Option.some.injEq, Function.iterate_zero, id] at hx hy
    rw [← hx, ← hy]
    have e : f^[N] b₀ = b₀ := Function.iterate_minimalPeriod
    rw [show N = N - 1 + 1 by omega, Function.iterate_succ_apply'] at e
    exact (congrArg S.next e.symm).trans (hf _)

/-- **The rim read round from a disc.** -/
theorem cycle_at [Finite Rm] {P Q : List (List Rm)} {A : List Rm} (he : segs = P ++ A :: Q) :
    (A ++ (Q ++ P).flatten).IsChain (fun x y => S.next y = x) ∧
      (∀ x ∈ (A ++ (Q ++ P).flatten).getLast?, ∀ y ∈ (A ++ (Q ++ P).flatten).head?,
        S.next y = x) ∧
      (A ++ (Q ++ P).flatten).Nodup ∧ ∀ b, b ∈ A ∨ b ∈ (Q ++ P).flatten := by
  have hfl : segs.flatten = P.flatten ++ (A ++ Q.flatten) := by simp [he]
  have hr : (A ++ (Q ++ P).flatten).IsRotated segs.flatten := by
    rw [hfl, List.flatten_append, ← List.append_assoc]
    exact List.isRotated_append
  obtain ⟨hc, hl⟩ := h.isChain_flatten
  obtain ⟨hc', hl'⟩ := isChain_close_of_isRotated hr hc hl
  refine ⟨hc', hl', hr.nodup_iff.2 ?_, fun b => List.mem_append.1 (hr.mem_iff.2 (h.cover b))⟩
  exact (h.segWord.perm.flatten).nodup_iff.2 h.nodup

/-- A segment read backwards follows the next sides. -/
theorem isChain_next {A : List Rm} (hA : A ∈ segs) :
    A.reverse.IsChain fun a a' => S.next a = a' := by
  rw [List.isChain_reverse, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b u v e
  exact h.next_eq hA e

omit h in
/-- A path read from its second side and the first make up the path read backwards. -/
theorem tail_reverse_append_head {A : List Rm} (hA : A ≠ []) :
    A.tail.reverse ++ [A.head hA] = A.reverse := by
  rw [← List.reverse_cons, List.cons_head_tail]

/-- The first side of a path and the partner of the last side of an arc are kept. -/
theorem isKeptSide_ends {L : List Rm} (hL : L.Perm (rimSides S arcs cs)) :
    (∀ A ∈ rimPaths S arcs cs, ∀ hA : A ≠ [], IsKeptSide S pair L (A.head hA)) ∧
      ∀ A ∈ arcs, ∀ hA : A ≠ [], IsKeptSide S pair L (pair (A.getLast hA)) := by
  refine ⟨fun A hA hne => (isKeptSide_iff_of_perm hL _).2 ?_,
    fun A hA hne => (isKeptSide_iff_of_perm hL _).2 ?_⟩
  · exact h.isKeptSide_head (t := A.tail) (by rw [List.cons_head_tail]; exact h.mem_segs.1 A hA)
  · have hne' : (A.map pair).reverse ≠ [] := by simp [hne]
    have e : (A.map pair).reverse.head hne' = pair (A.getLast hne) := by
      simp [List.head_reverse, List.getLast_map]
    rw [← e]
    exact h.isKeptSide_head (t := (A.map pair).reverse.tail)
      (by rw [List.cons_head_tail]; exact h.mem_segs.2 A hA)

/-- A listed side on an arc and the one it leads to have partners. -/
theorem pair_ne_of_mem_tail {A : List Rm} (hA : A ∈ arcs) {a : Rm} (ha : a ∈ A.tail) :
    pair (S.next a) ≠ S.next a ∧ pair a ≠ a := by
  obtain ⟨u, b, v, e⟩ := exists_eq_append_of_mem_tail ha
  have hA' : A ∈ rimPaths S arcs cs := List.mem_append_left _ hA
  have key : ∀ x ∈ A, pair x ≠ x := fun x hx e' =>
    h.notMem_map_pair hA' hx (e' ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hA, hx⟩))
  rw [h.next_eq (h.mem_segs.1 A hA') e]
  exact ⟨key b (by rw [e]; simp), key a (List.mem_of_mem_tail ha)⟩

/-- A listed side on a circle and the one it leads to are their own partners. -/
theorem pair_eq_of_mem_tail {c : κ} (hc : c ∈ cs) {a : Rm} (ha : a ∈ (S.side c).reverse.tail) :
    pair (S.next a) = S.next a ∧ pair a = a := by
  obtain ⟨u, b, v, e⟩ := exists_eq_append_of_mem_tail ha
  rw [h.next_eq (h.mem_segs.1 _ (List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩))) e]
  exact ⟨h.pair_circle c b (List.mem_reverse.1 (by rw [e]; simp)),
    h.pair_circle c a (List.mem_reverse.1 (List.mem_of_mem_tail ha))⟩

open Classical in
/-- An orientation along the paths has the signs of the rim. -/
theorem sign_eq_rimSign {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {p : Orientation M} {j : Rm → D} (hp : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpos : ∀ x ∈ (rimPaths S arcs cs).flatten, p.1 (j x) = true) (b : Rm) :
    p.1 (M.flip (j b)) = rimSign pair arcs b := by
  simp only [rimSign]
  by_cases hb : b ∈ arcs.flatten.map pair
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨A, hA, hcA⟩ := List.mem_flatten.1 hc
    have hA' : A ∈ rimPaths S arcs cs := List.mem_append_left _ hA
    have hne : pair c ≠ c := fun e =>
      h.notMem_map_pair hA' hcA (e ▸ List.mem_map_of_mem hc)
    have hpc : pair (pair c) = c := h.pair_arc c hc
    rw [hp (pair c) (by rw [hpc]; exact hne.symm), hpc,
      hpos c (List.mem_flatten.2 ⟨A, hA', hcA⟩), decide_eq_true hb]
  · rw [decide_eq_false hb]
    obtain ⟨B, hB, hbB⟩ := List.mem_flatten.1 (h.cover b)
    rcases List.mem_append.1 (h.segWord.perm.mem_iff.1 hB) with hB' | hB'
    · have e := p.2 (j b)
      rw [hpos b (List.mem_flatten.2 ⟨B, hB', hbB⟩)] at e
      exact e
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hbB)
      exact absurd (List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hA, hc⟩)) hb

end IsSubdividedRim

end ShortProofs.TuraevViroExtended
