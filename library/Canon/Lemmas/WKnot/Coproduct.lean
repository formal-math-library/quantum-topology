import Canon.Lemmas.WKnot.ArrowAlgebra
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The co-product of arrow diagrams and the juxtaposition product

An arrow diagram on a long line has a co-product: each arrow is given to one of two
co-factors, in every possible way, and the pairs of sub-diagrams so obtained are added up
(Bar-Natan and Dancso, *Finite type invariants of w-knotted objects I*, Section 3.2).  This
file defines it on words over arbitrary arrow names, with values in the tensor square of the
space of arrow diagrams, and shows that it does not depend on the names of the arrows, that the
co-product of a juxtaposition is the product of the co-products, and that it respects the TC,
RI and 6T relations.  Hence it is a linear map `WKnot.ArrowSpace.comul` from the space of arrow
diagrams to its tensor square, and this map is multiplicative (`WKnot.ArrowSpace.comul_mul`).
-/

namespace WKnot

open ArrowDiagram ArrowSpace TensorProduct
open scoped List

variable {ι κ : Type*}

section Words

variable [DecidableEq ι] [DecidableEq κ]

/-- The word of the arrows in `S`: the letters of the other arrows are removed. -/
def keepArrows (S : Finset ι) (w : List (ι ⊕ ι)) : List (ι ⊕ ι) :=
  w.filter fun x => decide (arrowOf x ∈ S)

/-- The word of the arrows outside `S`: the letters of the arrows in `S` are removed. -/
def dropArrows (S : Finset ι) (w : List (ι ⊕ ι)) : List (ι ⊕ ι) :=
  w.filter fun x => decide (arrowOf x ∉ S)

/-- The word of the arrows of a set of arrows of a valid word is valid. -/
theorem Valid.keepArrows {w : List (ι ⊕ ι)} (h : Valid w) (S : Finset ι) :
    Valid (keepArrows S w) :=
  h.filter fun a => decide (a ∈ S)

/-- The word of the arrows of a valid word outside a set is valid. -/
theorem Valid.dropArrows {w : List (ι ⊕ ι)} (h : Valid w) (S : Finset ι) :
    Valid (dropArrows S w) :=
  h.filter fun a => decide (a ∉ S)

/-- The arrows that are kept are arrows of the word. -/
theorem arrows_keepArrows_subset (S : Finset ι) (w : List (ι ⊕ ι)) :
    arrows (keepArrows S w) ⊆ arrows w :=
  arrows_filter_subset _ _

/-- The arrows that are left after some are removed are arrows of the word. -/
theorem arrows_dropArrows_subset (S : Finset ι) (w : List (ι ⊕ ι)) :
    arrows (dropArrows S w) ⊆ arrows w :=
  arrows_filter_subset _ _

/-- Keeping the arrows of a set commutes with a renaming of the arrows that is injective on
the arrows of the word. -/
theorem keepArrows_map {f : ι → κ} {w : List (ι ⊕ ι)} (hf : Set.InjOn f (arrows w))
    {S : Finset ι} (hS : (S : Set ι) ⊆ arrows w) :
    keepArrows (S.image f) (w.map (Sum.map f f)) = (keepArrows S w).map (Sum.map f f) := by
  unfold keepArrows
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun x hx => ?_)
  simp only [Function.comp_apply, arrowOf_map, Finset.mem_image, decide_eq_decide]
  refine ⟨fun ⟨a, ha, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  rwa [← hf (hS ha) (arrowOf_mem_arrows hx) e]

/-- Removing the arrows of a set commutes with a renaming of the arrows that is injective on
the arrows of the word. -/
theorem dropArrows_map {f : ι → κ} {w : List (ι ⊕ ι)} (hf : Set.InjOn f (arrows w))
    {S : Finset ι} (hS : (S : Set ι) ⊆ arrows w) :
    dropArrows (S.image f) (w.map (Sum.map f f)) = (dropArrows S w).map (Sum.map f f) := by
  unfold dropArrows
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun x hx => ?_)
  simp only [Function.comp_apply, arrowOf_map, Finset.mem_image, decide_eq_decide, not_iff_not]
  refine ⟨fun ⟨a, ha, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  rwa [← hf (hS ha) (arrowOf_mem_arrows hx) e]

/-- The co-product of a word of arrow ends, in the tensor square of the space of arrow
diagrams: the sum, over all sets `S` of arrows of the word, of the class of the diagram of the
arrows in `S` tensor the class of the diagram of the other arrows. -/
noncomputable def coWord (w : List (ι ⊕ ι)) : ArrowSpace ⊗[ℚ] ArrowSpace :=
  ∑ S ∈ (tails w).toFinset.powerset,
    ArrowSpace.of (ofWord (keepArrows S w)) ⊗ₜ[ℚ] ArrowSpace.of (ofWord (dropArrows S w))

/-- The co-product of a word does not depend on the names of its arrows. -/
theorem coWord_map {f : ι → κ} {w : List (ι ⊕ ι)} (hf : Set.InjOn f (arrows w)) :
    coWord (w.map (Sum.map f f)) = coWord w := by
  have hsub : ∀ S ∈ (tails w).toFinset.powerset, (S : Set ι) ⊆ arrows w := by
    intro S hS a ha
    exact mem_arrows_of_mem_tails (List.mem_toFinset.1 (Finset.mem_powerset.1 hS ha))
  have hp : ((tails w).toFinset.image f).powerset =
      (tails w).toFinset.powerset.image (Finset.image f) := by
    ext T
    simp only [Finset.mem_powerset, Finset.subset_image_iff, Finset.mem_image]
  have hmap : ((tails w).map f).toFinset = (tails w).toFinset.image f := by
    ext x
    simp
  unfold coWord
  rw [tails_map, hmap, hp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [keepArrows_map hf (hsub S hS), dropArrows_map hf (hsub S hS),
      ofWord_map f _ (hf.mono (arrows_keepArrows_subset S w)),
      ofWord_map f _ (hf.mono (arrows_dropArrows_subset S w))]
  · intro S hS S' hS' e
    have key : ∀ {A B : Finset ι}, (A : Set ι) ⊆ arrows w → (B : Set ι) ⊆ arrows w →
        A.image f = B.image f → A ⊆ B := by
      intro A B hA hB e a ha
      have h1 : f a ∈ B.image f := e ▸ Finset.mem_image_of_mem f ha
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 h1
      rwa [← hf (hB hb) (hA ha) hab]
    exact Finset.Subset.antisymm (key (hsub S hS) (hsub S' hS') e)
      (key (hsub S' hS') (hsub S hS) e.symm)

/-- Keeping the arrows of a set in a concatenation of two words whose arrows are kept apart. -/
theorem keepArrows_append_map (S : Finset (ι ⊕ κ)) (u : List (ι ⊕ ι)) (v : List (κ ⊕ κ)) :
    keepArrows S (u.map (Sum.map Sum.inl Sum.inl) ++ v.map (Sum.map Sum.inr Sum.inr)) =
      (keepArrows S.toLeft u).map (Sum.map Sum.inl Sum.inl) ++
        (keepArrows S.toRight v).map (Sum.map Sum.inr Sum.inr) := by
  unfold keepArrows
  rw [List.filter_append, List.filter_map, List.filter_map]
  refine congrArg₂ _ (congrArg _ (List.filter_congr fun x _ => ?_))
    (congrArg _ (List.filter_congr fun x _ => ?_)) <;>
  simp [arrowOf_map]

/-- Removing the arrows of a set in a concatenation of two words whose arrows are kept
apart. -/
theorem dropArrows_append_map (S : Finset (ι ⊕ κ)) (u : List (ι ⊕ ι)) (v : List (κ ⊕ κ)) :
    dropArrows S (u.map (Sum.map Sum.inl Sum.inl) ++ v.map (Sum.map Sum.inr Sum.inr)) =
      (dropArrows S.toLeft u).map (Sum.map Sum.inl Sum.inl) ++
        (dropArrows S.toRight v).map (Sum.map Sum.inr Sum.inr) := by
  unfold dropArrows
  rw [List.filter_append, List.filter_map, List.filter_map]
  refine congrArg₂ _ (congrArg _ (List.filter_congr fun x _ => ?_))
    (congrArg _ (List.filter_congr fun x _ => ?_)) <;>
  simp [arrowOf_map]

/-- The co-product of the concatenation of two valid words whose arrows are kept apart is the
product of their co-products. -/
theorem coWord_append_map {u : List (ι ⊕ ι)} {v : List (κ ⊕ κ)} (hu : Valid u) (hv : Valid v) :
    coWord (u.map (Sum.map Sum.inl Sum.inl) ++ v.map (Sum.map Sum.inr Sum.inr)) =
      coWord u * coWord v := by
  have hT : (tails (u.map (Sum.map Sum.inl Sum.inl) ++
      v.map (Sum.map Sum.inr Sum.inr))).toFinset =
      (tails u).toFinset.disjSum (tails v).toFinset := by
    ext x
    cases x <;> simp [tails_map]
  unfold coWord
  rw [hT, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun S => (S.toLeft, S.toRight)) (fun p => p.1.disjSum p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS
    simp only [Finset.mem_product, Finset.mem_powerset]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Finset.inl_mem_disjSum.1 (hS (Finset.mem_toLeft.1 ha))
    · exact Finset.inr_mem_disjSum.1 (hS (Finset.mem_toRight.1 hb))
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    exact Finset.mem_powerset.2 (Finset.disjSum_mono hp.1 hp.2)
  · intro S _
    exact Finset.toLeft_disjSum_toRight
  · intro p _
    simp
  · intro S _
    rw [Algebra.TensorProduct.tmul_mul_tmul, of_mul_of, of_mul_of,
      juxtapose_ofWord (hu.keepArrows _) (hv.keepArrows _),
      juxtapose_ofWord (hu.dropArrows _) (hv.dropArrows _), keepArrows_append_map,
      dropArrows_append_map]

/-- The co-product of a valid word is symmetric: exchanging the two co-factors does not change
it, since the arrows outside a set `S` are the arrows in the complement of `S`. -/
theorem comm_coWord {w : List (ι ⊕ ι)} (hw : Valid w) :
    TensorProduct.comm ℚ ArrowSpace ArrowSpace (coWord w) = coWord w := by
  have hmem : ∀ z ∈ w, arrowOf z ∈ (tails w).toFinset := fun z hz =>
    List.mem_toFinset.2 (hw.mem_arrows_iff.1 (arrowOf_mem_arrows hz))
  unfold coWord
  rw [map_sum]
  refine Finset.sum_nbij' (fun S => (tails w).toFinset \ S) (fun S => (tails w).toFinset \ S)
    ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro S _
    exact Finset.mem_powerset.2 Finset.sdiff_subset
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
  · intro S _
    have e1 : keepArrows ((tails w).toFinset \ S) w = dropArrows S w := by
      unfold keepArrows dropArrows
      refine List.filter_congr fun z hz => ?_
      simp [hmem z hz]
    have e2 : dropArrows ((tails w).toFinset \ S) w = keepArrows S w := by
      unfold keepArrows dropArrows
      refine List.filter_congr fun z hz => ?_
      simp [hmem z hz]
    rw [TensorProduct.comm_tmul, e1, e2]

end Words

/-! ### The co-product respects the TC and RI relations -/

/-- Two consecutive letters that are both kept stay consecutive. -/
theorem infix_filter {p : ι → Bool} {x y : ι ⊕ ι} {w : List (ι ⊕ ι)} (hxy : [x, y] <:+: w)
    (hx : p (arrowOf x) = true) (hy : p (arrowOf y) = true) :
    [x, y] <:+: w.filter fun z => p (arrowOf z) := by
  have h := hxy.filter fun z => p (arrowOf z)
  simpa [hx, hy] using h

section Descent

variable [DecidableEq ι]

/-- Removing the letters of some arrows commutes with the exchange of two letters whose arrows
are both kept or both removed. -/
theorem filter_arrowOf_swapLetters {p : ι → Bool} {x y : ι ⊕ ι} (h : p (arrowOf x) = p (arrowOf y))
    (w : List (ι ⊕ ι)) :
    (swapLetters x y w).filter (fun z => p (arrowOf z)) =
      swapLetters x y (w.filter fun z => p (arrowOf z)) := by
  unfold swapLetters
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun z _ => ?_)
  simp only [Function.comp_apply]
  by_cases h1 : z = x
  · subst h1; rw [Equiv.swap_apply_left, h]
  by_cases h2 : z = y
  · subst h2; rw [Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Exchanging two consecutive letters of which at most one is kept does not change the word
of the kept letters. -/
theorem filter_arrowOf_swapLetters_of_not_both {p : ι → Bool} {x y : ι ⊕ ι} {w : List (ι ⊕ ι)}
    (hw : w.Nodup) (hxy : [x, y] <:+: w)
    (h : ¬ (p (arrowOf x) = true ∧ p (arrowOf y) = true)) :
    (swapLetters x y w).filter (fun z => p (arrowOf z)) = w.filter fun z => p (arrowOf z) := by
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 hxy
  obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hw
  rw [swapLetters_pair h1 h2 h3 h4]
  simp only [List.filter_append, List.filter_cons]
  by_cases hx : p (arrowOf x) = true <;> by_cases hy : p (arrowOf y) = true <;> simp_all

/-- The class of the diagram of the kept arrows does not change when two consecutive tails are
exchanged: the two diagrams are equal or differ by a TC relation. -/
theorem of_ofWord_filter_swap_tails {w : List (ι ⊕ ι)} (hw : Valid w) {a b : ι}
    (h : [Sum.inl a, Sum.inl b] <:+: w) (p : ι → Bool) :
    ArrowSpace.of (ofWord ((swapLetters (Sum.inl a) (Sum.inl b) w).filter
      fun z => p (arrowOf z))) = ArrowSpace.of (ofWord (w.filter fun z => p (arrowOf z))) := by
  by_cases hab : p a = true ∧ p b = true
  · rw [filter_arrowOf_swapLetters (by rw [arrowOf_inl, arrowOf_inl, hab.1, hab.2]) w]
    exact (of_eq_of_tcPair (tcPair_ofWord (hw.filter p) (infix_filter h hab.1 hab.2))).symm
  · rw [filter_arrowOf_swapLetters_of_not_both hw.nodup h hab]

/-- The class of the diagram of the kept arrows does not change when an isolated arrow is
reversed: the two diagrams are equal or differ by an RI relation. -/
theorem of_ofWord_filter_swap_isolated {w : List (ι ⊕ ι)} (hw : Valid w) {a : ι}
    (h : [Sum.inl a, Sum.inr a] <:+: w) (p : ι → Bool) :
    ArrowSpace.of (ofWord ((swapLetters (Sum.inl a) (Sum.inr a) w).filter
      fun z => p (arrowOf z))) = ArrowSpace.of (ofWord (w.filter fun z => p (arrowOf z))) := by
  by_cases ha : p a = true
  · rw [filter_arrowOf_swapLetters (x := Sum.inl a) (y := Sum.inr a) rfl w]
    exact (of_eq_of_riPair (riPair_ofWord (hw.filter p) (infix_filter h ha ha))).symm
  · rw [filter_arrowOf_swapLetters_of_not_both hw.nodup h fun hh => ha hh.1]

/-- Two rearrangements of one another whose sub-diagrams on every set of arrows have the same
class have the same co-product. -/
theorem coWord_eq_of_forall {w w' : List (ι ⊕ ι)} (hp : w' ~ w)
    (h : ∀ p : ι → Bool, ArrowSpace.of (ofWord (w'.filter fun z => p (arrowOf z))) =
      ArrowSpace.of (ofWord (w.filter fun z => p (arrowOf z)))) : coWord w' = coWord w := by
  unfold coWord
  rw [List.toFinset_eq_of_perm _ _ (Perm.tails hp)]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact congrArg₂ (fun x y => x ⊗ₜ[ℚ] y) (h fun a => decide (a ∈ S)) (h fun a => decide (a ∉ S))

end Descent

/-! ### The co-product respects the 6T relations -/

section SixTerm

variable [DecidableEq ι]

/-- The exchange of letters of a third Reidemeister move does not change the word of the kept
letters when at most one of the three arrows is kept. -/
theorem filter_triangleSwap_of_le_one {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι}
    (hac : a ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) {p : ι → Bool}
    (hab : ¬ (p a = true ∧ p b = true)) (hac' : ¬ (p a = true ∧ p c = true))
    (hbc : ¬ (p b = true ∧ p c = true)) :
    (triangleSwap a b c w).filter (fun z => p (arrowOf z)) =
      w.filter fun z => p (arrowOf z) := by
  have hc : Sum.inl c ∈ w := h2.subset (by simp)
  have hra : Sum.inr a ∈ w := h2.subset (by simp)
  have hrb : Sum.inr b ∈ w := h3.subset (by simp)
  have hrc : Sum.inr c ∈ w := h3.subset (by simp)
  have hne_ab : a ≠ b := by
    obtain ⟨u, v, e⟩ := pair_infix_iff.1 h1
    exact fun e' => (nodup_pair (e ▸ hw.nodup)).2.2.2.2 (congrArg Sum.inl e')
  have hne_bc : b ≠ c := by
    obtain ⟨u, v, e⟩ := pair_infix_iff.1 h3
    exact fun e' => (nodup_pair (e ▸ hw.nodup)).2.2.2.2 (congrArg Sum.inr e')
  have p1 : swapLetters (Sum.inr b) (Sum.inr c) w ~ w := swapLetters_perm hrb hrc hw.nodup
  have p2 : swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w) ~ w :=
    (swapLetters_perm (p1.mem_iff.2 hra) (p1.mem_iff.2 hc) (p1.nodup_iff.2 hw.nodup)).trans p1
  have i2 : [Sum.inr a, Sum.inl c] <:+: swapLetters (Sum.inr b) (Sum.inr c) w := by
    have e1 : Equiv.swap (Sum.inr b : ι ⊕ ι) (Sum.inr c) (Sum.inr a) = Sum.inr a :=
      Equiv.swap_apply_of_ne_of_ne (by simpa using hne_ab) (by simpa using hac)
    have e2 : Equiv.swap (Sum.inr b : ι ⊕ ι) (Sum.inr c) (Sum.inl c) = Sum.inl c :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    have h := h2.map (Equiv.swap (Sum.inr b : ι ⊕ ι) (Sum.inr c))
    simp only [List.map_cons, List.map_nil, e1, e2] at h
    exact h
  have i1 : [Sum.inl a, Sum.inl b] <:+:
      swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w) := by
    have e1 : Equiv.swap (Sum.inr b : ι ⊕ ι) (Sum.inr c) (Sum.inl a) = Sum.inl a :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    have e2 : Equiv.swap (Sum.inr b : ι ⊕ ι) (Sum.inr c) (Sum.inl b) = Sum.inl b :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    have e3 : Equiv.swap (Sum.inr a : ι ⊕ ι) (Sum.inl c) (Sum.inl a) = Sum.inl a :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hac)
    have e4 : Equiv.swap (Sum.inr a : ι ⊕ ι) (Sum.inl c) (Sum.inl b) = Sum.inl b :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne_bc)
    have h := (h1.map (Equiv.swap (Sum.inr b : ι ⊕ ι) (Sum.inr c))).map
      (Equiv.swap (Sum.inr a : ι ⊕ ι) (Sum.inl c))
    simp only [List.map_cons, List.map_nil, e1, e2, e3, e4] at h
    exact h
  unfold triangleSwap
  rw [filter_arrowOf_swapLetters_of_not_both (p2.nodup_iff.2 hw.nodup) i1 (by simpa using hab),
    filter_arrowOf_swapLetters_of_not_both (p1.nodup_iff.2 hw.nodup) i2 (by simpa using hac'),
    filter_arrowOf_swapLetters_of_not_both hw.nodup h3 (by simpa using hbc)]

/-- Keeping the letters of a set of arrows that contains the three arrows of a third
Reidemeister move commutes with its exchange of letters. -/
theorem filter_triangleSwap_of_all {p : ι → Bool} {a b c : ι} (ha : p a = true)
    (hb : p b = true) (hc : p c = true) (w : List (ι ⊕ ι)) :
    (triangleSwap a b c w).filter (fun z => p (arrowOf z)) =
      triangleSwap a b c (w.filter fun z => p (arrowOf z)) := by
  unfold triangleSwap
  rw [filter_arrowOf_swapLetters (by simp [ha, hb]), filter_arrowOf_swapLetters (by simp [ha, hc]),
    filter_arrowOf_swapLetters (by simp [hb, hc])]

/-- One term of the co-product of a word `u` with the arrow `x` removed: the class of the
diagram of the arrows in `S` tensor the class of the diagram of the arrows outside `S` other
than `x`. -/
noncomputable def coTerm (u : List (ι ⊕ ι)) (x : ι) (S : Finset ι) : ArrowSpace ⊗[ℚ] ArrowSpace :=
  ArrowSpace.of (ofWord (keepArrows S u)) ⊗ₜ[ℚ]
    ArrowSpace.of (ofWord (dropArrows (insert x S) u))

/-- The co-product of a word with one arrow removed, as a sum over the sets of the other
arrows. -/
theorem coWord_deleteArrow (x : ι) (u : List (ι ⊕ ι)) :
    coWord (deleteArrow x u) = ∑ S ∈ ((tails u).toFinset.erase x).powerset, coTerm u x S := by
  have hT : (tails (deleteArrow x u)).toFinset = (tails u).toFinset.erase x := by
    rw [tails_deleteArrow]
    ext t
    simp [and_comm]
  unfold coWord coTerm
  rw [hT]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hx : x ∉ S := fun h => Finset.notMem_erase x _ (Finset.mem_powerset.1 hS h)
  have e1 : keepArrows S (deleteArrow x u) = keepArrows S u := by
    unfold keepArrows deleteArrow
    rw [List.filter_filter]
    refine List.filter_congr fun z _ => ?_
    by_cases hz : arrowOf z ∈ S
    · have : arrowOf z ≠ x := fun e => hx (e ▸ hz)
      simp [hz, this]
    · simp [hz]
  have e2 : dropArrows S (deleteArrow x u) = dropArrows (insert x S) u := by
    unfold dropArrows deleteArrow
    rw [List.filter_filter]
    refine List.filter_congr fun z _ => ?_
    simp [Finset.mem_insert, not_or, Bool.and_comm]
  rw [e1, e2]

/-- A sum over the subsets of a set with two more elements. -/
theorem sum_powerset_insert_insert {M : Type*} [AddCommMonoid M] {O : Finset ι} {y z : ι}
    (hy : y ∉ insert z O) (hz : z ∉ O) (f : Finset ι → M) :
    ∑ S ∈ (insert y (insert z O)).powerset, f S =
      ∑ T ∈ O.powerset, (f T + f (insert z T) + (f (insert y T) + f (insert y (insert z T)))) := by
  rw [Finset.sum_powerset_insert hy, Finset.sum_powerset_insert hz,
    Finset.sum_powerset_insert hz, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]

/-- Removing one more arrow. -/
theorem dropArrows_insert (x : ι) (S : Finset ι) (u : List (ι ⊕ ι)) :
    dropArrows (insert x S) u = deleteArrow x (dropArrows S u) := by
  unfold dropArrows deleteArrow
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  simp [Finset.mem_insert, not_or]

/-- Keeping all arrows of a set but one. -/
theorem keepArrows_eq_deleteArrow {S P : Finset ι} {x : ι} (h : ∀ t, t ∈ S ↔ t ∈ P ∧ t ≠ x)
    (u : List (ι ⊕ ι)) : keepArrows S u = deleteArrow x (keepArrows P u) := by
  unfold keepArrows deleteArrow
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  simp [h, and_comm]

/-- The exchange of letters of a third Reidemeister move does not change the word of the arrows
of a set that contains at most one of the three arrows. -/
theorem keepArrows_triangleSwap {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι}
    (hac : a ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) {S : Finset ι}
    (hab : ¬ (a ∈ S ∧ b ∈ S)) (hac' : ¬ (a ∈ S ∧ c ∈ S)) (hbc : ¬ (b ∈ S ∧ c ∈ S)) :
    keepArrows S (triangleSwap a b c w) = keepArrows S w :=
  filter_triangleSwap_of_le_one hw hac h1 h2 h3 (p := fun t => decide (t ∈ S))
    (by simpa using hab) (by simpa using hac') (by simpa using hbc)

/-- The exchange of letters of a third Reidemeister move does not change the word of the arrows
outside a set that contains at least two of the three arrows. -/
theorem dropArrows_triangleSwap {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι}
    (hac : a ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) {S : Finset ι}
    (hab : a ∈ S ∨ b ∈ S) (hac' : a ∈ S ∨ c ∈ S) (hbc : b ∈ S ∨ c ∈ S) :
    dropArrows S (triangleSwap a b c w) = dropArrows S w :=
  filter_triangleSwap_of_le_one hw hac h1 h2 h3 (p := fun t => decide (t ∉ S))
    (by simp only [decide_eq_true_eq]; tauto) (by simp only [decide_eq_true_eq]; tauto)
    (by simp only [decide_eq_true_eq]; tauto)

/-- The classes of the six diagrams of a 6T relation, for an arbitrary valid word with a
triangle, add up to zero. -/
theorem of_sixComb_eq_zero {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    ArrowSpace.of (ofWord (deleteArrow c w)) + ArrowSpace.of (ofWord (deleteArrow b w)) +
      ArrowSpace.of (ofWord (deleteArrow a w)) -
      ArrowSpace.of (ofWord (deleteArrow c (triangleSwap a b c w))) -
      ArrowSpace.of (ofWord (deleteArrow b (triangleSwap a b c w))) -
      ArrowSpace.of (ofWord (deleteArrow a (triangleSwap a b c w))) = 0 := by
  have h := proj_eq_zero_of_mem (sixComb_mem hw hac h1 h2 h3)
  simpa only [sixComb, map_add, map_sub, proj_single, one_smul] using h

/-- The terms of the co-products of the six diagrams of a 6T relation in which the arrows
other than the three of the triangle are divided in a fixed way add up to zero: when the two
remaining arrows of the triangle are separated the terms cancel in pairs, and when they stay
together the terms form a 6T relation in one of the two co-factors. -/
theorem coTerm_sixComb {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w)
    (h2 : [Sum.inr a, Sum.inl c] <:+: w) (h3 : [Sum.inr b, Sum.inr c] <:+: w) {T : Finset ι}
    (haT : a ∉ T) (hbT : b ∉ T) (hcT : c ∉ T) :
    (coTerm w c T + coTerm w c (insert b T) +
        (coTerm w c (insert a T) + coTerm w c (insert a (insert b T)))) +
      (coTerm w b T + coTerm w b (insert c T) +
        (coTerm w b (insert a T) + coTerm w b (insert a (insert c T)))) +
      (coTerm w a T + coTerm w a (insert c T) +
        (coTerm w a (insert b T) + coTerm w a (insert b (insert c T)))) -
      (coTerm (triangleSwap a b c w) c T + coTerm (triangleSwap a b c w) c (insert b T) +
        (coTerm (triangleSwap a b c w) c (insert a T) +
          coTerm (triangleSwap a b c w) c (insert a (insert b T)))) -
      (coTerm (triangleSwap a b c w) b T + coTerm (triangleSwap a b c w) b (insert c T) +
        (coTerm (triangleSwap a b c w) b (insert a T) +
          coTerm (triangleSwap a b c w) b (insert a (insert c T)))) -
      (coTerm (triangleSwap a b c w) a T + coTerm (triangleSwap a b c w) a (insert c T) +
        (coTerm (triangleSwap a b c w) a (insert b T) +
          coTerm (triangleSwap a b c w) a (insert b (insert c T)))) = 0 := by
  -- one arrow of the triangle on each side: the terms do not feel the exchange of letters
  have single : ∀ {x s : ι}, ¬ (a ∈ insert s T ∧ b ∈ insert s T) →
      ¬ (a ∈ insert s T ∧ c ∈ insert s T) → ¬ (b ∈ insert s T ∧ c ∈ insert s T) →
      (a ∈ insert x (insert s T) ∨ b ∈ insert x (insert s T)) →
      (a ∈ insert x (insert s T) ∨ c ∈ insert x (insert s T)) →
      (b ∈ insert x (insert s T) ∨ c ∈ insert x (insert s T)) →
      coTerm (triangleSwap a b c w) x (insert s T) = coTerm w x (insert s T) := by
    intro x s k1 k2 k3 d1 d2 d3
    unfold coTerm
    rw [keepArrows_triangleSwap hw hac h1 h2 h3 k1 k2 k3,
      dropArrows_triangleSwap hw hac h1 h2 h3 d1 d2 d3]
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have s1 := single (x := c) (s := b) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto)
  have s2 := single (x := c) (s := a) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto)
  have s3 := single (x := b) (s := c) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto)
  have s4 := single (x := b) (s := a) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto)
  have s5 := single (x := a) (s := c) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto)
  have s6 := single (x := a) (s := b) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto) (by simp only [Finset.mem_insert]; tauto)
    (by simp only [Finset.mem_insert]; tauto)
  -- both arrows on the right
  have hL : keepArrows T (triangleSwap a b c w) = keepArrows T w :=
    keepArrows_triangleSwap hw hac h1 h2 h3 (fun h => haT h.1) (fun h => haT h.1)
      fun h => hbT h.1
  have hW₂ : dropArrows T (triangleSwap a b c w) = triangleSwap a b c (dropArrows T w) :=
    filter_triangleSwap_of_all (p := fun t => decide (t ∉ T)) (decide_eq_true haT)
      (decide_eq_true hbT) (decide_eq_true hcT) w
  have six₂ := of_sixComb_eq_zero (hw.dropArrows T) hac
    (infix_filter (p := fun t => decide (t ∉ T)) h1 (decide_eq_true haT) (decide_eq_true hbT))
    (infix_filter (p := fun t => decide (t ∉ T)) h2 (decide_eq_true haT) (decide_eq_true hcT))
    (infix_filter (p := fun t => decide (t ∉ T)) h3 (decide_eq_true hbT) (decide_eq_true hcT))
  have r : ∀ (u : List (ι ⊕ ι)) (x : ι), coTerm u x T =
      ArrowSpace.of (ofWord (keepArrows T u)) ⊗ₜ[ℚ]
        ArrowSpace.of (ofWord (deleteArrow x (dropArrows T u))) := by
    intro u x
    unfold coTerm
    rw [dropArrows_insert]
  -- both arrows on the left
  have hW : keepArrows (insert a (insert b (insert c T))) (triangleSwap a b c w) =
      triangleSwap a b c (keepArrows (insert a (insert b (insert c T))) w) :=
    filter_triangleSwap_of_all (p := fun t => decide (t ∈ insert a (insert b (insert c T))))
      (by simp) (by simp) (by simp) w
  have six := of_sixComb_eq_zero (hw.keepArrows (insert a (insert b (insert c T)))) hac
    (infix_filter (p := fun t => decide (t ∈ insert a (insert b (insert c T)))) h1
      (by simp) (by simp))
    (infix_filter (p := fun t => decide (t ∈ insert a (insert b (insert c T)))) h2
      (by simp) (by simp))
    (infix_filter (p := fun t => decide (t ∈ insert a (insert b (insert c T)))) h3
      (by simp) (by simp))
  have ec : insert c (insert a (insert b T)) = insert a (insert b (insert c T)) := by
    rw [Finset.insert_comm c a, Finset.insert_comm c b]
  have eb : insert b (insert a (insert c T)) = insert a (insert b (insert c T)) := by
    rw [Finset.insert_comm b a]
  have hR : dropArrows (insert a (insert b (insert c T))) (triangleSwap a b c w) =
      dropArrows (insert a (insert b (insert c T))) w :=
    dropArrows_triangleSwap hw hac h1 h2 h3 (by simp) (by simp) (by simp)
  have lc : ∀ u : List (ι ⊕ ι), coTerm u c (insert a (insert b T)) =
      ArrowSpace.of (ofWord (deleteArrow c (keepArrows (insert a (insert b (insert c T))) u)))
        ⊗ₜ[ℚ] ArrowSpace.of (ofWord (dropArrows (insert a (insert b (insert c T))) u)) := by
    intro u
    unfold coTerm
    rw [ec, keepArrows_eq_deleteArrow (S := insert a (insert b T))
      (P := insert a (insert b (insert c T))) (x := c) _ u]
    intro t
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | rfl | h)
      · exact ⟨Or.inl rfl, hac⟩
      · exact ⟨Or.inr (Or.inl rfl), hbc⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)), fun e => hcT (e ▸ h)⟩
    · rintro ⟨rfl | rfl | rfl | h, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr h)
  have lb : ∀ u : List (ι ⊕ ι), coTerm u b (insert a (insert c T)) =
      ArrowSpace.of (ofWord (deleteArrow b (keepArrows (insert a (insert b (insert c T))) u)))
        ⊗ₜ[ℚ] ArrowSpace.of (ofWord (dropArrows (insert a (insert b (insert c T))) u)) := by
    intro u
    unfold coTerm
    rw [eb, keepArrows_eq_deleteArrow (S := insert a (insert c T))
      (P := insert a (insert b (insert c T))) (x := b) _ u]
    intro t
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | rfl | h)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbc.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)), fun e => hbT (e ▸ h)⟩
    · rintro ⟨rfl | rfl | rfl | h, hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
  have la : ∀ u : List (ι ⊕ ι), coTerm u a (insert b (insert c T)) =
      ArrowSpace.of (ofWord (deleteArrow a (keepArrows (insert a (insert b (insert c T))) u)))
        ⊗ₜ[ℚ] ArrowSpace.of (ofWord (dropArrows (insert a (insert b (insert c T))) u)) := by
    intro u
    unfold coTerm
    rw [keepArrows_eq_deleteArrow (S := insert b (insert c T))
      (P := insert a (insert b (insert c T))) (x := a) _ u]
    intro t
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | rfl | h)
      · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hac.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)), fun e => haT (e ▸ h)⟩
    · rintro ⟨rfl | rfl | rfl | h, hne⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
  rw [s1, s2, s3, s4, s5, s6, r w c, r w b, r w a, r _ c, r _ b, r _ a, hL, hW₂, lc w, lb w,
    la w, lc _, lb _, la _, hR, hW]
  have k₂ := congrArg (fun y => ArrowSpace.of (ofWord (keepArrows T w)) ⊗ₜ[ℚ] y) six₂
  have k := congrArg (fun y => y ⊗ₜ[ℚ]
    ArrowSpace.of (ofWord (dropArrows (insert a (insert b (insert c T))) w))) six
  simp only [tmul_add, tmul_sub, tmul_zero, add_tmul, sub_tmul, zero_tmul] at k₂ k
  rw [← add_zero (0 : ArrowSpace ⊗[ℚ] ArrowSpace)]
  nth_rewrite 1 [← k₂]
  nth_rewrite 1 [← k]
  abel

/-- A set without one of its elements, written as a set with two more elements. -/
theorem erase_eq_insert_insert_erase {A : Finset ι} {x y z : ι} (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    A.erase x = insert y (insert z (((A.erase x).erase y).erase z)) := by
  ext t
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨k1, k2⟩
    by_cases e1 : t = y
    · exact Or.inl e1
    by_cases e2 : t = z
    · exact Or.inr (Or.inl e2)
    exact Or.inr (Or.inr ⟨e2, e1, k1, k2⟩)
  · rintro (rfl | rfl | ⟨-, -, k1, k2⟩)
    · exact ⟨hxy.symm, hy⟩
    · exact ⟨hxz.symm, hz⟩
    · exact ⟨k1, k2⟩

/-- **The co-product respects the 6T relation.**  For an arbitrary valid word with a triangle,
the co-products of the six diagrams of its 6T relation add up to zero. -/
theorem coWord_sixComb {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    coWord (deleteArrow c w) + coWord (deleteArrow b w) + coWord (deleteArrow a w) -
      coWord (deleteArrow c (triangleSwap a b c w)) -
      coWord (deleteArrow b (triangleSwap a b c w)) -
      coWord (deleteArrow a (triangleSwap a b c w)) = 0 := by
  have ma : a ∈ tails w := mem_tails.2 (h1.subset (by simp))
  have mb : b ∈ tails w := mem_tails.2 (h1.subset (by simp))
  have mc : c ∈ tails w := mem_tails.2 (h2.subset (by simp))
  have hab : a ≠ b := by
    obtain ⟨u, v, e⟩ := pair_infix_iff.1 h1
    exact fun e' => (nodup_pair (e ▸ hw.nodup)).2.2.2.2 (congrArg Sum.inl e')
  have hbc : b ≠ c := by
    obtain ⟨u, v, e⟩ := pair_infix_iff.1 h3
    exact fun e' => (nodup_pair (e ▸ hw.nodup)).2.2.2.2 (congrArg Sum.inr e')
  have hT' : (tails (triangleSwap a b c w)).toFinset = (tails w).toFinset :=
    List.toFinset_eq_of_perm _ _ (Perm.tails (triangleSwap_perm hw ma mb mc))
  have na : a ∈ (tails w).toFinset := List.mem_toFinset.2 ma
  have nb : b ∈ (tails w).toFinset := List.mem_toFinset.2 mb
  have nc : c ∈ (tails w).toFinset := List.mem_toFinset.2 mc
  have ec : (tails w).toFinset.erase c =
      insert a (insert b ((((tails w).toFinset.erase a).erase b).erase c)) := by
    rw [erase_eq_insert_insert_erase na nb hac.symm hbc.symm,
      Finset.erase_right_comm (a := c) (b := a), Finset.erase_right_comm (a := c) (b := b)]
  have eb : (tails w).toFinset.erase b =
      insert a (insert c ((((tails w).toFinset.erase a).erase b).erase c)) := by
    rw [erase_eq_insert_insert_erase na nc hab.symm hbc, Finset.erase_right_comm (a := b) (b := a)]
  have ea : (tails w).toFinset.erase a =
      insert b (insert c ((((tails w).toFinset.erase a).erase b).erase c)) :=
    erase_eq_insert_insert_erase nb nc hab hac
  have oa : a ∉ (((tails w).toFinset.erase a).erase b).erase c := by simp
  have ob : b ∉ (((tails w).toFinset.erase a).erase b).erase c := by simp
  have oc : c ∉ (((tails w).toFinset.erase a).erase b).erase c := by simp
  obtain ⟨O, hO⟩ : ∃ O, (((tails w).toFinset.erase a).erase b).erase c = O := ⟨_, rfl⟩
  rw [hO] at ec eb ea oa ob oc
  simp only [coWord_deleteArrow, hT']
  rw [ec, eb, ea,
    sum_powerset_insert_insert (by simp only [Finset.mem_insert]; tauto) ob,
    sum_powerset_insert_insert (by simp only [Finset.mem_insert]; tauto) oc,
    sum_powerset_insert_insert (by simp only [Finset.mem_insert]; tauto) oc,
    sum_powerset_insert_insert (by simp only [Finset.mem_insert]; tauto) ob,
    sum_powerset_insert_insert (by simp only [Finset.mem_insert]; tauto) oc,
    sum_powerset_insert_insert (by simp only [Finset.mem_insert]; tauto) oc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [Finset.mem_powerset] at hT
  exact coTerm_sixComb hw hab hac hbc h1 h2 h3 (fun h => oa (hT h)) (fun h => ob (hT h))
    fun h => oc (hT h)

end SixTerm

namespace ArrowDiagram

/-- The **co-product** of an arrow diagram, in the tensor square of the space of arrow
diagrams: every arrow goes to the left or to the right co-factor, and the pairs of sub-diagrams
obtained in all possible ways are added up. -/
noncomputable def comul (D : ArrowDiagram) : ArrowSpace ⊗[ℚ] ArrowSpace :=
  coWord D.word

/-- The co-product of the diagram of a valid word is the co-product of the word. -/
theorem comul_ofWord [DecidableEq ι] {w : List (ι ⊕ ι)} (hw : Valid w) :
    (ofWord w).comul = coWord w := by
  unfold comul
  rw [word_ofWord hw, renumber_eq_map, coWord_map (renumber_injOn hw)]

/-- **The product is compatible with the co-product.**  The co-product of the juxtaposition of
two arrow diagrams is the product of their co-products. -/
theorem comul_juxtapose (D E : ArrowDiagram) :
    (D.juxtapose E).comul = D.comul * E.comul := by
  unfold juxtapose
  rw [comul_ofWord (valid_append_map D.valid_word E.valid_word),
    coWord_append_map D.valid_word E.valid_word]
  rfl

/-- Two diagrams that differ by a TC relation have the same co-product. -/
theorem comul_eq_of_tcPair {D D' : ArrowDiagram} (h : TCPair D D') : D'.comul = D.comul := by
  obtain ⟨a, -, b, -, hinf, rfl⟩ := h
  have ha : Sum.inl a ∈ D.word := hinf.subset (by simp)
  have hb : Sum.inl b ∈ D.word := hinf.subset (by simp)
  rw [comul_ofWord (D.valid_word.swapLetters ha hb)]
  exact coWord_eq_of_forall (swapLetters_perm ha hb D.valid_word.nodup)
    (of_ofWord_filter_swap_tails D.valid_word hinf)

/-- Two diagrams that differ by an RI relation have the same co-product. -/
theorem comul_eq_of_riPair {D D' : ArrowDiagram} (h : RIPair D D') : D'.comul = D.comul := by
  obtain ⟨a, -, hinf, rfl⟩ := h
  have ha : Sum.inl a ∈ D.word := hinf.subset (by simp)
  have hb : Sum.inr a ∈ D.word := hinf.subset (by simp)
  rw [comul_ofWord (D.valid_word.swapLetters ha hb)]
  exact coWord_eq_of_forall (swapLetters_perm ha hb D.valid_word.nodup)
    (of_ofWord_filter_swap_isolated D.valid_word hinf)

end ArrowDiagram

namespace ArrowSpace

/-- The linear extension of the co-product of diagrams to formal combinations of diagrams. -/
noncomputable def freeComul : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] ArrowSpace ⊗[ℚ] ArrowSpace :=
  Finsupp.lsum ℚ fun D => LinearMap.toSpanSingleton ℚ _ D.comul

/-- The value of the linear extension on a multiple of a diagram. -/
theorem freeComul_single (D : ArrowDiagram) (c : ℚ) :
    freeComul (Finsupp.single D c) = c • D.comul := by
  simp [freeComul]

/-- The co-product vanishes on the TC, RI and 6T relations. -/
theorem freeComul_eq_zero_of_mem {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    freeComul r = 0 := by
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, h, rfl⟩
  · rw [map_sub, freeComul_single, freeComul_single, one_smul, one_smul, sub_eq_zero]
    rcases h with h | h
    · exact (comul_eq_of_tcPair h).symm
    · exact (comul_eq_of_riPair h).symm
  · obtain ⟨hac, h1, h2, h3⟩ := h
    have ma : a ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
    have mb : b ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
    have mc : c ∈ tails D.word := mem_tails.2 (h2.subset (by simp))
    have hv := D.valid_word.triangleSwap ma mb mc
    rw [sum_sixTerms]
    unfold sixComb
    simp only [map_add, map_sub, freeComul_single, one_smul]
    rw [comul_ofWord (D.valid_word.deleteArrow c), comul_ofWord (D.valid_word.deleteArrow b),
      comul_ofWord (D.valid_word.deleteArrow a), comul_ofWord (hv.deleteArrow c),
      comul_ofWord (hv.deleteArrow b), comul_ofWord (hv.deleteArrow a)]
    exact coWord_sixComb D.valid_word hac h1 h2 h3

/-- The **co-product** of the space of arrow diagrams: the linear map to the tensor square
whose value on the class of a diagram is the co-product of the diagram.  It is well defined
because the co-product of diagrams respects the TC, RI and 6T relations. -/
noncomputable def comul : ArrowSpace →ₗ[ℚ] ArrowSpace ⊗[ℚ] ArrowSpace :=
  Submodule.liftQ _ freeComul (Submodule.span_le.2 fun _ hr => freeComul_eq_zero_of_mem hr)

/-- The co-product of the class of a diagram is the co-product of the diagram. -/
theorem comul_of (D : ArrowDiagram) : comul (of D) = D.comul := by
  change freeComul (Finsupp.single D 1) = _
  rw [freeComul_single, one_smul]

/-- **The space of arrow diagrams is a bi-algebra.**  The co-product is multiplicative: the
co-product of a product is the product of the co-products. -/
theorem comul_mul (x y : ArrowSpace) : comul (x * y) = comul x * comul y := by
  refine ArrowSpace.induction_on (P := fun x => comul (x * y) = comul x * comul y) x
    (fun D => ?_) ?_ (fun x z hx hz => ?_) fun c x hx => ?_
  · refine ArrowSpace.induction_on (P := fun y => comul (of D * y) = comul (of D) * comul y) y
      (fun E => ?_) ?_ (fun y z hy hz => ?_) fun c y hy => ?_
    · rw [of_mul_of, comul_of, comul_of, comul_of, ArrowDiagram.comul_juxtapose]
    · rw [mul_zero, map_zero, mul_zero]
    · rw [mul_add, map_add, map_add, mul_add, hy, hz]
    · rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  · rw [zero_mul, map_zero, zero_mul]
  · rw [add_mul, map_add, map_add, add_mul, hx, hz]
  · rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- **The co-product is co-commutative**: exchanging the two co-factors does not change it. -/
theorem comm_comul (x : ArrowSpace) :
    TensorProduct.comm ℚ ArrowSpace ArrowSpace (comul x) = comul x := by
  refine ArrowSpace.induction_on
    (P := fun x => TensorProduct.comm ℚ ArrowSpace ArrowSpace (comul x) = comul x) x
    (fun D => ?_) ?_ (fun x y hx hy => ?_) fun c x hx => ?_
  · rw [comul_of]
    exact comm_coWord D.valid_word
  · rw [map_zero, map_zero]
  · rw [map_add, map_add, hx, hy]
  · rw [map_smul, map_smul, hx]

end ArrowSpace

end WKnot
