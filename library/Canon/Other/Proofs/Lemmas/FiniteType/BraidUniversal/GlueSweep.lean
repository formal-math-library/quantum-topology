import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapGlue
import Canon.Other.Proofs.Lemmas.FiniteType.Zigzag.Value
import Mathlib.Data.Fin.VecNotation

/-!
# Sweeping a chord end across four strands

A loop goes up and down four strands in turn, joining the middle two at the bottom and the outer
two around everything. An end of a chord swept across a horizontal line through the four strands
gives zero, by the four-term and one-term relations. So the sum of the chords at one strand may be
inserted anywhere and is killed, and the loop reduces to the zigzag through three of its strands.

## Main statements

* `Canon.FiniteType.StrandLoop.glue_mul_sum_chord_mul`: the relation of the sweep.
* `Canon.FiniteType.StrandLoop.glue_outerLoop_strandMap`: the reduction to the zigzag.
-/

noncomputable section

namespace Canon.FiniteType.StrandLoop

open HorizontalChordAlgebra StrandBlocks

/-- The loop up the first and third of four strands and down the second and fourth. -/
def outerLoop : StrandLoop 4 where
  strands := [0, 1, 2, 3]
  nodup := by decide
  mem := by decide
  isUp := ![true, false, true, false]

variable {R : Type*} [CommRing R]

/-- Along a word that meets only the names in the range of an injection, the moves of a travelling
end around these names telescope. -/
theorem sum_travel_of_range {α β M : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    [AddCommGroup M] {e : β → α} (he : Function.Injective e) (m : α) {l : List α}
    (hl : ∀ a ∈ l, ∃ q, e q = a) (G : List α → M) :
    ∑ q, travel (e q) m l G = G (l ++ [m]) - G (m :: l) := by
  rw [← sum_travel m l G,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)) fun a _ ha =>
      travel_eq_zero (fun h => ha (by simpa using hl a h)) G,
    Finset.sum_map]
  rfl

/-- In a word with one letter singled out every name stands once. -/
theorem count_map_fst_around {m : ℕ} (u v : List (Fin m × Fin m)) (p : Fin m × Fin m)
    [BEq (Fin u.length ⊕ Option (Fin v.length))]
    [LawfulBEq (Fin u.length ⊕ Option (Fin v.length))]
    (x : Fin u.length ⊕ Option (Fin v.length)) :
    ((around u v p).map Prod.fst).count x = 1 := by
  have hfst : (around u v p).map Prod.fst = (List.finRange u.length).map .inl ++
      .inr none :: (List.finRange v.length).map fun i => .inr (some i) := by
    simp [around, label, Function.comp_def]
  rw [hfst]
  refine List.count_eq_one_of_mem ?_ ?_
  · simp [List.nodup_append, List.nodup_map_iff_inj_on, List.nodup_finRange]
  · rcases x with a | _ | a <;> simp

/-- A chord with one end held on the strand `i` and the other swept over a level gives zero. -/
theorem sum_wordValue_around (u v : List (Fin 4 × Fin 4)) (i : Fin 4) :
    ∑ j, outerLoop.wordValue (R := R) (u ++ (i, j) :: v) = 0 := by
  set L := outerLoop with hL
  by_cases hgood : (∀ p ∈ u, p.1 ≠ p.2) ∧ ∀ p ∈ v, p.1 ≠ p.2
  swap
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [wordValue, labelledValue, if_neg]
    intro h
    have hall : ∀ p ∈ u ++ (i, j) :: v, p.1 ≠ p.2 := fun p hp => by
      rw [← map_snd_label (u ++ (i, j) :: v), List.mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact h x hx
    exact hgood ⟨fun p hp => hall p (by simp [hp]), fun p hp => hall p (by simp [hp])⟩
  let : BEq (Fin u.length ⊕ Option (Fin v.length)) := instBEqOfDecidableEq
  let b : Fin u.length ⊕ Option (Fin v.length) := .inr none
  let U : Fin 4 → List (Fin u.length ⊕ Option (Fin v.length)) :=
    fun s => (ends (label u) s).map .inl
  let W : Fin 4 → List (Fin u.length ⊕ Option (Fin v.length)) :=
    fun s => (ends (label v) s).map fun q => .inr (some q)
  let B : Fin 4 → List (Fin u.length ⊕ Option (Fin v.length)) := fun s => if i = s then [b] else []
  let w : Fin 4 → List (Fin u.length ⊕ Option (Fin v.length)) := fun s => U s ++ B s ++ W s
  let N := u.length + (v.length + 1)
  let g : Fin 4 → List (Fin u.length ⊕ Option (Fin v.length)) → UnframedCircleSum R :=
    fun s l => toCircle N (ChordWord.classOf R N fun _ : Skeleton.circle.Component =>
      L.strands.flatMap (Function.update (fun d => L.orient d (w d)) s l))
  let bottom : Fin 4 → UnframedCircleSum R := fun s =>
    g s (if L.isUp s then b :: L.orient s (w s) else L.orient s (w s) ++ [b])
  let level : Fin 4 → UnframedCircleSum R := fun s =>
    g s (L.orient s (U s ++ (B s ++ [b]) ++ W s))
  have hlow : ∀ s (q : Fin v.length),
      Sum.inr (some q) ∉ U s ∧ Sum.inr (some q) ∉ B s := by
    intro s q
    simp only [U, B, b]
    split_ifs <;> simp
  have htel : ∀ s (G : List (Fin u.length ⊕ Option (Fin v.length)) → UnframedCircleSum R) l,
      (∀ a, a ∈ l → a ∈ W s) →
        ∑ q : Fin v.length, travel (.inr (some q)) b l G = G (l ++ [b]) - G (b :: l) :=
    fun s G l hl => sum_travel_of_range (Sum.inr_injective.comp (Option.some_injective _)) b
      (fun a ha => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 (hl a ha)
        exact ⟨q, rfl⟩) G
  have hstrand : ∀ s, ∑ q : Fin v.length, travel (.inr (some q)) b (L.orient s (w s))
      (g s) = L.endSign s • (bottom s - level s) := by
    intro s
    by_cases hs : L.isUp s
    · have ho : L.orient s (w s) = (W s).reverse ++ ((B s).reverse ++ (U s).reverse) := by
        simp [orient, hs, w, List.reverse_append]
      rw [ho]
      simp only [travel_append _ _ (W s).reverse]
      rw [Finset.sum_add_distrib, htel s _ _ fun a ha => List.mem_reverse.1 ha,
        Finset.sum_eq_zero fun q _ => travel_eq_zero (l := (B s).reverse ++ (U s).reverse)
          (by simp [hlow s q]) _]
      simp [bottom, level, endSign, orient, hs, w, List.reverse_append]
    · have ho : L.orient s (w s) = (U s ++ B s) ++ W s := by
        simp [orient, hs, w]
      rw [ho]
      simp only [travel_append _ _ (U s ++ B s)]
      rw [Finset.sum_add_distrib, htel s _ _ fun a ha => ha,
        Finset.sum_eq_zero fun q _ => travel_eq_zero (l := U s ++ B s) (by simp [hlow s q]) _]
      simp [bottom, level, endSign, orient, hs, w]
  -- the four-term relation
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, i ≠ j₀ := exists_ne i |>.imp fun _ => Ne.symm
  have hcount : ∀ x : Fin u.length ⊕ Option (Fin v.length), ∑ s, (w s).count x =
      if x = b then 1 else 2 := by
    intro x
    have hu : ∀ e ∈ around u v (i, j₀), e.2.1 ≠ e.2.2 := by
      intro e he
      have : e.2 ∈ u ++ (i, j₀) :: v := by
        have := List.mem_map_of_mem (f := Prod.snd) he
        simpa [around, Function.comp_def, map_snd_label] using this
      rcases List.mem_append.1 this with h | h
      · exact hgood.1 _ h
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; exact hj₀
        · exact hgood.2 _ h
    have hone := count_map_fst_around u v (i, j₀) x
    have h2 := sum_count_ends hu x
    rw [hone] at h2
    have hs : ∀ s, (ends (around u v (i, j₀)) s).count x =
        (w s).count x + if j₀ = s then (if b = x then 1 else 0) else 0 := by
      intro s
      rw [ends_around]
      simp only [w, U, W, B, List.count_append]
      rcases eq_or_ne i s with rfl | h
      · simp [hj₀.symm, b]
      · rcases eq_or_ne j₀ s with rfl | h' <;> (simp [*, b, List.count_singleton]; try omega)
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
    rcases eq_or_ne x b with h | h
    · subst h; simp only [if_true] at h2 ⊢; omega
    · simp only [if_neg h, if_neg h.symm] at h2 ⊢; omega
  have hsweep : ∑ s, L.endSign s • (bottom s - level s) = 0 := by
    simp only [← hstrand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h4 := congrArg (toCircle (R := R) N) (sum_travel_classOf_eq_zero (R := R)
      (fun _ : Skeleton.circle.Component => L.strands.flatMap fun s => L.orient s (w s))
      (.inr (some q)) b (by simp [b]) (n := N) (by simp [N])
      fun x => by
        rw [Fintype.sum_sum_type]
        simp only [Fin.sum_univ_one, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero]
        exact (L.count_flatMap_orient _ x).trans (hcount x))
    rw [map_sum, map_zero, Fintype.sum_sum_type] at h4
    simp only [Fin.sum_univ_one, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty,
      add_zero] at h4
    rw [← h4]
    refine Eq.trans ?_ (travel_map_addHom (toCircle (R := R) N).toAddMonoidHom _ _ _ _)
    rw [travel_flatMap L.nodup _ b, L.sum_map_strands]
    refine Finset.sum_congr rfl fun s _ => congrArg _ (funext fun l => ?_)
    show toCircle N _ = toCircle N _
    refine congrArg _ (congrArg _ (funext fun d => ?_))
    rcases d with d | d
    · simp [Subsingleton.elim d 0]
    · exact d.elim0
  -- at the bottom the sweep is closed
  have hbottom : ∑ s, L.endSign s • bottom s = 0 := by
    have h12 : bottom 1 = bottom 2 := by
      simp [bottom, g, hL, outerLoop, Function.update_apply]
    have h03 : bottom 3 = bottom 0 := by
      simp only [bottom, g]
      refine congrArg _ (ChordWord.classOf_congr_order fun c => ?_)
      rcases c with c | c
      · simp [hL, outerLoop]
        simp only [← List.append_assoc]
        exact List.isRotated_append
      · exact c.elim0
    simp [Fin.sum_univ_four, h12, h03, hL, outerLoop, endSign]
  -- the held end next to the moving one is isolated
  have hself : level i = 0 := by
    simp only [level, g, B, if_true]
    obtain ⟨p, r, hp⟩ : ∃ p r, L.strands.flatMap (Function.update (fun d => L.orient d (w d)) i
        (L.orient i (U i ++ ([b] ++ [b]) ++ W i))) = p ++ b :: b :: r := by
      obtain ⟨l₁, l₂, h⟩ := List.append_of_mem (L.mem i)
      rw [h, List.flatMap_append, List.flatMap_cons, Function.update_self]
      generalize l₁.flatMap _ = F₁
      generalize l₂.flatMap _ = F₂
      by_cases hs : L.isUp i
      · exact ⟨F₁ ++ (W i).reverse, (U i).reverse ++ F₂, by simp [orient, hs]⟩
      · exact ⟨F₁ ++ U i, W i ++ F₂, by simp [orient, hs]⟩
    rw [hp]
    exact toCircle_classOf_cons_cons N b (r := r ++ p)
      (by simpa using List.isRotated_append (l := p) (l' := b :: b :: r))
  -- each term is a level
  have hterm : ∀ s, L.wordValue (R := R) (u ++ (i, s) :: v) =
      (L.wordSign u * L.wordSign v * L.endSign i) • L.endSign s • level s := by
    intro s
    rcases eq_or_ne i s with rfl | hs
    · rw [hself, smul_zero, smul_zero, wordValue_diag]
    have hsnd : (around u v (i, s)).map Prod.snd = u ++ (i, s) :: v := by
      conv_rhs => rw [← map_snd_label u, ← map_snd_label v]
      simp [around, Function.comp_def]
    rw [wordValue_around, labelledValue, if_pos, hsnd, smul_smul]
    · refine congrArg₂ (· • ·) ?_ (congrArg _ (congrArg _ (funext fun _ => ?_)))
      · simp only [wordSign, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        ring
      · refine List.flatMap_congr fun d _ => ?_
        rw [ends_around]
        rcases eq_or_ne d s with rfl | hd
        · rw [Function.update_self]
          simp [U, W, B, b, hs]
        · rw [Function.update_of_ne hd]
          simp [w, U, W, B, b, hd.symm]
    · intro x hx
      have : x.2 ∈ u ++ (i, s) :: v := hsnd ▸ List.mem_map_of_mem hx
      rcases List.mem_append.1 this with h | h
      · exact hgood.1 _ h
      · rcases List.mem_cons.1 h with h | h
        · rw [h]; exact hs
        · exact hgood.2 _ h
  simp only [hterm, ← Finset.smul_sum]
  simp only [smul_sub, Finset.sum_sub_distrib, hbottom, zero_sub, neg_eq_zero] at hsweep
  rw [hsweep, smul_zero]

/-- Gluing the four strands kills the sum of the chords at one of them, wherever it is put. -/
theorem glue_mul_sum_chord_mul (x y : HorizontalChordAlgebra R 4) (i : Fin 4) :
    outerLoop.glue (x * (∑ j, chord i j) * y) = 0 := by
  refine chordsInside_induction (outerLoop.glue ∘ₗ LinearMap.mulRight R ((∑ j, chord i j) * y)) 0
    (fun u _ => ?_) (mem_chordsInside_univ x) |> fun h => by simpa [mul_assoc] using h
  refine chordsInside_induction
    (outerLoop.glue ∘ₗ LinearMap.mulLeft R (chordWordProd R u * ∑ j, chord i j)) 0
    (fun v _ => ?_) (mem_chordsInside_univ y) |> fun h => by simpa [mul_assoc] using h
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
  rw [← sum_wordValue_around (R := R) u v i]
  simp [Finset.mul_sum, Finset.sum_mul, ← glue_prod, chordWordProd, mul_assoc]

/-- Products of factors that differ by sums of chords at single strands glue to one value. -/
theorem glue_prod_ofFn_congr : ∀ {k : ℕ} (X Y : Fin k → HorizontalChordAlgebra R 4)
    (c : Fin k → Fin 4 → R), (∀ a, X a = Y a + ∑ i, c a i • ∑ j, chord i j) →
    ∀ z, outerLoop.glue (z * (List.ofFn X).prod) = outerLoop.glue (z * (List.ofFn Y).prod)
  | 0, X, Y, _, _, z => by simp
  | k + 1, X, Y, c, h, z => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc,
      glue_prod_ofFn_congr _ _ (fun a => c a.succ) (fun a => h a.succ), h 0, mul_add, add_mul,
      map_add, Finset.mul_sum (a := z), Finset.sum_mul, map_sum]
    simp [glue_mul_sum_chord_mul]

/-- Without chords at the last strand the four strands are the zigzag, read from the other
side. -/
theorem glue_outerLoop_strandMap (z : HorizontalChordAlgebra R 3) :
    outerLoop.glue (strandMap ![some 2, some 1, some 0, none] z) = zigzagLoop.glue z :=
  map_strandMap_embedding zigzagLoop outerLoop zigzagLoop.glue outerLoop.glue zigzagLoop.glue_prod
    outerLoop.glue_prod ⟨![2, 1, 0], by decide⟩ _ (by decide) (by decide) (by decide) z

/-- The zigzag kills a chord at its cap. -/
theorem glue_zigzagLoop_chord_mul (z : HorizontalChordAlgebra R 3) :
    zigzagLoop.glue (chord 1 2 * z) = 0 := by
  refine map_eq_zero_of_mem_capSubmodule (L := zigzagLoop) _ zigzagLoop.glue_prod
    (a := 1) (b := 2) (rest := [0]) (by rfl) rfl rfl (Submodule.subset_span
      ⟨1, one_mem _, chord 1 2, Set.mem_insert _ _, z, by simp⟩)

/-- The zigzag kills a chord at its cup. -/
theorem glue_zigzagLoop_mul_chord (z : HorizontalChordAlgebra R 3) :
    zigzagLoop.glue (z * chord 0 1) = 0 := by
  refine map_eq_zero_of_mem_cupSubmodule (L := zigzagLoop) _ zigzagLoop.glue_prod
    (a := 1) (b := 0) (rest := [2]) ⟨1, rfl⟩ rfl rfl (Submodule.subset_span
      ⟨1, one_mem _, chord 1 0, Set.mem_insert _ _, z, by simp [chord_comm 0 1]⟩)

end Canon.FiniteType.StrandLoop

end
