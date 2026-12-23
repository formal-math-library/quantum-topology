/-
The branches along the two cells that differ by a slide.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorSteps
import Canon.Lemmas.StringNet.EdgeAdd

/-!
# The branches along slid cells

A decomposition has a triangle with the sides `L'`, `P`, `Q` and a 2-cell that runs from `L`
through the branches `a`, `r` and `c`.  In both decompositions with `L` or `Q` erased the darts
of the three branches are those of the decomposition with the edge, in the same order.

## Main results

* `TreeShape.branch_segments`: the segments of a word, along a map of darts.
* `EraseCompatible.nested_segments`, `EraseCompatible.beside_segments`: the three branches.
-/

universe v u t

open StringNet

namespace ShortProofs.TuraevViroExtended

/-- A branch and the darts after it, along a map of darts. -/
theorem TreeShape.branch_segments {ι ι' : Type t} {s : ι → ι} {s' : ι' → ι'} (j : ι → ι')
    (a : TreeShape) {n : ℕ} {x : ι} {y : ι'}
    (h : ∀ m < a.len (n + 1), j (s^[m] x) = s'^[m] y) :
    (∀ m < a.len 0, j (s^[m] x) = s'^[m] y) ∧
      ∀ m < n, j (s^[m] (s (a.last s x))) = s'^[m] (s' (a.last s' y)) := by
  have hN := a.len_eq_add (n + 1)
  refine ⟨fun m hm => h m (by omega), fun m hm => ?_⟩
  have := h (a.len (m + 1)) (by rw [a.len_eq_add (m + 1)]; omega)
  rwa [a.iterate_len s, a.iterate_len s', Function.iterate_succ_apply,
    Function.iterate_succ_apply] at this

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {o : Orientation M} {o' : Orientation M'}
  {base : F → D} {base' base'' : F' → D'} {a r c : TreeShape} {L P Q : D}

open TreeShape

/-- The three branches in the decomposition with `L` erased. -/
theorem EraseCompatible.nested_segments
    (hc : EraseCompatible M M' ι (M.flip L) o o' base base') {f₁ : F'}
    (hf : hc.1.faceMap (M.face (M.flip L)) = f₁) (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P) :
    let s := ⇑(M.rot⁻¹ * M.flip)
    let s' := ⇑(M'.rot⁻¹ * M'.flip)
    let x := s' (s' (base' f₁))
    (∀ m < a.len 0, ι (s'^[m] x) = s^[m] (s L)) ∧
      (∀ m < r.len 0, ι (s'^[m] (s' (a.last s' x))) = s^[m] (s (M.flip Q))) ∧
        ∀ m < c.len 0,
          ι (s'^[m] (s' (r.last s' (s' (a.last s' x))))) = s^[m] (s (M.flip P)) := by
  intro s s' x
  have hw := hc.map_walk_new f₁ (hf ▸ hc.new_faceMap)
  have hL : (walk M (M.flip (M.flip L))).tail =
      List.iterate s (s L) (a.len (r.len (c.len 0 + 1) + 1)) := by
    rw [M.flip_flip, walk, hn]
    rfl
  rw [hL, hΔ] at hw
  have hlen := congrArg List.length hw
  simp only [walk, List.length_map, List.length_iterate, List.length_append, List.tail_cons,
    List.length_cons, List.length_nil] at hlen
  have hseg : ∀ m < a.len (r.len (c.len 0 + 1) + 1), ι (s'^[m] x) = s^[m] (s L) := fun m hm => by
    have h := List.getElem_of_eq hw (i := 2 + m) (by
      rw [List.length_map, walk, List.length_iterate, hlen]
      omega)
    simp only [walk, List.getElem_map, List.getElem_iterate, List.tail_cons] at h
    rw [List.getElem_append_right (by simp)] at h
    simp only [List.getElem_iterate, List.length_cons, List.length_nil] at h
    rw [show 2 + m - (0 + 1 + 1) = m by omega, show 2 + m = m + 2 by omega,
      Function.iterate_add_apply] at h
    exact h
  obtain ⟨hsa, hrest⟩ := a.branch_segments ι hseg
  rw [hQ] at hrest
  obtain ⟨hsr, hc'⟩ := r.branch_segments ι hrest
  rw [hP] at hc'
  exact ⟨hsa, hsr, hc'⟩

/-- The three branches in the decomposition with `Q` erased. -/
theorem EraseCompatible.beside_segments (hc : EraseCompatible M M' ι Q o o' base base') {f₂ : F'}
    (hf : hc.1.faceMap (M.face Q) = f₂) (hL : ι (base'' f₂) = L)
    (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P) :
    let s := ⇑(M.rot⁻¹ * M.flip)
    let s' := ⇑(M'.rot⁻¹ * M'.flip)
    let x := s' (base'' f₂)
    let y := s' (s' (a.last s' x))
    (∀ m < a.len 0, ι (s'^[m] x) = s^[m] (s L)) ∧
      (∀ m < r.len 0, ι (s'^[m] y) = s^[m] (s (M.flip Q))) ∧
        ∀ m < c.len 0, ι (s'^[m] (s' (r.last s' y))) = s^[m] (s (M.flip P)) := by
  intro s s' x y
  have h3 : Function.minimalPeriod s (M.flip L) = 3 := by
    have := congrArg List.length hΔ
    rwa [List.length_iterate] at this
  have h1 : s (M.flip L) = P ∧ s P = Q := by
    have hl := hΔ
    rw [walk, h3] at hl
    have e : s (M.flip L) = P := (List.cons.inj (List.cons.inj hl).2).1
    exact ⟨e, e ▸ (List.cons.inj (List.cons.inj (List.cons.inj hl).2).2).1⟩
  have hsQ : s^[2] (M.flip L) = Q := by
    rw [Function.iterate_succ_apply, h1.1]
    exact h1.2
  have hQl : s Q = M.flip L := by
    have h := Function.iterate_minimalPeriod (f := s) (x := M.flip L)
    rw [h3, Function.iterate_succ_apply'] at h
    rwa [hsQ] at h
  have hper : ∀ (m : ℕ) (x : D), Function.minimalPeriod s (s^[m] x) = Function.minimalPeriod s x :=
    fun m x => Function.minimalPeriod_apply_iterate
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts x) m
  have hsq : s^[a.len 0 + 1] L = M.flip Q :=
    (Function.iterate_succ_apply s _ L).trans ((a.iterate_len s 0 (s L)).trans hQ)
  have hwQ : (walk M Q).tail = [M.flip L, P] := by
    rw [walk, ← hsQ, hper, h3, hsQ]
    show [s Q, s (s Q)] = _
    rw [hQl, h1.1]
  have hwq : (walk M (M.flip Q)).tail =
      List.iterate s (s (M.flip Q)) (a.len (r.len (c.len 0 + 1) + 1)) := by
    rw [walk, ← hsq, hper, hn, hsq]
    rfl
  have hR : s^[r.len (c.len 0 + 1)] (s (M.flip Q)) = L := by
    have h := Function.iterate_minimalPeriod (f := s) (x := L)
    rw [hn, Function.iterate_succ_apply, a.iterate_len, Function.iterate_succ_apply, hQ] at h
    exact h
  have hw := hc.map_walk_new f₂ (hf ▸ hc.new_faceMap)
  rw [hwQ, hwq] at hw
  set u := base' f₂
  have hlen := congrArg List.length hw
  simp only [walk, List.length_map, List.length_iterate, List.length_append,
    List.length_cons, List.length_nil] at hlen
  have hA := a.len_eq_add (r.len (c.len 0 + 1) + 1)
  have hseg : ∀ m < a.len (r.len (c.len 0 + 1) + 1),
      ι (s'^[m] (s' (s' u))) = s^[m] (s (M.flip Q)) := fun m hm => by
    have h := List.getElem_of_eq hw (i := 2 + m) (by
      rw [List.length_map, walk, List.length_iterate, hlen]
      omega)
    simp only [walk, List.getElem_map, List.getElem_iterate] at h
    rw [List.getElem_append_right (by simp)] at h
    simp only [List.getElem_iterate, List.length_cons, List.length_nil] at h
    rw [show 2 + m - (0 + 1 + 1) = m by omega, show 2 + m = m + 2 by omega,
      Function.iterate_add_apply] at h
    exact h
  have hroot : base'' f₂ = s'^[r.len (c.len 0 + 1)] (s' (s' u)) :=
    hc.1.injective (hL.trans (hR.symm.trans (hseg _ (by omega)).symm))
  have hsa : ∀ m < a.len 0, ι (s'^[m] x) = s^[m] (s L) := fun m hm => by
    have h := hseg (m + 1 + r.len (c.len 0 + 1)) (by omega)
    rwa [Function.iterate_add_apply s', ← hroot, Function.iterate_succ_apply s',
      Function.iterate_add_apply s, hR, Function.iterate_succ_apply s] at h
  have hy : y = s' (s' u) := by
    have h := Function.iterate_minimalPeriod (f := s') (x := u)
    rw [hlen, show 0 + 1 + 1 + a.len (r.len (c.len 0 + 1) + 1) =
      a.len 0 + 1 + r.len (c.len 0 + 1) + 2 by omega,
      Function.iterate_add_apply s' (a.len 0 + 1 + r.len (c.len 0 + 1)) 2,
      Function.iterate_add_apply s' (a.len 0 + 1)] at h
    change s'^[a.len 0 + 1] (s'^[r.len (c.len 0 + 1)] (s' (s' u))) = u at h
    rw [← hroot, Function.iterate_succ_apply, a.iterate_len] at h
    exact congrArg (fun z => s' (s' z)) h
  have hrest : ∀ m < r.len (c.len 0 + 1), ι (s'^[m] y) = s^[m] (s (M.flip Q)) := fun m hm => by
    rw [hy]
    exact hseg m (by omega)
  obtain ⟨hsr, hc'⟩ := r.branch_segments ι hrest
  rw [hP] at hc'
  exact ⟨hsa, hsr, hc'⟩

end ShortProofs.TuraevViroExtended
