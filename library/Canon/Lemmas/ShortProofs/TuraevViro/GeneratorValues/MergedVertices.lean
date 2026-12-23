/-
The vertices and the 2-cells of a decomposition with two 2-cells merged along a loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeSquare

/-!
# Vertices after a loop is taken out

When the two 2-cells at a loop are merged, the rotation is kept away from the vertex of the loop,
and the darts at that vertex stay at one vertex of the old decomposition.  A dart in one of the
two 2-cells is in the merged one, and two other darts share a 2-cell if they did before.

## Main results

* `HasMergedCell.rot_apply_of_ne`, `HasMergedCell.vert_eq`, `HasMergedCell.vert_eq_of_ne`: the
  vertices.
* `HasMergedCell.face_eq_new`, `HasMergedCell.face_eq_of_face_eq`: the 2-cells.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open StringNet

/-- A list of iterates equal to another one gives the successors. -/
theorem apply_succ_of_map_iterate {α γ : Type*} {s : α → α} {f : γ → γ} {ι : α → γ} {c : α}
    {b : γ} {n n' : ℕ} (h : (List.iterate s c n).map ι = List.iterate f b n') (hc : s^[n] c = c)
    (hb : f^[n'] b = b) {z : α} (hz : z ∈ List.iterate s c n) : ι (s z) = f (ι z) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1 hz
  obtain rfl : n = n' := by simpa using congrArg List.length h
  have hat : ∀ i, i ≤ n → ι (s^[i] c) = f^[i] b := by
    have hlt : ∀ i, i < n → ι (s^[i] c) = f^[i] b := fun i hi => by
      have := List.getElem_of_eq h (i := i) (by simpa using hi)
      rw [List.getElem_map, List.getElem_iterate, List.getElem_iterate] at this
      exact this
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · exact hlt i hi
    · rw [hc, hb]
      exact hlt 0 (by omega)
  rw [← Function.iterate_succ_apply' s, hat _ hm, hat _ hm.le, Function.iterate_succ_apply']

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'} {em : E' → E}
  {g : F'} {K₁ K₂ : List D} {d : D}

/-- The face step goes to the vertex of the other end. -/
theorem vert_faceStep (x : D) : M.vert ((M.rot⁻¹ * M.flip) x) = M.vert (M.flip x) := by
  rw [← M.vert_rot_eq]
  simp

/-- The word after a side is the walk from the next one without the side. -/
theorem walk_tail_eq_iterate {x : D} {K : List D} (h : walk M x = x :: K) :
    K = List.iterate (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) x) K.length ∧
      (⇑(M.rot⁻¹ * M.flip))^[K.length + 1] x = x := by
  have hlen : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) x = K.length + 1 := by
    simpa [walk] using congrArg List.length h
  refine ⟨?_, hlen ▸ Function.iterate_minimalPeriod⟩
  rw [walk, hlen, List.iterate, List.cons.injEq] at h
  exact h.2.symm

namespace HasMergedCell

variable (hM : HasMergedCell M M' ι o o' base base' em g (K₁ ++ K₂))
  (hw₁ : walk M d = d :: K₁) (hw₂ : walk M (M.flip d) = M.flip d :: K₂)
include hM

/-- A dart over one of the merged words is in the merged cell. -/
theorem face_eq_new {x : D'} (hx : ι x ∈ K₁ ++ K₂) : M'.face x = g := by
  rw [← hM.walk_new, List.mem_map] at hx
  obtain ⟨y, hy, e⟩ := hx
  obtain rfl := hM.injective e
  exact ((mem_walk_iff M' _ _).1 hy).trans (hM.face_base g)

include hw₁ hw₂ in
/-- A dart over the 2-cells at the side is in the merged one. -/
theorem face_eq_new_of_face {x : D'} (hr : Set.range ι = {d, M.flip d}ᶜ)
    (hx : M.face (ι x) = M.face d ∨ M.face (ι x) = M.face (M.flip d)) : M'.face x = g := by
  refine hM.face_eq_new ?_
  have hout : ι x ∉ ({d, M.flip d} : Set D) := by
    rw [← Set.mem_compl_iff, ← hr]
    exact ⟨x, rfl⟩
  rcases hx with e | e
  · have h := (mem_walk_iff M d (ι x)).2 e
    rw [hw₁, List.mem_cons] at h
    exact List.mem_append_left _ (h.resolve_left fun e => hout (Or.inl e))
  · have h := (mem_walk_iff M (M.flip d) (ι x)).2 e
    rw [hw₂, List.mem_cons] at h
    exact List.mem_append_right _ (h.resolve_left fun e => hout (Or.inr e))

/-- Other darts share a 2-cell if they did above. -/
theorem face_eq_of_face_eq {x y : D'} (hx : M'.face x ≠ g) (hy : M'.face y ≠ g)
    (h : M.face (ι x) = M.face (ι y)) : M'.face x = M'.face y := by
  have e : base' (M'.face x) = base' (M'.face y) := hM.injective (by
    rw [← hM.base_old _ hx, ← hM.base_old _ hy, hM.face_old _ hx, hM.face_old _ hy, h])
  rw [← hM.face_base (M'.face x), ← hM.face_base (M'.face y), e]

include hw₁ hw₂ in
/-- A dart over a merged cell is over one of the two 2-cells. -/
theorem face_of_face_eq_new {x : D'} (hx : M'.face x = g) :
    M.face (ι x) = M.face d ∨ M.face (ι x) = M.face (M.flip d) := by
  have h : ι x ∈ K₁ ++ K₂ := hM.walk_new ▸ List.mem_map_of_mem
    ((mem_walk_iff M' _ _).2 (hx.trans (hM.face_base g).symm))
  rcases List.mem_append.1 h with h | h
  · exact Or.inl ((mem_walk_iff M d _).1 (hw₁ ▸ List.mem_cons_of_mem _ h))
  · exact Or.inr ((mem_walk_iff M _ _).1 (hw₂ ▸ List.mem_cons_of_mem _ h))

variable (hloop : M.vert (M.flip d) = M.vert d)
include hw₁ hw₂ hloop

/-- The face step is kept, or joins two darts at the vertex of the loop. -/
theorem faceStep_or (z : D') :
    ι ((M'.rot⁻¹ * M'.flip) z) = (M.rot⁻¹ * M.flip) (ι z) ∨
      M.vert (M.flip (ι z)) = M.vert d ∧
        M.vert (ι ((M'.rot⁻¹ * M'.flip) z)) = M.vert d := by
  by_cases hz : M'.face z = g
  · obtain ⟨m, hm, rfl⟩ : ∃ m, m < Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' g) ∧
        (⇑(M'.rot⁻¹ * M'.flip))^[m] (base' g) = z := by
      simpa [walk, eq_comm] using (mem_walk_iff M' (base' g) z).2
        (hz.trans (hM.face_base g).symm)
    set s := ⇑(M.rot⁻¹ * M.flip)
    set n := Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' g)
    have hL := hM.walk_new
    obtain ⟨hK₁, hp₁⟩ := walk_tail_eq_iterate hw₁
    obtain ⟨hK₂, hp₂⟩ := walk_tail_eq_iterate hw₂
    have hn : n = K₁.length + K₂.length := by simpa [walk, n] using congrArg List.length hL
    have hat : ∀ i, (hi : i < n) → ι ((⇑(M'.rot⁻¹ * M'.flip))^[i] (base' g)) =
        if i < K₁.length then s^[i] (s d) else s^[i - K₁.length] (s (M.flip d)) := fun i hi => by
      have := List.getElem_of_eq hL (i := i) (by simpa [walk, n] using hi)
      rw [List.getElem_map, List.getElem_append] at this
      simp only [walk, List.getElem_iterate] at this
      rw [this]
      split
      · rw [List.getElem_of_eq hK₁, List.getElem_iterate]
      · rw [List.getElem_of_eq hK₂, List.getElem_iterate]
    have hvs : ∀ x, M.vert (s x) = M.vert (M.flip x) := vert_faceStep
    have hhead : ∀ i, i < n → (i = 0 ∨ i = K₁.length) →
        M.vert (ι ((⇑(M'.rot⁻¹ * M'.flip))^[i] (base' g))) = M.vert d := fun i hi h => by
      rw [hat i hi]
      split
      · obtain rfl : i = 0 := by omega
        rw [Function.iterate_zero, id_eq, hvs, hloop]
      · rw [show i - K₁.length = 0 by omega, Function.iterate_zero, id_eq, hvs, M.flip_flip]
    rw [← Function.iterate_succ_apply' (f := ⇑(M'.rot⁻¹ * M'.flip))]
    by_cases h₁ : m + 1 = K₁.length
    · right
      refine ⟨?_, ?_⟩
      · rw [← vert_faceStep, hat m hm, if_pos (by omega)]
        show M.vert (s (s^[m] (s d))) = _
        rw [← Function.iterate_succ_apply' s, ← Function.iterate_succ_apply s,
          show m.succ.succ = K₁.length + 1 by omega, hp₁]
      · by_cases h₂ : m + 1 < n
        · exact hhead _ h₂ (Or.inr h₁)
        · rw [show m.succ = n by omega, Function.iterate_minimalPeriod]
          exact hhead 0 (by omega) (Or.inl rfl)
    by_cases h₂ : m + 1 = n
    · right
      refine ⟨?_, ?_⟩
      · rw [← vert_faceStep, hat m hm, if_neg (by omega)]
        show M.vert (s (s^[m - K₁.length] (s (M.flip d)))) = _
        rw [← Function.iterate_succ_apply' s, ← Function.iterate_succ_apply s,
          show (m - K₁.length).succ.succ = K₂.length + 1 by omega, hp₂, hloop]
      · rw [show m.succ = n from h₂, Function.iterate_minimalPeriod]
        exact hhead 0 (by omega) (Or.inl rfl)
    left
    rw [hat _ (by omega), hat m hm]
    by_cases h₃ : m < K₁.length
    · rw [if_pos h₃, if_pos (by omega)]
      exact Function.iterate_succ_apply' s m _
    · rw [if_neg h₃, if_neg (by omega), show m + 1 - K₁.length = m - K₁.length + 1 by omega]
      exact Function.iterate_succ_apply' s _ _
  · exact Or.inl (apply_succ_of_map_iterate
      (show (List.iterate (M'.rot⁻¹ * M'.flip) (base' (M'.face z)) _).map ι = _ from
        hM.walk_old _ hz)
      Function.iterate_minimalPeriod Function.iterate_minimalPeriod
      ((mem_walk_iff M' _ _).2 (hM.face_base _).symm))

/-- The rotation away from the vertex of the loop is kept. -/
theorem rot_apply_of_ne {x : D'} (hx : M.vert (ι x) ≠ M.vert d) :
    ι (M'.rot x) = M.rot (ι x) := by
  obtain ⟨z, rfl⟩ := (M'.rot⁻¹ * M'.flip).surjective x
  rcases hM.faceStep_or hw₁ hw₂ hloop z with e | ⟨-, e⟩
  · rw [e]
    simp [hM.flip_apply]
  · exact absurd e hx

/-- The rotation keeps the vertex above. -/
theorem vert_rot (x : D') : M.vert (ι (M'.rot x)) = M.vert (ι x) := by
  obtain ⟨z, rfl⟩ := (M'.rot⁻¹ * M'.flip).surjective x
  rcases hM.faceStep_or hw₁ hw₂ hloop z with e | ⟨e, e'⟩
  · rw [e, vert_faceStep]
    simp [hM.flip_apply]
  · rw [e', ← e]
    simp [hM.flip_apply]

/-- Darts at one vertex are over darts at one vertex. -/
theorem vert_eq {x y : D'} (h : M'.vert x = M'.vert y) : M.vert (ι x) = M.vert (ι y) := by
  obtain ⟨n, rfl⟩ := ((M'.vert_eq_iff _ _).1 h).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow]
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hM.vert_rot hw₁ hw₂ hloop, ih]

/-- Darts over one vertex other than that of the loop are at one vertex. -/
theorem vert_eq_of_ne {x y : D'} (hx : M.vert (ι x) ≠ M.vert d)
    (h : M.vert (ι x) = M.vert (ι y)) : M'.vert x = M'.vert y := by
  obtain ⟨n, hn⟩ := ((M.vert_eq_iff _ _).1 h).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hn
  have hit : ∀ m, ι ((⇑M'.rot)^[m] x) = (⇑M.rot)^[m] (ι x) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hM.rot_apply_of_ne hw₁ hw₂ hloop ?_, ih]
      rw [ih]
      refine fun e => hx (Eq.trans ?_ e)
      refine ((M.vert_eq_iff _ _).2 ?_).symm
      rw [Equiv.Perm.iterate_eq_pow]
      exact Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _)
  obtain rfl : (⇑M'.rot)^[n] x = y := hM.injective ((hit n).trans hn)
  rw [M'.vert_eq_iff, Equiv.Perm.iterate_eq_pow]
  exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

end HasMergedCell

end ShortProofs.TuraevViroExtended

end
