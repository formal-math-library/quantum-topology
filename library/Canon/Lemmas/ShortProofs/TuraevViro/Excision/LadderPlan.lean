/-
Plans for ladder bands between two circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.MergePlan

/-!
# Merging a ladder band

An annulus between two circles with equally many sides is cut along an edge between their first
vertices; facing sides bound squares, each divided by one of its diagonals, and the triangles are
hung on one after another.  The erasure of the inner edges merges them into the polygon.

* `TuraevViro.Excision.MergePlan.exists_splice`: one more 2-cell hung on a side.
* `TuraevViro.Excision.MergePlan.exists_square`: the two triangles of one more square hung on.
* `TuraevViro.Excision.MergePlan.exists_ladder`: the plan of a ladder band.
-/

universe t s

namespace TuraevViro.Excision.MergePlan

variable {α : Type t} {J : Type s} {word : J → List α}

/-- A list rotated to another one, cut at the first element of that one. -/
theorem exists_cut_of_isRotated {w R : List α} {b : α} (h : w ~r b :: R) :
    ∃ R₁ R₂, w = R₁ ++ b :: R₂ ∧ R₂ ++ R₁ = R := by
  obtain ⟨n, rfl⟩ := h.symm
  rw [← List.rotate_mod]
  have hn : n % (R.length + 1) < R.length + 1 := Nat.mod_lt n R.length.succ_pos
  rw [List.length_cons, List.rotate_eq_drop_append_take (by simp only [List.length_cons]; omega)]
  rcases n % (R.length + 1) with _ | m
  · exact ⟨[], R, by simp, by simp⟩
  · exact ⟨R.drop m, R.take m, by simp, List.take_append_drop m R⟩

/-- A plan for a list is a plan for an equal list. -/
theorem exists_congr {L L' : List α} (h : L = L') (P : MergePlan word L) :
    ∃ P' : MergePlan word L', P'.faces = P.faces ∧ P'.spokes = P.spokes := by
  subst h
  exact ⟨P, rfl, rfl⟩

/-- One 2-cell, read from any of its sides. -/
theorem exists_start {L : List α} {j : J} (h : word j ~r L) :
    ∃ P : MergePlan word L, P.faces = [j] ∧ P.spokes = [] := by
  rcases L with _ | ⟨b, R⟩
  · exact exists_congr (List.isRotated_nil_iff.1 h) (.start j)
  · obtain ⟨R₁, R₂, hw, hR⟩ := exists_cut_of_isRotated h
    obtain ⟨P, hP, hP'⟩ := exists_congr hw (.start j)
    obtain ⟨Q, hQ, hQ'⟩ := exists_congr (congrArg (List.cons b) hR) (.turn R₁ (b :: R₂) P)
    exact ⟨Q, hQ.trans hP, hQ'.trans hP'⟩

/-- A 2-cell hung on the side `d` of the merged one by its side `b`. -/
theorem exists_splice {A B R : List α} {d b : α} {j : J} (P : MergePlan word (A ++ d :: B))
    (h : word j ~r b :: R) :
    ∃ P' : MergePlan word (A ++ R ++ B),
      P'.faces = j :: P.faces ∧ P'.spokes = (d, b) :: P.spokes := by
  obtain ⟨R₁, R₂, hw, rfl⟩ := exists_cut_of_isRotated h
  obtain ⟨Q, hQ, hQ'⟩ := exists_congr (L' := B ++ (A ++ (R₂ ++ R₁))) (by simp)
    (.merge (a := d) (L := B ++ A) j R₁ b R₂ hw (.turn A (d :: B) P))
  obtain ⟨S, hS, hS'⟩ := exists_congr (L' := A ++ (R₂ ++ R₁) ++ B) (by simp)
    (.turn B (A ++ (R₂ ++ R₁)) Q)
  exact ⟨S, hS.trans hQ, hS'.trans hQ'⟩

variable {W : Type*} (dart : W → W → α) (x yb : ℕ → W) (χ : ℕ → Bool)

/-- The third vertices of the two triangles of the square `i`: the diagonal runs from `x (i + 1)`
when `χ i`, and from `x i` otherwise. -/
theorem exists_square {i : ℕ} {f g : J} {A B : List α}
    (hf : word f ~r [dart (cond (χ i) (yb i) (yb (i + 1))) (x i), dart (x i) (x (i + 1)),
      dart (x (i + 1)) (cond (χ i) (yb i) (yb (i + 1)))])
    (hg : word g ~r [dart (yb (i + 1)) (yb i), dart (yb i) (cond (χ i) (x (i + 1)) (x i)),
      dart (cond (χ i) (x (i + 1)) (x i)) (yb (i + 1))])
    (P : MergePlan word (A ++ dart (x i) (yb i) :: B)) :
    ∃ P' : MergePlan word ((A ++ [dart (x i) (x (i + 1))]) ++
        dart (x (i + 1)) (yb (i + 1)) :: dart (yb (i + 1)) (yb i) :: B),
      P'.faces.Perm (f :: g :: P.faces) ∧ P'.spokes ≠ [] ∧
        ∀ e ∈ P'.spokes, e ∈ P.spokes ∨ ∃ u w, e = (dart u w, dart w u) := by
  cases hχ : χ i <;> rw [hχ] at hf hg <;> simp only [cond_false, cond_true] at hf hg
  · obtain ⟨Q, hQ, hQ'⟩ := exists_splice P
      (hg.trans ⟨1, rfl⟩ : word g ~r [dart (yb i) (x i), dart (x i) (yb (i + 1)),
        dart (yb (i + 1)) (yb i)])
    obtain ⟨Q₁, hQ₁, hQ₁'⟩ := exists_congr
      (L' := A ++ dart (x i) (yb (i + 1)) :: (dart (yb (i + 1)) (yb i) :: B)) (by simp) Q
    obtain ⟨R, hR, hR'⟩ := exists_splice Q₁ hf
    obtain ⟨S, hS, hS'⟩ := exists_congr (L' := (A ++ [dart (x i) (x (i + 1))]) ++
      dart (x (i + 1)) (yb (i + 1)) :: dart (yb (i + 1)) (yb i) :: B) (by simp) R
    refine ⟨S, by rw [hS, hR, hQ₁, hQ], by simp [hS', hR'], fun e he => ?_⟩
    rw [hS', hR', hQ₁', hQ', List.mem_cons, List.mem_cons] at he
    rcases he with rfl | rfl | he
    exacts [Or.inr ⟨_, _, rfl⟩, Or.inr ⟨_, _, rfl⟩, Or.inl he]
  · obtain ⟨Q, hQ, hQ'⟩ := exists_splice P hf
    obtain ⟨Q₁, hQ₁, hQ₁'⟩ := exists_congr
      (L' := (A ++ [dart (x i) (x (i + 1))]) ++ dart (x (i + 1)) (yb i) :: B) (by simp) Q
    obtain ⟨R, hR, hR'⟩ := exists_splice Q₁
      (hg.trans ⟨1, rfl⟩ : word g ~r [dart (yb i) (x (i + 1)), dart (x (i + 1)) (yb (i + 1)),
        dart (yb (i + 1)) (yb i)])
    obtain ⟨S, hS, hS'⟩ := exists_congr (L' := (A ++ [dart (x i) (x (i + 1))]) ++
      dart (x (i + 1)) (yb (i + 1)) :: dart (yb (i + 1)) (yb i) :: B) (by simp) R
    refine ⟨S, ?_, by simp [hS', hR'], fun e he => ?_⟩
    · rw [hS, hR, hQ₁, hQ]
      exact List.Perm.swap f g _
    · rw [hS', hR', hQ₁', hQ', List.mem_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      exacts [Or.inr ⟨_, _, rfl⟩, Or.inr ⟨_, _, rfl⟩, Or.inl he]

/-- The first square, with the cut kept. -/
theorem exists_square_zero {f g : J}
    (hf : word f ~r [dart (cond (χ 0) (yb 0) (yb 1)) (x 0), dart (x 0) (x 1),
      dart (x 1) (cond (χ 0) (yb 0) (yb 1))])
    (hg : word g ~r [dart (yb 1) (yb 0), dart (yb 0) (cond (χ 0) (x 1) (x 0)),
      dart (cond (χ 0) (x 1) (x 0)) (yb 1)]) :
    ∃ P : MergePlan word
        ([dart (x 0) (x 1)] ++ dart (x 1) (yb 1) :: [dart (yb 1) (yb 0), dart (yb 0) (x 0)]),
      P.faces.Perm [f, g] ∧ P.spokes ≠ [] ∧ ∀ e ∈ P.spokes, ∃ u w, e = (dart u w, dart w u) := by
  cases hχ : χ 0 <;> rw [hχ] at hf hg <;> simp only [cond_false, cond_true] at hf hg
  · obtain ⟨P, hP, hP'⟩ := exists_start (hg.trans ⟨2, rfl⟩ :
      word g ~r [dart (x 0) (yb 1), dart (yb 1) (yb 0), dart (yb 0) (x 0)])
    obtain ⟨Q, hQ, hQ'⟩ := exists_splice (A := []) P hf
    exact ⟨Q, by rw [hQ, hP], by simp [hQ'], fun e he => by
      rw [hQ', hP', List.mem_singleton] at he; exact ⟨_, _, he⟩⟩
  · obtain ⟨P, hP, hP'⟩ := exists_start (hf.trans ⟨1, rfl⟩ :
      word f ~r [dart (x 0) (x 1), dart (x 1) (yb 0), dart (yb 0) (x 0)])
    obtain ⟨Q, hQ, hQ'⟩ := exists_splice (A := [dart (x 0) (x 1)]) P
      (hg.trans ⟨1, rfl⟩ :
        word g ~r [dart (yb 0) (x 1), dart (x 1) (yb 1), dart (yb 1) (yb 0)])
    refine ⟨Q, ?_, by simp [hQ'], fun e he => ?_⟩
    · rw [hQ, hP]
      exact List.Perm.swap f g _
    · rw [hQ', hP', List.mem_singleton] at he
      exact ⟨_, _, he⟩

/-- **The ladder band.**  The circles have the vertices `x 0, …, x p = x 0` and
`y 0, …, y p = y 0`, so the side from `x i` faces that to `y (p - i)`.  The triangles merge into
the polygon cut along the edge from `x 0` to `y 0`; only inner edges are erased. -/
theorem exists_ladder {p : ℕ} (hp : 1 ≤ p) (y : ℕ → W) (hx : x p = x 0) (hy : y p = y 0)
    (f g : ℕ → J)
    (hf : ∀ i < p, word (f i) ~r [dart (cond (χ i) (y (p - i)) (y (p - (i + 1)))) (x i),
      dart (x i) (x (i + 1)), dart (x (i + 1)) (cond (χ i) (y (p - i)) (y (p - (i + 1))))])
    (hg : ∀ i < p, word (g i) ~r [dart (y (p - (i + 1))) (y (p - i)),
      dart (y (p - i)) (cond (χ i) (x (i + 1)) (x i)),
      dart (cond (χ i) (x (i + 1)) (x i)) (y (p - (i + 1)))]) :
    ∃ P : MergePlan word ((List.range p).map (fun i => dart (x i) (x (i + 1))) ++
        dart (x 0) (y 0) ::
          ((List.range p).map (fun j => dart (y j) (y (j + 1))) ++ [dart (y 0) (x 0)])),
      P.faces.Perm ((List.range p).map f ++ (List.range p).map g) ∧ P.spokes ≠ [] ∧
        ∀ e ∈ P.spokes, ∃ u w, e = (dart u w, dart w u) := by
  classical
  have key : ∀ k, k < p → ∃ P : MergePlan word
      ((List.range (k + 1)).map (fun i => dart (x i) (x (i + 1))) ++
        dart (x (k + 1)) (y (p - (k + 1))) ::
          ((List.range (k + 1)).reverse.map (fun i => dart (y (p - (i + 1))) (y (p - i))) ++
            [dart (y (p - 0)) (x 0)])),
      P.faces.Perm ((List.range (k + 1)).map f ++ (List.range (k + 1)).map g) ∧ P.spokes ≠ [] ∧
        ∀ e ∈ P.spokes, ∃ u w, e = (dart u w, dart w u) := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨P, hP, hne, hP'⟩ :=
        exists_square_zero dart x (fun i => y (p - i)) χ (hf 0 hk) (hg 0 hk)
      exact ⟨P, hP, hne, hP'⟩
    | succ k ih =>
      obtain ⟨P, hP, -, hP'⟩ := ih (by omega)
      obtain ⟨Q, hQ, hne, hQ'⟩ :=
        exists_square dart x (fun i => y (p - i)) χ (hf (k + 1) hk) (hg (k + 1) hk) P
      obtain ⟨R, hR, hR'⟩ := exists_congr (L' :=
        (List.range (k + 1 + 1)).map (fun i => dart (x i) (x (i + 1))) ++
          dart (x (k + 1 + 1)) (y (p - (k + 1 + 1))) ::
            ((List.range (k + 1 + 1)).reverse.map (fun i => dart (y (p - (i + 1))) (y (p - i))) ++
              [dart (y (p - 0)) (x 0)]))
        (by simp [List.range_succ (n := k + 1), List.reverse_append]) Q
      refine ⟨R, ?_, hR' ▸ hne, fun e he => ?_⟩
      · rw [hR]
        refine List.perm_iff_count.2 fun z => ?_
        have e₁ := List.perm_iff_count.1 hQ z
        have e₂ := List.perm_iff_count.1 hP z
        simp only [List.range_succ (n := k + 1), List.map_append, List.map_cons, List.map_nil,
          List.count_append, List.count_cons, List.count_nil] at e₁ e₂ ⊢
        omega
      · rcases hQ' e (hR' ▸ he) with he | he
        exacts [hP' e he, he]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  obtain ⟨P, hP, hne, hP'⟩ := key k (Nat.lt_succ_self k)
  have hrev : (List.range (k + 1)).reverse.map (fun i => dart (y (k + 1 - (i + 1))) (y (k + 1 - i)))
      = (List.range (k + 1)).map (fun j => dart (y j) (y (j + 1))) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_reverse, List.length_range] at h1 h2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    congr 2 <;> omega
  obtain ⟨Q, hQ, hQ'⟩ := exists_congr (L' :=
    (List.range (k + 1)).map (fun i => dart (x i) (x (i + 1))) ++ dart (x 0) (y 0) ::
      ((List.range (k + 1)).map (fun j => dart (y j) (y (j + 1))) ++ [dart (y 0) (x 0)]))
    (by rw [hrev, Nat.sub_self, Nat.sub_zero, hx, hy]) P
  exact ⟨Q, hQ ▸ hP, hQ' ▸ hne, fun e he => hP' e (hQ' ▸ he)⟩

end TuraevViro.Excision.MergePlan
