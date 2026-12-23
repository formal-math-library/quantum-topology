/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.PositionalFlip
import Canon.Lemmas.StateSum.Graded.PatternSphere
import Canon.Lemmas.StateSum.Graded.PatternSum

/-!
# The two sides of a pattern have one sum

In a label model whose weights satisfy the identities of the moves on five vertices, the sums of
the two complementary sides of a pattern are equal
(`StateSum.LabelModel.sideSum_eq_sideSum_compl`): each is the positional sum on its side, and a
flip away from the point that closes the sphere of the pattern takes one to the other.
-/

open PreAbstractSimplicialComplex Finset

universe u v w x

namespace StateSum.LabelModel

variable {k : Type u} [Field k] {J : Type v} [Fintype J] [DecidableEq J] {I₀ : Type w}
  [Fintype I₀] {M : LabelModel.{u, v, w, x} k J I₀}

/-- **The two sides of a pattern have one sum** in a label model, when the weights of the edges,
frozen off the inner ones, satisfy the identities of the moves. -/
theorem sideSum_eq_sideSum_compl (D : M.SwapData) (hstar : ∀ j, D.star (D.star j) = j)
    {A : Finset (Fin 5)} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) {G : Type*} (col : G → Finset J)
    (d : J → k) {c : k} (hc : c ≠ 0) (g : Fin 5 → Fin 5 → G) (ℓ : Fin 5 × Fin 5 → J)
    (s : Fin 5 × Fin 5 → I₀) {de : ℕ → ℕ → J → k}
    (hde : ∀ x : Fin 5 × Fin 5, x.1 < x.2 → ∀ j, de x.1 x.2 j =
      if x ∈ sideEdges A ∨ x ∈ sideEdges Aᶜ then (if j ∈ col (g x.1 x.2) then d j else 0)
      else if j = ℓ x then 1 else 0)
    (hid : M.HasMoveIdentities D.star de c (vertexSet Aᶜ) (vertexSet A)) :
    sideSum M.gp M.gn col (fun _ _ _ => univ) d c false g A ℓ s =
      sideSum M.gp M.gn col (fun _ _ _ => univ) d c true g Aᶜ ℓ s := by
  classical
  -- the states of the mixed triangles are frozen
  let wt : ℕ → ℕ → ℕ → I₀ → k := fun a b e i =>
    if ∃ x : Fin 5 × Fin 5, x.1 < x.2 ∧ x ∉ sideTriangles A ∧ x ∉ sideTriangles Aᶜ ∧
      ((triangleVertex x 0 : ℕ), (triangleVertex x 1 : ℕ), (triangleVertex x 2 : ℕ)) = (a, b, e) ∧
      i ≠ s x then 0 else 1
  have key : ∀ x y : Fin 5 × Fin 5, x.1 < x.2 → y.1 < y.2 →
      ((triangleVertex x 0 : ℕ), (triangleVertex x 1 : ℕ), (triangleVertex x 2 : ℕ)) =
        ((triangleVertex y 0 : ℕ), (triangleVertex y 1 : ℕ), (triangleVertex y 2 : ℕ)) → x = y := by
    decide
  have hwtin : ∀ x : Fin 5 × Fin 5, x.1 < x.2 → (x ∈ sideTriangles A ∨ x ∈ sideTriangles Aᶜ) →
      ∀ i, wt (triangleVertex x 0) (triangleVertex x 1) (triangleVertex x 2) i = 1 :=
    fun x hlt hx i => if_neg fun ⟨y, hy, h1, h2, h, _⟩ => by
      obtain rfl := key y x hy hlt h
      exact hx.elim h1 h2
  have hwtout : ∀ x : Fin 5 × Fin 5, x.1 < x.2 → x ∉ sideTriangles A → x ∉ sideTriangles Aᶜ →
      (∀ i, wt (triangleVertex x 0) (triangleVertex x 1) (triangleVertex x 2) i ≠ 0 → i = s x) ∧
        wt (triangleVertex x 0) (triangleVertex x 1) (triangleVertex x 2) (s x) = 1 :=
    fun x hlt h1 h2 => ⟨fun i hi => by_contra fun hne =>
        hi (if_pos ⟨x, hlt, h1, h2, rfl, hne⟩),
      if_neg fun ⟨y, hy, _, _, h, hne⟩ => by
        obtain rfl := key y x hy hlt h
        exact hne rfl⟩
  have hK := isSingularManifold_patternSphere hA hA'
  have hP := isOrientation_patternSphere hA hA'
  have hfl := flippable_patternSphere hA hA'
  have hcard : (vertexSet Aᶜ).card + (vertexSet A).card = 5 := by
    rw [card_vertexSet, card_vertexSet, add_comm, card_add_card_compl, Fintype.card_fin]
  have hq : (5 : ℕ) ∉ vertexSet Aᶜ ∪ vertexSet A := by simp [vertexSet_union_compl]
  have hwt : ∀ a b e, a < b → b < e →
      insert 5 ({a, b, e} : Finset ℕ) ∉ (patternSphere A).faces → wt a b e = fun _ => 1 := by
    intro a b e _ _ hnot
    funext i
    refine if_neg fun ⟨x, hlt, h1, h2, h, _⟩ => hnot ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hmem : ∀ {B : Finset (Fin 5)}, x ∉ sideTriangles B → x.1 ∉ B ∨ x.2 ∉ B := fun {B} hB => by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      exact hB (mem_filter.2 ⟨mem_univ _, hlt, hcon⟩)
    have hin : ∀ z : Fin 5, (z = x.1 ∨ z = x.2) → ∀ {B : Finset (Fin 5)}, z ∈ B →
        ¬ vertexSet B ⊆ insert 5 {(triangleVertex x 0 : ℕ), (triangleVertex x 1 : ℕ),
          (triangleVertex x 2 : ℕ)} := by
      intro z hz B hzB hsub
      have h' := hsub (mem_map_of_mem _ hzB)
      rw [mem_insert] at h'
      rcases h' with h' | h'
      · exact absurd h' z.isLt.ne
      have h'' : z ∈ ({triangleVertex x 0, triangleVertex x 1, triangleVertex x 2} :
          Finset (Fin 5)) := by simpa [Fin.val_inj] using h'
      rcases hz with rfl | rfl
      · exact ((exists_triangleVertex_iff x hlt _).1 h'').1 rfl
      · exact ((exists_triangleVertex_iff x hlt _).1 h'').2 rfl
    refine (mem_patternSphere hA).2 ⟨⟨5, mem_insert_self _ _⟩, ?_, ?_, ?_⟩
    · have := (triangleVertex x 0).isLt
      have := (triangleVertex x 1).isLt
      have := (triangleVertex x 2).isLt
      simp [insert_subset_iff]
      omega
    · rcases hmem h2 with h | h <;> rw [mem_compl, not_not] at h
      · exact hin _ (Or.inl rfl) h
      · exact hin _ (Or.inr rfl) h
    · intro hsub
      rcases hmem h1 with h | h
      · exact hin _ (Or.inl rfl) (mem_compl.2 h) ((subset_insert _ _).trans hsub)
      · exact hin _ (Or.inr rfl) (mem_compl.2 h) ((subset_insert _ _).trans hsub)
  have e := normalized_positionalSum_flip D hstar hK hP hfl hcard hq hwt hc hid
  rw [positionalSum_eq_sideSum (P := A) (L := (patternSphere A).deletion 5)
      (O := patternOrientation A) (fun t => mem_patternSphere_deletion hA)
      (fun a ha => by rw [comp_succAbove_mem_patternOrientation ha]; simp)
      M.gp M.gn col d c g ℓ s (de := de) (wt := wt) ?_ ?_ ?_ ?_
      (fun x hx => hwtin x (mem_filter.1 hx).2.1 (Or.inl hx)) ?_ ?_,
    positionalSum_eq_sideSum (P := Aᶜ)
      (L := ((patternSphere A).flip (vertexSet Aᶜ) (vertexSet A)).deletion 5)
      (O := flipOrientation (patternOrientation A) (vertexSet Aᶜ) (vertexSet A))
      (fun t => mem_patternFlip_deletion hA)
      (fun a ha => by rw [comp_succAbove_mem_flipOrientation hA (mem_compl.1 ha)]; simp)
      M.gp M.gn col d c g ℓ s (de := de) (wt := wt) ?_ ?_ ?_ ?_
      (fun x hx => hwtin x (mem_filter.1 hx).2.1 (Or.inr hx)) ?_ ?_]
  rotate_left
  -- the conditions on the weights
  · exact fun x hx j hj => by
      rw [hde x (mem_filter.1 hx).2.1, if_pos (Or.inr hx)] at hj
      exact by_contra fun h => hj (if_neg h)
  · exact fun x hx j hj => by rw [hde x (mem_filter.1 hx).2.1, if_pos (Or.inr hx), if_pos hj]
  · exact fun x hx hx' j hj => by
      obtain ⟨-, hlt, hne⟩ := mem_filter.1 hx
      rw [compl_compl] at hne
      rw [hde x hlt, if_neg (by simp [hx', hne])] at hj
      exact by_contra fun h => hj (if_neg h)
  · exact fun x hx hx' => by
      obtain ⟨-, hlt, hne⟩ := mem_filter.1 hx
      rw [compl_compl] at hne
      rw [hde x hlt, if_neg (by simp [hx', hne]), if_pos rfl]
  · exact fun x hx hx' => by
      obtain ⟨-, hlt, hne⟩ := mem_filter.1 hx
      rw [compl_compl] at hne
      exact (hwtout x hlt hne hx').1
  · exact fun x hx hx' => by
      obtain ⟨-, hlt, hne⟩ := mem_filter.1 hx
      rw [compl_compl] at hne
      exact (hwtout x hlt hne hx').2
  · exact fun x hx j hj => by
      rw [hde x (mem_filter.1 hx).2.1, if_pos (Or.inl hx)] at hj
      exact by_contra fun h => hj (if_neg h)
  · exact fun x hx j hj => by rw [hde x (mem_filter.1 hx).2.1, if_pos (Or.inl hx), if_pos hj]
  · exact fun x hx hx' j hj => by
      obtain ⟨-, hlt, hne⟩ := mem_filter.1 hx
      rw [hde x hlt, if_neg (by simp [hx', hne])] at hj
      exact by_contra fun h => hj (if_neg h)
  · exact fun x hx hx' => by
      obtain ⟨-, hlt, hne⟩ := mem_filter.1 hx
      rw [hde x hlt, if_neg (by simp [hx', hne]), if_pos rfl]
  · exact fun x hx hx' =>
      (hwtout x (mem_filter.1 hx).2.1 hx' (mem_filter.1 hx).2.2).1
  · exact fun x hx hx' =>
      (hwtout x (mem_filter.1 hx).2.1 hx' (mem_filter.1 hx).2.2).2
  -- the number of vertices
  have hA1 := hA.card_pos
  have hA4 := hA'.card_pos
  have hsum : A.card + Aᶜ.card = 5 := by rw [card_add_card_compl, Fintype.card_fin]
  have hV := ncard_vertices_patternSphere hA hA'
  have hfin := finite_vertices (isSingularManifold_patternSphere hA hA').1
  rcases (show A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 by omega) with h | h | h | h
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h
    have hva : vertexSet ({a} : Finset (Fin 5)) = {(a : ℕ)} := Finset.map_singleton _ _
    rw [hva] at hfl e ⊢
    have ha : (a : ℕ) ∉ (patternSphere {a}).vertices := fun h' => hfl.not_mem h'
    rw [hfl.vertices_flip_singleton (by rw [card_vertexSet]; omega),
      Set.ncard_insert_of_notMem ha hfin, hV, if_pos h] at e
    rw [if_neg (by omega), if_pos (by omega), one_mul]
    rw [pow_succ, mul_assoc] at e
    exact (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hc)) e).symm
  · rw [hfl.vertices_flip (by rw [card_vertexSet]; omega) (by rw [card_vertexSet]; omega), hV,
      if_neg (by omega)] at e
    rw [if_neg (by omega), if_neg (by omega), one_mul, one_mul]
    exact (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hc)) e).symm
  · rw [hfl.vertices_flip (by rw [card_vertexSet]; omega) (by rw [card_vertexSet]; omega), hV,
      if_neg (by omega)] at e
    rw [if_neg (by omega), if_neg (by omega), one_mul, one_mul]
    exact (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hc)) e).symm
  · obtain ⟨b, hb⟩ := card_eq_one.1 (show Aᶜ.card = 1 by omega)
    have hvb : vertexSet Aᶜ = {(b : ℕ)} := by rw [hb]; exact Finset.map_singleton _ _
    rw [hvb] at hfl e ⊢
    have hback := hfl.symm.vertices_flip_singleton (by rw [card_vertexSet]; omega)
    rw [hfl.flip_flip] at hback
    have hbn : (b : ℕ) ∉ ((patternSphere A).flip {(b : ℕ)} (vertexSet A)).vertices :=
      fun h' => hfl.symm.not_mem h'
    have hfin' := finite_vertices (hK.flip hfl (by rw [card_vertexSet, card_singleton]; omega)).1
    have hcnt : ((patternSphere A).flip {(b : ℕ)} (vertexSet A)).vertices.ncard = 5 := by
      have := congrArg Set.ncard hback
      rw [Set.ncard_insert_of_notMem hbn hfin', hV, if_neg (by omega)] at this
      omega
    rw [hcnt, hV, if_neg (by omega), show c⁻¹ ^ 6 = c⁻¹ ^ 5 * c⁻¹ from pow_succ _ 5, mul_assoc] at e
    rw [if_pos (by omega), if_neg (by omega), one_mul]
    exact (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hc)) e).symm

end StateSum.LabelModel
