import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedDiagram

/-!
# A marking from lists of marks

A marking is given by listing, for each edge and each free circle, the names of its marks in
order, each name being used once.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.Marking

open MvPolynomial

variable {b : ℕ} {D : VirtualTangleDiagram b}

/-- Names listed along the edges and circles, each once, are the marks of a marking. -/
theorem exists_marking_of_lists {K : Type*} (P : DiagramEdge D → List K)
    (Q : Fin D.numFreeCircles → List K)
    (hpos : ∀ (x : DiagramEdge D) (y z : Fin D.numCrossings × Fin 4),
      x.1 = Sum.inl y → D.edge x.1 = Sum.inl z → P x ≠ [])
    (hcover : ∀ k, (∃ x, k ∈ P x) ∨ ∃ f, k ∈ Q f)
    (hP : ∀ x, (P x).Nodup) (hQ : ∀ f, (Q f).Nodup)
    (hPP : ∀ x x' k, k ∈ P x → k ∈ P x' → x = x')
    (hQQ : ∀ f f' k, k ∈ Q f → k ∈ Q f' → f = f') (hPQ : ∀ x f k, k ∈ P x → k ∉ Q f) :
    ∃ (μ : Marking D) (e : K ≃ μ.InternalMark),
      (∀ x, μ.edgePoints x =
        μ.endPoint x.1 ++ (P x).map (fun k => X (e k)) ++ μ.endPoint (D.edge x.1)) ∧
      (∀ f, μ.circlePoints f = (Q f).map fun k => X (e k)) ∧
      ∀ f, μ.circleMarks f = (Q f).length := by
  let μ : Marking D := ⟨fun x => (P x).length, fun f => (Q f).length,
    fun x y z hy hz => List.length_pos_iff.2 (hpos x y z hy hz)⟩
  let φ : μ.InternalMark → K :=
    Sum.elim (fun p => (P p.1)[p.2.val]'p.2.isLt) fun p => (Q p.1)[p.2.val]'p.2.isLt
  have hinj : Function.Injective φ := by
    rintro (⟨x, i⟩ | ⟨f, i⟩) (⟨x', i'⟩ | ⟨f', i'⟩) h <;>
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at h
    · obtain rfl := hPP x x' _ (List.getElem_mem i.isLt) (h ▸ List.getElem_mem i'.isLt)
      rw [(hP x).getElem_inj_iff] at h
      rw [Fin.ext h]
    · exact absurd (h ▸ List.getElem_mem i'.isLt) (hPQ x f' _ (List.getElem_mem i.isLt))
    · exact absurd (h ▸ List.getElem_mem i.isLt) (hPQ x' f _ (List.getElem_mem i'.isLt))
    · obtain rfl := hQQ f f' _ (List.getElem_mem i.isLt) (h ▸ List.getElem_mem i'.isLt)
      rw [(hQ f).getElem_inj_iff] at h
      rw [Fin.ext h]
  have hsurj : Function.Surjective φ := fun k => by
    rcases hcover k with ⟨x, h⟩ | ⟨f, h⟩ <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exacts [⟨.inl ⟨x, ⟨i, hi⟩⟩, rfl⟩, ⟨.inr ⟨f, ⟨i, hi⟩⟩, rfl⟩]
  let e := (Equiv.ofBijective φ ⟨hinj, hsurj⟩).symm
  have he : ∀ p, e (φ p) = p := fun p => (Equiv.ofBijective φ ⟨hinj, hsurj⟩).symm_apply_apply p
  refine ⟨μ, e, fun x => ?_, fun f => ?_, fun f => rfl⟩
  · rw [edgePoints]
    congr 2
    refine List.ext_getElem (by simp [μ]) fun i h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    exact congrArg X (he (.inl ⟨x, ⟨i, by simpa [μ] using h₁⟩⟩)).symm
  · refine List.ext_getElem (by simp [μ, circlePoints]) fun i h₁ h₂ => ?_
    simp only [circlePoints, List.getElem_ofFn, List.getElem_map]
    exact congrArg X (he (.inr ⟨f, ⟨i, by simpa [μ, circlePoints] using h₁⟩⟩)).symm

/-- The arcs along a list are kept by a map of the points. -/
lemma zip_tail_map {α β : Type*} (F : α → β) (l : List α) :
    (l.map F).tail.zip (l.map F) = (l.tail.zip l).map (Prod.map F F) := by
  rw [← List.map_tail, List.zip_map]

/-- The arcs along two lists put in a row are those of both and the one between them. -/
lemma zip_tail_append {α : Type*} :
    ∀ (l₁ l₂ : List α) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), (l₁ ++ l₂).tail.zip (l₁ ++ l₂) =
      l₁.tail.zip l₁ ++ (l₂.head h₂, l₁.getLast h₁) :: l₂.tail.zip l₂
  | [], _, h, _ => absurd rfl h
  | _, [], _, h => absurd rfl h
  | [a], c :: l₂, _, _ => by simp
  | a :: a' :: l₁, c :: l₂, _, _ => by
    have := zip_tail_append (a' :: l₁) (c :: l₂) (by simp) (by simp)
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.getLast_cons_cons,
      List.head_cons] at this ⊢
    rw [this]

/-- The arcs round a circle are those along it and the one back to the start. -/
lemma zip_rotate_eq {α : Type*} : ∀ (l : List α) (h : l ≠ []),
    (l.rotate 1).zip l = l.tail.zip l ++ [(l.head h, l.getLast h)]
  | [], h => absurd rfl h
  | a :: l, _ => by
    have key : ∀ (a c : α) (l : List α), (l ++ [c]).zip (a :: l) =
        l.zip (a :: l) ++ [(c, (a :: l).getLast (by simp))] := by
      intro a c l
      induction l generalizing a with
      | nil => simp
      | cons x l ih => simp [ih x]
    simpa using key a a l

end Canon.LinkHomology.KhovanovRozansky.Marking
