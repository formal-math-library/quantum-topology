import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs

/-!
# Renumbering the holes of a piece

The numbered ends at a crossing are determined by the crossing, and pieces of one region whose
ends correspond under a renumbering of the points have corresponding pairings. The arcs of a piece
join a place where a strand sets off to one where it arrives, so the code of a piece is directed.
-/

noncomputable section

open Set Function

namespace Canon.Link

variable {L : Link}

/-- The slots at a crossing are determined by the crossing. -/
theorem IsSlotList.unique {P : ℝ × ℝ} {k : ℕ} {e e' : Fin k → PictureEnd}
    (h : L.IsSlotList P e) (h' : L.IsSlotList P e') : e = e' := by
  obtain ⟨hk, u, w, positive, hu, hw, hz, -, hpos, hfib, he⟩ := h
  obtain ⟨hk', u', w', positive', hu', hw', hz', -, hpos', hfib', he'⟩ := h'
  have hheight : L.curve u'.1 u'.2 = L.curve u.1 u.2 ∧ L.curve w'.1 w'.2 = L.curve w.1 w.2 := by
    rcases hfib u'.1 u'.2 hu' with a | a <;> rcases hfib w'.1 w'.2 hw' with b | b <;>
      simp only [a, b] at hz' ⊢
    all_goals first
      | exact absurd hz' (lt_irrefl _)
      | exact absurd hz' (lt_asymm hz)
      | exact ⟨trivial, trivial⟩
  have hderiv : ∀ (p p' : Fin L.numComponents × ℝ), L.curve p'.1 p'.2 = L.curve p.1 p.2 →
      deriv (L.shadow p'.1) p'.2 = deriv (L.shadow p.1) p.2 := by
    rintro ⟨i, s⟩ ⟨i', s'⟩ hp
    obtain ⟨rfl, n, rfl⟩ := L.eq_imp i' i s' s hp
    exact (L.deriv_shadow_add_int i' s' n).symm
  have hsign : positive' = positive := by
    rw [hderiv u u' hheight.1, hderiv w w' hheight.2] at hpos'
    exact Bool.eq_iff_iff.2 (hpos'.trans hpos.symm)
  funext j
  rw [he j, he' j, hheight.1, hheight.2, hsign]

variable {d d₁ : ℕ} {k : Fin d → ℕ} {k₁ : Fin d₁ → ℕ} {l l₁ n n₁ : ℕ}
  {R : PictureRegion d} {R₁ : PictureRegion d₁}
  {hole : ∀ i, Fin (k i) → PictureEnd} {hole₁ : ∀ i, Fin (k₁ i) → PictureEnd}
  {rim : Fin l → PictureEnd} {rim₁ : Fin l₁ → PictureEnd}
  {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
  {circle₁ : Fin n₁ → Set (EuclideanSpace ℝ (Fin 3))}
  {arc : ArcCode.Point k l → ArcCode.Point k l}
  {arc₁ : ArcCode.Point k₁ l₁ → ArcCode.Point k₁ l₁}

/-- Pieces of one region whose ends correspond have corresponding pairings. -/
theorem IsPiece.arc_congr (h : L.IsPiece R hole rim circle arc)
    (h₁ : L.IsPiece R₁ hole₁ rim₁ circle₁ arc₁) (hint : R₁.interior = R.interior)
    (φ : ArcCode.Point k l → ArcCode.Point k₁ l₁)
    (hφ : ∀ x, setsOff hole₁ rim₁ (φ x) = setsOff hole rim x) (x : ArcCode.Point k l) :
    arc₁ (φ x) = φ (arc x) := by
  have key : ∀ x, (setsOff hole rim x).2 = true → arc₁ (φ x) = φ (arc x) := fun x hx => by
    have h₁x := h₁.runsThrough (φ x) (by rw [hφ, hx])
    rw [hint, hφ] at h₁x
    refine h₁.setsOff_injective (Prod.ext ?_ ?_)
    · rw [hφ]
      exact h₁x.unique (h.runsThrough x hx)
    · rw [hφ, h₁.arc_flag, hφ, h.arc_flag]
  by_cases hx : (setsOff hole rim x).2 = true
  · exact key x hx
  · have := key (arc x) (by rw [h.arc_flag]; simpa using hx)
    rw [h.arc_arc x] at this
    rw [← this, h₁.arc_arc]

/-- The circles of two pieces of one region correspond. -/
theorem IsPiece.exists_circleEquiv (h : L.IsPiece R hole rim circle arc)
    (h₁ : L.IsPiece R₁ hole₁ rim₁ circle₁ arc₁) (hint : R₁.interior = R.interior) :
    ∃ τ : Fin n ≃ Fin n₁, ∀ a, circle₁ (τ a) = circle a := by
  have hrange : range circle = range circle₁ := by rw [h.range_circle, h₁.range_circle, hint]
  exact ⟨(Equiv.ofInjective _ h.circle_injective).trans ((Equiv.setCongr hrange).trans
    (Equiv.ofInjective _ h₁.circle_injective).symm), fun a => by
      simp [Equiv.apply_ofInjective_symm h₁.circle_injective]⟩

/-- The code of a piece is directed: a strand runs into a hole where it does not leave it. -/
theorem IsPiece.isDirected {A : ArcCode k l} (h : L.IsPiece R hole rim circle A.arc) :
    A.IsDirected (fun i j => !(hole i j).2) fun o => !(rim o).2 := by
  intro x
  have hel : ∀ z, Sum.elim (fun y : Σ i, Fin (k i) => !!(hole y.1 y.2).2) (fun o => !(rim o).2) z =
      (setsOff hole rim z).2 := by
    rintro (y | o)
    · exact Bool.not_not _
    · rfl
  exact ((hel _).trans (h.arc_flag x)).trans (congrArg not (hel x).symm)

end Canon.Link

end
