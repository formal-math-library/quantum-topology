/-
The bands in the disc-band position of Seifert's algorithm are half-twisted bands.
-/
import Canon.Lemmas.Links3.SeifertAlgorithm.Window
import Canon.Published3.SeifertAlgorithm.HalfTwistedBand

/-!
# Bands over a window

A square over a window about a crossing, two opposite sides of which are the arcs of the smoothing
and whose other two sides make up the part of the link over the window, is a half-twisted band: as
the sides are connected, each of the two free sides is one of the two strands.

## Main statement

* `Published3.Window.exists_isHalfTwistedBand`: the square is a half-twisted band.
-/

namespace Published3.Window

open scoped Manifold
open Set Diagram
open Diagram.PlaneDiagram (lift square)

/-- Two disjoint closed sets that together cover the disjoint sets `S` and `T`, where `S` is
connected and contains the first of them, are `S` and `T`. -/
theorem eq_of_union_eq {X : Type*} [TopologicalSpace X] {E E' S T : Set X}
    (hS : IsPreconnected S) (cE : IsClosed E) (cE' : IsClosed E') (nE : E.Nonempty)
    (h : E ∪ E' = S ∪ T) (d : Disjoint E E') (d' : Disjoint S T) (hs : E ⊆ S) :
    E = S ∧ E' = T := by
  have h1 : E = S := by
    refine hs.antisymm ((isPreconnected_iff_subset_of_disjoint_closed.1 hS E E' cE cE'
      (subset_union_left.trans h.superset) (by rw [d.inter_eq, inter_empty])).resolve_right
      fun h2 => ?_)
    obtain ⟨x, hx⟩ := nE
    exact disjoint_left.1 d hx (h2 (hs hx))
  subst h1
  have := congrArg (· \ E) h
  exact ⟨rfl, by simpa [union_sdiff_left, d.symm.sdiff_eq_left, d'.symm.sdiff_eq_left] using this⟩

/-- **A band over a window is half-twisted,** with its ends on any set that contains the arcs of the
smoothing. -/
theorem exists_isHalfTwistedBand {n : ℕ} {P : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hP : P.IsProjectionOf L) {x : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {w : ℝ → ℝ}
    (hw : StandardForms.AlexanderBreadth.IsWindow P x φ w)
    (hx : ∀ q ∈ P.crossings, q ∈ φ '' square → q = x)
    {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (cβ : ContinuousOn β square) (iβ : InjOn β square)
    (hmem : ∀ p ∈ square, vertProj (β p) ∈ φ '' square)
    (hr : β '' (Icc (-1) 1 ×ˢ {1}) = (fun y => lift (φ (w y, y)) 0) '' Icc (-1) 1)
    (hl : β '' (Icc (-1) 1 ×ˢ {-1}) = (fun y => lift (φ (-w y, y)) 0) '' Icc (-1) 1)
    (he : β '' ({-1, 1} ×ˢ Icc (-1) 1) = L.carrier ∩ vertProj ⁻¹' (φ '' square))
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : ∀ q ∈ StandardForms.AlexanderBreadth.smoothingArcs φ w, q ∈ C) :
    ∃ a b, IsHalfTwistedBand φ a b C (β '' square) ∧
      L.carrier ∩ vertProj ⁻¹' (φ '' square) = (fun y => lift (φ (y, y)) (a y)) '' Icc (-1) 1 ∪
        (fun y => lift (φ (-y, y)) (b y)) '' Icc (-1) 1 := by
  obtain ⟨cφ, iφ, φ0, hdiag, ⟨i, j, σ, τ, hσ, hτ, cσ, cτ, hστ⟩, -, wm, w1, hw'⟩ := hw
  have hne := not_sameParam iφ hσ hτ cσ cτ hστ
  have hS := carrier_inter hP iφ hne (fun q hq h => (hx q hq h).trans φ0.symm) hdiag hστ
  set S := (fun y => lift (φ (y, y)) (L i (σ y) 2)) '' Icc (-1) 1
  set T := (fun y => lift (φ (-y, y)) (L j (τ y) 2)) '' Icc (-1) 1
  let E : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun κ => β '' ({κ} ×ˢ Icc (-1) 1)
  have hκ2 : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) →
      κ * κ = 1 ∧ ∀ y ∈ Icc (-1 : ℝ) 1, κ * y ∈ Icc (-1 : ℝ) 1 := by
    rintro κ (rfl | rfl)
    · simp
    · exact ⟨by norm_num, fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
  -- each free side of the square is one of the two strands
  obtain ⟨κ, hκ, hE, hE'⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ E κ = S ∧ E (-κ) = T := by
    have hu : E 1 ∪ E (-1) = S ∪ T := by
      rw [← hS, ← he, ← image_union, ← union_prod, union_comm, ← insert_eq]
    have hsub : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) → {κ} ×ˢ Icc (-1 : ℝ) 1 ⊆ square := by
      rintro κ hκ ⟨_, y⟩ ⟨rfl, hy⟩
      exact ⟨by rcases hκ with h | h <;> simp only at h ⊢ <;> rw [h] <;> norm_num, hy⟩
    have hEp : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) →
        IsPreconnected (E κ) ∧ IsClosed (E κ) ∧ (E κ).Nonempty := fun κ hκ =>
      ⟨(isPreconnected_singleton.prod isPreconnected_Icc).image _ (cβ.mono (hsub κ hκ)),
        ((isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
          (cβ.mono (hsub κ hκ))).isClosed, ⟨_, (κ, 0), ⟨rfl, by norm_num⟩, rfl⟩⟩
    have hdE : Disjoint (E 1) (E (-1)) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      have := congrArg Prod.fst (iβ (hsub _ (Or.inr rfl) hq) (hsub _ (Or.inl rfl) hp) e)
      rw [hq.1, hp.1] at this
      norm_num at this
    have cL : ∀ i, Continuous (L i) := fun i => (L.contMDiff i).continuous
    have eS : S = (fun y => L i (σ y)) '' Icc (-1) 1 := image_congr fun y hy => by
      rw [← (hστ y hy).1, hP.1, lift_vertProj]
    have eT : T = (fun y => L j (τ y)) '' Icc (-1) 1 := image_congr fun y hy => by
      rw [← (hστ y hy).2, hP.1, lift_vertProj]
    have pS : IsPreconnected S ∧ IsClosed S := by
      rw [eS]
      exact ⟨isPreconnected_Icc.image _ ((cL i).comp_continuousOn cσ),
        (isCompact_Icc.image_of_continuousOn ((cL i).comp_continuousOn cσ)).isClosed⟩
    have pT : IsPreconnected T ∧ IsClosed T := by
      rw [eT]
      exact ⟨isPreconnected_Icc.image _ ((cL j).comp_continuousOn cτ),
        (isCompact_Icc.image_of_continuousOn ((cL j).comp_continuousOn cτ)).isClosed⟩
    have hdS : Disjoint S T := by
      refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
      obtain ⟨e1, e2⟩ := lift_inj.1 e
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (iφ (x₁ := (-z, z)) (x₂ := (y, y))
        ⟨⟨by linarith [hz.2], by linarith [hz.1]⟩, hz⟩ ⟨hy, hy⟩ e1)
      simp only at h1 h2
      obtain rfl : y = 0 := by linarith
      obtain rfl : z = 0 := h2
      have at0 : P i (σ 0) = P j (τ 0) := by rw [(hστ 0 hy).1, (hστ 0 hy).2, neg_zero]
      have h3 := P.isOver_xor at0 hne
      rw [hP.2 _ _ _ _ at0 hne, hP.2 _ _ _ _ at0.symm fun h => hne h.symm, e2] at h3
      simp at h3
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hEp 1 (Or.inl rfl)).1 S T pS.2 pT.2
      (subset_union_left.trans hu.subset) (by rw [hdS.inter_eq, inter_empty]) with h1 | h1
    · obtain ⟨h2, h3⟩ := eq_of_union_eq pS.1 (hEp 1 (Or.inl rfl)).2.1 (hEp (-1) (Or.inr rfl)).2.1
        (hEp 1 (Or.inl rfl)).2.2 hu hdE hdS h1
      exact ⟨1, Or.inl rfl, h2, h3⟩
    · obtain ⟨h2, h3⟩ := eq_of_union_eq pT.1 (hEp 1 (Or.inl rfl)).2.1 (hEp (-1) (Or.inr rfl)).2.1
        (hEp 1 (Or.inl rfl)).2.2 (hu.trans (union_comm _ _)) hdE hdS.symm h1
      exact ⟨-1, Or.inr rfl, h3, by rwa [neg_neg]⟩
  have hwI : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < w y ∧ w y ≤ 1 := by
    intro y hy
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with rfl | rfl | h
    · simp [wm]
    · simp [w1]
    · exact ⟨(abs_nonneg y).trans_lt (hw' y h).1, (hw' y h).2⟩
  have hsq : ∀ p ∈ square, (κ * p.2, p.1) ∈ square := fun p hp => ⟨(hκ2 κ hκ).2 _ hp.2, hp.1⟩
  refine ⟨_, _, ⟨cφ, iφ, fun p => β (κ * p.2, p.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hS⟩
  · exact cβ.comp (by fun_prop) hsq
  · intro p hp q hq e
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (iβ (hsq p hp) (hsq q hq) e)
    exact Prod.ext h2 (by rcases hκ with rfl | rfl <;> simpa using h1)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hsq p hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.2, κ * p.1), ⟨hp.2, (hκ2 κ hκ).2 _ hp.1⟩, by
        simp only [← mul_assoc, (hκ2 κ hκ).1, one_mul]⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hmem p hp
  · refine (Subset.antisymm ?_ ?_).trans hE
    · rintro _ ⟨⟨y, _⟩, ⟨hy, rfl⟩, rfl⟩
      exact ⟨(κ * 1, y), ⟨mul_one κ, hy⟩, rfl⟩
    · rintro _ ⟨⟨_, y⟩, ⟨rfl, hy⟩, rfl⟩
      exact ⟨(y, 1), ⟨hy, rfl⟩, by simp⟩
  · refine (Subset.antisymm ?_ ?_).trans hE'
    · rintro _ ⟨⟨y, _⟩, ⟨hy, rfl⟩, rfl⟩
      exact ⟨(κ * -1, y), ⟨mul_neg_one κ, hy⟩, rfl⟩
    · rintro _ ⟨⟨_, y⟩, ⟨rfl, hy⟩, rfl⟩
      exact ⟨(y, -1), ⟨hy, rfl⟩, by simp⟩
  · intro y hy
    obtain ⟨z, hz, e⟩ := hr.subset ⟨(κ * y, 1), ⟨(hκ2 κ hκ).2 y hy, rfl⟩, rfl⟩
    have := hwI z hz
    exact ⟨(w z, z), ⟨⟨by linarith, this.2⟩, hz⟩, this.1, hC _ (Or.inl ⟨z, hz, rfl⟩), e.symm⟩
  · intro y hy
    obtain ⟨z, hz, e⟩ := hl.subset ⟨(κ * y, -1), ⟨(hκ2 κ hκ).2 y hy, rfl⟩, rfl⟩
    have := hwI z hz
    exact ⟨(-w z, z), ⟨⟨by linarith, by linarith⟩, hz⟩, neg_neg_of_pos this.1,
      hC _ (Or.inr ⟨z, hz, rfl⟩), by simpa using e.symm⟩

end Published3.Window
