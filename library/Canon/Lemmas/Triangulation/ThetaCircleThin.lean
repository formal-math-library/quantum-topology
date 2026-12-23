/-
A circle inside one of the tori of the theta graph times the circle.
-/
import Canon.Lemmas.Triangulation.ThetaCircleTorsionData

/-!
# The first circuit as a subcomplex

* `ThetaCircle.thinSurface`: the first torus replaced by its circuit at level zero.
* `ThetaCircle.thinHeight`: a function on the circuit that takes no value three times.
-/

noncomputable section

open Set
open scoped unitInterval

namespace ThetaCircle

/-- The three tori, the first replaced by its circuit at level zero. -/
def thinSurface (i : Fin 3) : Set Space :=
  if i = 0 then
    {p | ∃ k, (p : Fin 12 → ℝ) ∈
      AbstractSimplicialComplex.closedFace {circuit 0 k, circuit 0 (k + 1)}}
  else surface i

theorem thinSurface_zero : thinSurface 0 = {p : Space | ∃ k, (p : Fin 12 → ℝ) ∈
    AbstractSimplicialComplex.closedFace {circuit 0 k, circuit 0 (k + 1)}} :=
  if_pos rfl

theorem thinSurface_of_ne {i : Fin 3} (h : i ≠ 0) : thinSurface i = surface i :=
  if_neg h

/-- A height along the circuit. -/
def thinHeight (p : Space) : ℝ :=
  (p : Fin 12 → ℝ) 3 + 2 * (p : Fin 12 → ℝ) 6

theorem continuous_thinHeight : Continuous thinHeight :=
  ((continuous_apply (3 : Fin 12)).comp continuous_subtype_val).add
    (continuous_const.mul ((continuous_apply (6 : Fin 12)).comp continuous_subtype_val))

/-- The height takes no value at three points of the circuit. -/
theorem thinHeight_twoToOne :
    ∀ a ∈ thinSurface 0, ∀ b ∈ thinSurface 0, ∀ c ∈ thinSurface 0,
      thinHeight a = thinHeight b → thinHeight b = thinHeight c → a = b ∨ b = c ∨ a = c := by
  have hshape : ∀ p ∈ thinSurface 0, ∃ s ∈ Icc (0 : ℝ) 1,
      ((p : Fin 12 → ℝ) = Pi.single 0 (1 - s) + Pi.single 3 s ∧ thinHeight p = s) ∨
      ((p : Fin 12 → ℝ) = Pi.single 3 (1 - s) + Pi.single 6 s ∧ thinHeight p = 1 + s) ∨
      ((p : Fin 12 → ℝ) = Pi.single 0 (1 - s) + Pi.single 6 s ∧ thinHeight p = 2 * s) := by
    intro p hp
    rw [thinSurface_zero] at hp
    obtain ⟨k, hk⟩ := hp
    have key : ∀ u w : Fin 12, u ≠ w →
        (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace {u, w} →
        (p : Fin 12 → ℝ) w ∈ Icc (0 : ℝ) 1 ∧ (p : Fin 12 → ℝ) =
          Pi.single u (1 - (p : Fin 12 → ℝ) w) + Pi.single w ((p : Fin 12 → ℝ) w) := by
      intro u w huw h
      have hsum : (p : Fin 12 → ℝ) u + (p : Fin 12 → ℝ) w = 1 := by
        rw [← Finset.sum_pair (f := (p : Fin 12 → ℝ)) huw, ← h.1.2]
        exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => h.2 v hv
      refine ⟨⟨h.1.1 w, by linarith [h.1.1 u]⟩, funext fun v => ?_⟩
      rcases eq_or_ne v u with rfl | hu
      · simp [huw, ← hsum]
      rcases eq_or_ne v w with rfl | hw
      · simp [huw.symm]
      · simp [hu, hw, h.2 v (by simp [hu, hw])]
    fin_cases k
    · obtain ⟨h1, h2⟩ := key 0 3 (by decide) hk
      exact ⟨_, h1, Or.inl ⟨h2, by rw [thinHeight, h2]; simp⟩⟩
    · obtain ⟨h1, h2⟩ := key 3 6 (by decide) hk
      exact ⟨_, h1, Or.inr (Or.inl ⟨h2, by rw [thinHeight, h2]; simp; ring⟩)⟩
    · obtain ⟨h1, h2⟩ := key 0 6 (by decide) (by rw [Finset.pair_comm]; exact hk)
      exact ⟨_, h1, Or.inr (Or.inr ⟨h2, by rw [thinHeight, h2]; simp⟩)⟩
  intro a ha b hb c hc hab hbc
  obtain ⟨s, hs, ha⟩ := hshape a ha
  obtain ⟨t, ht, hb⟩ := hshape b hb
  obtain ⟨r, hr, hc⟩ := hshape c hc
  rcases ha with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ea⟩ <;>
    rcases hb with ⟨hb, eb⟩ | ⟨hb, eb⟩ | ⟨hb, eb⟩ <;>
    rcases hc with ⟨hc, ec⟩ | ⟨hc, ec⟩ | ⟨hc, ec⟩ <;>
    first
      | (left; refine Subtype.ext ?_; rw [ha, hb, show s = t by linarith])
      | (right; left; refine Subtype.ext ?_; rw [hb, hc, show t = r by linarith])
      | (right; right; refine Subtype.ext ?_; rw [ha, hc, show s = r by linarith])
      | (left; refine Subtype.ext ?_
         obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := ⟨by linarith [hs.1, ht.2, hr.1, hr.2],
           by linarith [hs.1, ht.2, hr.1, hr.2]⟩
         rw [ha, hb]; simp; done)
      | (left; refine Subtype.ext ?_
         obtain ⟨rfl, rfl⟩ : s = 1 ∧ t = 0 := ⟨by linarith [hs.2, ht.1, hr.1, hr.2],
           by linarith [hs.2, ht.1, hr.1, hr.2]⟩
         rw [ha, hb]; simp; done)
      | (right; left; refine Subtype.ext ?_
         obtain ⟨rfl, rfl⟩ : t = 0 ∧ r = 1 := ⟨by linarith [ht.1, hr.2, hs.1, hs.2],
           by linarith [ht.1, hr.2, hs.1, hs.2]⟩
         rw [hb, hc]; simp; done)
      | (right; left; refine Subtype.ext ?_
         obtain ⟨rfl, rfl⟩ : t = 1 ∧ r = 0 := ⟨by linarith [ht.2, hr.1, hs.1, hs.2],
           by linarith [ht.2, hr.1, hs.1, hs.2]⟩
         rw [hb, hc]; simp; done)
      | (right; right; refine Subtype.ext ?_
         obtain ⟨rfl, rfl⟩ : s = 0 ∧ r = 1 := ⟨by linarith [hs.1, hr.2, ht.1, ht.2],
           by linarith [hs.1, hr.2, ht.1, ht.2]⟩
         rw [ha, hc]; simp; done)
      | (right; right; refine Subtype.ext ?_
         obtain ⟨rfl, rfl⟩ : s = 1 ∧ r = 0 := ⟨by linarith [hs.2, hr.1, ht.1, ht.2],
           by linarith [hs.2, hr.1, ht.1, ht.2]⟩
         rw [ha, hc]; simp)

/-- The circuit has no triangle. -/
theorem not_carrier_subset_thinSurface (s : triangulation.Simplex 2) :
    ¬triangulation.toHomeomorph ''
      {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1} ⊆ thinSurface 0 := by
  intro h
  set p : Fin 12 → ℝ := fun v => if v ∈ s.1 then (3 : ℝ)⁻¹ else 0 with hp
  have hcard : s.1.card = 3 := s.2.2
  have hmem : p ∈ AbstractSimplicialComplex.closedFace s.1 := by
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
    · simp only [hp]
      split_ifs <;> norm_num
    · simp only [hp]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard]
      norm_num
  have hq := h ⟨⟨p, complex.closedFace_subset_realization s.2.1 hmem⟩, hmem, rfl⟩
  rw [thinSurface_zero] at hq
  obtain ⟨k, hk⟩ := hq
  have hsub : s.1 ⊆ {circuit 0 k, circuit 0 (k + 1)} := fun v hv => by
    by_contra hne
    have := hk.2 v hne
    simp [hp, hv] at this
  have := Finset.card_le_card hsub
  have h2 : ({circuit 0 k, circuit 0 (k + 1)} : Finset (Fin 12)).card ≤ 2 := Finset.card_le_two
  omega

/-- A face in the circuit lies in the first torus. -/
theorem thinSurface_subset (i : Fin 3) : thinSurface i ⊆ surface i := by
  intro p hp
  rcases eq_or_ne i 0 with rfl | hi
  · rw [thinSurface_zero] at hp
    obtain ⟨k, hk⟩ := hp
    exact (carrier_subset_iff 0 (circuit_edge 0 k).1).2 (circuit_edge 0 k).2 ⟨p, hk, rfl⟩
  · rwa [thinSurface_of_ne hi] at hp

/-- The circuit is a subcomplex. -/
theorem exists_face_subset_thinSurface {x : Space} (hx : x ∈ thinSurface 0) :
    ∃ s ∈ triangulation.faces, triangulation.toHomeomorph ''
        {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s} ⊆ thinSurface 0 ∧
      x ∈ triangulation.toHomeomorph ''
        {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s} := by
  rw [thinSurface_zero] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨_, (circuit_edge 0 k).1, ?_, ⟨x, hk, rfl⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨k, hp⟩

end ThetaCircle

end
