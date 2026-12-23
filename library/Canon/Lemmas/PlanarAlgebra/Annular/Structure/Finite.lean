import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.EssentialWinding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Finitely many diagrams up to whole turns

Between given numbers of points and with a bounded number of closed curves there are, up to Dehn
twists, finitely many annular diagrams: after a suitable twist no curve crosses more than two
periods.

## Main results

* `AnnularTL.Diagram.exists_twist_bounded`.
* `AnnularTL.Diagram.finite_bounded`.
-/

namespace AnnularTL.Diagram

open Sum Winding

variable {n p : ℕ}

/-- Curves between the two circles leave them in the same order. -/
theorem through_pos_lt (D : Diagram n p) {a a' : Point n} {b b' : Point p}
    (h : D.arc (inl a) = inr b) (h' : D.arc (inl a') = inr b') (hlt : a.pos < a'.pos) :
    b.pos < b'.pos := by
  rcases lt_trichotomy b.pos b'.pos with hb | hb | hb
  · exact hb
  · exfalso
    have e : D.arc (inl a) = D.arc (inl a') := by rw [h, h', Point.pos_injective hb]
    have e' := congrArg D.arc e
    rw [D.arc_arc, D.arc_arc] at e'
    rw [Sum.inl_injective e'] at hlt
    exact lt_irrefl _ hlt
  · exfalso
    refine D.noncrossing (inl a) (inl a') ?_ ?_ ?_
    · exact hlt
    · rw [h]; exact trivial
    · rw [h, h']; exact hb

/-- After a twist every curve crosses at most two periods. -/
theorem exists_twist_bounded (D : Diagram n p) :
    ∃ c : ℤ, ∀ x, (wind (D.twist c) x).2.natAbs ≤ 2 := by
  -- returning curves
  have hret : ∀ {a b : ℕ} (D : Diagram a b) (i : Fin a) (v : Fin a) (w : ℤ),
      wind D (inl i) = (inl v, w) → w.natAbs ≤ 1 := fun D i v w hv => by
    have h := arc_lift D 0 (inl i)
    rw [hv, zero_add] at h
    have hb := D.abs_pos_sub_lt (a := (0, i)) (b := (w, v)) h
    simp only [Point.pos, zero_mul, zero_add, abs_lt] at hb
    have h1 : w < 2 := by
      by_contra hw
      nlinarith [i.isLt, v.isLt]
    have h2 : -2 < w := by
      by_contra hw
      nlinarith [i.isLt, v.isLt]
    omega
  have hret' : ∀ (c : ℤ) (j v : Fin p) (w : ℤ),
      wind (D.twist c) (inr j) = (inr v, w) → w.natAbs ≤ 1 := fun c j v w hv => by
    refine hret (D.twist c).adjoint j v w ?_
    rw [wind_adjoint]
    simp [flipped, hv, pushArc]
  by_cases hth : ∃ i j w, wind D (inl i) = (inr j, w)
  · obtain ⟨i₀, j₀, q, hq⟩ := hth
    refine ⟨-q, ?_⟩
    generalize hD' : D.twist (-q) = D'
    have h0 : wind D' (inl i₀) = (inr j₀, 0) := by
      rw [← hD', wind_twist]
      simp [regauge, hq]
    have hl0 : ∀ m : ℤ, D'.arc (inl (m, i₀)) = inr (m, j₀) := fun m => by
      have h := arc_lift D' m (inl i₀)
      rw [h0, add_zero] at h
      exact h
    have hthru : ∀ i j w, wind D' (inl i) = (inr j, w) → w.natAbs ≤ 2 := fun i j w hw => by
      have hl : D'.arc (inl (0, i)) = inr (w, j) := by
        have h := arc_lift D' 0 (inl i)
        rw [hw, zero_add] at h
        exact h
      have hlo := D'.through_pos_lt (hl0 (-1)) hl (by
        simp only [Point.pos]; nlinarith [i.isLt, i₀.isLt])
      have hhi := D'.through_pos_lt hl (hl0 1) (by
        simp only [Point.pos]; nlinarith [i.isLt, i₀.isLt])
      simp only [Point.pos] at hlo hhi
      have h1 : w < 2 := by
        by_contra hw'
        nlinarith [j.isLt, j₀.isLt]
      have h2 : -2 < w := by
        by_contra hw'
        nlinarith [j.isLt, j₀.isLt]
      omega
    rintro (i | j)
    · obtain ⟨v | v, w, hv⟩ : ∃ v w, wind D' (inl i) = (v, w) := ⟨_, _, rfl⟩
      · rw [hv]; exact (hret D' i v w hv).trans (by omega)
      · rw [hv]; exact hthru i v w hv
    · obtain ⟨v | v, w, hv⟩ : ∃ v w, wind D' (inr j) = (v, w) := ⟨_, _, rfl⟩
      · have hs := (isPartial_wind D').symm (inr j)
        rw [hv] at hs
        have := hthru v j (-w) hs
        rw [hv]
        simpa using this
      · subst hD'
        rw [hv]; exact (hret' _ j v w hv).trans (by omega)
  · refine ⟨0, ?_⟩
    rw [twist_zero]
    rintro (i | j)
    · obtain ⟨v | v, w, hv⟩ : ∃ v w, wind D (inl i) = (v, w) := ⟨_, _, rfl⟩
      · rw [hv]; exact (hret D i v w hv).trans (by omega)
      · exact absurd ⟨i, v, w, hv⟩ hth
    · obtain ⟨v | v, w, hv⟩ : ∃ v w, wind D (inr j) = (v, w) := ⟨_, _, rfl⟩
      · have hs := (isPartial_wind D).symm (inr j)
        rw [hv] at hs
        exact absurd ⟨v, j, -w, hs⟩ hth
      · rw [hv]
        exact (hret' 0 j v w (by rw [twist_zero]; exact hv)).trans (by omega)

/-- There are finitely many diagrams whose curves cross at most two periods and that have at
most `L` closed curves. -/
theorem finite_bounded (n p L : ℕ) :
    {D : Diagram n p | (∀ x, (wind D x).2.natAbs ≤ 2) ∧ D.loops ≤ L}.Finite := by
  let code : Diagram n p → (Fin n ⊕ Fin p → (Fin n ⊕ Fin p) × ℤ) × ℕ :=
    fun D => (wind D, D.loops)
  refine Set.Finite.of_finite_image (f := code) ?_ ?_
  · refine Set.Finite.subset
      ((Set.Finite.pi' fun _ => Set.finite_univ.prod (Set.finite_Icc (-2 : ℤ) 2)).prod
        (Set.finite_Iic L)) ?_
    rintro _ ⟨D, hD, rfl⟩
    refine ⟨fun x => ⟨Set.mem_univ _, ?_⟩, hD.2⟩
    have := hD.1 x
    simp only [code, Set.mem_Icc]
    omega
  · intro D _ D' _ h
    simp only [code, Prod.ext_iff] at h
    exact diagram_ext h.1 h.2

end AnnularTL.Diagram
