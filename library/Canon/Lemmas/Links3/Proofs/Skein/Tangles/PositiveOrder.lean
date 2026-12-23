import Canon.Lemmas.SharedLemmasB.Proofs.PositiveOrder
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Thickenings

/-!
# The positive order of a stated tangle and of its thickenings

Two notions of positive order are compared.  `Canon.Skein.Tangle.IsPositivelyOrdered` compares the
heights of the end points of framed arcs, `Skein.StatedTangle.IsPositivelyOrdered` those of all
points on the ends of the bands.  On a surface whose boundary circles all carry a marked point a
stated tangle satisfies the first exactly if its thickenings satisfy the second.

## Main results

* `Published3.Links.Tangles.isPositivelyOrdered_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.Tangles

open Canon.Skein

/-- The ends of two different rectangles of a tangle, or the two ends of one, that lie over one
component of `X` are in the same vertical order as the end points of the cores. -/
theorem height_lt_of_core_lt {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {X : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : Skein.IsTangleParam (𝓡∂ 2) X c a) {j j' : Fin m} {t t' : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) (ht' : t' ∈ ({0, 1} : Set ℝ))
    (hX : connectedComponentIn X (a j (t, 0)).1 = connectedComponentIn X (a j' (t', 0)).1)
    (hlt : (a j (t, 0)).2 < (a j' (t', 0)).2) {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (hs' : s' ∈ Icc (-1 : ℝ) 1) : (a j (t, s)).2 < (a j' (t', s')).2 := by
  have hI : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → t ∈ Icc (0 : ℝ) 1 := by
    rintro _ (rfl | rfl) <;> simp
  have hu : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → ∀ u ∈ Icc (0 : ℝ) 1, u * s ∈ Icc (-1 : ℝ) 1 :=
    fun hs u hu => ⟨by nlinarith [hs.1, hs.2, hu.1, hu.2], by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩
  have hcont : ∀ (j : Fin m) {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      ContinuousOn (fun u => (a j (t, u * s)).2) (Icc 0 1) := fun j t ht s hs =>
    continuous_snd.comp_continuousOn ((h.1.2.1 j).continuousOn.comp (by fun_prop)
      fun u hu' => ⟨hI ht, hu hs u hu'⟩)
  by_contra hle
  -- at some time between the end points of the cores and the given points the heights agree
  obtain ⟨u, hu', e⟩ : ∃ u ∈ Icc (0 : ℝ) 1,
      (a j (t, u * s)).2 - (a j' (t', u * s')).2 = 0 :=
    intermediate_value_Icc zero_le_one ((hcont j ht hs).sub (hcont j' ht' hs'))
      ⟨by simpa using hlt.le, by simpa using not_lt.1 hle⟩
  have hb : ∀ (j : Fin m) {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      a j (t, s) ∈ Skein.bandSystemSet c a ∧
        a j (t, s) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := fun j t ht s hs =>
    ⟨Or.inr (mem_iUnion.2 ⟨j, (t, s), ⟨hI ht, hs⟩, rfl⟩),
      (h.1.2.2.2.2.1 j (t, s) ⟨hI ht, hs⟩).2 ht⟩
  have hp := hb j ht (hu hs u hu')
  have hq := hb j' ht' (hu hs' u hu')
  have heq := h.2.2.2 _ hp.1 _ hq.1 hp.2 hq.2 (by
    rwa [(h.2.1 j t ht _ (hu hs u hu')).2, (h.2.1 j' t' ht' _ (hu hs' u hu')).2])
    (sub_eq_zero.1 e)
  obtain ⟨rfl, he⟩ := h.1.2.2.2.1 j j' _ ⟨hI ht, hu hs u hu'⟩ _ ⟨hI ht', hu hs' u hu'⟩ heq
  obtain rfl : t = t' := congrArg Prod.fst he
  exact hlt.false

/-- **The two positive orders agree.**  On a marked surface with a marked point on every boundary
circle a stated tangle is positively ordered exactly if its thickenings are. -/
theorem isPositivelyOrdered_iff {S : Canon.MarkedSurface}
    (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (ho : o.Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val)
    {α : Canon.Skein.StatedTangle S.punctured} {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (hT : IsThickening α T) :
    α.IsPositivelyOrdered ↔ Skein.StatedTangle.IsPositivelyOrdered o T := by
  obtain ⟨c, a, h, hTe, hal⟩ := hT
  have hB : T.1.1 = Skein.bandSystemSet c a := congrArg Prod.fst hTe
  have hI : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hI' : ∀ b, endTime b ∈ ({0, 1} : Set ℝ) := fun b => by cases b <;> simp [endTime]
  have hcore : ∀ e : α.End, a e.1 (endTime e.2, 0) = (α.endPoint e).proj := fun e =>
    hal.arc_core e.1 (hI e.2)
  refine ⟨fun hα p hp q hq hpq => ?_, fun H e e' hee => ?_⟩
  · -- points over the boundary lie on ends
    have hend : ∀ p ∈ T.1.1, p.1 ∈ (𝓡∂ 2).boundary S.punctured →
        ∃ e : α.End, ∃ s ∈ Icc (-1 : ℝ) 1, a e.1 (endTime e.2, s) = p := by
      intro p hp hb
      have hb' : p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S.punctured × ℝ) := by
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨hb, mem_univ _⟩
      rw [hB] at hp
      rcases hp with ⟨i, r, s, hs, rfl⟩ | hp
      · exact absurd hb' (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
          (h.1.1.2.2.2.2 i r s hs))
      · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hp
        rcases (h.1.2.2.2.2.1 j u hu).1 hb' with h0 | h1
        · exact ⟨(j, false), u.2, hu.2, congrArg (a j) (Prod.ext h0.symm rfl)⟩
        · exact ⟨(j, true), u.2, hu.2, congrArg (a j) (Prod.ext h1.symm rfl)⟩
    obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, hxp, hyq⟩ := id hpq
    have hpb : p.1 ∈ (𝓡∂ 2).boundary S.punctured := hxp ▸ (hψ.2.2.2 x).2 hx
    have hqb : q.1 ∈ (𝓡∂ 2).boundary S.punctured := hyq ▸ (hψ.2.2.2 y).2 hy
    obtain ⟨e, s, hs, rfl⟩ := hend p hp hpb
    obtain ⟨e', s', hs', rfl⟩ := hend q hq hqb
    have hfst := fun (e : α.End) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) =>
      (h.2.1 e.1 _ (hI' e.2) s hs).2
    have hedge : connectedComponentIn ((𝓡∂ 2).boundary S.punctured) (a e.1 (endTime e.2, s)).1 =
        connectedComponentIn ((𝓡∂ 2).boundary S.punctured) (a e'.1 (endTime e'.2, s')).1 := by
      rw [← hxp, ← hyq, Skein.HalfPlaneBoundary.eq_bpt hx, Skein.HalfPlaneBoundary.eq_bpt hy]
      exact connectedComponentIn_eq ((isPreconnected_range (hψ.1.continuous.comp
        Skein.HalfPlaneBoundary.continuous_bpt)).subset_connectedComponentIn ⟨_, rfl⟩
        (by rintro _ ⟨u, rfl⟩; exact (hψ.2.2.2 _).2 (Skein.HalfPlaneBoundary.bpt_val_zero u))
        ⟨_, rfl⟩)
    have hprec := (SharedLemmasB.PositiveOrder.boundaryPrecedes_iff hM ho).2 hpq
    rw [hfst e s hs, hfst e' s' hs'] at hprec hedge
    refine height_lt_of_core_lt h (hI' e.2) (hI' e'.2) hedge ?_ hs hs'
    rw [hcore, hcore] at hprec ⊢
    exact hα e e' hprec
  · have hmem : ∀ e : α.End, (α.endPoint e).proj ∈ T.1.1 := fun e => by
      rw [hB, ← hcore e]
      exact Or.inr (mem_iUnion.2 ⟨e.1, (endTime e.2, 0), ⟨hI e.2, by simp⟩, rfl⟩)
    exact H _ (hmem e) _ (hmem e')
      ((SharedLemmasB.PositiveOrder.boundaryPrecedes_iff hM ho).1 hee)

end Published3.Links.Tangles
