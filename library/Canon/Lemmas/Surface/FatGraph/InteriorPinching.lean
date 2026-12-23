/-
Interior points pinched by composites.
-/
import Canon.Lemmas.Surface.FatGraph.CompositePinching
import Canon.Lemmas.Surface.FatGraph.SubdivideGrowth

/-!
# Pinched interior points of composites

* `Surface.FatGraph.FatMap.exists_pinched_of_not_isImmersed`: where such a point comes from.
* `Surface.FatGraph.FatMap.pinchedDarts_comp_unit`: it is a pinched vertex of the subdivision.
-/

noncomputable section

namespace Surface

namespace FatGraph

open FatMap

variable {G H : FatGraph}

/-- A pinched point in the interior of an edge of a composite is pinched by the second map or
comes from a strand of the first one at such a point. -/
theorem FatMap.exists_pinched_of_not_isImmersed {K : FatGraph} {h : FatMap H K} {g : FatMap G H}
    (hh : h.IsImmersed) (hk : ¬ (h.comp g).IsImmersed) :
    ∃ a b : g.Strands, (a.2 : ℕ) ≠ 0 ∧ a ≠ b ∧
      (h.comp g).Pinched (h.liftFirst g a) (h.liftFirst g b) := by
  simp only [IsImmersed, not_forall, not_not] at hk
  obtain ⟨s, t, hs, hp⟩ := hk
  obtain ⟨hst, hlt, hm⟩ := id hp
  by_cases hj : ((h.inner g s).2 : ℕ) = 0
  · have hat : ((h.inner g t).2 : ℕ) = 0 := by
      rcases (h.sameVertex_comp_iff g).1 hst with k | k
      exacts [k.2.1, absurd hj k.1]
    have lift : ∀ u : (h.comp g).Strands, ((h.inner g u).2 : ℕ) = 0 →
        h.liftFirst g (h.outer g u) = u := fun u hu =>
      h.split_ext g (h.outer_liftFirst g _)
        ((h.inner_liftFirst g _).trans (strand_ext (h.inner_fst g u).symm hu.symm))
    refine ⟨h.outer g s, h.outer g t, fun k => hs ((h.val_eq_zero_iff g s).2 ⟨k, hj⟩),
      fun k => (h.comp g).ne_of_lt hlt ?_, ?_⟩
    · rw [← lift s hj, ← lift t hat, k]
    · rw [lift s hj, lift t hat]
      exact hp
  · exfalso
    have hin := h.sameVertex_inner g hst
    rcases (comp_lt_iff (g := h) (f := g) s t).1 hlt with hl | ⟨e, hl⟩
    · refine hh _ _ hj ⟨hin, hl, fun u hu h₁ h₂ => ?_⟩
      obtain ⟨d, hd, hdu⟩ := g.exists_marked_over u.1 hu.2
      have hne : ¬ (h.inner g s).SameVertex u := fun k =>
        hj (isMarked_of_sameVertex (strandSameVertex_symm k) hu).1
      obtain ⟨k₁, k₂⟩ := lt_lt_of_sameVertex hin hne h₁ h₂
        (t := h.first (g.base d)) (Or.inl ⟨hu.1, rfl, hdu.symm⟩)
      refine hm (h.liftFirst g (g.first d)) ((h.isMarked_liftFirst g _).2 ⟨rfl, hd⟩) ?_ ?_ <;>
        refine (comp_lt_iff (g := h) (f := g) _ _).2 (Or.inl ?_) <;>
        rw [inner_liftFirst, over_first]
      exacts [k₁, k₂]
    · rcases (h.sameVertex_comp_iff g).1 hst with ⟨k, -⟩ | ⟨-, rfl | ⟨k, -⟩⟩
      · exact hj k
      · exact (h.comp g).lt_irrefl _ hlt
      · exact H.τ_ne (h.outer g s).over ((g.toWalkMap.over_of_isRev k).symm.trans
          ((h.inner_fst g t).symm.trans ((congrArg Sigma.fst e).symm.trans (h.inner_fst g s))))

/-- A point of an edge pinched by a composite is a pinched vertex of valence two of the
subdivision. -/
theorem FatMap.pinchedDarts_comp_unit {K : FatGraph} {h : FatMap H K} {g : FatMap G H}
    {a b : g.Strands} (hp : (h.comp g).Pinched (h.liftFirst g a) (h.liftFirst g b)) :
    (h.comp g.unit).Pinched ((h.comp g.unit).first a) ((h.comp g.unit).first b) := by
  obtain ⟨hv, hlt, hm⟩ := hp
  have hb : ∀ x : g.Strands, g.unit.base x = Strand.over x := fun x => by
    rw [← over_first]
    exact g.over_liftUnit x
  rw [sameVertex_liftFirst_iff] at hv
  rw [lt_liftFirst_iff] at hlt
  have hl : ∀ x y : g.Strands, g.unit.lt (g.unit.first x) (g.unit.first y) ↔ g.lt x y :=
    fun x y => g.unit_lt_iff _ _
  refine ⟨sameVertex_first_iff.2 ⟨rfl, (g.subdivision_sameVertex a b).2 hv⟩,
    (lt_comp_first h g.unit a b).2 (by rwa [hb, hb, hl]), fun u hu h₁ h₂ => ?_⟩
  have hu₀ : (u.2 : ℕ) = 0 := hu.1
  rw [eq_first_of_eq_zero hu₀, lt_comp_first, hb, hb, hl] at h₁ h₂
  refine hm (h.liftFirst g u.1) ((h.isMarked_liftFirst g _).2 hu.2) ?_ ?_ <;>
    rw [lt_liftFirst_iff]
  exacts [h₁, h₂]

end FatGraph

end Surface

end
