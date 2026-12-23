/-
The figure of one unknot in each of two 3-spheres.
-/
import Canon.Lemmas.Published5.SphereSum.SphereCharts
import Canon.Lemmas.Published5.SphereSum.TwoUnknots
import Canon.Published5.SphereSum

/-!
# The figure of two unknots

The ribbon graph `Published5.TwoUnknots.twoUnknots X d` is the unknot in both spheres.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric
open scoped Manifold ContDiff

namespace Published5.TwoUnknots

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph `twoUnknots X d` is the unknot in the first sphere and the unknot in the second. -/
theorem figure_twoUnknots (X : C) (d : Bool) :
    (twoUnknots X d).figure =
      IsSphereSum.outside (𝓡 3) (roundGraph X d).figure ∅ Sum.inl ⊔
        IsSphereSum.outside (𝓡 3) (roundGraph X d).figure ∅ Sum.inr := by
  have h0 : ∀ s, (roundStrand s).2.2 < 5 / 8 := fun s => by
    show (1 / 2 : ℝ) < 5 / 8
    norm_num
  have h1 : ∀ s, 5 / 8 < (pairStrand 1 s).2.2 := fun s => by
    show 5 / 8 < (1 / 2 : ℝ) + ((1 : ℕ) : ℝ) / 4
    norm_num
  have hs : ∀ s, pairStrand 1 s - (0, 0, 1 / 4) = roundStrand s := fun s => by
    simp [pairStrand]
  have hl : ∀ x, mfderiv (𝓡 3) (𝓡 3) (Sum.inl : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x =
      .id ℝ _ := fun x => (Manifold.mfderiv_inl_comp id x).trans mfderiv_id
  have hr : ∀ x, mfderiv (𝓡 3) (𝓡 3) (Sum.inr : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x =
      .id ℝ _ := fun x => (Manifold.mfderiv_inr_comp id x).trans mfderiv_id
  have e0 : ∀ s (a v : ℝ × ℝ × ℝ), (⟨Sum.inl (roundChart (roundStrand s)),
      mfderiv (𝓡 3) (𝓡 3) Sum.inl (roundChart (roundStrand s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s) a),
      mfderiv (𝓡 3) (𝓡 3) Sum.inl (roundChart (roundStrand s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s) v), X⟩ :
      Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨pairChart (pairStrand 0 s), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) pairChart (pairStrand 0 s) a,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) pairChart (pairStrand 0 s) v, X⟩ := fun s a v => by
    rw [pairStrand_zero]
    refine sigma_tangent_ext (pairChart_eventuallyEq_inl (h0 s)).eq_of_nhds.symm ?_
    rw [hl]
    exact Prod.ext (mfderiv_pairChart_inl (h0 s) a).symm
      (Prod.ext (mfderiv_pairChart_inl (h0 s) v).symm rfl)
  have e1 : ∀ s (a v : ℝ × ℝ × ℝ), (⟨Sum.inr (roundChart (roundStrand s)),
      mfderiv (𝓡 3) (𝓡 3) Sum.inr (roundChart (roundStrand s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s) a),
      mfderiv (𝓡 3) (𝓡 3) Sum.inr (roundChart (roundStrand s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) roundChart (roundStrand s) v), X⟩ :
      Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨pairChart (pairStrand 1 s), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) pairChart (pairStrand 1 s) a,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) pairChart (pairStrand 1 s) v, X⟩ := fun s a v => by
    refine sigma_tangent_ext ?_ ?_
    · rw [(pairChart_eventuallyEq_inr (h1 s)).eq_of_nhds, Function.comp_apply, hs]
    · rw [hr]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · exact ((mfderiv_pairChart_inr (h1 s) a).trans (by rw [hs]; rfl)).symm
      · exact ((mfderiv_pairChart_inr (h1 s) v).trans (by rw [hs]; rfl)).symm
  have hd : ∀ r : Fin 2, deriv (pairStrand r) = deriv roundStrand := fun r =>
    funext (deriv_pairStrand r)
  refine Prod.ext (ext fun z => ?_) ?_
  · refine (twoUnknotsDrawing X d).mem_strands_graph_iff.trans ?_
    show (∃ r : Fin 2, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨pairChart (pairStrand r s), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) pairChart (pairStrand r s)
        ((a * outward d) • deriv (pairStrand r) s), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) pairChart
          (pairStrand r s) (b • (0, 0, 1) + c • deriv (pairStrand r) s), X⟩) ↔ _
    simp only [hd]
    constructor
    · rintro ⟨r, s, hs', a, ha, b, hb, c, rfl⟩
      obtain rfl | rfl := (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) r
      · exact Or.inl ⟨_, ⟨(roundDrawing X d).mem_strands_graph_iff.2
          ⟨(0 : Fin 1), s, hs', a, ha, b, hb, c, rfl⟩, notMem_empty _⟩, e0 s _ _⟩
      · exact Or.inr ⟨_, ⟨(roundDrawing X d).mem_strands_graph_iff.2
          ⟨(0 : Fin 1), s, hs', a, ha, b, hb, c, rfl⟩, notMem_empty _⟩, e1 s _ _⟩
    · rintro (⟨z, ⟨hz, -⟩, rfl⟩ | ⟨z, ⟨hz, -⟩, rfl⟩)
      · obtain ⟨r, s, hs', a, ha, b, hb, c, rfl⟩ := (roundDrawing X d).mem_strands_graph_iff.1 hz
        exact ⟨0, s, hs', a, ha, b, hb, c, e0 s _ _⟩
      · obtain ⟨r, s, hs', a, ha, b, hb, c, rfl⟩ := (roundDrawing X d).mem_strands_graph_iff.1 hz
        exact ⟨1, s, hs', a, ha, b, hb, c, e1 s _ _⟩
  · have h : (twoUnknots X d).figure.2 = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro w ⟨w₀, ⟨c, -⟩, -⟩
      exact c.elim0
    rw [h]
    show ∅ = _ '' {w ∈ (roundGraph X d).coupons | _} ∪ _ '' {w ∈ (roundGraph X d).coupons | _}
    rw [UnknotBalls.coupons_roundGraph]
    simp

end Published5.TwoUnknots
