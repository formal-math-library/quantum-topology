import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.LevelTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Side
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# The bicollar of a separating surface

Sliding along the levels of its function gives a separating surface a product neighbourhood, so its
image in the manifold is two-sided.
-/

noncomputable section

open Set Topology Geometry
open scoped Manifold

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : X → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {P : E → ℝ} {S : Set E} {h : X → ℝ}

/-- The image of a separating surface is two-sided. -/
theorem IsSeparatingSurface.isTwoSided_image [T2Space M]
    (hS : IsSeparatingSurface p K ρ P S h) : IsTwoSided (ρ '' S) := by
  classical
  obtain ⟨η, hη, hP⟩ := hS.exists_le_abs
  have hSK : S ⊆ K.space := fun y hy ↦ (hS.mem_level hy).1
  have := isCompact_iff_compactSpace.1 hS.isCompact
  have hlt : ∀ t : Ioo (-1 : ℝ) 1, |η * t.1| < η := fun t ↦ by
    rw [abs_mul, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη (abs_lt.2 t.2)
  have h0 : ∀ {y}, y ∈ S → |vertexMap K P y| < η := fun hy ↦ by
    simpa [(hS.mem_level hy).2] using hη
  let slide : S × Ioo (-1 : ℝ) 1 → levelBand K P η S := fun q ↦
    ⟨levelFlow K P q.1.1 (η * q.2.1), levelFlow_mem_levelBand hP q.1.2 (hSK q.1.2)
      (hS.mem_level q.1.2).2 (hlt q.2)⟩
  let back : levelBand K P η S → S × Ioo (-1 : ℝ) 1 := fun x ↦
    (⟨levelFlow K P x.1 0, x.2.2.2⟩, ⟨vertexMap K P x.1 / η, by
      rw [mem_Ioo, lt_div_iff₀ hη, div_lt_iff₀ hη, one_mul, neg_one_mul]
      exact abs_lt.1 x.2.2.1⟩)
  have hflow := continuousOn_levelFlow hP hS.finite
  let e : S × Ioo (-1 : ℝ) 1 ≃ₜ levelBand K P η S :=
    { toFun := slide
      invFun := back
      left_inv := fun q ↦ by
        have hv := (levelFlow_spec hP (hSK q.1.2) (h0 q.1.2) (hlt q.2)).2.1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show levelFlow K P (levelFlow K P q.1.1 (η * q.2.1)) 0 = q.1.1
          rw [levelFlow_levelFlow hP (hSK q.1.2) (h0 q.1.2) (hlt q.2),
            ← (hS.mem_level q.1.2).2, levelFlow_self]
        · show vertexMap K P (levelFlow K P q.1.1 (η * q.2.1)) / η = q.2.1
          rw [hv, mul_div_cancel_left₀ _ hη.ne']
      right_inv := fun x ↦ Subtype.ext <| by
        show levelFlow K P (levelFlow K P x.1 0) (η * (vertexMap K P x.1 / η)) = x.1
        rw [levelFlow_levelFlow hP x.2.1 x.2.2.1 (by simpa using hη),
          mul_div_cancel₀ _ hη.ne', levelFlow_self]
      continuous_toFun := (hflow.comp_continuous (f := fun q : S × Ioo (-1 : ℝ) 1 ↦
        (q.1.1, η * q.2.1)) (by fun_prop) fun q ↦ ⟨⟨hSK q.1.2, h0 q.1.2⟩, trivial⟩).subtype_mk _
      continuous_invFun := ((hflow.comp_continuous (f := fun x : levelBand K P η S ↦ (x.1, (0 : ℝ)))
        (by fun_prop) fun x ↦ ⟨⟨x.2.1, x.2.2.1⟩, trivial⟩).subtype_mk _).prodMk
        ((((isPiecewiseAffineOn_vertexMap hS.finite P).1.comp_continuous continuous_subtype_val
          fun x : levelBand K P η S ↦ x.2.1).div_const η).subtype_mk _) }
  have hρc : Continuous (K.space.domRestrict ρ) :=
    continuousOn_iff_continuous_domRestrict.1 hS.isPLMapOn.1
  have : CompactSpace K.space := isCompact_iff_compactSpace.1
    (hS.finite.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hρ : IsEmbedding (K.space.domRestrict ρ) :=
    (hρc.isClosedEmbedding hS.injOn.injective).isEmbedding
  have hband : IsOpenEmbedding fun x : levelBand K P η S ↦ ρ x.1 := by
    refine ⟨hρ.comp (IsEmbedding.inclusion fun x hx ↦ hx.1), ?_⟩
    obtain ⟨hU, hb⟩ := hS.levelBand_spec hP
    have := hS.isOpen_image hU hb
    rwa [image_eq_range] at this
  let f : S → ρ '' S := fun y ↦ ⟨ρ y.1, mem_image_of_mem ρ y.2⟩
  have hf : Continuous f := (hS.isPLMapOn.1.comp_continuous continuous_subtype_val
    fun y : S ↦ hSK y.2).subtype_mk _
  have hfb : Function.Bijective f :=
    ⟨fun a b hab ↦ Subtype.ext (hS.injOn (hSK a.2) (hSK b.2) (congrArg Subtype.val hab)),
      fun z ↦ by obtain ⟨y, hy, hyz⟩ := z.2; exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩
  let j := (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb))
  refine ⟨fun q ↦ ρ (e (j.symm q.1, q.2)).1,
    hband.comp (e.isOpenEmbedding.comp (j.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding),
    fun z ↦ ?_⟩
  show ρ (levelFlow K P (j.symm z).1 (η * 0)) = z
  rw [mul_zero, ← (hS.mem_level (j.symm z).2).2, levelFlow_self]
  exact congrArg Subtype.val (j.apply_symm_apply z)

end Canon.SphereTheorem
