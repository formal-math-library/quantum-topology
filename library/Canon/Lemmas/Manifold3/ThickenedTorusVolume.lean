/-
The simplicial volume of the thickened torus vanishes.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.CircleProductVolume
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# The simplicial volume of the thickened torus

* `Manifold3.ThickenedTorusVolume.collared`: `T² × [0, 1]` is a product with the circle as in
  `Manifold3.CircleProduct.Collared`, so its simplicial volume is zero.
* `Manifold3.ThickenedTorusVolume.exists_rOrientation_simplicialVolume_eq_zero`: it is orientable.
-/

open AlgebraicTopology Set Topology

namespace Manifold3.ThickenedTorusVolume

noncomputable section

/-- The thickened torus. -/
abbrev Thickened : Type := (Circle × Circle) × unitInterval

/-- The thickened torus as a product with the first circle. -/
def toProduct : Thickened ≃ₜ (Circle × unitInterval) × Circle where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The two ends of the annulus. -/
abbrev annulusEnds : Set (Circle × unitInterval) := {p | p.2 = 0 ∨ p.2 = 1}

/-- The thickened torus is a collared product with the circle. -/
theorem collared :
    CircleProduct.Collared annulusEnds ((1, ⟨1 / 2, by norm_num, by norm_num⟩) :
      Circle × unitInterval) := by
  have hM : TopManifold.IsTopologicalManifold 3 ((Circle × unitInterval) × Circle) :=
    (TopManifold.isTopologicalManifold_torus.prod_one
      TopManifold.isTopologicalManifold_unitInterval).of_homeomorph toProduct
  refine ⟨hM, (isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const), ?_, ?_, ?_, ?_⟩
  · have h := TopManifold.preimage_boundary (n := 3) toProduct.symm
    rw [TopManifold.boundary_torus_prod_unitInterval] at h
    exact h.symm
  · rintro (h | h) <;>
    · have h2 := congrArg Subtype.val h
      norm_num at h2
  · have himg : (Prod.fst ⁻¹' annulusEnds : Set ((Circle × unitInterval) × Circle))ᶜ =
        ((univ ×ˢ (Subtype.val ⁻¹' Ioo (0 : ℝ) 1)) ×ˢ univ) := by
      ext ⟨⟨z, t⟩, w⟩
      simp only [mem_compl_iff, mem_preimage, mem_prod, mem_univ, true_and, and_true, mem_Ioo,
        mem_ofPred_eq, not_or]
      refine ⟨fun h => ⟨t.2.1.lt_of_ne fun e => h.1 (Subtype.ext e.symm),
        t.2.2.lt_of_ne fun e => h.2 (Subtype.ext e)⟩, fun h => ⟨fun e => ?_, fun e => ?_⟩⟩
      · rw [e] at h
        exact lt_irrefl _ h.1
      · rw [e] at h
        exact lt_irrefl _ h.2
    rw [himg]
    refine (isPreconnected_univ.prod ?_).prod isPreconnected_univ
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 Ioo_subset_Icc_self]
    exact isPreconnected_Ioo
  · let ρ : (Circle × unitInterval) × Circle → unitInterval := fun x =>
      projIcc 0 1 zero_le_one (2 * (x.1.2 : ℝ) - 1 / 2)
    have hρc : Continuous ρ := continuous_projIcc.comp (by fun_prop)
    have hint : ∀ q : ((Circle × unitInterval) × Circle) × unitInterval,
        (1 - (q.2 : ℝ)) * q.1.1.2 + q.2 * ρ q.1 ∈ Icc (0 : ℝ) 1 := fun q =>
      (convex_Icc (0 : ℝ) 1) q.1.1.2.2 (ρ q.1).2 (sub_nonneg.2 q.2.2.2) q.2.2.1
        (sub_add_cancel _ _)
    refine ⟨{x | 1 / 4 ≤ (x.1.2 : ℝ) ∧ (x.1.2 : ℝ) ≤ 3 / 4},
      ⟨fun q => ((q.1.1.1, ⟨_, hint q⟩), q.1.2), by fun_prop⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have hc : Continuous fun x : (Circle × unitInterval) × Circle => (x.1.2 : ℝ) := by fun_prop
      exact ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).isCompact
    · rw [disjoint_left]
      rintro x ⟨h1, h2⟩ (h | h) <;> rw [h] at h1 h2
      · norm_num at h1
      · norm_num at h2
    · intro x
      exact Prod.ext (Prod.ext rfl (Subtype.ext (by simp))) rfl
    · intro x hx
      rcases not_and_or.1 hx with h1 | h1 <;> rw [not_le] at h1
      · refine Or.inl (Subtype.ext ?_)
        simp only [ContinuousMap.coe_mk, ρ, projIcc_of_le_left zero_le_one
          (by linarith : 2 * (x.1.2 : ℝ) - 1 / 2 ≤ 0)]
        simp
      · refine Or.inr (Subtype.ext ?_)
        simp only [ContinuousMap.coe_mk, ρ, projIcc_of_right_le zero_le_one
          (by linarith : (1 : ℝ) ≤ 2 * (x.1.2 : ℝ) - 1 / 2)]
        simp
    · rintro ⟨⟨z, t⟩, w⟩ ((rfl : t = 0) | (rfl : t = 1)) u
      · refine Or.inl (Subtype.ext ?_)
        simp only [ContinuousMap.coe_mk, ρ]
        rw [projIcc_of_le_left zero_le_one (by norm_num)]
        simp
      · refine Or.inr (Subtype.ext ?_)
        simp only [ContinuousMap.coe_mk, ρ]
        rw [projIcc_of_right_le zero_le_one (by norm_num)]
        simp

/-- **The thickened torus has simplicial volume zero**, for every orientation of its interior. -/
theorem simplicialVolume_eq_zero
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.manifoldBoundary 3 Thickened)ᶜ) :
    TopManifold.simplicialVolume μ = 0 :=
  collared.simplicialVolume_eq_zero toProduct μ

/-- A point off the ends has a chart in Euclidean space. -/
theorem exists_chart_interior (x : ↥(TopManifold.manifoldBoundary 3 Thickened)ᶜ) :
    ∃ φ : OpenPartialHomeomorph ↥(TopManifold.manifoldBoundary 3 Thickened)ᶜ
      (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source := by
  rcases (TopManifold.isTopologicalManifold_torus.prod_one
    TopManifold.isTopologicalManifold_unitInterval).exists_chart (x : Thickened) with
    ⟨Φ, hΦ⟩ | ⟨Φ, hΦ⟩
  · have hopen : IsOpen (TopManifold.manifoldBoundary 3 Thickened)ᶜ := by
      refine isOpen_compl_iff.2 ?_
      change IsClosed (TopManifold.boundary 3 Thickened)
      rw [TopManifold.boundary_torus_prod_unitInterval]
      exact (isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const)
    exact ⟨Φ.subtypeRestr (s := ⟨_, hopen⟩) ⟨x⟩, by simpa using hΦ⟩
  · exact absurd ⟨Φ, hΦ⟩ x.2

/-- The interior of the thickened torus embeds openly in space, as a thickened standard torus. -/
theorem exists_isOpenEmbedding_interior :
    ∃ g : ↥(TopManifold.manifoldBoundary 3 Thickened)ᶜ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding g := by
  let ρ : Thickened → ℝ := fun p => 2 + (p.2 : ℝ) * (p.1.2 : ℂ).re
  let g : ↥(TopManifold.manifoldBoundary 3 Thickened)ᶜ → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[ρ p.1 * (p.1.1.1 : ℂ).re, ρ p.1 * (p.1.1.1 : ℂ).im, (p.1.2 : ℝ) * (p.1.1.2 : ℂ).im]
  have hcont : Continuous g := by fun_prop
  have hinj : Function.Injective g := by
    rintro ⟨⟨⟨z, w⟩, t⟩, hp⟩ ⟨⟨⟨z', w'⟩, t'⟩, hp'⟩ h
    have hpos : ∀ (s : unitInterval) (u : Circle), 0 < 2 + (s : ℝ) * (u : ℂ).re := fun s u => by
      have := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
      nlinarith [s.2.1, s.2.2]
    have ht : ∀ {q : Circle × Circle} {s : unitInterval},
        ((q, s) : Thickened) ∈ (TopManifold.manifoldBoundary 3 Thickened)ᶜ → 0 < (s : ℝ) := by
      intro q s hs
      refine s.2.1.lt_of_ne fun h0 => hs ?_
      change (q, s) ∈ TopManifold.boundary 3 Thickened
      rw [TopManifold.boundary_torus_prod_unitInterval]
      exact Or.inl (Subtype.ext h0.symm)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [g, ρ] at h0 h1 h2
    have hz : ((2 + (t : ℝ) * (w : ℂ).re : ℝ) : ℂ) * z = ((2 + t' * (w' : ℂ).re : ℝ) : ℂ) * z' :=
      Complex.ext (by simpa using h0) (by simpa using h1)
    have hn := congrArg norm hz
    simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (hpos t w), abs_of_pos (hpos t' w')] at hn
    have hzz : z = z' := by
      rw [hn] at hz
      exact Circle.ext (mul_left_cancel₀ (by exact_mod_cast (hpos t' w').ne') hz)
    have hw : ((t : ℝ) : ℂ) * w = ((t' : ℝ) : ℂ) * w' :=
      Complex.ext (by simpa using (by linarith : (t : ℝ) * (w : ℂ).re = t' * (w' : ℂ).re))
        (by simpa using h2)
    have hn' := congrArg norm hw
    simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (ht hp), abs_of_pos (ht hp')] at hn'
    have hww : w = w' := by
      rw [hn'] at hw
      exact Circle.ext (mul_left_cancel₀ (by exact_mod_cast (ht hp').ne') hw)
    simp [hzz, hww, Subtype.ext hn']
  exact ⟨g, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    (Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := id) continuous_id
      Function.injective_id exists_chart_interior
      (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩) hcont hinj)⟩

/-- **The thickened torus is orientable, with simplicial volume zero.** -/
theorem exists_rOrientation_simplicialVolume_eq_zero :
    ∃ μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.manifoldBoundary 3 Thickened)ᶜ,
      TopManifold.simplicialVolume μ = 0 := by
  obtain ⟨g, hg⟩ := exists_isOpenEmbedding_interior
  obtain ⟨ν⟩ := TopManifold.ROrientation.nonempty_euclideanSpace ℤ 3
  obtain ⟨μ, -⟩ := TopManifold.ROrientation.exists_map_eq g hg ν
  exact ⟨μ, simplicialVolume_eq_zero μ⟩

end

end Manifold3.ThickenedTorusVolume
