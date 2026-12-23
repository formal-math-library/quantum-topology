import Canon.Other.Proofs.Lemmas.Knot.Virtual.Cellular
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# A region crossed by a strip is no disc

A strip whose two long sides lie on the projection and whose two short sides are joined off the
projection and off the strip winds round the region that holds it: that region is no disc, so the
link is not cellular.

## Main result

* `Canon.SurfaceLink.not_isCellular_of_crossedStrip`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceLink

variable {S : ClosedOrientedManifold 2}

/-- A link is not cellular when a box runs from the projection to the projection and its two
other sides are joined in the complement of the projection and of the box. -/
theorem not_isCellular_of_crossedStrip (M : SurfaceLink S) {c : ℝ × ℝ → S.carrier} {a b d e m : ℝ}
    (hab : a < b) (hm : m ∈ Ioo d e) (hc : ContinuousOn c (Icc a b ×ˢ Icc d e))
    (hinj : InjOn c (Icc a b ×ˢ Icc d e)) (hopen : IsOpen (c '' (Ioo a b ×ˢ Ioo d e)))
    (hrim : ∀ u ∈ Icc a b, c (u, d) ∈ M.shadowImage ∧ c (u, e) ∈ M.shadowImage)
    (hoff : ∀ z ∈ Icc a b ×ˢ Ioo d e, c z ∉ M.shadowImage)
    {C : Set S.carrier} (hC : IsPreconnected C) (hCM : Disjoint C M.shadowImage)
    (hCc : Disjoint C (c '' (Ioo a b ×ˢ Icc d e)))
    (hCa : c (a, m) ∈ C) (hCb : c (b, m) ∈ C) : ¬ M.IsCellular := by
  intro hcell
  have hmem : ∀ {u : ℝ}, u ∈ Icc a b → (u, m) ∈ Icc a b ×ˢ Icc d e := fun hu =>
    ⟨hu, Ioo_subset_Icc_self hm⟩
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  obtain ⟨φ, hφ, hφd, hφr⟩ := hcell (c (a, m)) (hoff (a, m) ⟨ha, hm⟩)
  have hφc : Continuous φ := hφd.contMDiff.continuous
  have hemb : Topology.IsOpenEmbedding φ :=
    .of_continuous_injective_isOpenMap hφc hφ hφd.isOpenMap
  have hφoff : ∀ y, φ y ∉ M.shadowImage := fun y =>
    connectedComponentIn_subset _ _ (hφr ▸ mem_range_self y)
  -- the coordinate along the strip
  set K : Set S.carrier := c '' (Icc a b ×ˢ Icc d e) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hc
  have hKc : ContinuousOn (invFunOn c (Icc a b ×ˢ Icc d e)) K :=
    continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc) hc hinj
  set κ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y =>
    ((invFunOn c (Icc a b ×ˢ Icc d e) (φ y)).1 - a) / (b - a)
  set A₁ := φ ⁻¹' K
  set A₂ := φ ⁻¹' (c '' (Ioo a b ×ˢ Ioo d e))ᶜ
  classical
  set f : EuclideanSpace ℝ (Fin 2) → Circle := fun y =>
    if φ y ∈ K then Circle.exp (2 * Real.pi * κ y) else 1
  have hone : ∀ y ∈ A₂, f y = 1 := by
    intro y hy
    by_cases hyK : φ y ∈ K
    · obtain ⟨⟨u, v⟩, hz, hzy⟩ := hyK
      have hinv : invFunOn c (Icc a b ×ˢ Icc d e) (φ y) = (u, v) := by
        rw [← hzy]; exact hinj.leftInvOn_invFunOn hz
      have hv : v ∈ Ioo d e := by
        refine ⟨hz.2.1.lt_of_ne ?_, hz.2.2.lt_of_ne ?_⟩ <;> rintro rfl
        · exact hφoff y (hzy ▸ (hrim u hz.1).1)
        · exact hφoff y (hzy ▸ (hrim u hz.1).2)
      have hu : u = a ∨ u = b := by
        by_contra! h
        exact hy ⟨(u, v), ⟨⟨hz.1.1.lt_of_ne' h.1, hz.1.2.lt_of_ne h.2⟩, hv⟩, hzy⟩
      simp only [f, if_pos (show φ y ∈ K from ⟨(u, v), hz, hzy⟩), κ, hinv]
      rcases hu with rfl | rfl
      · simp
      · rw [div_self (sub_ne_zero.2 hab.ne'), mul_one, Circle.exp_two_pi]
    · simp [f, hyK]
  have hf : Continuous f := by
    have h₁ : ContinuousOn f A₁ := by
      refine ContinuousOn.congr ?_ fun y hy => if_pos hy
      refine Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul ?_)
      exact ((continuous_fst.comp_continuousOn (hKc.comp hφc.continuousOn (mapsTo_preimage _ _))
        ).sub continuousOn_const).div_const _
    have h₂ : ContinuousOn f A₂ := continuousOn_const.congr hone
    have h := h₁.union_of_isClosed h₂ (hK.isClosed.preimage hφc) (hopen.isClosed_compl.preimage hφc)
    rw [← continuousOn_univ]
    refine h.mono fun y _ => ?_
    by_cases hy : φ y ∈ c '' (Ioo a b ×ˢ Ioo d e)
    · exact .inl (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hy)
    · exact .inr hy
  -- the lift
  set P : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => invFun φ (c (u, m))
  have hseg : ∀ u ∈ Icc a b, c (u, m) ∈ range φ := fun u hu => by
    rw [hφr]
    refine IsPreconnected.subset_connectedComponentIn (isPreconnected_Icc.image (fun u => c (u, m))
      (hc.comp (Continuous.continuousOn (by fun_prop)) fun u hu => hmem hu)) ⟨a, ha, rfl⟩ ?_
      ⟨u, hu, rfl⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hoff (w, m) ⟨hw, hm⟩
  have hP : ∀ u ∈ Icc a b, φ (P u) = c (u, m) := fun u hu => invFun_eq (hseg u hu)
  have hPc : ContinuousOn P (Icc a b) := by
    rw [hemb.isInducing.continuousOn_iff]
    exact (hc.comp (Continuous.continuousOn (by fun_prop)) fun u hu => hmem hu).congr hP
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, Circle.exp z₀ = f (P a) :=
    Circle.exp_surjective (f (P a))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ (P a) z₀ hz₀
  have hG' : ∀ y, Circle.exp (G y) = f y := fun y => congrFun hG y
  -- along the strip the lift rises by one turn
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ u ∈ Icc a b,
      G (P u) / (2 * Real.pi) - (u - a) / (b - a) = k := by
    set h : ℝ → ℝ := fun u => G (P u) / (2 * Real.pi) - (u - a) / (b - a)
    have hh : ∀ u ∈ Icc a b, h u ∈ range ((↑) : ℤ → ℝ) := by
      intro u hu
      have hin : invFunOn c (Icc a b ×ˢ Icc d e) (φ (P u)) = (u, m) := by
        rw [hP u hu]; exact hinj.leftInvOn_invFunOn (hmem hu)
      have := hG' (P u)
      simp only [f, κ, if_pos (show φ (P u) ∈ K from hP u hu ▸ mem_image_of_mem _ (hmem hu)), hin,
        Circle.exp_eq_exp] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by simp only [h, hk]; field_simp; ring⟩
    have hcont : ContinuousOn h (Icc a b) :=
      ((G.continuous.comp_continuousOn hPc).div_const _).sub (Continuous.continuousOn (by fun_prop))
    obtain ⟨k, hk⟩ := hh a ha
    exact ⟨k, fun u hu => (isPreconnected_Icc.constant_of_mapsTo
      (Int.isClosedEmbedding_coe_real.isDiscrete_range) hcont hh hu ha).trans hk.symm⟩
  -- outside it the lift is constant
  set D := φ ⁻¹' C
  have hCr : C ⊆ range φ := hφr ▸ hC.subset_connectedComponentIn hCa hCM.subset_compl_right
  have hD : IsPreconnected D := hC.preimage_of_isOpenMap hφ hemb.isOpenMap hCr
  have hPD : ∀ u ∈ Icc a b, c (u, m) ∈ C → P u ∈ D := fun u hu h => by
    show φ (P u) ∈ C
    rwa [hP u hu]
  have hDone : MapsTo (fun y => G y / (2 * Real.pi)) D (range ((↑) : ℤ → ℝ)) := fun y hy => by
    have h1 : f y = 1 := hone y fun hi =>
      disjoint_left.1 hCc hy (image_mono (Set.prod_mono le_rfl Ioo_subset_Icc_self) hi)
    have := hG' y
    rw [h1, ← Circle.exp_zero, Circle.exp_eq_exp] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by simp only [hk]; field_simp; ring⟩
  have hconst := hD.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isDiscrete_range
    (G.continuous.div_const _).continuousOn hDone (hPD a ha hCa)
    (hPD b (right_mem_Icc.2 hab.le) hCb)
  have h₁ := hk a ha
  have h₂ := hk b (right_mem_Icc.2 hab.le)
  rw [sub_self, zero_div] at h₁
  rw [div_self (sub_ne_zero.2 hab.ne')] at h₂
  linarith

end Canon.SurfaceLink
