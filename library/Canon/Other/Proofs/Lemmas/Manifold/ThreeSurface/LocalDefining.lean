import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing defining functions of a surface

Two functions that define the same set on two open sets, regularly, and have the same sign off it
where both are defined, combine by a partition of unity to one defining function. The point is
that regular functions of equal sign have differentials that agree in sign.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- If `g` is positive wherever `f` is, both vanish at `x` and the differential of `f` is positive
on a vector that does not point out of the manifold, then that of `g` is nonnegative on it. -/
theorem mfderiv_nonneg_of_sign {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g x)
    (hf0 : f x = 0) (hg0 : g x = 0) (hsign : ∀ᶠ y in 𝓝 x, 0 < f y → 0 < g y)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : x ∈ (𝓡∂ 3).boundary M → v 0 = 0)
    (hpos : (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v) :
    (0 : ℝ) ≤ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v := by
  set c := extChartAt (𝓡∂ 3) x
  set p : EuclideanSpace ℝ (Fin 3) := c x
  have hp : 0 ≤ p 0 := (chartAt (EuclideanHalfSpace 3) x x).2
  have hpb : p 0 = 0 → v 0 = 0 := fun h => hv
    ((mem_boundary_iff_chart_zero _ (mem_chart_source (EuclideanHalfSpace 3) x)).2 h)
  have hline : Continuous fun s : ℝ => p + s • v := by fun_prop
  -- a short segment in the direction of the vector stays in the half-space
  have hevrange : ∀ᶠ s in 𝓝[≥] (0 : ℝ), p + s • v ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rcases hp.eq_or_lt with h | h
    · filter_upwards with s
      show 0 ≤ (p + s • v) 0
      simp [← h, hpb h.symm]
    · have hc : Continuous fun s : ℝ => (p + s • v) 0 := by fun_prop
      filter_upwards [(hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))).filter_mono
        nhdsWithin_le_nhds] with s hs using le_of_lt hs
  have hcurve : HasDerivWithinAt (fun s : ℝ => p + s • v) v (Ici 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).hasDerivWithinAt
  have hderiv : ∀ h : M → ℝ, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) h x →
      Tendsto (fun s => s⁻¹ * (h (c.symm (p + s • v)) - h x)) (𝓝[>] 0)
        (𝓝 (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v : ℝ)) := by
    intro h hh
    have h0 : HasFDerivWithinAt (fun z => h (c.symm z)) (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x)
        (range (𝓡∂ 3)) p := hh.hasMFDerivAt.2
    let A : Set ℝ := Ici 0 ∩ (fun s : ℝ => p + s • v) ⁻¹' range (𝓡∂ 3)
    have hcA : HasDerivWithinAt (fun s : ℝ => p + s • v) v A 0 := hcurve.mono inter_subset_left
    have hmaps : MapsTo (fun s : ℝ => p + s • v) A (range (𝓡∂ 3)) := fun s hs => hs.2
    obtain ⟨L, hL, he⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        HasFDerivWithinAt (fun z => h (c.symm z)) L (range (𝓡∂ 3)) (p + (0 : ℝ) • v) ∧
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v = L v :=
      ⟨mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x, by rw [zero_smul, add_zero]; exact h0, rfl⟩
    have h2 : HasDerivWithinAt (fun s : ℝ => h (c.symm (p + s • v))) (L v) (Ici 0) 0 :=
      (HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => p + s • v) (0 : ℝ) hL hcA
        hmaps).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin hevrange)
    have h3 := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp h2.Ioi_of_Ici
    rw [he]
    refine h3.congr fun s => ?_
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero]
    rw [show c.symm p = x from extChartAt_to_inv x, div_eq_inv_mul]
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (c.symm (p + s • v)) → 0 < g (c.symm (p + s • v)) := by
    have ht : Tendsto (fun s : ℝ => c.symm (p + s • v)) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Tendsto (fun s : ℝ => p + s • v) (𝓝[>] 0) (𝓝 p) := by
        simpa using (hline.tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 := (continuousAt_extChartAt_symm (I := 𝓡∂ 3) x).tendsto.comp h1
      rwa [extChartAt_to_inv] at h2
    exact ht.eventually hsign
  refine ge_of_tendsto (hderiv g hg) ?_
  filter_upwards [(hderiv f hf).eventually (lt_mem_nhds hpos), hnear,
    self_mem_nhdsWithin] with s hs hn hs0
  rw [hg0, sub_zero]
  rw [hf0, sub_zero] at hs
  exact (mul_pos (inv_pos.mpr hs0) (hn (pos_of_mul_pos_right hs (inv_nonneg.mpr (le_of_lt
      hs0))))).le

/-- Two regular defining functions with the same sign off the surface combine to one. -/
theorem isSmoothTwoSidedSurface_of_two [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {S : Set M} (hS : IsClosed S) {U₁ U₂ : Set M} {f₁ f₂ : M → ℝ} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hf₁ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f₁ U₁)
    (hf₂ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f₂ U₂)
    (hz₁ : ∀ x ∈ U₁, x ∈ S ↔ f₁ x = 0) (hz₂ : ∀ x ∈ U₂, x ∈ S ↔ f₂ x = 0)
    (hd₁ : ∀ x ∈ S ∩ U₁, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₁ x v ≠ (0 : ℝ))
    (hd₂ : ∀ x ∈ S ∩ U₂, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f₂ x v ≠ (0 : ℝ))
    (hcover : S ⊆ U₁ ∪ U₂) (hsign : ∀ x ∈ U₁ ∩ U₂, 0 < f₁ x ↔ 0 < f₂ x) :
    IsSmoothTwoSidedSurface S := by
  have : NormalSpace M := inferInstance
  have hA : IsClosed (S \ U₂) := hS.sdiff hU₂
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡∂ 3)
    hU₁.isClosed_compl hA (disjoint_left.mpr fun x hx hxA => hx ((hcover hxA.1).resolve_right
        hxA.2))
  set F : M → ℝ := fun x => φ x * f₁ x + (1 - φ x) * f₂ x
  -- where the weight is one, where it is zero, and where both functions are defined
  set P₁ : Set M := interior {x | φ x = 1} ∩ U₁
  set P₂ : Set M := interior {x | φ x = 0} ∩ U₂
  have hPf : ∀ x ∈ P₁, F =ᶠ[𝓝 x] f₁ := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds hx.1] with y hy
    have hy' : φ y = 1 := (interior_subset hy : y ∈ {x | φ x = 1})
    simp [F, hy']
  have hPf' : ∀ x ∈ P₂, F =ᶠ[𝓝 x] f₂ := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds hx.1] with y hy
    have hy' : φ y = 0 := (interior_subset hy : y ∈ {x | φ x = 0})
    simp [F, hy']
  refine ⟨hS, P₁ ∪ P₂ ∪ (U₁ ∩ U₂), F, ((isOpen_interior.inter hU₁).union
    (isOpen_interior.inter hU₂)).union (hU₁.inter hU₂), ?_, ?_, ?_⟩
  · intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hx with (hx | hx) | hx
    · exact (hf₁.contMDiffAt (hU₁.mem_nhds hx.2)).congr_of_eventuallyEq (hPf x hx)
    · exact (hf₂.contMDiffAt (hU₂.mem_nhds hx.2)).congr_of_eventuallyEq (hPf' x hx)
    · exact ContMDiffAt.add (ContMDiffAt.mul φ.contMDiff.contMDiffAt
        (hf₁.contMDiffAt (hU₁.mem_nhds hx.1))) (ContMDiffAt.mul
          ((contMDiffAt_const (c := (1 : ℝ))).sub φ.contMDiff.contMDiffAt)
          (hf₂.contMDiffAt (hU₂.mem_nhds hx.2)))
  · have hzero : ∀ x ∈ U₁ ∩ U₂, x ∈ S ↔ F x = 0 := by
      intro x hx
      refine ⟨fun h => by simp [F, (hz₁ x hx.1).1 h, (hz₂ x hx.2).1 h], fun h => by_contra fun
          hS' => ?_⟩
      have h1 : f₁ x ≠ 0 := fun h0 => hS' ((hz₁ x hx.1).2 h0)
      have h2 : f₂ x ≠ 0 := fun h0 => hS' ((hz₂ x hx.2).2 h0)
      obtain ⟨hl, hr⟩ := hφ x
      have hF : φ x * f₁ x + (1 - φ x) * f₂ x = 0 := h
      rcases h1.lt_or_gt with hneg | hpos
      · have h2' : f₂ x < 0 := h2.lt_or_gt.resolve_right fun h' =>
          hneg.not_gt ((hsign x hx).2 h')
        nlinarith [mul_nonneg hl (neg_nonneg.mpr hneg.le),
          mul_nonneg (sub_nonneg.mpr hr) (neg_nonneg.mpr h2'.le)]
      · have h2' := (hsign x hx).1 hpos
        nlinarith [mul_nonneg hl hpos.le, mul_nonneg (sub_nonneg.mpr hr) h2'.le]
    ext x
    constructor
    · intro hxS
      by_cases h₁ : x ∈ U₁
      · by_cases h₂ : x ∈ U₂
        · exact ⟨.inr ⟨h₁, h₂⟩, (hzero x ⟨h₁, h₂⟩).1 hxS⟩
        · have hx : x ∈ P₁ := ⟨mem_interior_iff_mem_nhds.mpr
            (mem_nhdsSet_iff_forall.mp hφ1 x ⟨hxS, h₂⟩), h₁⟩
          exact ⟨.inl (.inl hx), by rw [(hPf x hx).eq_of_nhds]; exact (hz₁ x h₁).1 hxS⟩
      · have h₂ := (hcover hxS).resolve_left h₁
        have hx : x ∈ P₂ := ⟨mem_interior_iff_mem_nhds.mpr
          (mem_nhdsSet_iff_forall.mp hφ0 x h₁), h₂⟩
        exact ⟨.inl (.inr hx), by rw [(hPf' x hx).eq_of_nhds]; exact (hz₂ x h₂).1 hxS⟩
    · rintro ⟨(hx | hx) | hx, hF⟩
      · rw [(hPf x hx).eq_of_nhds] at hF
        exact (hz₁ x hx.2).2 hF
      · rw [(hPf' x hx).eq_of_nhds] at hF
        exact (hz₂ x hx.2).2 hF
      · exact (hzero x hx).2 hF
  · intro x hxS
    by_cases h₁ : x ∈ U₁
    swap
    · have h₂ := (hcover hxS).resolve_left h₁
      have hx : x ∈ P₂ := ⟨mem_interior_iff_mem_nhds.mpr
        (mem_nhdsSet_iff_forall.mp hφ0 x h₁), h₂⟩
      obtain ⟨v, hv0, hv⟩ := hd₂ x ⟨hxS, h₂⟩
      exact ⟨v, hv0, by rw [(hPf' x hx).mfderiv_eq]; exact hv⟩
    by_cases h₂ : x ∈ U₂
    swap
    · have hx : x ∈ P₁ := ⟨mem_interior_iff_mem_nhds.mpr
        (mem_nhdsSet_iff_forall.mp hφ1 x ⟨hxS, h₂⟩), h₁⟩
      obtain ⟨v, hv0, hv⟩ := hd₁ x ⟨hxS, h₁⟩
      exact ⟨v, hv0, by rw [(hPf x hx).mfderiv_eq]; exact hv⟩
    have hm₁ := (hf₁.contMDiffAt (hU₁.mem_nhds h₁)).mdifferentiableAt (by simp)
    have hm₂ := (hf₂.contMDiffAt (hU₂.mem_nhds h₂)).mdifferentiableAt (by simp)
    have hmφ := (φ.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hz1 := (hz₁ x h₁).1 hxS
    have hz2 := (hz₂ x h₂).1 hxS
    have hlin : ∀ {h : M → ℝ}, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) h x →
        ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) h x L ∧
          ∀ v, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v = L v := fun hh =>
      ⟨_, hh.hasMFDerivAt, fun v => rfl⟩
    obtain ⟨L₁, hL₁, he₁⟩ := hlin hm₁
    obtain ⟨L₂, hL₂, he₂⟩ := hlin hm₂
    obtain ⟨Lφ, hLφ, -⟩ := hlin hmφ
    have hD : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F x (φ x • L₁ + (1 - φ x) • L₂) := by
      have h := (hLφ.mul hL₁).add (((hasMFDerivAt_const (1 : ℝ) x).sub hLφ).mul hL₂)
      refine h.congr_mfderiv ?_
      ext v
      show (φ x * L₁ v + f₁ x * Lφ v) + ((1 - φ x) * L₂ v + f₂ x * (0 - Lφ v)) =
        φ x * L₁ v + (1 - φ x) * L₂ v
      rw [hz1, hz2]
      ring
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ U₁ ∩ U₂ := (hU₁.inter hU₂).mem_nhds ⟨h₁, h₂⟩
    obtain ⟨hl, hr⟩ := hφ x
    rcases hl.eq_or_lt with h0 | h0
    · obtain ⟨v, hv0, hv⟩ := hd₂ x ⟨hxS, h₂⟩
      refine ⟨v, hv0, ?_⟩
      rw [hD.mfderiv]
      show φ x * L₁ v + (1 - φ x) * L₂ v ≠ 0
      rw [← h0, zero_mul, zero_add, sub_zero, one_mul]
      exact fun h => hv ((he₂ v).trans h)
    · obtain ⟨v, hv0, hv⟩ := hd₁ x ⟨hxS, h₁⟩
      have key : ∀ w : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → w 0 = 0) →
          0 < L₁ w → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F x w ≠ (0 : ℝ) := by
        intro w hw0 hw
        have h2w : 0 ≤ L₂ w := by
          have := mfderiv_nonneg_of_sign hm₁ hm₂ hz1 hz2 (hnear.mono fun y hy => (hsign y hy).1)
            hw0 (lt_of_lt_of_eq hw (he₁ w).symm)
          exact le_of_le_of_eq this (he₂ w)
        rw [hD.mfderiv]
        show φ x * L₁ w + (1 - φ x) * L₂ w ≠ 0
        exact (add_pos_of_pos_of_nonneg (mul_pos h0 hw)
          (mul_nonneg (sub_nonneg.mpr hr) h2w)).ne'
      have hv' : L₁ v ≠ 0 := fun h => hv ((he₁ v).trans h)
      rcases hv'.lt_or_gt with h | h
      · exact ⟨-v, fun hb => by simp [hv0 hb],
          key (-v) (fun hb => by simp [hv0 hb]) (by simpa using h)⟩
      · exact ⟨v, hv0, key v hv0 h⟩

end Canon

end
