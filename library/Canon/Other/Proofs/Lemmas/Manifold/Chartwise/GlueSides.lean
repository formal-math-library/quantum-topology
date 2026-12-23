import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Gluing diffeomorphisms of the two sides of a level

Extensions to the two closed sides of a germ along a level, agreeing with the germ near the level,
are together one diffeomorphism of the whole manifolds.

## Main results

* `Canon.Chartwise.exists_diffeomorph_of_sides`
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

/-- A map given by two smooth ones on the two sides of a level of a continuous function, equal
near the level, is smooth. -/
theorem contMDiff_ite_of_sides {g : N → ℝ} (hg : Continuous g) {ψ₀ ψ₁ : N → N'} {U₀ U₁ : Set N}
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (h₀ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ₀ U₀)
    (h₁ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ₁ U₁) (hs₀ : {x | g x ≤ 0} ⊆ U₀) (hs₁ : {x | 0 ≤ g x} ⊆ U₁)
    (heq : ∀ x, g x = 0 → ψ₀ =ᶠ[𝓝 x] ψ₁) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun x ↦ if g x ≤ 0 then ψ₀ x else ψ₁ x := by
  intro x
  rcases lt_trichotomy (g x) 0 with h | h | h
  · refine ((h₀.contMDiffAt (hU₀.mem_nhds (hs₀ h.le))).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_Iio.preimage hg).mem_nhds (show g x ∈ Iio 0 from h)] with y hy
    rw [if_pos (le_of_lt hy)]
  · refine ((h₀.contMDiffAt (hU₀.mem_nhds (hs₀ h.le))).congr_of_eventuallyEq ?_)
    filter_upwards [heq x h] with y hy
    split_ifs
    exacts [rfl, hy.symm]
  · refine ((h₁.contMDiffAt (hU₁.mem_nhds (hs₁ h.le))).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_Ioi.preimage hg).mem_nhds (show g x ∈ Ioi 0 from h)] with y hy
    rw [if_neg (not_le.2 hy)]

variable {g : N → ℝ} {g' : N' → ℝ} {φ ψ₀ ψ₁ : OpenPartialHomeomorph N N'}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] in
/-- Partial homeomorphisms equal near a point have inverses equal near its image. -/
theorem eventuallyEq_symm_of_eventuallyEq {x : N} (hψ : x ∈ ψ₀.source) (hx : x ∈ φ.source)
    (h : ψ₀ =ᶠ[𝓝 x] φ) : ψ₀.symm =ᶠ[𝓝 (φ x)] φ.symm := by
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.1 (inter_mem h
    (inter_mem (ψ₀.open_source.mem_nhds hψ) (φ.open_source.mem_nhds hx)))
  filter_upwards [(φ.isOpen_image_of_subset_source hW fun w hw ↦ (hWsub hw).2.2).mem_nhds
    (mem_image_of_mem φ hxW)]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨he, hw₀, hwφ⟩ := hWsub hw
  rw [φ.left_inv hwφ, ← (he : ψ₀ w = φ w), ψ₀.left_inv hw₀]

/-- Diffeomorphisms of the two closed sides that extend one germ along the level glue to a
diffeomorphism of the manifolds which keeps the sides and restricts to the germ on the level. -/
theorem exists_diffeomorph_of_sides (hg : Continuous g) (hg' : Continuous g')
    (hφ : IsSideGerm g g' φ)
    (h₀ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ₀ ψ₀.source)
    (h₀' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ₀.symm ψ₀.target)
    (h₁ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ₁ ψ₁.source)
    (h₁' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ₁.symm ψ₁.target)
    (hs₀ : {x | g x ≤ 0} ⊆ ψ₀.source) (hi₀ : ψ₀ '' {x | g x ≤ 0} = {y | g' y ≤ 0})
    (hs₁ : {x | 0 ≤ g x} ⊆ ψ₁.source) (hi₁ : ψ₁ '' {x | 0 ≤ g x} = {y | 0 ≤ g' y})
    (he₀ : ψ₀ =ᶠ[𝓝ˢ {x | g x = 0}] φ) (he₁ : ψ₁ =ᶠ[𝓝ˢ {x | g x = 0}] φ) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', (∀ x, (0 < g' (Φ x) ↔ 0 < g x) ∧ (g' (Φ x) = 0 ↔ g x = 0)) ∧
      ∀ x, g x = 0 → Φ x = φ x := by
  have e₀ : ∀ x, g x = 0 → ψ₀ =ᶠ[𝓝 x] φ := fun x hx ↦ he₀.filter_mono (nhds_le_nhdsSet hx)
  have e₁ : ∀ x, g x = 0 → ψ₁ =ᶠ[𝓝 x] φ := fun x hx ↦ he₁.filter_mono (nhds_le_nhdsSet hx)
  -- only the level goes to the level
  have hneg : ∀ x, g x < 0 → g' (ψ₀ x) < 0 := fun x hx ↦ by
    refine lt_of_le_of_ne (hi₀.subset (mem_image_of_mem ψ₀ hx.le)) fun h ↦ ?_
    obtain ⟨z, hz, hzx⟩ := hφ.image_eq.superset h
    rw [← (e₀ z hz).eq_of_nhds] at hzx
    exact hx.ne (ψ₀.injOn (hs₀ hz.le) (hs₀ hx.le) hzx ▸ hz)
  have hpos : ∀ x, 0 < g x → 0 < g' (ψ₁ x) := fun x hx ↦ by
    refine lt_of_le_of_ne (hi₁.subset (mem_image_of_mem ψ₁ hx.le)) fun h ↦ ?_
    obtain ⟨z, hz, hzx⟩ := hφ.image_eq.superset h.symm
    rw [← (e₁ z hz).eq_of_nhds] at hzx
    exact hx.ne' (ψ₁.injOn (hs₁ hz.ge) (hs₁ hx.le) hzx ▸ hz)
  have hzero : ∀ x, g x = 0 → g' (ψ₀ x) = 0 := fun x hx ↦ by
    rw [(e₀ x hx).eq_of_nhds]
    exact (hφ.eq_zero_iff (hφ.subset_source hx)).2 hx
  have esymm : ∀ y, g' y = 0 → ψ₀.symm =ᶠ[𝓝 y] ψ₁.symm := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hφ.image_eq.superset hy
    exact (eventuallyEq_symm_of_eventuallyEq (hs₀ (show g x = 0 from hx).le) (hφ.subset_source hx)
      (e₀ x hx)).trans (eventuallyEq_symm_of_eventuallyEq (hs₁ (show g x = 0 from hx).ge)
      (hφ.subset_source hx) (e₁ x hx)).symm
  let Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N' :=
    { toFun := fun x ↦ if g x ≤ 0 then ψ₀ x else ψ₁ x
      invFun := fun y ↦ if g' y ≤ 0 then ψ₀.symm y else ψ₁.symm y
      left_inv := fun x ↦ by
        by_cases hx : g x ≤ 0
        · have h : g' (ψ₀ x) ≤ 0 := hi₀.subset (mem_image_of_mem ψ₀ hx)
          simp only [if_pos hx, if_pos h, ψ₀.left_inv (hs₀ hx)]
        · have h := hpos x (not_le.1 hx)
          simp only [if_neg hx, if_neg (not_le.2 h), ψ₁.left_inv (hs₁ (not_le.1 hx).le)]
      right_inv := fun y ↦ by
        by_cases hy : g' y ≤ 0
        · obtain ⟨x, hx, rfl⟩ := hi₀.superset hy
          simp only [if_pos hy, ψ₀.left_inv (hs₀ hx), if_pos (show g x ≤ 0 from hx)]
        · obtain ⟨x, hx, rfl⟩ := hi₁.superset (show 0 ≤ g' y from (not_le.1 hy).le)
          have hx' : ¬ g x ≤ 0 := fun h ↦ hy <| by
            have h0 : g x = 0 := le_antisymm h hx
            rw [(e₁ x h0).eq_of_nhds, ← (e₀ x h0).eq_of_nhds, hzero x h0]
          simp only [if_neg hy, ψ₁.left_inv (hs₁ hx), if_neg hx']
      contMDiff_toFun := contMDiff_ite_of_sides hg ψ₀.open_source ψ₁.open_source h₀ h₁ hs₀ hs₁
        fun x hx ↦ (e₀ x hx).trans (e₁ x hx).symm
      contMDiff_invFun := contMDiff_ite_of_sides hg' ψ₀.open_target ψ₁.open_target h₀' h₁'
        (hi₀.superset.trans (image_subset_iff.2 fun x hx ↦ ψ₀.map_source (hs₀ hx)))
        (hi₁.superset.trans (image_subset_iff.2 fun x hx ↦ ψ₁.map_source (hs₁ hx))) esymm }
  refine ⟨Φ, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · change (0 < g' (if g x ≤ 0 then ψ₀ x else ψ₁ x) ↔ 0 < g x) ∧
      (g' (if g x ≤ 0 then ψ₀ x else ψ₁ x) = 0 ↔ g x = 0)
    rcases lt_trichotomy (g x) 0 with h | h | h
    · have := hneg x h
      rw [if_pos h.le]
      constructor <;> constructor <;> intro <;> linarith
    · have := hzero x h
      rw [if_pos h.le]
      constructor <;> constructor <;> intro <;> linarith
    · have := hpos x h
      rw [if_neg (not_le.2 h)]
      constructor <;> constructor <;> intro <;> linarith
  · change (if g x ≤ 0 then ψ₀ x else ψ₁ x) = _
    rw [if_pos hx.le, (e₀ x hx).eq_of_nhds]

end Canon.Chartwise
