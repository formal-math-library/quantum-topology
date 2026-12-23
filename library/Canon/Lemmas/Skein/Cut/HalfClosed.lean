/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.TwoPunctures

/-!
# Closed parts of the preimage of a picture at the wall

Let `ψ` be a chart of a surface `S` in which the wall is the line `x₀ = 0`
(`Skein.IsOrientedWallDisc`), and let `ψp` and `ψm` be lifts of its two halves to a surface
`S₁` over `S`.  A closed set of the thickened surface which is a given picture in the box of `ψ`
has a closed preimage in the thickening of `S₁`; this file shows that the part of the preimage
outside the half-box of `ψp` is still closed when the picture, on the side of `ψp`, stays away
from the faces of the box.  It is used to remove from a lift the part that lies in one of the two
half-boxes.

## Main results

* `Skein.IsOrientedWallDisc.isOpenMap`: a wall chart is an open map.
* `Skein.IsOrientedWallDisc.isClosed_preimage_diff_image_halfBall`: the part of the preimage of
  a picture outside one lifted half-box is closed.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

section WallDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {ψ : EuclideanSpace ℝ (Fin 2) → S}

/-- A wall chart is an open map. -/
theorem IsOrientedWallDisc.isOpenMap [CompleteSpace E] (hψ : IsOrientedWallDisc o W ψ) :
    IsOpenMap ψ := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨D, ρ, hD, hbD, hψD, hρ, hρψ⟩ := hψ.exists_local_inverse b
  have h1 : IsOpen (ψ '' D ∩ ρ ⁻¹' U) := hρ.isOpen_inter_preimage hψD hU
  refine Filter.mem_of_superset (h1.mem_nhds ⟨mem_image_of_mem ψ hbD, ?_⟩) ?_
  · rw [mem_preimage, hρψ b hbD]
    exact hb
  · rintro _ ⟨⟨b', hb', rfl⟩, h2⟩
    rw [mem_preimage, hρψ b' hb'] at h2
    exact mem_image_of_mem ψ h2

end WallDisc

variable {S₁ S : Type*} [TopologicalSpace S₁] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S} {W : Set S}

/-- **The preimage of a picture outside one lifted half-box is closed.**  Let `ψ` be a wall
chart, and let `ψp`, `ψm` lift its two halves to the cut surface.  Let the closed set `A` of the
thickened surface be the picture `Q` in the box of `ψ`, where the part of `Q` on the side
`x₀ ≥ 0` lies in the open box.  Then the part of the preimage of `A` outside the half-box of `ψp`
is closed: it consists of the preimage of the part of `A` outside the image of the open box,
which is an open set, and of the part of the preimage of `A` in the half-box of `ψm`, which is
compact. -/
theorem IsOrientedWallDisc.isClosed_preimage_diff_image_halfBall [T2Space S₁]
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : IsOrientedWallDisc o W ψ) (hj : Continuous j)
    {ψp ψm : EuclideanHalfSpace 2 → S₁} (hmc : Continuous ψm)
    (hp : ∀ x, j (ψp x) = ψ x.1)
    (hcov : ∀ (w : S₁) (x : EuclideanSpace ℝ (Fin 2)), j w = ψ x →
      (∃ hx : 0 ≤ x 0, w = ψp ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, w = ψm ⟨-x, hx⟩)
    (hne : ∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψp x ≠ ψm y)
    {f : ℝ → ℝ} (hf : IsHeightChange f) {A : Set (S × ℝ)} (hAc : IsClosed A)
    {Q : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hA : A ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (Q ∩ wallBall))
    (hQ : ∀ p ∈ Q ∩ wallBall, 0 ≤ p.1 0 → (∀ k, |p.1 k| < 3) ∧ |p.2| < 3) :
    IsClosed (Prod.map j (id : ℝ → ℝ) ⁻¹' A \ Prod.map ψp f '' standardHalfBall) := by
  have hfc : Continuous f := hf.1.continuous
  have hfi : Function.Injective f := (strictMono_of_deriv_pos hf.2).injective
  -- the image of the open box is open
  set O : Set (S × ℝ) := Prod.map ψ f '' ({x | ∀ k, |x k| < 3} ×ˢ Ioo (-3) 3) with hO
  have hOo : IsOpen O := by
    have hfo : IsOpenMap f :=
      isOpenMap_of_hasStrictDerivAt (f' := deriv f)
        (fun x => hf.1.contDiffAt.hasStrictDerivAt (by simp)) fun x => (hf.2 x).ne'
    refine (hψ.isOpenMap.prodMap hfo) _ (IsOpen.prod ?_ isOpen_Ioo)
    have : {x : EuclideanSpace ℝ (Fin 2) | ∀ k, |x k| < 3} = ⋂ k, {x | |x k| < 3} := by
      ext x
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  -- the half-box of `ψm` is compact
  have hmK : IsClosed (Prod.map ψm f '' standardHalfBall) :=
    ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
      (hmc.prodMap hfc)).isClosed
  have hjc : Continuous (Prod.map j (id : ℝ → ℝ)) := hj.prodMap continuous_id
  have key : Prod.map j (id : ℝ → ℝ) ⁻¹' A \ Prod.map ψp f '' standardHalfBall =
      Prod.map j (id : ℝ → ℝ) ⁻¹' (A \ O) ∪
        Prod.map j (id : ℝ → ℝ) ⁻¹' A ∩ Prod.map ψm f '' standardHalfBall := by
    ext q
    constructor
    · rintro ⟨hqA, hqp⟩
      by_cases hqO : Prod.map j (id : ℝ → ℝ) q ∈ O
      · obtain ⟨⟨x, h⟩, ⟨hx, hh⟩, hxq⟩ := hqO
        have h1 : j q.1 = ψ x := (congrArg Prod.fst hxq).symm
        have h2 : q.2 = f h := (congrArg Prod.snd hxq).symm
        rcases hcov q.1 x h1 with ⟨hx0, hq1⟩ | ⟨hx0, hq1⟩
        · exact absurd ⟨(⟨x, hx0⟩, h), ⟨fun k => (hx k).le, ⟨hh.1.le, hh.2.le⟩⟩,
            Prod.ext hq1.symm h2.symm⟩ hqp
        · refine Or.inr ⟨hqA, (⟨-x, hx0⟩, h), ⟨fun k => ?_, ⟨hh.1.le, hh.2.le⟩⟩,
            Prod.ext hq1.symm h2.symm⟩
          change |(-x) k| ≤ 3
          rw [PiLp.neg_apply, abs_neg]
          exact (hx k).le
      · exact Or.inl ⟨hqA, hqO⟩
    · rintro (⟨hqA, hqO⟩ | ⟨hqA, hqm⟩)
      · refine ⟨hqA, ?_⟩
        rintro ⟨⟨y, h⟩, ⟨hy, hh⟩, hyq⟩
        have h1 : Prod.map j (id : ℝ → ℝ) q = Prod.map ψ f (y.1, h) := by
          rw [← hyq]
          exact Prod.ext (hp y) rfl
        have h2 : Prod.map ψ f (y.1, h) ∈ A ∩ Prod.map ψ f '' wallBall :=
          ⟨h1 ▸ hqA, (y.1, h), ⟨hy, hh⟩, rfl⟩
        rw [hA] at h2
        obtain ⟨⟨x', h'⟩, hQ', hx'⟩ := h2
        have h3 : x' = y.1 := hψ.2.2.1 hQ'.2.1 hy (congrArg Prod.fst hx')
        have h4 : h' = h := hfi (congrArg Prod.snd hx')
        subst h3 h4
        have h5 := hQ _ hQ' y.2
        exact hqO (h1 ▸ ⟨(y.1, h'), ⟨h5.1, abs_lt.1 h5.2⟩, rfl⟩)
      · refine ⟨hqA, ?_⟩
        rintro ⟨⟨y, h⟩, ⟨hy, -⟩, hyq⟩
        obtain ⟨⟨y', h'⟩, ⟨hy', -⟩, hyq'⟩ := hqm
        exact hne y hy y' hy' ((congrArg Prod.fst hyq).trans (congrArg Prod.fst hyq').symm)
  rw [key]
  exact ((hAc.sdiff hOo).preimage hjc).union ((hAc.preimage hjc).inter hmK)

end Skein
