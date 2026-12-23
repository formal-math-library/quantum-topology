/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.FamilyDivide
import Canon.Lemmas.Skein.Cut.FamilyLift
import Canon.Lemmas.Skein.Cut.FamilySum
import Canon.Lemmas.Skein.Cut.WallCut
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Skein.Splitting

/-!
# The state sum of a cut under a wall isotopy

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`).  The sum of the
classes of the lifts of a stated tangle transverse to the wall does not change when the tangle
moves by an isotopy through tangles transverse to the wall: near every time of the isotopy the
tangles are divided at the wall into a smooth family of pieces
(`Skein.exists_isCutBandSystem_family`), which lifts to a smooth family of tangles of the cut
surface (`Skein.IsCutMap.exists_isSmoothBandDeformation_lift`); so the lifts at two nearby times
correspond, isotopic in pairs (`Skein.IsFamilyLift.finsum_lifts_eq`), the sum is locally
constant in the time, and the interval of times is connected.

## Main results

* `Skein.IsCutMap.finsum_lifts_eq_of_isWallIsotopic`: every function of isotopy classes has the
  same sum over the lifts of two wall isotopic tangles.
* `Skein.IsWallCut.finsum_lifts_eq_of_isWallIsotopic`: the sum of the classes of the lifts in the
  stated skein module of the cut surface is invariant under wall isotopy.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}

/-- **The state sum of a cut is locally constant along a wall isotopy.**  Let `cl u`, `a u` be a
smooth family of parametrisations which, for the times `u ∈ [0, 1]`, are tangles transverse to
the wall of a cut map, with the states `σ` at the ends.  Near every time `u₀ ∈ [0, 1]` every
function of isotopy classes has the same sum over the lifts of the tangles of any two times. -/
theorem IsCutMap.exists_pos_forall_finsum_lifts_eq [T2Space S₁] {N : Type*} [AddCommMonoid N]
    (hj : IsCutMap j W) {n m : ℕ} {cl : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hsm : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl a)
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (cl u) (a u) ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl u i p).1 ∈ W →
        IsVerticalCrossing (𝓡∂ 2) W (cl u i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (a u j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a u j) p) ∧
      ∀ p ∈ bandSystemSet (cl u) (a u), ∀ q ∈ bandSystemSet (cl u) (a u),
        p.1 ∈ W → q.1 ∈ W → connectedComponentIn W p.1 = connectedComponentIn W q.1 →
        p.2 = q.2 → p = q)
    (σ : Fin m → Bool → ℤˣ) (g : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ → N)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, |u₁ - u₀| < ε → |u₂ - u₀| < ε →
      ∀ T T' : StatedSurfaceTangle (𝓡∂ 2) S,
        T.1 = (bandSystemSet (cl u₁) (a u₁), bandEnds (a u₁) σ) →
        T'.1 = (bandSystemSet (cl u₂) (a u₂), bandEnds (a u₂) σ) →
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, g (Quot.mk _ T₁) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T', g (Quot.mk _ T₁) := by
  obtain ⟨ε, hε, n', m', κ, A, hAsm, hAcut, hAends⟩ :=
    exists_isCutBandSystem_family hj.isClosed_wall hj.disjoint_wall_boundary hsm
      (fun u hu' => ⟨(hu u hu').1, (hu u hu').2.1, (hu u hu').2.2.1⟩) hu₀
  refine ⟨ε, hε, fun u₁ h₁ u₂ h₂ hε₁ hε₂ T T' hT hT' => ?_⟩
  -- the times between `u₁` and `u₂`, run through by a smooth step
  set φ : ℝ → ℝ := fun v => u₁ + Real.smoothTransition v * (u₂ - u₁) with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hρ0 : ∀ v : ℝ, 0 ≤ Real.smoothTransition v := Real.smoothTransition.nonneg
  have hρ1 : ∀ v : ℝ, Real.smoothTransition v ≤ 1 := Real.smoothTransition.le_one
  have hφeq : ∀ v, φ v = (1 - Real.smoothTransition v) * u₁ + Real.smoothTransition v * u₂ :=
    fun v => by rw [hφ]; ring
  have hφ01 : ∀ v, φ v ∈ Icc (0 : ℝ) 1 := by
    intro v
    rw [hφeq]
    have h1 : 0 ≤ 1 - Real.smoothTransition v := sub_nonneg.2 (hρ1 v)
    constructor
    · exact add_nonneg (mul_nonneg h1 h₁.1) (mul_nonneg (hρ0 v) h₂.1)
    · nlinarith [mul_le_mul_of_nonneg_left h₁.2 h1, mul_le_mul_of_nonneg_left h₂.2 (hρ0 v)]
  have hφε : ∀ v, |φ v - u₀| < ε := by
    intro v
    have h1 : 0 ≤ 1 - Real.smoothTransition v := sub_nonneg.2 (hρ1 v)
    have e : φ v - u₀ = (1 - Real.smoothTransition v) * (u₁ - u₀) +
        Real.smoothTransition v * (u₂ - u₀) := by rw [hφeq]; ring
    rw [e, abs_lt]
    obtain ⟨a1, a2⟩ := abs_lt.1 hε₁
    obtain ⟨b1, b2⟩ := abs_lt.1 hε₂
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a1.le h1, mul_le_mul_of_nonneg_left b1.le (hρ0 v),
        mul_nonneg h1 (sub_nonneg.2 a1.le), mul_nonneg (hρ0 v) (sub_nonneg.2 b1.le)]
    · nlinarith [mul_le_mul_of_nonneg_left a2.le h1, mul_le_mul_of_nonneg_left b2.le (hρ0 v)]
  have hφ0 : ∀ v, v ≤ 0 → φ v = u₁ := fun v hv => by
    rw [hφ]
    simp [Real.smoothTransition.zero_of_nonpos hv]
  have hφ1 : ∀ v, 1 ≤ v → φ v = u₂ := fun v hv => by
    rw [hφ]
    simp [Real.smoothTransition.one_of_one_le hv]
  -- the pieces along these times
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (φ p.1, p.2) :=
    (hφs.comp contDiff_fst).prodMk contDiff_snd
  have hsm' : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun v i' => cl (φ v) (κ i'))
      fun v => A (φ v) :=
    ⟨fun i' => (hsm.1 (κ i')).comp hin.contMDiff,
      fun k => (hAsm k).comp hin.contMDiff.contMDiffOn fun p hp => ⟨hφε p.1, hp.2⟩⟩
  obtain ⟨c₁, a₁, hsm₁, hlift⟩ := hj.exists_isSmoothBandDeformation_lift hsm'
    (fun v hv => by rw [hφ0 v hv, hφ0 0 le_rfl]) (fun v hv => by rw [hφ1 v hv, hφ1 1 le_rfl])
    (fun v => (hAcut (φ v) (hφ01 v) (hφε v)).1) (by
      intro v y y' hy' t hyt hyt'
      rw [(hAcut (φ v) (hφ01 v) (hφε v)).2] at hyt hyt'
      exact hj.apply_eq_of_component_heights (hu (φ v) (hφ01 v)).1 (hu (φ v) (hφ01 v)).2.2.2
        y y' hy' t hyt hyt')
  have hfam : IsFamilyLift j W (fun v => cl (φ v)) (fun v => a (φ v)) c₁ a₁ := by
    refine ⟨hsm₁, fun v _ => (hlift v).1, fun v _ => ?_, fun e₁ => ?_⟩
    · rw [(hlift v).2.1, (hAcut (φ v) (hφ01 v) (hφε v)).2]
    · rcases hAends e₁ with ⟨e, he⟩ | ⟨e₁', hne, he⟩
      · refine Or.inl ⟨e, fun v _ s hs => ?_⟩
        rw [(hlift v).2.2 e₁.1 _ (endParam_mem_bandRect e₁.2 hs)]
        exact he (φ v) s
      · refine Or.inr ⟨e₁', hne, fun v _ s hs => ?_⟩
        rw [(hlift v).2.2 e₁.1 _ (endParam_mem_bandRect e₁.2 hs),
          (hlift v).2.2 e₁'.1 _ (endParam_mem_bandRect e₁'.2 hs)]
        exact he (φ v) (hφ01 v) s
  exact hfam.finsum_lifts_eq hj (fun v _ => (hu (φ v) (hφ01 v)).1) (σ := σ)
    (by rw [hT, hφ0 0 le_rfl]) (by rw [hT', hφ1 1 le_rfl]) g

/-- **The state sum of a cut is invariant under wall isotopy.**  Let `j : S₁ → S` cut the surface
`S` along the wall `W`.  If two stated tangles of `S` are joined by an isotopy through tangles
transverse to the wall, then every function of isotopy classes of stated tangles of `S₁` has the
same sum over the lifts of the two tangles. -/
theorem IsCutMap.finsum_lifts_eq_of_isWallIsotopic [T2Space S₁] {N : Type*} [AddCommMonoid N]
    (hj : IsCutMap j W) {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hTT' : StatedTangle.IsWallIsotopic W T T')
    (g : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ → N) :
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, g (Quot.mk _ T₁) =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T', g (Quot.mk _ T₁) := by
  obtain ⟨n, m, cl, a, σ, hsm, hu, hT, hT'⟩ := hTT'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the sum as a function of the time
  let F : Icc (0 : ℝ) 1 → N := fun u =>
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts j (StatedTangle.ofParam (hu u.1 u.2).1 σ), g (Quot.mk _ T₁)
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_exists_open]
    intro u₀
    obtain ⟨ε, hε, h⟩ := hj.exists_pos_forall_finsum_lifts_eq hsm hu σ g u₀.2
    refine ⟨{u | |u.1 - u₀.1| < ε}, ?_, by simpa using hε, fun u hu' =>
      h u.1 u.2 u₀.1 u₀.2 hu' (by simpa using hε) _ _ rfl rfl⟩
    exact isOpen_lt (by fun_prop) continuous_const
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hFe := hF.apply_eq_of_preconnectedSpace ⟨0, h0⟩ ⟨1, h1⟩
  have e0 : T = StatedTangle.ofParam (hu 0 h0).1 σ := Subtype.ext hT
  have e1 : T' = StatedTangle.ofParam (hu 1 h1).1 σ := Subtype.ext hT'
  rw [e0, e1]
  exact hFe

/-- **The state sum of a cut is invariant under wall isotopy.**  For a cut of the oriented
surface `S` along the wall curve `W` into the oriented surface `S₁`, the sum of the classes of
the lifts of a stated tangle, in the stated skein module of `S₁`, does not change when the
tangle moves by an isotopy through tangles transverse to the wall. -/
theorem IsWallCut.finsum_lifts_eq_of_isWallIsotopic [T2Space S₁]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
    {R : Type*} [CommRing R] {r : Rˣ} (h : IsWallCut o₁ o j W)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hTT' : StatedTangle.IsWallIsotopic W T T') :
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₁ R r T₁ =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T', StatedSkein.mk o₁ R r T₁ :=
  h.isCutMap.finsum_lifts_eq_of_isWallIsotopic hTT'
    fun c => (Submodule.Quotient.mk (Finsupp.single c 1) : StatedSkein o₁ R r)

end Skein
