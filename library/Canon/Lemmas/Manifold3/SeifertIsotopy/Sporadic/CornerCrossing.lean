/-
The passes of the knot at the corners of a low and a high arc.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ArcClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnWindows

/-!
# Passes of the knot at joined corners

An edge join keeps to one pass of the knot through the slab, so it does not change the foot on the
level. A low arc and a high one with classes at middle corners of one foot thus bound, along the knot,
a fall, a segment below, a rise, a segment above and a fall. The last fall is the first one of the
next period exactly when the two outer corners have one foot, and else it ends before that.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.IsEdgeJoin.levelProj_eq`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_windows`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {α : ℕ} {a : ℝ × ℝ → M} {Φ : C(SolidTorus, M)}
  {ψ : C(ℝ × ℝ, Cover)} {c c' d d' T : ℝ} {η : I}

namespace IsBandPushed

variable {hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η}

/-- **A join keeps the foot.** -/
theorem IsEdgeJoin.levelProj_eq [T2Space M] (B : IsBandMap γ α a)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) {z₀ z : ↥(bandDomain (h ∘ a) c' d')}
    {K : Path.Homotopic.Quotient (hp.push z₀) (hp.push z)} (hK : hp.IsEdgeJoin z₀ z K) :
    levelProj h Θ T (a z) = levelProj h Θ T (a z₀) := by
  obtain ⟨z', Y, he, hz, hY, -⟩ := hK
  set F : I → M := fun s => (hp.foot (Y s) : {y : M // h y = T})
  have hF : Continuous F :=
    continuous_subtype_val.comp (hp.foot.continuous.comp Y.continuous)
  have hsub : range F ⊆ range γ ∩ h ⁻¹' {T} := by
    rintro _ ⟨s, rfl⟩
    refine ⟨(hp.flow.levelProj_mem_range_iff hp.level ?_).2 ?_, hp.height_foot (Y s)⟩
    · rw [← hp.lift _ (Y s).2.1]
      simpa [pushPoint, shrinkCover_zero] using hp.height _ (Y s).2 0 η.2.1
    · exact edge_mem_range B (by rw [hY s]; exact hz)
  have hS : (range F).Subsingleton := by
    by_contra hne
    exact (isPreconnected_range hF).infinite_of_nontrivial (not_subsingleton_iff.1 hne)
      (hfin.subset hsub)
  have h1 := hS (mem_range_self 1) (mem_range_self 0)
  simp only [F, Y.source, Y.target] at h1
  rw [show a z₀ = a z' by rw [← hp.lift z₀ z₀.2.1, ← hp.lift z' z'.2.1, he]]
  exact h1

/-- The feet of the ends of an arc are those of the corners of its class. -/
theorem IsArcClass.levelProj_ends [T2Space M] (B : IsBandMap γ α a)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) {w : ℝ → ℝ × ℝ}
    {z₀ z₁ : ↥(bandDomain (h ∘ a) c' d')}
    {C : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)} (hC : hp.IsArcClass w z₀ z₁ C) :
    levelProj h Θ T (a (w (-1))) = levelProj h Θ T (a z₀) ∧
      levelProj h Θ T (a (w 1)) = levelProj h Θ T (a z₁) := by
  obtain ⟨za, zb, W, K, K', hW, hK, hK', -⟩ := hC
  have h0 := hW 0
  have h1 := hW 1
  rw [W.source, Icc.coe_zero, mul_zero, zero_sub] at h0
  rw [W.target, Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] at h1
  rw [← h0, ← h1]
  exact ⟨hK.levelProj_eq B hfin, hK'.levelProj_eq B hfin⟩

/-- **The passes at a low and a high arc with middle corners of one foot.** In knot parameters the low
segment is `[A₁, B₁]`, the high one `[A₂, B₂]`, and the knot falls on `[A₀, A₁]`, rises on
`[B₁, A₂]` and falls on `[B₂, B₃]`, all within one period unless the outer corners have one foot;
then the last fall is the first of the next period. -/
theorem exists_windows [T2Space M] (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0)
    (hreg₀ : IsRegularLevel (h ∘ a) t₀) (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    {e p q e' p' q' : ℝ} {w w' : ℝ → ℝ × ℝ} (hlow : IsSideArc (h ∘ a) t₀ e p q w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e' p' q' w')
    {z₀ z₁ z₁' z₂ : ↥(bandDomain (h ∘ a) c' d')}
    {L : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)}
    {H : Path.Homotopic.Quotient (hp.push z₁') (hp.push z₂)}
    (hL : hp.IsArcClass w z₀ z₁ L) (hH : hp.IsArcClass w' z₁' z₂ H)
    (hmid : levelProj h Θ T (a z₁') = levelProj h Θ T (a z₁)) :
    ∃ μ μ' A₀ A₁ B₁ A₂ B₂ B₃ : ℝ,
      (∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) ∧ (∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u) ∧
      IsSideArc (h ∘ a) t₀ e ((α : ℝ)⁻¹ * A₁ + μ) ((α : ℝ)⁻¹ * B₁ + μ) w ∧
      IsSideArc (fun z => -(h ∘ a) z) (-t₁) e' ((α : ℝ)⁻¹ * A₂ + μ') ((α : ℝ)⁻¹ * B₂ + μ') w' ∧
      A₀ < A₁ ∧ A₁ < B₁ ∧ B₁ < A₂ ∧ A₂ < B₂ ∧ B₂ < B₃ ∧
      (∀ u ∈ Icc A₀ A₁, deriv (h ∘ γ) u < 0) ∧ h (γ A₀) = t₁ ∧
      (∀ u ∈ Icc B₁ A₂, 0 < deriv (h ∘ γ) u) ∧
      (∀ u ∈ Icc B₂ B₃, deriv (h ∘ γ) u < 0) ∧ h (γ B₃) = t₀ ∧
      levelProj h Θ T (γ A₁) = levelProj h Θ T (a z₀) ∧
      levelProj h Θ T (γ B₁) = levelProj h Θ T (a z₁) ∧
      levelProj h Θ T (γ B₂) = levelProj h Θ T (a z₂) ∧
      (levelProj h Θ T (a z₀) ≠ levelProj h Θ T (a z₂) → B₃ ≤ A₀ + 1) ∧
      (levelProj h Θ T (a z₀) = levelProj h Θ T (a z₂) → B₂ = A₀ + 1 ∧ B₃ = A₁ + 1) := by
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  have hlam : 0 < (α : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by have := B.two_le; omega))
  obtain ⟨μ, hμ⟩ := B.exists_edgeLine hlow.edge_eq
  obtain ⟨ν, hν⟩ := B.exists_edgeLine hhigh.edge_eq
  have hpar : ∀ ρ x : ℝ, (α : ℝ)⁻¹ * ((x - ρ) * α) + ρ = x := fun ρ x => by field_simp; ring
  rw [← hpar μ p, ← hpar μ q] at hlow
  rw [← hpar ν p', ← hpar ν q'] at hhigh
  set A₁ := (p - μ) * α
  set B₁ := (q - μ) * α
  set A := (p' - ν) * α
  set B' := (q' - ν) * α
  have hγA : a (w (-1)) = γ A₁ := by rw [hlow.left, hμ]
  have hγB : a (w 1) = γ B₁ := by rw [hlow.right, hμ]
  have hγA' : a (w' (-1)) = γ A := by rw [hhigh.left, hν]
  have hγB' : a (w' 1) = γ B' := by rw [hhigh.right, hν]
  obtain ⟨hz₀, hz₁⟩ := hL.levelProj_ends B hfin
  obtain ⟨hz₁', hz₂⟩ := hH.levelProj_ends B hfin
  rw [hγA] at hz₀
  rw [hγB] at hz₁
  rw [hγA'] at hz₁'
  rw [hγB'] at hz₂
  have hA₁B₁ := (hlow.edge_slopes hreg₀ hlam rfl rfl).1
  have hAB' := (hhigh.edge_slopes hreg₁.neg hlam rfl rfl).1
  obtain ⟨k, A₀, B₃, hA₀, hB₁A₂, hB₃, hfall, hfA₀, hrise, hfall', hfB₃, hne, heq⟩ :=
    hp.flow.exists_turn_windows hh B.knot_smooth B.knot_period B.knot_injective hp.level hfin ht hc
      hd hknot hA₁B₁ (by rw [← hμ A₁]; exact hlow.apply_ends.1)
      (by rw [← hμ B₁]; exact hlow.apply_ends.2)
      (fun u hu => by rw [← hμ u]; exact hlow.below _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)
      hAB' (by rw [← hν A]; exact neg_inj.1 hhigh.apply_ends.1)
      (by rw [← hν B']; exact neg_inj.1 hhigh.apply_ends.2)
      (fun u hu => by
        rw [← hν u]
        exact neg_lt_neg_iff.1 (hhigh.below _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩))
      (hz₁.trans (hmid.symm.trans hz₁'.symm))
  have hshift : ∀ v, (α : ℝ)⁻¹ * (v + k) + (ν - (α : ℝ)⁻¹ * k) = (α : ℝ)⁻¹ * v + ν :=
    fun v => by ring
  refine ⟨μ, ν - (α : ℝ)⁻¹ * k, A₀, A₁, B₁, A + k, B' + k, B₃, hμ, fun u => ?_, hlow, ?_, hA₀,
    hA₁B₁, hB₁A₂, by linarith, hB₃, hfall, hfA₀, hrise, hfall', hfB₃, hz₀, hz₁, ?_,
    fun h => hne (by rwa [hz₀, hz₂]), fun h => heq (by rwa [hz₀, hz₂])⟩
  · rw [show (α : ℝ)⁻¹ * u + (ν - (α : ℝ)⁻¹ * k) = (α : ℝ)⁻¹ * (u + (-k : ℤ)) + ν by
      push_cast; ring, hν]
    simpa using B.knot_period.int_mul (-k) u
  · rw [hshift, hshift]
    exact hhigh
  · rw [show γ (B' + k) = γ B' by simpa using B.knot_period.int_mul k B', hz₂]

end IsBandPushed

end Manifold3.SeifertIsotopy

end
