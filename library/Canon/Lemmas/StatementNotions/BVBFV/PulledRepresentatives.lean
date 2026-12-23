/-
Gauge fixings with representatives pulled back by a map that fixes the boundary.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.BoundaryMatching

/-!
# Pulling back the representatives of a gauge fixing

Let a smooth map of a polarised manifold to itself fix the boundary, and fix by pull-back the
representatives of one gauge fixing.  Then it keeps all relative classes, so every gauge fixing can
be replaced by one whose representatives are pulled back by the map.

## Main results

* `StatementNotions.BVBFV.exists_gaugeFixing_exactChange`: representatives changed by exact forms.
* `StatementNotions.BVBFV.exists_gaugeFixing_pullback`: representatives pulled back.
-/

open Set Filter Function
open Manifold Manifold.BoundaryKernel Manifold.LocalCohomology QuantisationTheory.BVBFV
open scoped Manifold ContDiff Topology
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Exact

variable {n q : ℕ} {Q : PolarisedManifold n} {s : Set Q.N} {σ : Q.M → Q.M}

/-- A form with the conditions pulls back to one by a map that fixes the boundary. -/
theorem pullback_mem_relativeForms (hσ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ σ)
    (hfix : ∀ z, σ (Q.incl z) = Q.incl z)
    {α : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : α ∈ relativeForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q) :
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) σ α ∈
      relativeForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q :=
  ⟨hα.1.pullback hσ, fun z hz => by
    rw [← pullback_comp_apply (hσ.mdifferentiableAt (by simp))
      (Q.smooth_incl.mdifferentiableAt (by simp)), show σ ∘ Q.incl = Q.incl from funext hfix]
    exact hα.2 z hz⟩

/-- An exact form pulls back to an exact form by a map that fixes the boundary. -/
theorem pullback_mem_relativeExactForms (hσ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ σ)
    (hfix : ∀ z, σ (Q.incl z) = Q.incl z)
    {α : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : α ∈ relativeExactForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q) :
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) σ α ∈
      relativeExactForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q := by
  cases q with
  | zero =>
    obtain rfl : α = 0 := hα
    rw [pullback_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨β, rfl⟩ := hα
    exact ⟨⟨_, pullback_mem_relativeForms hσ hfix β.2⟩, Manifold.extDeriv_pullback β.2.1 hσ⟩

/-- A primitive of an exact form, one degree below. -/
theorem exists_primitive_of_mem_relativeExactForms {k : ℕ} (hk : k = q - 1)
    {α : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : α ∈ relativeExactForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q) :
    ∃ β : relativeForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s k,
      degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) β.1) = α := by
  subst hk
  cases q with
  | zero => exact ⟨0, (degreeCast_of_ne (by simp) _).trans (Eq.symm hα)⟩
  | succ q =>
    obtain ⟨β, rfl⟩ := hα
    exact ⟨β, degreeCast_self _⟩

/-- Representatives of one class differ by an exact form. -/
theorem sub_mem_relativeExactForms {hs : IsOpen s}
    {α β : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q)}
    (h : Q.dirichletClass ⟨s, hs⟩ q α =
      Q.dirichletClass ⟨s, hs⟩ q β) :
    α.1.1 - β.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q :=
  (Submodule.Quotient.eq ((relativeExactForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q).comap
    ((relativeForms (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q).subtype ∘ₗ
      (LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) Q.M (𝓡 n) Q.incl s q)).subtype))).1 h

end Exact

variable {m : ℕ} {Q : PolarisedManifold (m + 1)} {g g₀ : GaugeFixing Q} (c : ResidualBases g)

/-- **A gauge fixing with representatives changed by exact forms.** -/
theorem exists_gaugeFixing_exactChange
    (δA : ∀ t : c.gaugeData.Res, (x : Q.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (c.gaugeData.deg t)]→L[ℝ] ℝ)
    (δB : ∀ t : c.gaugeData.Res, (x : Q.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - c.gaugeData.deg t)]→L[ℝ] ℝ)
    (hA : ∀ t, δA t ∈ relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1)) Q.incl Q.aPart _)
    (hB : ∀ t, δB t ∈ relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1)) Q.incl Q.bPart _) :
    ∃ g' : GaugeFixing Q,
      (∀ t, (transportedBases c g').gaugeData.chi t = c.gaugeData.chi t + δA t) ∧
      ∀ t, (transportedBases c g').gaugeData.chiDual t = c.gaugeData.chiDual t + δB t := by
  choose a ha using fun t => exists_primitive_of_mem_relativeExactForms rfl (hA t)
  choose b hb using fun t : c.gaugeData.Res => exists_primitive_of_mem_relativeExactForms
    (k := m + 1 - c.gaugeData.deg t) (by omega) (hB t)
  have ha' : ∀ t, (changeFormA (W := ResidualSpace.ofBases c) a t).1 = δA t := fun t =>
    (coe_changeFormA_ofBases c a t).trans (ha t)
  have hb' : ∀ t, (changeFormB (W := ResidualSpace.ofBases c) b t).1 = δB t := fun t =>
    (coe_changeFormB_ofBases c b t).trans (hb t)
  obtain ⟨g', -, h1, h2⟩ := exists_gaugeFixing_change c a b (fun t => ha' t ▸ hA t)
    (fun t => hb' t ▸ hB t) (lam := 0) isSmoothForm_zero
    ((funext extDeriv_zero_apply : Manifold.extDeriv _ (0 : Q.PairForm m) = 0) ▸
      Submodule.zero_mem _)
  exact ⟨g', fun t => (h1 t).trans (congrArg (_ + ·) (ha' t)),
    fun t => (h2 t).trans (congrArg (_ + ·) (hb' t))⟩

/-- **A gauge fixing with the representatives pulled back** by a map that fixes the boundary and
the representatives of one gauge fixing. -/
theorem exists_gaugeFixing_pullback {σ : Q.M → Q.M}
    (hσ : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ σ) (hfix : ∀ z, σ (Q.incl z) = Q.incl z)
    (hA : ∀ t, pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) σ
      ((transportedBases c g₀).gaugeData.chi t) = (transportedBases c g₀).gaugeData.chi t)
    (hB : ∀ t, pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) σ
      ((transportedBases c g₀).gaugeData.chiDual t) = (transportedBases c g₀).gaugeData.chiDual t) :
    ∃ g' : GaugeFixing Q,
      (∀ t, (transportedBases c g').gaugeData.chi t =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) σ (c.gaugeData.chi t)) ∧
      ∀ t, (transportedBases c g').gaugeData.chiDual t =
        pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) σ (c.gaugeData.chiDual t) := by
  have key : ∀ {s : Set Q.N} {q : ℕ}
      {α β : (x : Q.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin q]→L[ℝ] ℝ},
      α - β ∈ relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1)) Q.incl s q →
      pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) σ β = β →
      pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) σ α - α ∈
        relativeExactForms (𝓡∂ (m + 1 + 1)) Q.M (𝓡 (m + 1)) Q.incl s q := fun {s q α β} h hβ => by
    have h1 := Submodule.sub_mem _ (pullback_mem_relativeExactForms hσ hfix h) h
    rwa [Manifold.pullback_sub, hβ, sub_sub_sub_cancel_right] at h1
  obtain ⟨g', h1, h2⟩ := exists_gaugeFixing_exactChange c
    (fun t => pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) σ (c.gaugeData.chi t) - c.gaugeData.chi t)
    (fun t => pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) σ (c.gaugeData.chiDual t) -
      c.gaugeData.chiDual t)
    (fun t => key (β := (transportedBases c g₀).gaugeData.chi t)
      (sub_mem_relativeExactForms ((g.classA_repA _ (c.basisA t.1 t.2)).trans
        (g₀.classA_repA _ (c.basisA t.1 t.2)).symm)) (hA t))
    (fun t => key (β := (transportedBases c g₀).gaugeData.chiDual t)
      (sub_mem_relativeExactForms ((g.classB_repB _ (c.basisB t.1 t.2)).trans
        (g₀.classB_repB _ (c.basisB t.1 t.2)).symm)) (hB t))
  exact ⟨g', fun t => (h1 t).trans (add_sub_cancel _ _),
    fun t => (h2 t).trans (add_sub_cancel _ _)⟩

end StatementNotions.BVBFV

end
