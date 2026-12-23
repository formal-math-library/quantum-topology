/-
Kernels of the graphs of a piece along the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.StateRing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphPointFactors
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.ExpansionKernels

/-!
# Kernels of the graphs of a piece

The dependence of the state of a piece on fields of one letter along a seam is given by kernels
that are, graph by graph and with exact signs, parts of the fibre integrals of the factors other
than the fields.

## Main definitions

* `QuantisationTheory.BVBFV.frontDegree`, `QuantisationTheory.BVBFV.frontKernel`: degree and kernel
  of one graph.

## Main results

* `QuantisationTheory.BVBFV.exists_frontPointFactors`: the factors as regular factors.
* `QuantisationTheory.BVBFV.exists_frontKernels`: **kernels of the state, graph by graph.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {P' : PolarisedManifold n} {ι : Type} (V : Interaction n P'.M ι) (gd : GaugeData n P'.M P'.N)
  {k K : ℕ} (inA : Bool) (i : Fin k → ι) (a : List (gd.variables ι).Point)

variable {V gd inA i a} {τ : Fin K → V.Monomial}
  (Γ : HalfEdge V gd τ (frontRef inA i a) →
    HalfEdge V gd τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length)

/-- The degree of the fibre integral of the factors of a graph other than the fields. -/
def frontDegree : ℕ :=
  ((frontRest V gd τ (frontRef inA i a) k Γ).map (slotDegree Γ)).sum -
    (K * (n + 1) + boundaryCount gd a * n)

/-- The kernel of one graph: the part of degrees `deg` of its fibre integral, pulled back. -/
def frontKernel (σ : G.S → P'.N) (deg : Fin k → ℕ) : SeamKernel G k :=
  ⟨frontDegree Γ, fun s => blockPart deg
    ((fibreForm P'.orientation P'.boundaryOrientation (frontFactors Γ) (frontDegree Γ)
      (σ ∘ s)).compContinuousLinearMap (powerDeriv σ s)), 0⟩

/-- A regular factor on configurations of as many points, renamed. -/
theorem exists_regular_cast {m m' : ℕ} (h : m = m') (j : PointFactor n K m P'.M P'.N)
    (hj : j.IsRegular) :
    ∃ j' : PointFactor n K m' P'.M P'.N, j'.IsRegular ∧ j'.degree = j.degree ∧ ∀ x y,
      (j.hom gd x (y ∘ Fin.cast h)).comp (configurationCast n K h.symm) = j'.hom gd x y := by
  subst h
  exact ⟨j, hj, rfl, fun x y => rfl⟩

/-- The factors other than the fields in front are those of regular factors. -/
theorem exists_frontPointFactors
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd.chi r))
    (hchiDual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd.chiDual r))
    (hΓ : IsGraph V gd τ (frontRef inA i a) Γ) :
    ∃ L : List (PointFactor n K (k + boundaryCount gd a) P'.M P'.N), (∀ j ∈ L, j.IsRegular) ∧
      frontFactors Γ = factorForms gd L ∧ (L.map PointFactor.degree).sum =
        ((frontRest V gd τ (frontRef inA i a) k Γ).map (slotDegree Γ)).sum := by
  have hreg : ∀ z, (slotPointFactor Γ z).IsRegular := fun z => by
    rcases z with (v | b) | h
    · exact V.isSmooth (τ v)
    · exact isSmoothForm_boundaryFieldForm b
    · show (insertionPointFactor h (Γ h)).IsRegular
      rcases e : Γ h with h' | p
      · exact (hΓ.1 h h' e).2.vertex_ne
      · exact isSmoothForm_residualFieldForm hchi hchiDual p
  have hdeg : ∀ z, (slotPointFactor Γ z).degree = slotDegree Γ z := fun z => by
    rcases z with (v | b) | h
    · rfl
    · rfl
    · show (insertionPointFactor h (Γ h)).degree = insertionDegree (Γ h)
      cases Γ h <;> rfl
  choose f hf hfdeg hfeq using fun z => exists_regular_cast (gd := gd)
    (boundaryCount_frontList inA i a (fun _ => 0) 0) (slotPointFactor Γ z) (hreg z)
  refine ⟨(frontRest V gd τ (frontRef inA i a) k Γ).map f, fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hj
    exact hf z
  · funext x y
    rw [frontFactors, factorForms, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    rw [← hom_slotPointFactor]
    exact hfeq z x y
  · rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z _ => (hfdeg z).trans (hdeg z))

/-- The kernel of a graph is that of its factors. -/
theorem frontKernel_eq_termKernel
    {L : List (PointFactor n K (k + boundaryCount gd a) P'.M P'.N)}
    (hL : frontFactors Γ = factorForms gd L) (σ : G.S → P'.N) (deg : Fin k → ℕ) :
    frontKernel G Γ σ deg = termKernel gd L σ (frontDegree Γ) deg := by
  simp only [frontKernel, termKernel, pieceFibre, hL]
  rfl

variable (gd inA) in
/-- A form on the seam as a field of one part of the boundary. -/
def seamField {σ : G.S → P'.N} (hA : range σ ⊆ bif inA then gd.aPart else gd.aPartᶜ) {q : ℕ}
    (β : formsOn P' (range σ) q) : sideForms n P'.N (bif inA then gd.aPart else gd.aPartᶜ) q :=
  ⟨β.1, β.2.1, fun y hy => β.2.2 y fun h => hy (hA h)⟩

/-- One product of regular factors with fields on the image of a seam, in all degrees. -/
theorem configurationIntegral_termKernel_all {σ : G.S → P'.N} {ε : ℝ}
    (h : IsSeamMap G.seamOrientation P'.boundaryOrientation σ ε) (hincl : gd.incl = P'.incl)
    (heta : IsSmoothOnTwoPoints P' gd.eta) {m D : ℕ}
    {L : List (PointFactor n K (k + m) P'.M P'.N)} (hL : ∀ j ∈ L, j.IsRegular)
    {u deg : Fin k → ℕ} (hq : ∀ r, u r + deg r = n)
    (hD : D = (L.map PointFactor.degree).sum - (K * (n + 1) + m * n))
    (β : ∀ r, formsOn P' (range σ) (u r)) :
    IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun r =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y)
          (termKernel gd L σ D deg)) ∧
      configurationIntegral P'.orientation P'.boundaryOrientation
          (frontIntegrand (factorForms gd L) (q := u) fun r => (β r).1) =
        (frameConstant n k K m : ℂ) * (ε : ℂ) ^ k *
          configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y)
              (termKernel gd L σ D deg)) := by
  by_cases ht : (∑ r, u r) + D = k * n
  · exact h.configurationIntegral_termKernel P.orientation hincl heta hL hq ht β fun x y w => by
      simp only [kernelIntegrand, termKernel, Pi.zero_apply, seamFactor]
      rw [wedgeValue_eq_zero_of_mem (q := D)
        (l := _ ++ [(⟨D, 0⟩ : HomForm (PowerVector n k))]) (by simp)]
      simp
  have hsum : (∑ r, u r) + ∑ r, deg r = k * n := by
    rw [← Finset.sum_add_distrib]
    simp [hq]
  have hzero : (kernelIntegrand G (fun y => List.ofFn fun r =>
      seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y)
      (termKernel gd L σ D deg)) = fun _ _ _ => 0 := by
    funext x y w
    simp only [kernelIntegrand, termKernel, Pi.zero_apply,
      blockPart_eq_zero_of_sum_ne (deg := deg) (D := D) (by omega)]
    rw [wedgeValue_eq_zero_of_mem (q := D) (by simp)]
    simp
  have hfront : frontIntegrand (factorForms gd L) (q := u) (fun r => (β r).1) =
      fun _ _ _ => (0 : ℂ) := by
    funext x y w
    refine Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne ?_ _)
    rw [degreeSum_append, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn,
      factorForms, degreeSum_map_mk, Nat.add_mul]
    show (∑ r, u r) + _ ≠ _
    have : (∑ r, u r) ≤ k * n := by omega
    omega
  rw [hzero, hfront]
  refine ⟨⟨fun x y _ _ _ => ⟨0, fun w => by simp⟩, fun c e => ?_⟩,
    by simp [configurationIntegral, configurationIntegrand]⟩
  rw [show configurationIntegrand P.orientation G.seamOrientation (fun _ _ _ => (0 : ℂ)) c e = 0
    from funext fun v => by simp [configurationIntegrand]]
  exact MeasureTheory.integrableOn_zero

variable (V gd inA i a) in
open Classical in
/-- **Kernels of the state, graph by graph.** -/
theorem exists_frontKernels {σ : G.S → P'.N} {ε : ℝ}
    (h : IsSeamMap G.seamOrientation P'.boundaryOrientation σ ε) (hincl : gd.incl = P'.incl)
    (heta : IsSmoothOnTwoPoints P' gd.eta) 
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd.chi r))
    (hchiDual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (gd.chiDual r))
    (hdeg : ∀ r, gd.deg r ≤ n + 1) (hA : range σ ⊆ bif inA then gd.aPart else gd.aPartᶜ)
    (K : ℕ) (u deg : (Fin k → Fin (n + 1)) → Fin k → ℕ) (hq : ∀ q r, u q r + deg q r = n) :
    ∃ κ : (Fin k → Fin (n + 1)) → ℤ → SeamKernel G k,
      (∀ q e, IsBlockHomogeneous G (κ q e) (deg q) ∧ ∀ β : ∀ r, formsOn P' (range σ) (u q r),
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y) (κ q e)) ∧
        (PowerSeries.coeff K (feynmanState V gd P'.orientation P'.boundaryOrientation
            (frontList gd inA i a (u q) fun r => seamField G gd inA hA (β r)))).coeff e =
          configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r =>
              seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y) (κ q e))) ∧
      ∀ q e μ x y w,
        kernelProduct G (κ q e) μ x y w = ∑ τ : Fin K → V.Monomial,
          ∑ Γ ∈ Finset.univ.filter (fun Γ => IsGraph V gd τ (frontRef inA i a) Γ ∧
              graphExponent Γ = e),
            (K.factorial : ℂ)⁻¹ * graphConstant Γ * (((frontSign Γ (u q) : ℤˣ) : ℤ) : ℂ) *
              ((frameConstant n k K (boundaryCount gd a) : ℂ) * (ε : ℂ) ^ k) *
              kernelProduct G (frontKernel G Γ σ (deg q)) μ x y w ∧
        kernelProduct G μ (κ q e) x y w = ∑ τ : Fin K → V.Monomial,
          ∑ Γ ∈ Finset.univ.filter (fun Γ => IsGraph V gd τ (frontRef inA i a) Γ ∧
              graphExponent Γ = e),
            (K.factorial : ℂ)⁻¹ * graphConstant Γ * (((frontSign Γ (u q) : ℤˣ) : ℤ) : ℂ) *
              ((frameConstant n k K (boundaryCount gd a) : ℂ) * (ε : ℂ) ^ k) *
              kernelProduct G μ (frontKernel G Γ σ (deg q)) x y w := by
  classical
  -- the graphs
  let J := Σ τ : Fin K → V.Monomial, HalfEdge V gd τ (frontRef inA i a) →
    HalfEdge V gd τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length
  let S : ℤ → Finset J := fun e => Finset.univ.sigma fun τ =>
    Finset.univ.filter fun Γ => IsGraph V gd τ (frontRef inA i a) Γ ∧ graphExponent Γ = e
  let c : (Fin k → Fin (n + 1)) → J → ℂ := fun q t =>
    (K.factorial : ℂ)⁻¹ * graphConstant t.2 * (((frontSign t.2 (u q) : ℤˣ) : ℤ) : ℂ) *
      ((frameConstant n k K (boundaryCount gd a) : ℂ) * (ε : ℂ) ^ k)
  have hfac : ∀ e, ∀ t ∈ S e, ∃ L : List (PointFactor n K (k + boundaryCount gd a) P'.M P'.N),
      (∀ j ∈ L, j.IsRegular) ∧ frontFactors t.2 = factorForms gd L ∧
        (L.map PointFactor.degree).sum =
          ((frontRest V gd t.1 (frontRef inA i a) k t.2).map (slotDegree t.2)).sum :=
    fun e t ht => exists_frontPointFactors t.2 hchi hchiDual
      (Finset.mem_filter.1 (Finset.mem_sigma.1 ht).2).2.1
  choose κ hκ hfs hprod using fun q (e : ℤ) => exists_kernel_sum (S e) (c q)
    (fun t => frontKernel G t.2 σ (deg q)) fun t ht => by
      obtain ⟨L, -, hL, -⟩ := hfac e t ht
      rw [frontKernel_eq_termKernel G t.2 hL]
      exact isBlockHomogeneous_termKernel L σ _ (deg q)
  refine ⟨κ, fun q e => ⟨hκ q e, fun β => ?_⟩, fun q e μ x y w => ?_⟩
  swap
  · exact ⟨(hprod q e μ x y w).1.trans (Finset.sum_sigma ..),
      (hprod q e μ x y w).2.trans (Finset.sum_sigma ..)⟩
  -- one graph
  set fs : (Fin k → G.S) → List (HomForm (PowerVector n k)) := fun y => List.ofFn fun r =>
    seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1) r y
  have hterm : ∀ t ∈ S e,
      IsConfigurationIntegrable P.orientation G.seamOrientation
          (kernelIntegrand G fs (frontKernel G t.2 σ (deg q))) ∧
        configurationIntegral P'.orientation P'.boundaryOrientation
            (frontIntegrand (frontFactors t.2) (q := u q) fun r => (β r).1) =
          (frameConstant n k K (boundaryCount gd a) : ℂ) * (ε : ℂ) ^ k *
            configurationIntegral P.orientation G.seamOrientation
              (kernelIntegrand G fs (frontKernel G t.2 σ (deg q))) := by
    intro t ht
    obtain ⟨L, hreg, hL, hsum⟩ := hfac e t ht
    rw [frontKernel_eq_termKernel G t.2 hL, hL]
    exact configurationIntegral_termKernel_all G h hincl heta hreg (hq q)
      (D := frontDegree t.2) (by rw [hsum]; rfl) β
  have hcF : ∀ t ∈ S e, IsConfigurationIntegrable P.orientation G.seamOrientation fun x y w =>
      c q t * kernelIntegrand G fs (frontKernel G t.2 σ (deg q)) x y w :=
    fun t ht => (hterm t ht).1.const_mul (c q t)
  obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := P.orientation)
    (oN := G.seamOrientation) _ _ hcF
  rw [hfs]
  refine ⟨h1, ?_⟩
  rw [h2, coeff_feynmanState_frontList V inA i a hdeg]
  simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
    coeff_hbarMonomial_apply]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.filter_filter, Finset.sum_filter (p := fun Γ => graphExponent Γ = e)]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  rw [mul_ite, mul_zero]
  refine ite_congr rfl (fun he => ?_) fun _ => rfl
  rw [configurationIntegral_mul_left]
  show (K.factorial : ℂ)⁻¹ * (graphConstant Γ * (((frontSign Γ (u q) : ℤˣ) : ℤ) : ℂ) *
    configurationIntegral P'.orientation P'.boundaryOrientation
      (frontIntegrand (frontFactors Γ) (q := u q) fun r => (β r).1)) = _
  rw [(hterm ⟨τ, Γ⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2
    ⟨Finset.mem_univ _, (Finset.mem_filter.1 hΓ).2, he⟩⟩)).2]
  simp only [c]
  ring

end QuantisationTheory.BVBFV
