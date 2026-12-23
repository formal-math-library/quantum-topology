/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.WallDisc
import Canon.Lemmas.Skein.Fibred.ThickeningFamily

/-!
# The cores of a germ of a transverse tangle are in good position

Let a parametrisation of a tangle by bands cross the wall `W × ℝ` vertically and transversally,
with distinct heights over each connected component of `W`, and let a germ of a tangle be this
parametrisation with other parameters, to first order along the cores
(`Skein.KRel.IsReparam`).  Then the cores of the germ are in good position with respect to the
wall (`Skein.KRel.IsCoreGood`).

Transversality of a band to the wall is stated with an arbitrary local equation of the wall
(`Skein.IsTransverseAtB`), and good position with the first coordinate of the wall charts.  Two
local equations of the wall have proportional differentials along the wall, which gives the
comparison.

## Main results

* `Skein.KRel.IsWallChart.deriv_ne_zero_of_hasDerivAt`: a curve which is transverse to the wall
  for some local equation of the wall is transverse to it in every wall chart.
* `Skein.KRel.isCoreGood_of_isReparam`: the cores of a germ of a tangle transverse to the wall
  are in good position.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **Transversality to the wall does not depend on the equation of the wall.**  Let the curve
`η` of the surface pass through a point of the wall at the parameter `s`, and let `φ` be a
smooth function near this point whose zero set is the wall there.  If `φ ∘ η` has nonzero
derivative at `s`, then the first coordinate of `η` in a wall chart has nonzero derivative at
`s`. -/
theorem IsWallChart.deriv_ne_zero_of_hasDerivAt (hψ : IsWallChart o W e ψ) {η : ℝ → S} {s : ℝ}
    (hη : ContinuousAt η s) (hdiff : DifferentiableAt ℝ (fun s' => e (η s')) s)
    (hsrc : η s ∈ e.source) (h0 : e (η s) 0 = 0) {U : Set S} (hU : U ∈ 𝓝 (η s)) {φ : S → ℝ}
    (hφ : ContMDiffOn I 𝓘(ℝ) ∞ φ U) (hWU : W ∩ U = {z ∈ U | φ z = 0}) {d : ℝ} (hd : d ≠ 0)
    (hder : HasDerivAt (φ ∘ η) d s) : deriv (fun s' => e (η s') 0) s ≠ 0 := by
  intro hzero
  have htarget : ∀ x, x ∈ e.target := fun x => by
    rw [hψ.isFibreChart.target_eq]
    exact mem_univ x
  set q₀ : EuclideanSpace ℝ (Fin 2) := e (η s) with hq₀
  have hsymm : e.symm q₀ = η s := e.left_inv hsrc
  -- the equation of the wall read in the chart
  have hφ' : DifferentiableAt ℝ (φ ∘ e.symm) q₀ := by
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ φ (e.symm q₀) := hφ.contMDiffAt (hsymm ▸ hU)
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (φ ∘ e.symm) q₀ :=
      h1.comp q₀ hψ.contMDiff_symm.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)
  -- it vanishes on the line `x = 0`
  have hline : ∀ y : ℝ, (y • !₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := fun y => by simp
  have hq₀' : q₀ = q₀ 1 • !₂[(0 : ℝ), 1] := by
    ext i
    fin_cases i
    · simpa using h0
    · simp
  have hvanish : ∀ᶠ y in 𝓝 (q₀ 1), (φ ∘ e.symm) (y • !₂[(0 : ℝ), 1]) = 0 := by
    have hcont : ContinuousAt (fun y : ℝ => e.symm (y • !₂[(0 : ℝ), 1])) (q₀ 1) :=
      (hψ.isFibreChart.continuous_symm.comp (continuous_id.smul continuous_const)).continuousAt
    have hmem : U ∈ 𝓝 (e.symm (q₀ 1 • !₂[(0 : ℝ), 1])) := by
      rw [← hq₀', hsymm]
      exact hU
    filter_upwards [hcont.preimage_mem_nhds hmem] with y hy
    have hW' : e.symm (y • !₂[(0 : ℝ), 1]) ∈ W := by
      rw [hψ.mem_wall_iff _ (e.map_target (htarget _)), e.right_inv (htarget _)]
      exact hline y
    have : e.symm (y • !₂[(0 : ℝ), 1]) ∈ {z ∈ U | φ z = 0} := hWU ▸ ⟨hW', hy⟩
    exact this.2
  have hD : fderiv ℝ (φ ∘ e.symm) q₀ !₂[(0 : ℝ), 1] = 0 := by
    have h1 : HasDerivAt (fun y : ℝ => y • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)))
        !₂[(0 : ℝ), 1] (q₀ 1) := by
      simpa using (hasDerivAt_id (q₀ 1)).smul_const (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))
    have h2 : HasFDerivAt (φ ∘ e.symm) (fderiv ℝ (φ ∘ e.symm) q₀) (q₀ 1 • !₂[(0 : ℝ), 1]) := by
      rw [← hq₀']
      exact hφ'.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (q₀ 1) h1
    have h4 : HasDerivAt (fun y : ℝ => (φ ∘ e.symm) (y • !₂[(0 : ℝ), 1])) 0 (q₀ 1) :=
      (hasDerivAt_const (q₀ 1) (0 : ℝ)).congr_of_eventuallyEq hvanish
    exact h3.unique h4
  -- the curve read in the chart
  have hg : HasDerivAt (fun s' => e (η s')) (deriv (fun s' => e (η s')) s) s := hdiff.hasDerivAt
  have hg0 : deriv (fun s' => e (η s')) s 0 = 0 := by
    have h1 : HasDerivAt (fun s' => e (η s') 0) (deriv (fun s' => e (η s')) s 0) s :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt s hg
    rw [← hzero]
    exact h1.deriv.symm
  have hg' : deriv (fun s' => e (η s')) s = deriv (fun s' => e (η s')) s 1 • !₂[(0 : ℝ), 1] := by
    ext i
    fin_cases i
    · simpa using hg0
    · simp
  have hcomp : HasDerivAt (φ ∘ η) (fderiv ℝ (φ ∘ e.symm) q₀ (deriv (fun s' => e (η s')) s)) s := by
    have h1 := hφ'.hasFDerivAt.comp_hasDerivAt s hg
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hη.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with s' hs'
    simp only [comp_apply]
    rw [e.left_inv hs']
  have := hder.unique hcomp
  rw [hg', map_smul, hD, smul_zero] at this
  exact hd this

/-- The cores of a germ which is, to first order and with other parameters, a
parametrisation of a tangle crossing the wall vertically and transversally with distinct
heights over each component of the wall, are in good position. -/
theorem isCoreGood_of_isReparam (o : Manifold.Orientation I S) {n m n' m' : ℕ}
    {cl : Fin n' → ℝ × ℝ → S × ℝ} {al : Fin m' → ℝ × ℝ → S × ℝ}
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing I W (cl i) p)
    (hal : ∀ j, ∀ p ∈ bandRect, (al j p).1 ∈ W → IsVerticalCrossing I W (al j) p)
    (hdist : ∀ p ∈ bandSystemSet cl al, ∀ q ∈ bandSystemSet cl al, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hre : IsReparam I c a cl al) :
    IsCoreGood o W c a := by
  obtain ⟨σ, τ, ρ, κ, hρ, hκ⟩ := hre
  have h0mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hκmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, κ j t ∈ Icc (0 : ℝ) 1 := fun j t ht =>
    (hκ j).2.2.1 ▸ mem_image_of_mem _ ht
  constructor
  · intro e ψ hψ k s hs hsrc h0
    have hcore := hψ.contMDiffAt_core hg hs hsrc
    have hdiff : DifferentiableAt ℝ (fun s' => e (core c a k s').1) s :=
      (hψ.isFibreChart.contDiffAt_chart_proj_comp hcore
        (isInteriorPoint_prod_real_iff.2 (hψ.isInteriorPoint hsrc)) hsrc).differentiableAt
        (by simp)
    have hη : ContinuousAt (fun s' => (core c a k s').1) s :=
      continuous_fst.continuousAt.comp hcore.continuousAt
    have hW' : (core c a k s).1 ∈ W := (hψ.mem_wall_iff _ hsrc).2 h0
    rcases k with i | j
    · obtain ⟨hρs, hρd, -, hρc⟩ := hρ i
      have hpt : cl (σ i) (ρ i s, 0) = c i (s, 0) := (hρc s).1
      obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ :=
        (hcl (σ i) (ρ i s, 0) h0mem (by rw [hpt]; exact hW')).2.2
      have hρ' : HasDerivAt (ρ i) (deriv (ρ i) s) s :=
        (hρs.differentiable (by simp)).differentiableAt.hasDerivAt
      have hder' : HasDerivAt (φ ∘ fun s' => (core c a (Sum.inl i) s').1)
          (d * deriv (ρ i) s) s := by
        refine (hder.comp s hρ').congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => ?_)
        simp only [comp_apply, core_inl]
        rw [(hρc s').1]
      refine hψ.deriv_ne_zero_of_hasDerivAt hη hdiff hsrc h0 ?_ hφ hWU
        (mul_ne_zero hd (hρd s)) hder'
      simpa only [core_inl, hpt] using hU
    · have hs01 : s ∈ Ioo (0 : ℝ) 1 := hψ.mem_Ioo_of_arc_mem_source hg hs hsrc
      obtain ⟨hκs, hκd, -, hκc⟩ := hκ j
      have hpt : al (τ j) (κ j s, 0) = a j (s, 0) := (hκc s hs).1
      obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ :=
        (hal (τ j) (κ j s, 0) ⟨hκmem j s hs, h0mem⟩ (by rw [hpt]; exact hW')).2.2
      have hκ' : HasDerivAt (κ j) (deriv (κ j) s) s :=
        (hκs.differentiable (by simp)).differentiableAt.hasDerivAt
      have hder' : HasDerivAt (φ ∘ fun s' => (core c a (Sum.inr j) s').1)
          (d * deriv (κ j) s) s := by
        refine (hder.comp s hκ').congr_of_eventuallyEq ?_
        filter_upwards [Icc_mem_nhds hs01.1 hs01.2] with s' hs'
        simp only [comp_apply, core_inr]
        rw [(hκc s' hs').1]
      refine hψ.deriv_ne_zero_of_hasDerivAt hη hdiff hsrc h0 ?_ hφ hWU
        (mul_ne_zero hd (hκd s)) hder'
      simpa only [core_inr, hpt] using hU
  · intro k k' s hs s' hs' hW₁ hW₂ hcomp hheight
    have hmem : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ bandSystemSet cl al := by
      intro k s hs
      rcases k with i | j
      · exact Or.inl ⟨σ i, ρ i s, 0, by simp, ((hρ i).2.2.2 s).1⟩
      · exact Or.inr (mem_iUnion.2 ⟨τ j, (κ j s, 0), ⟨hκmem j s hs, h0mem⟩,
          ((hκ j).2.2.2 s hs).1⟩)
    have heq := hdist _ (hmem k s hs) _ (hmem k' s' hs') hW₁ hW₂ hcomp hheight
    rcases k with i | j <;> rcases k' with i' | j'
    · obtain ⟨rfl, z, hz⟩ := hg.closed.2.2.2.1 i i' s s' heq
      exact ⟨rfl, Or.inr ⟨rfl, z, hz⟩⟩
    · exact absurd heq (hg.closed_ne_arc i s j' s' hs')
    · exact absurd heq.symm (hg.closed_ne_arc i' s' j s hs)
    · obtain ⟨rfl, rfl⟩ := hg.arc_injective j j' s hs s' hs' heq
      exact SameParam.rfl

end Skein.KRel
