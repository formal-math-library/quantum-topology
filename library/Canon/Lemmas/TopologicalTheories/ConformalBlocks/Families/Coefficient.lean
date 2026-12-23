/-
The Beltrami coefficients of a smooth family of complex structures.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Charts

/-!
# The coefficients of a family of complex structures

A family of complex structures with smooth coordinates has, in the charts of one member, smooth
Beltrami coefficients.  A smooth coordinate, read in a chart with the parameter kept, is a local
homeomorphism with smooth inverse.

## Main definitions

* `FarTopology.ConformalBlocks.HasCoordinateFamilies`: smooth families of complex structures.
* `FarTopology.ConformalBlocks.coefficientFamily`: their coefficients in the charts of a member.

## Main results

* `FarTopology.ConformalBlocks.exists_readingHomeomorph`: a coordinate family read in a chart.
* `FarTopology.ConformalBlocks.isSmoothFamilyOn_coefficientFamily`.
-/

noncomputable section

open Set Filter StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth family of complex structures: near every parameter and point some holomorphic
coordinates of the members depend smoothly on parameter and point. -/
def HasCoordinateFamilies (C : P → ComplexStructure S) : Prop :=
  ∀ p x, ∃ z : P → S.carrier → ℂ, ∃ U ∈ 𝓝 (p, x),
    ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => z q.1 q.2) U ∧
      (∀ q, (C q).IsHolomorphicOn (z q) {y | (q, y) ∈ U}) ∧
      Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z p) x)

/-- **The Beltrami coefficients** of a family of complex structures, in the charts of a member. -/
def coefficientFamily (C : P → ComplexStructure S) (p₀ p : P) :
    atlas ℂ (C p₀).Curve → ℂ → ℂ :=
  Beltrami.coefficientOf ((C p₀).change (C p))

variable {C : P → ComplexStructure S}

/-- **The coefficients of a smooth family are smooth.** -/
theorem isSmoothFamilyOn_coefficientFamily (hC : HasCoordinateFamilies C) (p₀ : P) :
    Beltrami.IsSmoothFamilyOn (coefficientFamily C p₀) univ :=
  (C p₀).isSmoothFamilyOn_coefficientOf hC

/-- **A family of coordinates read in a chart**, the parameter kept, has a smooth inverse. -/
theorem exists_readingHomeomorph [FiniteDimensional ℝ P] (hC : HasCoordinateFamilies C)
    (C₀ : ComplexStructure S) (p : P) (e : atlas ℂ C₀.Curve) {z : ℂ} (hz : z ∈ e.1.target) :
    ∃ (Φ : OpenPartialHomeomorph (P × ℂ) (P × ℂ)) (F : P × ℂ → ℂ), (p, z) ∈ Φ.source ∧
      (∀ q ∈ Φ.source, q.2 ∈ e.1.target) ∧ (∀ q ∈ Φ.source, Φ q = (q.1, F q)) ∧
      ContDiffOn ℝ ∞ F Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ q ∈ Φ.source, 0 < (fderiv ℝ (fun w => F (q.1, w)) q.2).det ∧
        wirtingerBar (fun w => F (q.1, w)) q.2 = Beltrami.coefficientOf (C₀.change (C q.1)) e q.2 *
          wirtinger (fun w => F (q.1, w)) q.2 := by
  obtain ⟨f, U, hU, hs, hh, hb⟩ := hC p (e.1.symm z : S.carrier)
  obtain ⟨V, O, hV, hpV, hO, hzO, hOt, -, hT, hgood⟩ :=
    C₀.exists_reading hU hs hh hb e (e.1.map_target hz)
  rw [show e.1 (e.1.symm z) = z from e.1.right_inv hz] at hzO
  set F : P × ℂ → ℂ := fun q => f q.1 (e.1.symm q.2)
  let G : P × ℂ → P × ℂ := fun q => (q.1, F q)
  have hVO : IsOpen (V ×ˢ O) := hV.prod hO
  have hG : ∀ q ∈ V ×ˢ O, ContDiffAt ℝ ∞ G q := fun q hq =>
    contDiffAt_fst.prodMk (hT.contDiffAt (hVO.mem_nhds hq))
  have hG' : ∀ q ∈ V ×ˢ O, ∃ A : (P × ℂ) ≃L[ℝ] P × ℂ,
      HasFDerivAt G (A : P × ℂ →L[ℝ] P × ℂ) q := by
    intro q hq
    have hF : DifferentiableAt ℝ F q :=
      (hT.contDiffAt (hVO.mem_nhds hq)).differentiableAt (by simp)
    let L := (ContinuousLinearMap.fst ℝ P ℂ).prod (fderiv ℝ F q)
    have hinj : Function.Injective L.toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
      have ha' : a = ((0 : P), a.2) := Prod.ext h1 rfl
      refine ha'.trans (Prod.ext rfl ?_)
      have h3 : fderiv ℝ (fun w => F (q.1, w)) q.2 a.2 = 0 := by
        show fderiv ℝ ((fun p w => F (p, w)) q.1) q.2 a.2 = 0
        rw [Beltrami.fderiv_slice (T := fun p w => F (p, w)) hF, ← ha']
        exact h2
      by_contra hne
      exact ((hgood q.1 hq.1).2 q.2 hq.2).1.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2
        ((Submodule.ne_bot_iff _).2 ⟨a.2, h3, hne⟩))
    exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv,
      hasFDerivAt_fst.prodMk hF.hasFDerivAt⟩
  obtain ⟨A, hA⟩ := hG' _ (mk_mem_prod hpV hzO)
  let Φ := ((hG _ (mk_mem_prod hpV hzO)).toOpenPartialHomeomorph G hA (by simp)).restrOpen _ hVO
  refine ⟨Φ, F, ⟨(hG _ (mk_mem_prod hpV hzO)).mem_toOpenPartialHomeomorph_source hA (by simp),
    hpV, hzO⟩, fun q hq => hOt hq.2.2, fun q _ => rfl, hT.mono fun q hq => hq.2, fun w hw => ?_,
    fun q hq => (hgood q.1 hq.2.1).2 q.2 hq.2.2⟩
  obtain ⟨A', hA'⟩ := hG' _ (Φ.map_target hw).2
  exact (Φ.contDiffAt_symm hw hA' (hG _ (Φ.map_target hw).2)).contDiffWithinAt

end FarTopology.ConformalBlocks

end
