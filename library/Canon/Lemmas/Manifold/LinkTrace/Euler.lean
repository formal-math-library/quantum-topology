/-
The Euler characteristic of a link trace.
-/
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.HandleCalculus.Euler.Gluing
import Canon.Lemmas.Manifold.LinkTrace.Cohomology

/-!
# The Euler characteristic of a link trace

A handle with core of dimension `k + 1` changes the Euler characteristic by `(-1) ^ (k + 1)`.

## Main results

* `Manifold.FramedSphere.IsLinkTraceWith.hasFiniteEuler`.
-/

open scoped Manifold ContDiff unitInterval
open Metric Set Topology AlgebraicTopology HandleCalculus

noncomputable section

namespace Manifold.FramedSphere.IsLinkTraceWith

variable {n : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]
  {o : Orientation (𝓡 n) M} {k m r : ℕ} {S : Fin r → FramedSphere.Embedding o k m}
  {oN : Orientation (𝓡 n) N} {oW : Orientation (𝓡∂ (n + 1)) W} {j : M ⊕ N → W}
  {c : M × unitInterval → W}
  {h : Fin r → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W}

/-- **The Euler characteristic of a link trace**: each of the `r` handles adds `(-1) ^ (k + 1)`. -/
theorem hasFiniteEuler (hS : IsLinkTraceWith S oN oW j c h) {a : ℤ} (hM : HasFiniteEuler M a) :
    HasFiniteEuler W (a + (-1) ^ (k + 1) * r) := by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have hc : HasFiniteEuler ↥(range c) a :=
    (hM.prod_contractible (Y := I)).of_homeomorph hS.1.isEmbedding.toHomeomorph.symm
  obtain ⟨H, h0, hfix, h1⟩ := hS.exists_deformation
  have hV : HasFiniteEuler ↥(cocoreCompl h) a := DeformsTo.hasFiniteEuler
    ⟨hS.range_subset_cocoreCompl, H.comp ⟨Prod.swap, continuous_swap⟩, h0, h1,
      fun x hx t => hfix t x hx⟩ hc
  -- the open handles
  let f : Fin r × ↥(openHandle k m) → W := fun p => h p.1 p.2
  let e : Fin r × ↥(openHandle k m) ≃ₜ (_ : Fin r) × ↥(openHandle k m) :=
    { toEquiv := (Equiv.sigmaEquivProd _ _).symm
      continuous_toFun := continuous_prod_of_discrete_left.2 fun a =>
        (continuous_sigmaMk : Continuous (Sigma.mk a : _ → (_ : Fin r) × ↥(openHandle k m)))
      continuous_invFun := continuous_sigma fun a => Continuous.prodMk_right a }
  have hf : IsEmbedding f := hS.isOpenEmbedding_handles.isEmbedding.comp e.isEmbedding
  have hfr : range f = (range c)ᶜ :=
    (e.surjective.range_comp hS.handles).trans hS.range_handles
  have hconv : Convex ℝ (openHandle k m) := (convex_ball _ 1).prod (convex_closedBall 0 1)
  have : ContractibleSpace ↥(openHandle k m) :=
    hconv.contractibleSpace ⟨0, mem_ball_self one_pos, mem_closedBall_self zero_le_one⟩
  have hU : HasFiniteEuler ↥(range c)ᶜ r := by
    obtain ⟨h2, h3⟩ := (isHomologyFinite_of_contractibleSpace (X := ↥(openHandle k m))).fin_prod r
    exact HasFiniteEuler.of_homeomorph ⟨_, h2, h3.trans (by
      rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace, mul_one])⟩
      (hf.toHomeomorph.trans (Homeomorph.setCongr hfr)).symm
  -- the punctured handles
  have hg : IsEmbedding fun p : Fin r × ↥(puncturedHandle k m) => f (p.1, p.2.1) :=
    hf.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hgr : (range fun p : Fin r × ↥(puncturedHandle k m) => f (p.1, p.2.1)) =
      (range c)ᶜ ∩ cocoreCompl h := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨hfr.subset ⟨_, rfl⟩, (hS.handles_mem_cocoreCompl_iff p.1 p.2.1).2 p.2.2⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨p, rfl⟩ := hfr.ge hx
      exact ⟨(p.1, ⟨p.2, (hS.handles_mem_cocoreCompl_iff p.1 p.2).1 hx'⟩), rfl⟩
  have hI : HasFiniteEuler ↥((range c)ᶜ ∩ cocoreCompl h) (r * (1 + (-1) ^ k)) := by
    obtain ⟨ρ, l, hl, hρ⟩ := exists_homotopic_sphere k m
    let E : ContinuousMap.HomotopyEquiv ↥(puncturedHandle k m)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
      ⟨ρ, l, hl, hρ ▸ ContinuousMap.Homotopic.refl _⟩
    obtain ⟨h2, h3⟩ := ((isHomologyFinite_sphere k).of_homotopyEquiv E).fin_prod r
    exact HasFiniteEuler.of_homeomorph ⟨_, h2, h3.trans (by
      rw [eulerCharacteristic_eq_of_homotopyEquiv E, eulerCharacteristic_unitSphere])⟩
      (hg.toHomeomorph.trans (Homeomorph.setCongr hgr)).symm
  have key := HasFiniteEuler.of_cover hS.1.isClosed_range.isOpen_compl hS.isOpen_cocoreCompl
    (eq_univ_of_forall fun x => (em (x ∈ range c)).symm.imp_right fun hx =>
      hS.range_subset_cocoreCompl hx) hU hV hI
  convert key using 1
  ring

end Manifold.FramedSphere.IsLinkTraceWith
