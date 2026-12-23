/-
The collar of a seam frame and the flux of image charge gauge fixings.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.FluxSign
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedSides
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SeamCollar

/-!
# The seam frame as input of the leaves

A seam frame of a gluing with a retraction has a collar, and gauge fixings whose propagators are
near the seam image charges of its mean angular form have unit flux through it.

## Main results

* `QuantisationTheory.BVBFV.exists_collar_of_seamFrame`: the collar.
* `QuantisationTheory.BVBFV.hasUnitFlux_of_germs`: the unit flux.
-/

open Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open AngularForm
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ}
  {ν : EuclideanSpace ℝ (Fin N)} {r : P.M → P.M} {W₀ : Set P.M}
  (hW : SeamRegularisation.IsSeamFrame A₀ es t ν W₀)
  (heW : ∀ x ∈ W₀, A₀.e x = es x + t x • ν) (hsW : range G.seam ⊆ W₀)
  (ht0 : ∀ x ∈ W₀, (t x = 0 ↔ x ∈ range G.seam) ∧ (t x = 0 → r x = x))

include hW heW hsW ht0 in
/-- **The collar of a seam frame.** -/
theorem exists_collar_of_seamFrame [Nonempty P.M] {p : P.M → G.S}
    (hp : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞ p W₀) (hps : ∀ s, p (G.seam s) = s)
    (hes : ∀ x ∈ W₀, es x = es (G.seam (p x))) :
    ∃ (V : Set P.M) (B : G.S × ℝ → P.M) (δ : ℝ), V ⊆ W₀ ∧
      IsSeamCollar (k := n) G.seam V B p t δ := by
  have hseam : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.seam := G.isCutAlong.2.1.1
  obtain ⟨V, B, δ, hδ, hV, hsV, hVW, hB, hmem, hinv, hB0⟩ :=
    SeamRegularisation.exists_seamCollar hseam.continuous hW.isOpen hsW hW.isInteriorPoint hp hps
      hW.contMDiff_height (fun s => (ht0 _ (hsW ⟨s, rfl⟩)).1.2 ⟨s, rfl⟩) fun s v hv hw => by
      set x := G.seam s
      have hx : x ∈ W₀ := hsW ⟨s, rfl⟩
      have hg : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
          fun z : G.S × ℝ => es (G.seam z.1) + z.2 • ν :=
        ((hW.contMDiff_horizontal.comp hseam).comp contMDiff_fst).add
          (contMDiff_snd.smul contMDiff_const)
      have hev : A₀.e =ᶠ[𝓝 x]
          (fun z : G.S × ℝ => es (G.seam z.1) + z.2 • ν) ∘ fun y => (p y, t y) :=
        eventually_of_mem (hW.isOpen.mem_nhds hx) fun y hy => by
          simp only [Function.comp_apply]
          rw [heW y hy, hes y hy]
      have hpd := (hp.contMDiffAt (hW.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
      have htd := hW.contMDiff_height.mdifferentiableAt (x := x) (by simp)
      refine A₀.injective_mfderiv x (Eq.trans ?_ (map_zero _).symm)
      have h := (hev.mfderiv_eq (I := 𝓡∂ (n + 1))
        (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))).trans
          (mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hpd.prodMk htd))
      refine (DFunLike.congr_fun h v).trans ?_
      refine (congrArg (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (fun z : G.S × ℝ => es (G.seam z.1) + z.2 • ν) (p x, t x)) ?_).trans (map_zero _)
      rw [mfderiv_prodMk hpd htd]
      exact Prod.ext hv hw
  exact ⟨V, B, δ, hVW, hδ, hV, hsV, fun x hx => hW.isInteriorPoint x (hVW hx), hB,
    hp.mono hVW, hW.contMDiff_height, hmem, hinv, hB0⟩

include hW heW hsW ht0 in
/-- **The unit flux of image charge gauge fixings.** -/
theorem hasUnitFlux_of_germs (hAo : A₀.orientation = P.orientation) (hs : ∀ x, A₀.s x = 0)
    (hgr : ∀ a b, ‖a‖ = ‖b‖ → A₀.g a = A₀.g b)
    (hr : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W₀)
    (hrW : ∀ x ∈ W₀, r x ∈ W₀ ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)
    {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {δ : ℝ}
    (hC : IsSeamCollar (k := n) G.seam V B p t δ) (hes : ∀ x ∈ V, es x = es (G.seam (p x)))
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂) {γ₁ : P₁.PairForm n} {γ₂ : P₂.PairForm n}
    (hγ₁ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ₁)
    (hγ₂ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ₂)
    (h₁ : ∀ s, ∀ᶠ q in 𝓝 (seamPointFst G s, seamPointFst G s), g₁.propagator q =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl)) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map id r) (meanPullback A₀ A₀.e A₀.e)) q - γ₁ q)
    (h₂ : ∀ s, ∀ᶠ q in 𝓝 (seamPointSnd G s, seamPointSnd G s), g₂.propagator q =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr)) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map r id) (meanPullback A₀ A₀.e A₀.e)) q - γ₂ q) :
    HasUnitFlux G B g₁ g₂ where
  fst hS a ha := seamParameterSign_mul_integral_fst hW heW hr hrW G hAo hs hgr hsW ht0 hC hes
    hpos g₁ hγ₁ hS.isPolarLeg (hS.contDiffOn.continuousOn.mono hS.subset)
    (fun z hz h0 => by
      obtain ⟨h1, -, -, -, h5, h6⟩ := hS.mem z (hS.subset hz) h0
      exact ⟨h1, h5, h6⟩) ha rfl (h₁ _)
  snd hS a ha := by
    rw [← mul_assoc]
    exact seamParameterSign_mul_integral_snd hW heW hr hrW G hAo hs hgr hsW ht0 hC hes hneg g₂
      hγ₂ hS.isPolarLeg (hS.contDiffOn.continuousOn.mono hS.subset)
      (fun z hz h0 => by
        obtain ⟨h1, -, -, -, h5, h6⟩ := hS.mem z (hS.subset hz) h0
        exact ⟨h1, h5, h6⟩) ha rfl (h₂ _)

end QuantisationTheory.BVBFV

end
