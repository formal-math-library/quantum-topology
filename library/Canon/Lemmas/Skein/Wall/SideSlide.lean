/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.SideGerm
import Canon.Lemmas.Skein.Wall.SideFraming

/-!
# Framings on one side of the bands are in the same class

Two germs of tangles `(c, a)`, `(c', a')` of a thickened oriented surface with the same cores
are framings in the same class (`Skein.KRel.FramingHomotopic`) as soon as, along every closed
core, the transversal of `c'` never points to the negative side of the band of `c` - or never
to the positive side: the side determinants `Skein.KRel.sideDet` in the fibre charts are `≥ 0`
along the whole core, or `≤ 0` along the whole core.  The transversal of `c'` may be tangent to
the band of `c`, and may there be opposite to the transversal of `c`; so a band with two half
twists of opposite handedness is in the class of the band without them.

The proof goes through the side germ `(cN, a)` of `(c, a)`
(`Skein.KRel.IsTangleGerm.exists_sideGerm`), whose transversals point strictly to the sides
`ε i`: `(c, a)` and `(cN, a)` are in the same class by `Skein.KRel.framingHomotopic_sideGerm`,
`(cN, a)` and `(c', a')` by `Skein.KRel.framingHomotopic_of_sideGerm`.

## Main results

* `Skein.KRel.framingHomotopic_of_sideDet`: germs with the same cores whose side determinants
  have one sign along every closed core are framings in the same class.
* `Skein.KRel.framingHomotopic_of_sideDet_lift`, `Skein.KRel.thinIsotopic_of_sideDet_lift`: the
  same with the sign read, near every point of the closed cores, in any parametrisation which
  preserves the orientation; such germs have isotopic thin bands.
* `Skein.KRel.exists_lift_det_eq_zero`: where the transversal of the second band is tangent to
  the first band, a fibre chart is such a parametrisation, with determinant zero.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {X : Set S} {n m : ℕ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

/-- **Framings on one side of the bands are in the same class.**  Two germs of tangles of the
thickened surface with the same cores are framings in the same class as soon as, along every
closed core, the transversal of the second never points to the negative side of the band of the
first, or never to the positive side: for some `ε ≠ 0` the side determinants, read in the fibre
charts, satisfy `0 ≤ ε * sideDet ψ (c i) (c' i) s` along the whole core.  (Along the arcs the
transversals are asked not to be opposite.) -/
theorem framingHomotopic_of_sideDet (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c' a') (hcore : SameCores c c' a a')
    (hc : ∀ i, ∃ ε : ℝ, ε ≠ 0 ∧ ∀ s e ψ,
      IsFibreChart (thickenedOrientation o) (Prod.fst : S × ℝ → S) e ψ →
        c i (s, 0) ∈ range ψ → 0 ≤ ε * sideDet ψ (c i) (c' i) s)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α β : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (0, 1) → 0 < β) :
    FramingHomotopic I X c c' a a' := by
  choose ε hε hc using hc
  obtain ⟨cN, hgN, hcoreN, hN⟩ := hg.exists_sideGerm hE o ε hε
  have hint : ∀ i s, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (c i (s, 0)) := hg.closed.2.2.2.2
  have h1 : FramingHomotopic I X c cN a a :=
    framingHomotopic_sideGerm o hg hgN hcoreN fun i s => by
      obtain ⟨e, ψ, hψ, hsrc⟩ := isFibred_fst hE o (c i (s, 0)) (hint i s)
      have hx : c i (s, 0) ∈ range ψ := hψ.mem_range _ (hint i s) hsrc
      exact ⟨e, ψ, hψ, hx, fun h0 => by
        have := hN i s e ψ hψ hx
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this⟩
  exact h1.trans (framingHomotopic_of_sideGerm hE o hg hgN hg' hcoreN hcore ε hN hc ha)

/-- **Framings on one side of the bands, the side read in any oriented parametrisation.**  Two
germs of tangles of the thickened surface with the same cores are framings in the same class as
soon as, for every closed core, there is `ε ≠ 0` such that near every point `(s, 0)` of the
core the two bands are `φ ∘ σ` and `φ ∘ σ'` for a map `φ` of Euclidean space which is smooth
and preserves the orientation at the point of the core (a ball chart, say), with
`0 ≤ ε * det (∂σ/∂s, ∂σ/∂t, ∂σ'/∂t)` at `(s, 0)`. -/
theorem framingHomotopic_of_sideDet_lift (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S)
    (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c' a') (hcore : SameCores c c' a a')
    (hc : ∀ i, ∃ ε : ℝ, ε ≠ 0 ∧ ∀ s, ∃ (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
      (σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ φ (σ (s, 0)) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (thickenedOrientation o) φ (σ (s, 0)) ∧
      DifferentiableAt ℝ σ (s, 0) ∧ DifferentiableAt ℝ σ' (s, 0) ∧ σ' (s, 0) = σ (s, 0) ∧
      c i =ᶠ[𝓝 (s, 0)] (fun q => φ (σ q)) ∧ c' i =ᶠ[𝓝 (s, 0)] (fun q => φ (σ' q)) ∧
      0 ≤ ε * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), fderiv ℝ σ' (s, 0) (0, 1)])
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α β : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (0, 1) → 0 < β) :
    FramingHomotopic I X c c' a a' := by
  refine framingHomotopic_of_sideDet hE o hg hg' hcore (fun i => ?_) ha
  obtain ⟨ε, hε, h⟩ := hc i
  refine ⟨ε, hε, fun s e ψ hψ hx => ?_⟩
  obtain ⟨φ, σ, σ', hφ, hpres, hσ, hσ', hσσ', hci, hci', hdet⟩ := h s
  have hx' : φ (σ (s, 0)) ∈ range ψ := by
    have h0 : c i (s, 0) = φ (σ (s, 0)) := hci.self_of_nhds
    rw [← h0]
    exact hx
  obtain ⟨κ, hκ, hκeq⟩ := hψ.exists_sideDet_eq_mul_of_lift hφ hpres hσ hσ' hσσ' hci hci' hx'
  rw [hκeq, mul_left_comm]
  exact mul_nonneg hκ.le hdet

/-- **Framings on one side of the bands, read in oriented parametrisations, have isotopic thin
bands.** -/
theorem thinIsotopic_of_sideDet_lift {L : Type*} (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S)
    (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c' a') (hcore : SameCores c c' a a')
    (hc : ∀ i, ∃ ε : ℝ, ε ≠ 0 ∧ ∀ s, ∃ (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
      (σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ φ (σ (s, 0)) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (thickenedOrientation o) φ (σ (s, 0)) ∧
      DifferentiableAt ℝ σ (s, 0) ∧ DifferentiableAt ℝ σ' (s, 0) ∧ σ' (s, 0) = σ (s, 0) ∧
      c i =ᶠ[𝓝 (s, 0)] (fun q => φ (σ q)) ∧ c' i =ᶠ[𝓝 (s, 0)] (fun q => φ (σ' q)) ∧
      0 ≤ ε * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), fderiv ℝ σ' (s, 0) (0, 1)])
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α β : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (0, 1) → 0 < β) :
    ThinIsotopic I X L c c' a a' :=
  (framingHomotopic_of_sideDet_lift hE o hg hg' hcore hc ha).thinIsotopic

omit [T2Space S] in
/-- **A tangent transversal, read in a fibre chart.**  Let `g`, `g'` be two bands of the thickened
surface with the same core point at the parameter `s`, an interior point.  If the transversal
derivative of `g'` there is a combination of the velocity of the core and of the transversal
derivative of `g`, then read in a fibre chart `φ` at the core point the two bands are `φ ∘ σ`
and `φ ∘ σ'` with vanishing determinant of the partial derivatives. -/
theorem exists_lift_det_eq_zero (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {g g' : ℝ × ℝ → S × ℝ} {s : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ g (s, 0))
    (hg' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ g' (s, 0))
    (hint : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (g (s, 0))) (hcore : g' (s, 0) = g (s, 0))
    {α β : ℝ}
    (heq : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g' (s, 0) (0, 1) =
      α • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g (s, 0) (1, 0) +
        β • mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) g (s, 0) (0, 1)) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ φ (σ (s, 0)) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (thickenedOrientation o) φ (σ (s, 0)) ∧
      DifferentiableAt ℝ σ (s, 0) ∧ DifferentiableAt ℝ σ' (s, 0) ∧ σ' (s, 0) = σ (s, 0) ∧
      g =ᶠ[𝓝 (s, 0)] (fun q => φ (σ q)) ∧ g' =ᶠ[𝓝 (s, 0)] (fun q => φ (σ' q)) ∧
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), fderiv ℝ σ' (s, 0) (0, 1)] = 0 := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := isFibred_fst hE o (g (s, 0)) hint
  have hx : g (s, 0) ∈ range ψ := hψ.mem_range _ hint hsrc
  have hx' : g' (s, 0) ∈ range ψ := by
    rw [hcore]
    exact hx
  refine ⟨ψ, fun q => fibreInv ψ (g q), fun q => fibreInv ψ (g' q), hψ.contMDiff.contMDiffAt,
    hψ.preserves _, hψ.differentiableAt_fibreInv_comp hg hx,
    hψ.differentiableAt_fibreInv_comp hg' hx', congrArg (fibreInv ψ) hcore, ?_, ?_, ?_⟩
  · filter_upwards [hg.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hx)] with q hq
    exact (hψ.apply_fibreInv hq).symm
  · filter_upwards [hg'.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hx')] with q hq
    exact (hψ.apply_fibreInv hq).symm
  · have key : sideDet ψ g g' s = β * sideDet ψ g g s :=
      hψ.sideDet_eq_mul hg hg hg' hx (fun _ => rfl) hcore heq
    rw [sideDet_self, mul_zero] at key
    exact key

end Skein.KRel
