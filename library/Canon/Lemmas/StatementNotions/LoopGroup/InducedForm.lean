/-
The two-form that a loop group space with proper moment map induces on a holonomy manifold.
-/
import Canon.Geometry.Manifold.LoopGroup.HolonomyParts
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondencePieces
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceQuotient
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeRoundTrip

/-!
# The induced two-form of a holonomy manifold

On every holonomy manifold of a Hamiltonian loop group space with proper moment map exactly one
two-form pulls back to `σ + Ψ^* ϖ`, and it satisfies the axioms of a quasi-Hamiltonian space.

## Main results

* `StatementNotions.LoopGroup.exists_form_of_isHolonomyManifold`: on one holonomy manifold.
* `StatementNotions.LoopGroup.exists_isInducedForm`: on every part of any choice of parts.
-/

noncomputable section

open Set Filter Function LieGroup
open scoped Manifold ContDiff Topology

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- On any holonomy manifold of a loop group space with proper moment map one two-form, and no
other, pulls back to the form of the equivalence theorem, and it is quasi-Hamiltonian. -/
theorem exists_form_of_isHolonomyManifold (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (N : HamiltonianLoopSpace.{v} m s) (hN : IsProperMap N.momentMap) {d : ℕ} {M : Type v}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [MulAction G M] {Φ : M → G} {q : N.carrier → M}
    (hq : IsHolonomyManifold 𝓘(ℝ, N.Model) (𝓡 d) m N.form N.momentMap Φ q) :
    ∃ τ : (p : M) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ, IsQuasiHamiltonian (𝓡 d) m τ Φ ∧
      Manifold.pullback 𝓘(ℝ, N.Model) (𝓡 d) q τ =
        N.form + Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap
          (loopConnectionForm m) ∧
      ∀ τ' : (p : M) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ,
        Manifold.pullback 𝓘(ℝ, N.Model) (𝓡 d) q τ' =
          N.form + Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap
            (loopConnectionForm m) → τ' = τ := by
  have h := hq.isHamiltonian
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  let ev : SobolevLoop E G s →* G := SobolevLoop.evalHom (0 : AddCircle (1 : ℝ))
  let hol : LoopConnection E s → G := fun a => loopHolonomy a 1
  obtain ⟨U, sec, g, hcover⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  obtain ⟨c, hc, hcv⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  have hev : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ev 1 :=
    (SobolevLoop.contMDiff_evalHom 0).mdifferentiableAt (by simp)
  have hsm := h.contMDiffSMul
  have hQ := Manifold.isGaugeQuotient_of_submersion
    (Ω := SobolevLoop.basedSubgroup E G s) (hol := hol)
    hsm.contMDiff_smul h.contMDiff_momentMap hN
    (fun u _ z => h.momentMap_smul u z) hq.contMDiff hq.surjective hq.surjective_mfderiv
    hq.eq_iff hq.momentMap_eq
  refine isQuasiHamiltonian_gaugeQuotient (J := 𝓡 d) (c := c) (ev := ev) hQ hq.contMDiff
    hq.surjective_mfderiv hc (fun k => hcv k 0) (fun u z => hq.map_smul u z) hcover
    SobolevLoop.contMDiff_uncurry_gaugeAction hev (fun u hu => MonoidHom.mem_ker.1 hu) (map_one c)
    SobolevLoop.exists_basedCurve loopHolonomy_gaugeAction h.momentMap_smul hm h.isSmoothForm
    h.extDeriv_eq_zero h.pullback_smul h.eq_zero_of_forall (isSmoothForm_loopConnectionForm m)
    (extDeriv_loopConnectionForm m) (pullback_gaugeAction_loopConnectionForm m) (fun z ξ w => ?_)
  have hΨd : MDifferentiableAt 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap z :=
    (h.contMDiff_momentMap.mdifferentiable (by simp)) z
  have hgen := mfderiv_comp_apply_of_eq (g := N.momentMap)
    (f := fun u : SobolevLoop E G s => u • z) 1 hΨd (mdifferentiableAt_orbitMap z 1)
    (one_smul _ z) ξ
  rw [show N.momentMap ∘ (fun u : SobolevLoop E G s => u • z) = fun u => u • N.momentMap z from
    funext fun u => h.momentMap_smul u z] at hgen
  have hhd : MDifferentiableAt 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E) hol (N.momentMap z) :=
    (contMDiff_loopHolonomy.mdifferentiable (by simp)) _
  rw [Manifold.pullback_apply (I := 𝓘(ℝ, N.Model)) (I' := 𝓘(ℝ, LoopConnection E s))
    N.momentMap (loopConnectionForm m)]
  refine (congrArg₂ (· + ·) (h.apply_generatingVectorField ξ z w)
    ((congrArg (loopConnectionForm m (N.momentMap z)) (funext fun i => ?_)).trans
      (loopConnectionForm_generatingVector m (N.momentMap z)
        (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap z w) ξ))).trans ?_
  · fin_cases i
    · exact hgen.symm
    · rfl
  · rw [← add_assoc, add_neg_cancel, zero_add,
      Manifold.pullback_apply (I := 𝓘(ℝ, LoopConnection E s)) (I' := 𝓘(ℝ, E)) hol,
      Manifold.pullback_apply (I := 𝓘(ℝ, N.Model)) (I' := 𝓘(ℝ, E)) (hol ∘ N.momentMap),
      mfderiv_comp z hhd hΨd]
    congr 3

/-- For a proper moment map every part, of any choice of parts, has exactly one induced form, and
with it the part is quasi-Hamiltonian. -/
theorem exists_isInducedForm (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    {N : HamiltonianLoopSpace.{v} m s} (hN : IsProperMap N.momentMap) (P : HolonomyParts N)
    (d : ℕ) :
    ∃ τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ,
      P.IsInducedForm d τ ∧ IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d) ∧
        ∀ τ', P.IsInducedForm d τ' → τ' = τ :=
  (exists_form_of_isHolonomyManifold hm _
    (N.isProperMap_restrict hN P.pairwise_disjoint P.iSup_eq_top d)
    (P.isHolonomyManifold d)).elim fun τ h => ⟨τ, h.2.1, h.1, h.2.2⟩

end StatementNotions.LoopGroup

end
