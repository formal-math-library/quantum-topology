/-
Kernels with given values at one point.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.EquivariantKernel
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopFamily

/-!
# Kernels with given values at one point

An equivariant kernel on pairs of points of a bundle keeps its properties at pairs of points over
distinct points of the base when it is given other values at one point, carried along the fibre by
equivariance.

## Main definitions

* `StatementNotions.AxelrodSinger.withDiagonal`: the kernel with the new values.

## Main results

* `StatementNotions.AxelrodSinger.withDiagonal_self`, `withDiagonal_of_ne`: its values.
* `StatementNotions.AxelrodSinger.withDiagonal_equivariant`: it is equivariant.
* `StatementNotions.AxelrodSinger.isPropagatorKernel_congr`: a propagator kernel remains one.
* `StatementNotions.AxelrodSinger.exists_isLoopFamily`: a polar family with given values at one point.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Manifold Gauge Gauge.AxelrodSinger MeasureTheory
open Jacobi.ConfigurationPartition
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel)

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Values

variable {M : Type*} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

open Classical in
variable (I) in
/-- The kernel `L` with the value `σ` at one point in place of its own, carried along the fibre by
equivariance. -/
def withDiagonal (L : P.E → P.E → V [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (σ : P.E → V [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) (p q : P.E) :
    V [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  if P.proj p = P.proj q then
    (bilinearPrecomp (adjointMap I (sectionTranslation (Function.surjInv P.surjective_proj) p))
      (adjointMap I (sectionTranslation (Function.surjInv P.surjective_proj)
        q))).compContinuousAlternatingMap (σ (Function.surjInv P.surjective_proj (P.proj p)))
  else L p q

variable {L : P.E → P.E → V [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {σ : P.E → V [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The values over distinct points are those of the kernel. -/
theorem withDiagonal_of_ne {p q : P.E} (h : P.proj p ≠ P.proj q) :
    withDiagonal I L σ p q = L p q :=
  if_neg h

/-- The values along the fibres, seen from one point of each. -/
theorem withDiagonal_smul_surjInv (x : M) (a b : G) (v : Fin k → V) (ξ ζ : E) :
    withDiagonal I L σ (op a • Function.surjInv P.surjective_proj x)
        (op b • Function.surjInv P.surjective_proj x) v ξ ζ =
      σ (Function.surjInv P.surjective_proj x) v (LieGroup.adjoint I G a ξ)
        (LieGroup.adjoint I G b ζ) := by
  have hs : ∀ x, P.proj (Function.surjInv P.surjective_proj x) = x :=
    Function.surjInv_eq P.surjective_proj
  have hp : ∀ c : G, P.proj (op c • Function.surjInv P.surjective_proj x) = x := fun c =>
    (P.proj_smul _ _).trans (hs x)
  rw [withDiagonal, if_pos ((hp a).trans (hp b).symm), sectionTranslation_smul hs,
    sectionTranslation_smul hs, hp]
  rfl

/-- **The value at one point** is the given one. -/
theorem withDiagonal_self (hσ : ∀ (a : G) (p : P.E) (v : Fin k → V) (ξ ζ : E),
      σ (op a • p) v ξ ζ = σ p v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a ζ)) (p : P.E) :
    withDiagonal I L σ p p = σ p := by
  obtain ⟨a, ha⟩ := P.exists_smul_eq (Function.surjInv_eq P.surjective_proj (P.proj p))
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  have h := withDiagonal_smul_surjInv (I := I) (L := L) (σ := σ) (P.proj p) a a v ξ ζ
  rw [← hσ, ha] at h
  exact h

/-- **The kernel with the new values is equivariant.** -/
theorem withDiagonal_equivariant (hL : ∀ (a b : G) (p q : P.E) (v : Fin k → V) (ξ ζ : E),
      L (op a • p) (op b • q) v ξ ζ =
        L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (a b : G) (p q : P.E) (v : Fin k → V) (ξ ζ : E) :
    withDiagonal I L σ (op a • p) (op b • q) v ξ ζ =
      withDiagonal I L σ p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ) := by
  by_cases h : P.proj p = P.proj q
  · obtain ⟨a₀, ha⟩ := P.exists_smul_eq (Function.surjInv_eq P.surjective_proj (P.proj p))
    obtain ⟨b₀, hb⟩ := P.exists_smul_eq
      ((Function.surjInv_eq P.surjective_proj (P.proj p)).trans h)
    generalize P.proj p = x at ha hb
    rw [← ha, ← hb, smul_smul, smul_smul, ← op_mul, ← op_mul, withDiagonal_smul_surjInv]
    refine Eq.trans ?_ (withDiagonal_smul_surjInv x a₀ b₀ v _ _).symm
    exact congrArg₂ (fun s t => σ (Function.surjInv P.surjective_proj x) v s t)
      (LieGroup.adjoint_mul_apply I a₀ a ξ) (LieGroup.adjoint_mul_apply I b₀ b ζ)
  · rw [withDiagonal_of_ne h, withDiagonal_of_ne (by rwa [P.proj_smul, P.proj_smul])]
    exact hL a b p q v ξ ζ

end Values

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}

section Kernel

variable [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **A propagator kernel may be changed at pairs of points over one point**, as long as it stays
equivariant. -/
theorem isPropagatorKernel_congr (hL : IsPropagatorKernel Θ g o B L)
    (he : ∀ (a b : G) (p q : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (ξ ζ : E), L' (op a • p) (op b • q) v ξ ζ =
        L' p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (h : ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q) : IsPropagatorKernel Θ g o B L' := by
  refine ⟨hL.1, he, fun U W s t hs ht p₀ => (hL.2.2.1 U W s t hs ht p₀).congr fun y hy => ?_,
    fun k φ ψ η hφ hψ hl hη p ξ v q hq w hw => ?_⟩
  · obtain ⟨-, h1, h2, h3⟩ := hy
    simp only [Manifold.formInChartB, kernelSectionForm]
    rw [h _ _ (by rwa [(hs.2.2 _ h1).1, (ht.2.2 _ h2).1])]
  · obtain ⟨hi, hsum⟩ := hL.2.2.2 k φ ψ η hφ hψ hl hη p ξ v q hq w hw
    have hae : ∀ c : Fin 1 → M,
        Jacobi.Diagram.weightedIntegrand o (fun (y : Fin 1 → M) u =>
            kernelPairing L ψ p (q (y 0)) ξ v fun i => u (0, i)) (fun a b => w a b) c
          =ᵐ[volume.restrict (Jacobi.Diagram.configurationChartDomain c)]
        Jacobi.Diagram.weightedIntegrand o (fun (y : Fin 1 → M) u =>
            kernelPairing L' ψ p (q (y 0)) ξ v fun i => u (0, i)) (fun a b => w a b) c := fun c => by
      refine (ae_restrict_iff' (isOpen_configurationChartDomain c).measurableSet).2 ?_
      filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin 1 => (volume : Measure E₃)) (0 : Fin 1)
        (extChartAt (𝓡 3) (c 0) (P.proj p))] with y hy hyc
      have hne : P.proj p ≠ P.proj (q ((extChartAt (𝓡 3) (c 0)).symm (y 0))) := fun he => hy (by
        rw [he, hq, (extChartAt (𝓡 3) (c 0)).right_inv (hyc.1 0)])
      simp only [Jacobi.Diagram.weightedIntegrand, kernelPairing, h _ _ hne]
    exact ⟨fun c => (hi c).congr_fun_ae (hae c),
      (finsum_congr fun c => (integral_congr_ae (hae c)).symm).trans hsum⟩

end Kernel

section Family

variable [T2Space M]
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω Ω' : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **A polar family may be changed at pairs of points over one point**, as long as it stays
equivariant. -/
theorem isPolarFamily_congr (hΩ : IsPolarFamily Θ B τ α Ω ρ)
    (he : ∀ (t : ℝ) (a b : G) (p q : P.E)
      (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      Ω' t (op a • p) (op b • q) v ξ ζ =
        Ω' t p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (h : ∀ t p q, P.proj p ≠ P.proj q → Ω' t p q = Ω t p q) : IsPolarFamily Θ B τ α Ω' ρ where
  equivariant := he
  smooth U W s t hs ht p₀ := (hΩ.smooth U W s t hs ht p₀).congr fun y hy => by
    obtain ⟨-, h1, h2, h3⟩ := hy
    simp only [Manifold.formInChartB, familySectionForm]
    rw [h _ _ _ (by rwa [(hs.2.2 _ h1).1, (ht.2.2 _ h2).1])]
  closed U W s t hs ht z h1 h2 h3 := by
    refine (extDeriv_congr_of_eqOn (η' := familySectionForm Ω s t)
      (U := {z : ℝ × (M × M) | z.2.1 ∈ U ∧ z.2.2 ∈ W ∧ z.2.1 ≠ z.2.2}) ?_ (fun w hw => ?_)
      ⟨h1, h2, h3⟩).trans (hΩ.closed U W s t hs ht z h1 h2 h3)
    · exact (hs.1.preimage (continuous_fst.comp continuous_snd)).inter
        ((ht.1.preimage (continuous_snd.comp continuous_snd)).inter
          (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
    · exact h _ _ _ (by rw [(hs.2.2 _ hw.1).1, (ht.2.2 _ hw.2.1).1]; exact hw.2.2)
  antisymm t p q hpq v ξ ζ := by
    rw [h t p q hpq, h t q p hpq.symm]
    exact hΩ.antisymm t p q hpq v ξ ζ
  equivariant_rho := hΩ.equivariant_rho
  antisymm_rho := hΩ.antisymm_rho
  zero_contraction := hΩ.zero_contraction
  boundary x₀ U s hs ξ ζ := by
    obtain ⟨F, hF, hF1, hF2⟩ := hΩ.boundary x₀ U s hs ξ ζ
    refine ⟨F, hF, fun q hq hpos => (hF1 q hq hpos).trans ?_, hF2⟩
    refine pullback_apply_congr (f := fun w : ℝ × PolarSpace => (w.1, chartPair x₀ w.2)) ?_
    refine congrArg (componentAt ξ ζ).compContinuousAlternatingMap (h _ _ _ ?_).symm
    rw [(hs.2.2 _ hq.2.2.1).1, (hs.2.2 _ hq.2.2.2.1).1]
    exact chartPair_ne hq hpos.ne'

/-- **A polar family with given values at one point**: a family whose negative is a polar family
for the negative inner product takes the value of its diagonal part at one point, once it is changed
at pairs of points over one point. -/
theorem exists_isLoopFamily [FiniteDimensional ℝ E] (h : IsPolarFamily Θ (-B) τ α (-Ω) (-ρ)) :
    ∃ Ω', IsLoopFamily Θ B τ α Ω' ρ ∧ ∀ t p q, P.proj p ≠ P.proj q → Ω' t p q = Ω t p q := by
  set κ : ℝ × E₃ × E₃ →L[ℝ] ℝ × E₃ := (ContinuousLinearMap.fst ℝ ℝ (E₃ × E₃)).prod
    ((ContinuousLinearMap.fst ℝ E₃ E₃).comp (ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃)))
  have hσ : ∀ (t : ℝ) (a : G) (p : P.E) (v : Fin 2 → ℝ × E₃ × E₃) (ξ ζ : E),
      (ρ (t, op a • p)).compContinuousLinearMap κ v ξ ζ =
        (ρ (t, p)).compContinuousLinearMap κ v (LieGroup.adjoint I G a ξ)
          (LieGroup.adjoint I G a ζ) := fun t a p v ξ ζ =>
    neg_injective (h.equivariant_rho t a p (fun i => κ (v i)) ξ ζ)
  have hΩ : ∀ (t : ℝ) (a b : G) (p q : P.E) (v : Fin 2 → ℝ × E₃ × E₃) (ξ ζ : E),
      Ω t (op a • p) (op b • q) v ξ ζ =
        Ω t p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ) := fun t a b p q v ξ ζ =>
    neg_injective (h.equivariant t a b p q v ξ ζ)
  refine ⟨fun t => withDiagonal I (Ω t) fun p => (ρ (t, p)).compContinuousLinearMap κ,
    ⟨isPolarFamily_congr h (fun t a b p q v ξ ζ => ?_) fun t p q hne => ?_, fun t p v ξ ζ => ?_⟩,
    fun t p q hne => withDiagonal_of_ne hne⟩
  · exact congrArg Neg.neg (withDiagonal_equivariant (hΩ t) a b p q v ξ ζ)
  · exact congrArg Neg.neg (withDiagonal_of_ne hne)
  · show withDiagonal I (Ω t) _ p p _ ξ ζ = _
    rw [withDiagonal_self (hσ t)]
    rfl

end Family

end StatementNotions.AxelrodSinger

end
