/-
Weighted signatures of topological actions on closed four-manifolds.
-/
import Canon.Lemmas.CassonGordon.Signature.Cut
import Canon.Lemmas.TopologicalTheories.CG.Locality.TwistedSignature
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Topological actions on four-manifolds

A finite commutative group acting continuously on a closed topological manifold keeps a metric.
So the comparison of the signatures at a character and at its twist needs neither a metric nor
smoothness, and for a free action all characters see the same signature.

## Main results

* `FarTopology.CG.exists_invariant_metric`.
* `FarTopology.CG.mult_mul_signatureOn_weighted_sub_of_chart`: twisting without a chosen metric.
* `FarTopology.CG.card_mul_signatureOn_weighted_of_free`: free topological actions.
-/

open Function Topology AlgebraicTopology MonoidAlgebra
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.CG

variable {G : Type} [CommGroup G] [Fintype G] {M : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]

omit [CommGroup G] [Fintype G] [MulAction G M] [ContinuousConstSMul G M] in
/-- A closed topological manifold is metrisable. -/
theorem metrizableSpace_of_isOrientation {n : ℕ} {O : singularChain M n → M → Prop}
    (hO : IsOrientation O) : TopologicalSpace.MetrizableSpace M := by
  choose e he _ using hO
  let C : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := Set.range e, chartAt := e, mem_chart_source := he,
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  infer_instance

/-- **A finite group acting continuously keeps a metric of the topology.** -/
theorem exists_invariant_metric [TopologicalSpace.MetrizableSpace M] :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› ∧
      ∀ (g : G) (x y : M), m.dist (g • x) (g • y) = m.dist x y := by
  classical
  let m₀ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let f : M → G → M := fun x g => g • x
  have hf : Continuous f := continuous_pi fun g => continuous_const_smul g
  have hinj : Injective f := fun x y h => by simpa [f] using congrFun h 1
  have hemb : IsEmbedding f := (hf.isClosedEmbedding hinj).isEmbedding
  refine ⟨@IsEmbedding.comapMetricSpace M (G → M) _ _ f hemb, rfl, fun g x y => ?_⟩
  have key : ∀ (h : G) (a b : M), dist (f (h • a)) (f (h • b)) ≤ dist (f a) (f b) := fun h a b =>
    (dist_pi_le_iff dist_nonneg).2 fun k => by
      simpa [f, mul_smul] using dist_le_pi_dist (f a) (f b) (k * h)
  refine le_antisymm (key g x y) ?_
  have h := key g⁻¹ (g • x) (g • y)
  rwa [inv_smul_smul, inv_smul_smul] at h

variable {O : singularChain M 4 → M → Prop}

/-- **Twisting a character by one trivial on the isotropy groups, for a continuous action.** -/
theorem mult_mul_signatureOn_weighted_sub_of_chart (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (η : G →* Circle) (hη : ∀ (g : G) (x : M), g • x = x → η g = 1) (χ : G →* Circle)
    {q q' : MonoidAlgebra ℚ G} (he : q.mapDomain (·⁻¹) = q) (he' : q'.mapDomain (·⁻¹) = q')
    (hq : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ G U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χ τ 1))
    (hq' : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ G U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q'))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart (χ * η) τ 1)) :
    let B := Oriented.selfPairing hO (k := 2) rfl
    let ρ := cohomologyRep G M 2
    (eigenMultiplicity (χ * η) 1 : ℤ) * ((B.weighted ρ q).signatureOn ⊤ - B.signatureOn ⊤) =
      (eigenMultiplicity χ 1 : ℤ) * ((B.weighted ρ q').signatureOn ⊤ - B.signatureOn ⊤) := by
  have := metrizableSpace_of_isOrientation hO
  obtain ⟨m, htop, hinv⟩ := exists_invariant_metric (G := G) (M := M)
  subst htop
  let _ := m
  have : IsIsometricSMul G M := ⟨fun g => Isometry.of_dist_eq (hinv g)⟩
  exact mult_mul_signatureOn_weighted_sub hO hg η hη χ he he' hq hq'

/-- The signature of a free action at a power of a character is that of the trivial one. -/
theorem signatureOn_eigenPart_of_free (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) (χ : G →* Circle)
    {σ : Representation ℝ G (TensorProduct ℚ ℝ (singularCohomologyB ℚ M ℚ 2))}
    (hσ : ∀ g (r : ℝ) x, σ g (TensorProduct.tmul ℚ r x) =
      TensorProduct.tmul ℚ r (cohomologyRep G M 2 g x)) (i : ℕ) :
    ((Oriented.selfPairing hO (k := 2) rfl).baseChange ℝ).signatureOn
        (LinearMap.BilinForm.eigenPart χ σ i) =
      (eigenMultiplicity χ i : ℤ) *
        ((Oriented.selfPairing hO (k := 2) rfl).baseChange ℝ).signatureOn
          (LinearMap.BilinForm.eigenPart χ σ 0) := by
  classical
  have := metrizableSpace_of_isOrientation hO
  obtain ⟨m, htop, hinv⟩ := exists_invariant_metric (G := G) (M := M)
  subst htop
  let _ := m
  have : IsIsometricSMul G M := ⟨fun g => Isometry.of_dist_eq (hinv g)⟩
  have hpow : ∀ j : ℕ, LinearMap.BilinForm.eigenPart (χ ^ j) σ 1 =
      LinearMap.BilinForm.eigenPart χ σ j ∧
        eigenMultiplicity (χ ^ j) 1 = eigenMultiplicity χ j := fun j => by
    have hm : eigenMultiplicity (χ ^ j) 1 = eigenMultiplicity χ j := by
      have hj : ∀ g, ((χ ^ j) g : ℂ) ^ (2 * 1) = (χ g : ℂ) ^ (2 * j) := fun g => by
        rw [MonoidHom.pow_apply, Circle.coe_pow, mul_one, ← pow_mul, mul_comm]
      simp only [eigenMultiplicity, hj]
    refine ⟨?_, hm⟩
    rw [LinearMap.BilinForm.eigenPart, LinearMap.BilinForm.eigenPart]
    congr 2
    ext g
    simp [coeff_eigenIdempotent, hm, Circle.coe_pow]
  have h := mult_mul_signatureOn_eigenPart hO hg (χ ^ i)
    (fun g x hx => by rw [hfree g x hx, map_one]) hσ 1
  obtain ⟨h0, m0⟩ := hpow 0
  rw [pow_zero] at h0 m0
  rw [one_mul, (hpow i).1, (hpow i).2, h0, m0, eigenMultiplicity_zero, Nat.cast_one, one_mul] at h
  exact h.symm

/-- **All weights see the same signature for a free topological action**: the order of the group
times a weighted signature is the circulant signature of the weight times the signature. -/
theorem card_mul_signatureOn_weighted_of_free {χ : G →* Circle} (hχ : Injective χ)
    (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1)
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w) :
    (Fintype.card G : ℤ) *
        ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G M 2) w).signatureOn ⊤ =
      (circulantForm w).signatureOn ⊤ *
        (Oriented.selfPairing hO (k := 2) rfl).signatureOn ⊤ := by
  classical
  set B := Oriented.selfPairing hO (k := 2) rfl
  have := Oriented.finiteDimensional_middle hO (by norm_num) (show 2 + 2 = 4 from rfl)
  obtain ⟨σ, hCs, hCσ, hσ, hweight⟩ := LinearMap.BilinForm.exists_realification (B := B)
    (ρ := cohomologyRep G M 2) (Oriented.selfPairing_isSymm hO rfl even_two)
    fun g => Oriented.selfPairing_cohomologyRep hO hg rfl g
  set σ₀ := (B.baseChange ℝ).signatureOn (LinearMap.BilinForm.eigenPart χ σ 0)
  have main : ∀ q : MonoidAlgebra ℚ G, q.mapDomain (·⁻¹) = q →
      (B.weighted (cohomologyRep G M 2) q).signatureOn ⊤ =
        (circulantForm q).signatureOn ⊤ * σ₀ := fun q hq => by
    have hqR : (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q).mapDomain (·⁻¹) =
        MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q := by
      ext g
      show Finsupp.mapDomain (·⁻¹) _ g = _
      conv_lhs => rw [← inv_inv g]
      rw [Finsupp.mapDomain_apply inv_injective]
      have h : q.coeff g⁻¹ = q.coeff g := by
        conv_lhs => rw [← hq]
        exact Finsupp.mapDomain_apply inv_injective q.coeff g
      simp [h]
    set qR := MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q
    let s : MonoidAlgebra ℝ G → ℤ := fun P => if h : ∃ i, eigenIdempotent χ i = P then
      ((SignType.sign (fourierValue χ qR h.choose) : SignType) : ℤ) else 0
    have hs : ∀ i, s (eigenIdempotent χ i) =
        ((SignType.sign (fourierValue χ qR i) : SignType) : ℤ) := fun i => by
      have h : ∃ j, eigenIdempotent χ j = eigenIdempotent χ i := ⟨i, rfl⟩
      simp only [s, dif_pos h,
        LinearMap.BilinForm.fourierValue_congr χ hqR h.choose_spec]
    let mult : MonoidAlgebra ℝ G → ℕ := fun P => if h : ∃ i, eigenIdempotent χ i = P then
      eigenMultiplicity χ h.choose else 0
    have hmult : ∀ i, mult (eigenIdempotent χ i) = eigenMultiplicity χ i := fun i => by
      have h : ∃ j, eigenIdempotent χ j = eigenIdempotent χ i := ⟨i, rfl⟩
      simp only [mult, dif_pos h, LinearMap.BilinForm.eigenMultiplicity_congr χ h.choose_spec]
    rw [hweight q hq, LinearMap.BilinForm.signatureOn_weighted_eq_sum χ hχ hCs hCσ hqR s hs,
      LinearMap.BilinForm.signatureOn_circulantForm_eq_sum χ hχ hq s hs mult hmult,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨i, -, rfl⟩ := LinearMap.BilinForm.exists_eigenIdempotent_eq χ hP
    rw [hmult, mul_assoc]
    exact congrArg _ (signatureOn_eigenPart_of_free hO hg hfree χ hσ i)
  have hone := main 1 (by simp [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single])
  rw [LinearMap.BilinForm.weighted_one, signatureOn_circulantForm_one] at hone
  rw [main w hw, hone]
  ring

end FarTopology.CG

end
