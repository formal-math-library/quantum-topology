import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoefficientMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.DeformedEnds
import Canon.Other.Proofs.Manifold.DehnSurgeryCoefficient

/-!
# Deformed structures with given surgery coefficients

Cusp data can be read in translates of its frames. A deformation family over a ball of parameters
gives along each radius a deformation of the complete structure, and at its end the coefficient of
the parameter. A neighbourhood of `(∞, …, ∞)` contains the tuples of primitive coefficients that
avoid finitely many pairs at each torus.

## Main results

* `Canon.IsCuspData.conj`
* `Canon.DeformedEnd.IsDeformationFamily.admitsDeformedStructure`
* `Canon.exists_finset_forall_toReal_mem`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups OnePoint unitInterval

namespace Canon

open UpperHalfSpace3

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- Cusp data in the frames moved by the elements `δ i`, which act by the matrices `A i`. -/
theorem IsCuspData.conj (hD : IsCuspData Γ g h m l τ) (δ : ι → Γ) (A : ι → SL(2, ℂ))
    (hA : ∀ i (p : UpperHalfSpace3), δ i • p = A i • p) :
    IsCuspData Γ (fun i => A i * g i) h (fun i => δ i * m i * (δ i)⁻¹)
      (fun i => δ i * l i * (δ i)⁻¹) τ := by
  have hframe : ∀ i (p : UpperHalfSpace3), (A i * g i) • p = δ i • g i • p := fun i p => by
    rw [mul_smul, hA]
  have hinv : ∀ i (p : UpperHalfSpace3), (A i * g i)⁻¹ • p = (g i)⁻¹ • (δ i)⁻¹ • p := fun i p => by
    rw [inv_smul_eq_iff, hframe, smul_inv_smul, smul_inv_smul]
  exact {
    properlyDiscontinuous := hD.properlyDiscontinuous
    eq_one_of_smul_eq := hD.eq_one_of_smul_eq
    height_pos := hD.height_pos
    tau_im_ne_zero := hD.tau_im_ne_zero
    meridian_smul := fun i p => by
      rw [hframe, hframe, mul_smul, mul_smul, inv_smul_smul, hD.meridian_smul]
    longitude_smul := fun i p => by
      rw [hframe, hframe, mul_smul, mul_smul, inv_smul_smul, hD.longitude_smul]
    eq_of_height_le := fun i j γ p hi hj => by
      rw [hinv] at hi hj
      obtain ⟨rfl, a, b, hab⟩ := hD.eq_of_height_le i j ((δ j)⁻¹ * γ * δ i) ((δ i)⁻¹ • p) hi
        (by rwa [mul_smul, mul_smul, smul_inv_smul])
      refine ⟨rfl, a, b, ?_⟩
      rw [conj_zpow, conj_zpow]
      calc γ = δ i * ((δ i)⁻¹ * γ * δ i) * (δ i)⁻¹ := by group
        _ = δ i * (m i ^ a * l i ^ b) * (δ i)⁻¹ := by rw [hab]
        _ = _ := by group
    exists_isCompact := by
      obtain ⟨K, hK, hKcov⟩ := hD.exists_isCompact
      refine ⟨K, hK, fun p => ?_⟩
      obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hKcov p
      · exact ⟨γ, .inl hγ⟩
      · refine ⟨δ i * γ, .inr ⟨i, ?_⟩⟩
        rwa [hinv, mul_smul, inv_smul_smul] }

/-- Frames moved by elements of the group have the same regions at the tori. -/
theorem cuspRegion_image_conj {M : Type*} [TopologicalSpace M] {W : Set M} {e : ι → Torus → M}
    {φ : W ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {δ : ι → Γ} {A : ι → SL(2, ℂ)}
    (hA : ∀ i (p : UpperHalfSpace3), δ i • p = A i • p) (S : ι → Set UpperHalfSpace3) (i : ι) :
    cuspRegion e φ (fun j => (fun p => (A j * g j) • p) '' S j) i =
      cuspRegion e φ (fun j => (fun p => g j • p) '' S j) i := by
  unfold cuspRegion
  simp only [image_image, mul_smul, ← hA]
  congr 4
  funext p
  exact Quotient.sound' (MulAction.orbitRel_apply.2 ⟨δ i, rfl⟩)

/-- A neighbourhood of `(∞, …, ∞)` contains every tuple of primitive coefficients that avoids
finitely many pairs at each torus. -/
theorem exists_finset_forall_toReal_mem [Finite ι] {W : Set (ι → OnePoint (ℝ × ℝ))}
    (hW : W ∈ 𝓝 (fun _ : ι => (∞ : OnePoint (ℝ × ℝ)))) :
    ∃ E : ι → Finset (ℤ × ℤ), ∀ d : ι → PrimitiveSurgeryCoefficient,
      (∀ i pq, d i = some pq → pq.1 ∉ E i) → (fun i => (d i).toReal) ∈ W := by
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨_, t, ht, htW⟩ := hW
  choose K hK hKt using fun i => (OnePoint.hasBasis_nhds_infty (X := ℝ × ℝ)).mem_iff.1 (ht i)
  have hfin : ∀ i, {pq : ℤ × ℤ | ((pq.1 : ℝ), (pq.2 : ℝ)) ∈ K i}.Finite := fun i => by
    have hemb : IsClosedEmbedding fun pq : ℤ × ℤ => ((pq.1 : ℝ), (pq.2 : ℝ)) :=
      Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real
    exact (hemb.isCompact_preimage (hK i).2).finite_of_discrete
  refine ⟨fun i => (hfin i).toFinset, fun d hd => htW fun i _ => hKt i ?_⟩
  match hdi : d i with
  | none => exact .inr rfl
  | some pq =>
    refine .inl ⟨_, fun hmem => hd i pq hdi ((hfin i).mem_toFinset.2 hmem), ?_⟩
    simp [PrimitiveSurgeryCoefficient.toReal]

namespace DeformedEnd

open LatticeCusp CoefficientMap

variable {H : ι → ℝ} {U U' : Set (ι → ℂ)} {F : (ι → ℂ) → HyperbolicDevelopingPair Γ}
  {k : (ι → ℂ) → ι → SL(2, ℂ)} {T : (ι → ℂ) → ι → ℂ} {M : Type*} [TopologicalSpace M] {W : Set M}
  {e : ι → Torus → M} {φ : W ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

/-- A deformation family restricts to smaller open sets around the complete structure. -/
theorem IsDeformationFamily.mono (hF : IsDeformationFamily g τ H U F k T) (hU' : IsOpen U')
    (h0 : (0 : ι → ℂ) ∈ U') (hsub : U' ⊆ U) : IsDeformationFamily g τ H U' F k T where
  isOpen := hU'
  zero_mem := h0
  developingMap_zero := hF.developingMap_zero
  continuousOn := hF.continuousOn.mono (prod_mono hsub le_rfl)
  continuousOn_conjugator i a b := (hF.continuousOn_conjugator i a b).mono hsub
  continuousOn_modulus := hF.continuousOn_modulus.mono hsub
  modulus_zero := hF.modulus_zero
  modulus_im_ne_zero u hu := hF.modulus_im_ne_zero u (hsub hu)
  developingMap_eq u hu := hF.developingMap_eq u (hsub hu)

/-- A member of a deformation family has at each torus the coefficient of its parameter. -/
theorem IsDeformationFamily.hasSurgeryCoefficient_coefficient
    (hF : IsDeformationFamily g τ H U F k T) (hD : IsCuspData Γ g h m l τ) {u : ι → ℂ}
    (hu : u ∈ U) {i : ι}
    (hnhds : ∀ t : ℝ, cuspRegion e φ (fun j => (fun p => g j • p) '' {p | t < p.height}) i ∈
      𝓝ˢ (range (e i))) :
    HasSurgeryCoefficient e φ (F u) i (m i) (l i) (u i) (u i * T u i)
      (coefficient (T u i) (u i)) := by
  refine hF.hasSurgeryCoefficient hD hu hnhds ?_
  by_cases hui : u i = 0
  · exact .inl ⟨hui, by rw [hui, coefficient_zero]⟩
  · exact .inr ⟨_, coefficient_of_ne_zero _ hui,
      (realCoords_eq_iff (hF.modulus_im_ne_zero u hu i) hui _ _).2 rfl⟩

/-- The coefficients of a deformation family over a ball are realised by deformed structures, if
those of primitive coefficients have completions. -/
theorem IsDeformationFamily.admitsDeformedStructure [Fintype ι] {M : Type} [TopologicalSpace M]
    {W : Set M} {e : ι → Torus → M} {φ : W ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {ε : ℝ}
    (hF : IsDeformationFamily g τ H (ball 0 ε) F k T) (hD : IsCuspData Γ g h m l τ)
    (hnhds : ∀ (i : ι) (t : ℝ), cuspRegion e φ (fun j => (fun p => g j • p) '' {p | t < p.height}) i
      ∈ 𝓝ˢ (range (e i)))
    (hper : ∀ i, IsPeripheralPair e φ i (m i) (l i))
    (hlen : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ i,
      HasComplexLengths ((F u).holonomy (m i)) ((F u).holonomy (l i)) (u i) (u i * T u i))
    {u : ι → ℂ} (hu : u ∈ ball (0 : ι → ℂ) ε)
    (hcompl : ∀ d : ι → PrimitiveSurgeryCoefficient,
      (∀ i, coefficient (T u i) (u i) = (d i).toReal) →
      ∃ (N : Type) (_ : TopologicalSpace N) (j : C(M, N))
        (f : {i : ι // (d i).isSome} → SolidTorus → N) (κ : C(W, N)),
        IsDehnFillingBy (fun i : {i : ι // (d i).isSome} => e i.1)
          (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) j f ∧
        IsCompletedBy φ (F u) κ ∧
        (j.restrict W).HomotopicWith κ fun g => Set.range g ⊆ Set.range κ) :
    AdmitsDeformedStructure e φ fun i => coefficient (T u i) (u i) := by
  have hray : ∀ t : I, (t : ℝ) • u ∈ ball (0 : ι → ℂ) ε := fun t =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt
      (by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) t.2.2)
      (mem_ball_zero_iff.1 hu))
  have hc : Continuous fun t : I => (t : ℝ) • u := continuous_subtype_val.smul continuous_const
  have hT : ∀ i, Continuous fun t : I => T ((t : ℝ) • u) i := fun i =>
    (continuous_apply i).comp (hF.continuousOn_modulus.comp_continuous hc hray)
  refine ⟨fun t => F ((t : ℝ) • u), ⟨?_, ?_⟩, fun i => ?_, fun d hd => ?_⟩
  · exact hF.continuousOn.comp_continuous
      (f := fun x : I × UpperHalfSpace3 => ((x.1 : ℝ) • u, x.2))
      ((hc.comp continuous_fst).prodMk continuous_snd) fun x => ⟨hray x.1, trivial⟩
  · simpa using hF.developingMap_zero
  · refine ⟨m i, l i, ⟨fun t : I => (((t : ℝ) • u) i, ((t : ℝ) • u) i * T ((t : ℝ) • u) i),
      ((continuous_apply i).comp hc).prodMk (((continuous_apply i).comp hc).mul (hT i))⟩,
      hper i, by simp, fun t => hlen _ (hray t) i, ?_⟩
    simpa using hF.hasSurgeryCoefficient_coefficient hD hu (hnhds i)
  · simpa using hcompl d hd

end DeformedEnd

end Canon

end
