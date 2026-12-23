/-
Floer cohomology for a potential on the fibres is that for the flat form.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.ComplexCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedStabilisation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Potential
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Continuation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SameImage
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FiniteStrips

/-!
# Floer cohomology for a potential and for the flat form

On the fibres of the slice two graded submanifolds that are exact for a potential, and are linked to
the Lagrangian submanifolds of flat data for a braid, have the Floer cohomology of these data, over
the field with two elements and, with signs, over every commutative ring.

## Main results

* `KahlerPotential.FloerData.compare`
-/

open EmbeddedKahler Function HeegaardFloer Set SeidelSmith SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff Manifold

/-- **Structures that the form of a potential tames** are tamed on every other manifold with the
same image. -/
theorem SeidelSmith.IsTamedFor.exists_model {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace M']
    [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M'] {ι : M → E} {ι' : M' → E}
    (hι : IsKahlerEmbedding (d := d) ι) (hι' : IsKahlerEmbedding (d := d) ι')
    (hr : range ι = range ι') {Φ : E → ℝ} {K' : Set M'} (hK' : IsCompact K')
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'} (hJ' : IsTamedFor ι' Φ K' J') :
    ∃ (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
      (K : Set M), (∀ p, ι' (e p) = ι p) ∧ IsCompact K ∧ IsTamedFor ι Φ K J ∧
        IntertwinesOn e univ J J' :=
  let ⟨e, J, K, he, hK, hJJ', hJ, hpos, hstd⟩ := SeidelSmith.exists_model hι hι' hr hK'
    hJ'.isAlmostComplexPath hJ'.eq_complexStructure (Ω := kahlerFormOf Φ) hJ'.pos
  ⟨e, J, K, he, hK, ⟨hJ, hpos, hstd⟩, hJJ'⟩

/-- The rigid strips of a pair for a potential are finite in number. -/
theorem SeidelSmith.IsPotentialPair.finite_rigidStrips {E X : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d n : ℕ} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    {ι : X → E} {Ψ : E → ℝ} {L₀ L₁ : Set E} {a₀ a₁ : E → ℝ}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg : X → ℤ}
    (h : IsPotentialPair n η Ψ L₀ a₀ L₁ a₁ ι J deg) : ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁,
      ∀ y ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, (rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y).Finite :=
  let ⟨_, hC, hJ⟩ := h.isTamedFor
  hJ.finite_rigidStrips hC h.isKahlerEmbedding h.contDiff h.levi_pos h.isSubmanifold_fst
    h.isSubmanifold_snd h.subset_fst h.subset_snd (isCompact_of_isSpherePower h.isSpherePower_fst)
    (isCompact_of_isSpherePower h.isSpherePower_snd) h.isExactFor_fst h.isExactFor_snd h.inf_eq_bot
    h.hasIndices

namespace KahlerPotential.FloerData

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d n : ℕ} {Φ : E → ℝ}
  {Y L₀ L₁ : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ b : E → ℝ}
  (F : KahlerPotential.FloerData Φ Y η L₀ θ₀ L₁ θ₁)

/-- **The same discs in a complex manifold.**  Floer data for products of spheres are carried by a
diffeomorphism from a complex manifold, where they are a pair for a potential. -/
theorem exists_isPotentialPair (hd : d = 2 * n) (h₀ : IsSpherePower n L₀)
    (h₁ : IsSpherePower n (F.flow 1 '' L₁)) (hb : IsGrading η (F.flow 1 '' L₁) b)
    (hbF : ∀ y ∈ L₁, b (F.flow 1 y) = F.grading y 1) {deg : F.M → ℤ}
    (hdeg : ∀ (x : F.Generator) (k : ℤ), F.HasDegree x k ↔ deg x.1 = k) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (Fin d → ℂ) N)
      (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω N)
      (e : N ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ F.M) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) N)
      (Ψ : E → ℝ), IntertwinesOn e univ J F.J ∧
        IsPotentialPair n η Ψ L₀ θ₀ (F.flow 1 '' L₁) b (F.ι ∘ e) J (deg ∘ e) := by
  have hL := F.isCompactExactLagrangian_fst
  have := hL.isSymplecticSubmanifold.finiteDimensional
  have hΦ := F.isKahlerPotential
  have hι := F.isRegularPath.1.2.2.2
  obtain ⟨hc, hY, hs, he, -⟩ := F.exists_isGrading
  obtain ⟨C, hC, hJ⟩ := F.isRegularPath.1.exists_isTamedFor hΦ.contDiff
  obtain ⟨N, _, _, _, κ, hκ, hr⟩ := FurtherNotions.KahlerFloer.exists_isKahlerEmbedding_complex hι
  obtain ⟨e, J, K, heκ, hK, hJ', hJF⟩ := hJ.exists_model hκ hι hr hC
  obtain rfl : F.ι ∘ e = κ := funext heκ
  have hr' := hr.trans F.range_eq
  have hreg : IsRegularFor J (e ⁻¹' F.firstSet) (e ⁻¹' F.secondSet) := by
    refine isRegularFor_of_image e isOpen_univ hJF hJ'.isAlmostComplexPath F.isRegularPath.1.1
      (fun _ _ _ _ _ _ _ _ => trivial) ?_
    have he : Surjective e := e.surjective
    rw [he.image_preimage, he.image_preimage]
    exact F.isRegularPath.2.2
  obtain ⟨Ψ, hΨ⟩ := SeidelSmith.exists_isPotentialPair hd hκ (hr'.symm ▸ F.isVolumeFormOn)
    hΦ.contDiff (fun y _ v _ hv => hΦ.levi_pos y hv) (hL.subset.trans_eq hr'.symm)
    (hY.trans_eq hr'.symm) (hL.isSubmanifold_of_isGrading F.isGrading_fst) hs hL.isCompact hc
    hL.isExactFor he F.isGrading_fst hb h₀ h₁ F.isRegularPath.2.1 hK hJ' hreg (deg := deg ∘ e)
    fun x hx => by
      obtain ⟨y, hy, hyx, h⟩ := (hdeg ⟨e x, hx⟩ _).2 rfl
      rw [← hbF y hy, hyx] at h
      rw [hr']
      exact h
  exact ⟨N, _, _, ‹_›, e, J, Ψ, hJF, hΨ⟩

end General

variable {n : ℕ} {Φ : Slice n → ℝ} {L₀ L₁ : Set (Slice n)} {θ₀ θ₁ : Slice n → ℝ}

/-- The isotopy of Floer data on a fibre links the second submanifold to its image. -/
theorem exists_linkedAlong {μ : Fin (2 * n) → ℂ}
    (F : KahlerPotential.FloerData Φ (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁)
    {x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} (hμ : IsConfigurationOf μ x) :
    ∃ b, (∀ y ∈ L₁, b (F.flow 1 y) = F.grading y 1) ∧
      LinkedAlong (.refl x) L₁ θ₁ (F.flow 1 '' L₁) b := by
  have hL := F.isCompactExactLagrangian_snd
  have hΦ := F.isKahlerPotential
  obtain ⟨-, -, -, -, b, -, hb⟩ := F.exists_isGrading
  obtain ⟨f, hf, hfF⟩ := F.isHamiltonianFlow.1.exists_isPotentialPath hL.isCompact hL.subset
    (hL.isSubmanifold_of_isGrading F.isGrading_snd) hL.isExactFor
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have him : ∀ r ∈ Icc (0 : ℝ) 1, f r '' L₁ = F.flow r '' L₁ := fun r hr =>
    image_congr fun y hy => hfF y hy r hr
  have hg : IsGradedPotentialPath (fibreVolume n) (fun _ => fibre n μ) (fun _ => Φ) L₁ f
      F.grading := { hf with
    continuousOn := F.continuousOn_grading
    hasSquaredPhase := fun y hy r hr => by
      rw [him r hr, hfF y hy r hr]
      exact F.hasSquaredPhase y hy r hr }
  exact ⟨b, hb, him 1 h1 ▸ hg.linkedAlong (c := fun _ => μ) contDiff_const
    (Φ := fun _ => Φ) (hΦ.contDiff.comp contDiff_snd) (fun _ _ y v hv => hΦ.levi_pos y hv)
    (fun _ => hμ) (.refl _) F.grading_zero fun y hy => by rw [hfF y hy 1 h1, hb y hy]⟩

open Braid in
/-- **Floer cohomology for a potential.**  Floer data for submanifolds that are linked to those of
flat data for a braid have the cohomology of these, over the field with two elements and, for all
systems of orientations, over every commutative ring. -/
theorem compare (hn : 1 ≤ n) {β : BraidGroup n} {D : SymplecticKhovanov.InvariantData n β}
    {x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} {p : Path x x} (hp : HasTrace D.loop p)
    (h₀ : LinkedAlong (.refl x) D.lagrangian D.grading L₀ θ₀)
    (h₁ : LinkedAlong p D.lagrangian D.grading L₁ θ₁) {Y : Set (Slice n)}
    (hY : Y = fibre n fun k => (D.points k : ℂ))
    (F : KahlerPotential.FloerData Φ Y (fibreVolume n) L₀ θ₀ L₁ θ₁) :
    F.differential ∘ₗ F.differential = 0 ∧
      (∀ k, Nonempty (F.cohomology k ≃ₗ[ZMod 2] D.floer.cohomology k)) ∧
      ∀ (R : Type) [CommRing R], Nonempty (CoherentOrientation {F.J} F.firstSet F.secondSet) ∧
        ∀ o, F.differentialOver R o ∘ₗ F.differentialOver R o = 0 ∧ ∀ o' k,
          Nonempty (gradedCohomology (F.differentialOver R o)
            (fun i => Finsupp.supported _ _ {x | F.HasDegree x i}) k ≃ₗ[R]
              D.floer.cohomologyOver R o' k) := by
  subst hY
  have hμ := isConfigurationOf_points D hp
  have hL := isSpherePower_of_isNested D.isNestedMatchingLagrangian
  -- the second submanifold after the isotopy
  obtain ⟨b, hbF, hb⟩ := F.exists_linkedAlong hμ
  have h₂ := (h₁.trans hb).of_homotopic (.trans_refl p)
  -- the pair
  obtain ⟨deg, hdeg, -⟩ := F.exists_degree
  obtain ⟨N, _, _, _, e, J, Ψ, hJF, hN⟩ := F.exists_isPotentialPair rfl (h₀.isSpherePower hL)
    (h₂.isSpherePower hL) h₂.isGrading hbF hdeg
  have hr := (e.surjective.range_comp F.ι).trans F.range_eq
  obtain ⟨P, hP⟩ := exists_isRegularPairOf hn D
  obtain ⟨deg₀, hdeg₀, s₀⟩ := hP.isSame_floerData (isRegularFibre_fibre hn hμ.1) D.floer
    contDiff_const (mapsTo_univ _ _)
  have s := s₀.trans (hP.isSame_of_linkedAlong hn hp (.trans_refl p) h₀ h₂ hμ hr hN)
  have key : ∀ (R : Type) [CommRing R], SameSignedCohomology R D.floer.J D.floer.firstSet
      D.floer.secondSet deg₀ F.J F.firstSet F.secondSet deg 0 := fun R _ =>
    (s.sameSignedCohomology R).image e hJF hN.isTamedPath.1 F.isRegularPath.1.1 rfl rfl rfl
      hN.finite_rigidStrips fun _ hx _ => F.finite_rigidStrips hx
  have hR : ∀ (R : Type) [CommRing R] o o' k, Nonempty (gradedCohomology (F.differentialOver R o)
      (fun i => Finsupp.supported _ _ {x | F.HasDegree x i}) k ≃ₗ[R]
        D.floer.cohomologyOver R o' k) := fun R _ o o' k => by
    have h := (key R).nonempty_equiv o' o k
    rw [add_zero] at h
    obtain ⟨e₁⟩ := h
    obtain ⟨e₂⟩ := nonempty_cohomologyOver_equiv_of_hasDegree D.floer R o' hdeg₀ k
    obtain ⟨e₃⟩ := KhovanovStudies.SymplecticKhovanov.gradedCohomology_congr (F.differentialOver R o)
      (C := fun i => Finsupp.supported _ _ {x | F.HasDegree x i})
      (C' := fun i => Finsupp.supported _ _ {x : F.Generator | deg x.1 = i})
      (fun i => congrArg _ (Set.ext fun x => hdeg x i)) k
    exact ⟨e₃.trans (e₂.trans e₁).symm⟩
  obtain ⟨o⟩ := (key (ZMod 2)).nonempty_snd
  obtain ⟨o'⟩ := (key (ZMod 2)).nonempty_fst
  refine ⟨?_, fun k => ?_, fun R _ => ⟨⟨o⟩, fun o => ⟨(key R).comp_self_snd o, hR R o⟩⟩⟩
  · rw [← F.differentialOver_zmod_two o]
    exact (key (ZMod 2)).comp_self_snd o
  · obtain ⟨e₁⟩ := hR (ZMod 2) o o' k
    obtain ⟨e₂⟩ := FurtherNotions.KahlerFloer.nonempty_cohomologyOver_zmod_two o' k
    rw [F.differentialOver_zmod_two o] at e₁
    exact ⟨e₁.trans e₂⟩

end KahlerPotential.FloerData
