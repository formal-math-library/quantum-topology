/-
The rigid strips between submanifolds that are exact for a potential are finite in number.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.Confinement
import Canon.Lemmas.FurtherNotions.KahlerFloer.SignedComplex
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FloerDegrees

/-!
# Finitely many rigid strips, for a potential

Two transverse compact submanifolds of a closed complex submanifold that are exact for a potential,
with structures that its Kähler form tames, are a confined pair: the form has the one-form of the
potential as a primitive, and by the maximum principle holomorphic discs stay in a ball.

## Main results

* `SeidelSmith.IsTamedFor.exists_isConfinedPair`
* `SeidelSmith.IsTamedFor.finite_rigidStrips`, `KahlerPotential.FloerData.finite_rigidStrips`
* `KahlerPotential.FloerData.differentialOver_zmod_two`
-/

open Set HeegaardFloer EmbeddedKahler
open FurtherTheory.SymplecticKhovanov (exists_norm_holomorphicDisk_le)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {ι : X → E}
  {Φ : E → ℝ} {L₀ L₁ : Set E} {C : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hJ : IsTamedFor ι Φ C J) (hC : IsCompact C) (hι : IsKahlerEmbedding (d := d) ι)
  (hΦ : ContDiff ℝ ∞ Φ) (hpos : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y, v ≠ 0 → 0 < levi Φ y v)
  (hs₀ : HigherBord.IsSubmanifold d L₀) (hs₁ : HigherBord.IsSubmanifold d L₁)
  (hL₀ : L₀ ⊆ range ι) (hL₁ : L₁ ⊆ range ι) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
  (he₀ : IsExactFor Φ L₀) (he₁ : IsExactFor Φ L₁)
  (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥)
include hJ hC hι hΦ hpos hs₀ hs₁ hL₀ hL₁ hc₀ hc₁ he₀ he₁ ht

/-- **Compact submanifolds that are exact for a potential are a confined pair.** -/
theorem IsTamedFor.exists_isConfinedPair :
    ∃ k₀ k₁ K, IsConfinedPair (ι ⁻¹' L₀) (ι ⁻¹' L₁) J ι (potentialOneForm Φ) k₀ k₁ K := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hT := hJ.isTamedPath hι hΦ hpos hs₀ hs₁ he₀ he₁
  obtain ⟨k₀, hk₀, he₀⟩ := he₀
  obtain ⟨k₁, hk₁, he₁⟩ := he₁
  obtain ⟨R, hR⟩ := exists_norm_holomorphicDisk_le hι hC hJ.eq_complexStructure
    (hc₀.union hc₁).isBounded
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have hprim : ∀ {L : Set E} {k : E → ℝ},
      (∀ y ∈ L, ∀ v ∈ tangent L y, potentialForm Φ y v = fderiv ℝ k y v) →
      IsPrimitiveOn (potentialOneForm Φ) k (ι '' (ι ⁻¹' L)) := fun {L k} hk y hy w hw =>
    hk y (image_preimage_subset ι L hy) w
      (Submodule.subset_span (tangentConeAt_mono (image_preimage_subset ι L) hw))
  exact ⟨k₀, k₁, ι ⁻¹' Metric.closedBall 0 R,
    { straight := isStraightPair_preimage hι hs₀ hs₁ hL₀ hL₁ ht
      tamedPath := hT
      isClosed_fst := hc₀.isClosed.preimage hemb.continuous
      isClosed_snd := hc₁.isClosed.preimage hemb.continuous
      finite_inter := show (ι ⁻¹' (L₀ ∩ L₁)).Finite from
        (finite_inter_of_transverse hs₀ hs₁ hc₀ hc₁ ht).preimage hemb.injective.injOn
      contMDiff := hι.1.contMDiff
      isClosedEmbedding := hemb
      injective_mfderiv := injective_mfderiv_of_isKahlerEmbedding hι
      contDiff_form := contDiff_potentialOneForm hΦ
      contDiff_fst := hk₀
      contDiff_snd := hk₁
      isPrimitiveOn_fst := hprim he₀
      isPrimitiveOn_snd := hprim he₁
      isCompact := hemb.isCompact_preimage (ProperSpace.isCompact_closedBall 0 R)
      taming_pos := fun s hs x _ a ha =>
        (hJ.pos s hs x a ha).trans_eq (curl_potentialOneForm hΦ).symm
      mem_of_disc := fun x _ y _ u hu hol z => mem_closedBall_zero_iff.2
        (hR u hol (fun w hw => (le_total 0 (w : ℂ).re).imp (hu.2.2.1 w hw) (hu.2.2.2 w hw)) z) }⟩

/-- **Finitely many rigid strips** join two common points, if the discs have the indices that
degrees give. -/
theorem IsTamedFor.finite_rigidStrips {deg : X → ℤ}
    (hind : HasIndices J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg) : ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁,
      ∀ y ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, (rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y).Finite := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨k₀, k₁, K, h⟩ :=
    hJ.exists_isConfinedPair hC hι hΦ hpos hs₀ hs₁ hL₀ hL₁ hc₀ hc₁ he₀ he₁ ht
  exact fun x hx y hy =>
    h.finite_rigidStrips_of_hasIndices hind (isAlmostComplexPath_complexStructurePath hι) hx hy

end SeidelSmith

namespace KahlerPotential

open SeidelSmith

/-- **Admissible structures** are tamed by the form of the potential. -/
theorem IsFloerPath.exists_isTamedFor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {Φ : E → ℝ}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsFloerPath Φ ι J)
    (hΦ : ContDiff ℝ ∞ Φ) : ∃ C, IsCompact C ∧ IsTamedFor ι Φ C J :=
  let ⟨C, hC, h⟩ := hJ.2.2.1
  ⟨C, hC, hJ.1, fun s hs p v hv => ((hJ.2.1 s hs p v v).2 hv).trans_eq
    (kahlerForm_eq (contDiff_infty.1 hΦ 2)),
    fun s hs p hp => (eq_complexStructure_iff hJ.2.2.2).2 (h s hs p hp)⟩

namespace FloerData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Φ : E → ℝ}
  {Y L₀ L₁ : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} (F : FloerData Φ Y η L₀ θ₀ L₁ θ₁)

/-- **Finitely many rigid strips** join two generators. -/
theorem finite_rigidStrips {x y : F.M} (hx : x ∈ F.firstSet ∩ F.secondSet)
    (hy : y ∈ F.firstSet ∩ F.secondSet) : (rigidStrips F.J F.firstSet F.secondSet x y).Finite := by
  have hL := F.isCompactExactLagrangian_fst
  have := hL.isSymplecticSubmanifold.finiteDimensional
  have hΦ := F.isKahlerPotential
  obtain ⟨hc, hY, hs, he, -⟩ := F.exists_isGrading
  obtain ⟨deg, -, hind⟩ := F.exists_degree
  obtain ⟨C, hC, hJ⟩ := F.isRegularPath.1.exists_isTamedFor hΦ.contDiff
  exact hJ.finite_rigidStrips hC F.isRegularPath.1.2.2.2 hΦ.contDiff
    (fun y _ v _ hv => hΦ.levi_pos y hv)
    (hL.isSubmanifold_of_isGrading F.isGrading_fst) hs (hL.subset.trans_eq F.range_eq.symm)
    (hY.trans_eq F.range_eq.symm) hL.isCompact hc hL.isExactFor he F.isRegularPath.2.1 hind x hx y
    hy

/-- **Modulo two** the differential with signs is the one without. -/
theorem differentialOver_zmod_two (o : CoherentOrientation {F.J} F.firstSet F.secondSet) :
    F.differentialOver (ZMod 2) o = F.differential := by
  obtain ⟨deg, -, hind⟩ := F.exists_degree
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun y => finsum_congr fun x => ?_)
  rw [KhovanovStudies.SymplecticKhovanov.intCast_signedCount_eq_ncard (hind.signsEveryStrip o)
    (F.finite_rigidStrips x.2 y.2)]

end FloerData

end KahlerPotential
