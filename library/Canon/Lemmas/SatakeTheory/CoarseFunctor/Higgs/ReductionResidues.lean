import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Uniqueness
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpAnnihilator
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ExtendedForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentResidues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ReductionLoops
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.SectionReduction

/-!
# Residues of covectors that vanish on a reduction

A covector of the stack of bundles that vanishes on the deformations of a reduction to a parabolic
subgroup has nilpotent residues.  Residues may be computed over a larger field.

## Main results

* `SatakeTheory.CoarseFunctor.hasNilpotentResidues_of_frames`: a criterion in terms of residue forms.
* `SatakeTheory.CoarseFunctor.hasNilpotentResidues_of_reduction`
* `SatakeTheory.CoarseFunctor.HasNilpotentResidues.of_isExtension`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (TorsorMapAlong)
open scoped PowerSeries LaurentSeries TensorProduct

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Linear forms on a finite-dimensional Lie algebra are coadjoint vectors. -/
theorem exists_coadjointValue_eq [FiniteDimensional k (PointDerivation k H)] {A : Type*}
    [CommRing A] [Algebra k A] (α : PointDerivation k H →ₗ[k] A) :
    ∃ s : A ⊗[k] Module.Dual k (PointDerivation k H), coadjointValue s = α := by
  let e := Module.finBasis k (PointDerivation k H)
  refine ⟨∑ i, α (e i) ⊗ₜ[k] e.coord i, e.ext fun j => ?_⟩
  rw [coadjointValue, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · simp

/-- The coefficient of simple poles in a Higgs field, as a coadjoint vector. -/
theorem IsReductive.exists_coadjointValue_eq_pole [IsAlgClosed k] [CharZero k]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    {K : Type u} [Field K] [Algebra k K] {θ : tangentSpace k H K⸨X⸩ →+ K} (hθ : IsHiggsForm θ) :
    ∃ a : K ⊗[k] Module.Dual k (PointDerivation k H),
      ∀ d, coadjointValue a d = θ (pole k H K d) := by
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hG.exists_pinning
  obtain ⟨ι, _, D, b, -, hD, -, hsurj, _, hev, -⟩ := P.toBorelTorus.exists_cellDatum hG
  obtain ⟨n, -, M, hM⟩ := exists_weightRep D.torus
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_residue hM hθ
  obtain ⟨a, ha⟩ := exists_coadjointValue_eq
    (traceDual M (tangentBaseChange (constantAlgHom k K) v))
  exact ⟨a, fun d => by rw [ha, ← M.coeff_trace_mul_pole v fun _ => rfl, hv]⟩

end HopfAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  [CharZero k] [Algebra.FinitePresentation k H] {F : Type u} [Field F] [Algebra k F]
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k F))}
  {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint (.of k F) E)}

/-- **Covectors have nilpotent residues** if their residue forms, in some frames on the discs,
vanish on the tangent vectors of a parabolic subgroup. -/
theorem hasNilpotentResidues_of_frames [IsAlgClosed F] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : IsParabolic π)
    (h : ∀ ⦃V : X.left.Opens⦄ (hV : IsAffineOpen V) ⦃s : Γ(X.left, V)⦄ (hs : IsCoordinate X.hom s)
      ⦃x : testScheme (CommAlgCat.of k F) ⟶ X⦄ (hx : ⊤ ≤ x.left ⁻¹ᵁ V),
      ∃ (σ : discOver k F ⟶ E.tot) (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι),
        ∀ (t : tangentSpace k H F⸨X⸩) (v : tangentSpace k H' F⸨X⸩), (∀ a, t.1 a = v.1 (π a)) →
          pointForm (R := .of k F) hV hs hx hσ η t = 0) : HasNilpotentResidues η := by
  intro V hV s hs x hx σ hσ
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hG.exists_pinning
  obtain ⟨ι, _, D, b, -, hD, -, hsurj, _, hev, -⟩ := P.toBorelTorus.exists_cellDatum hG
  obtain ⟨n, -, M, hM⟩ := exists_weightRep D.torus
  obtain ⟨σ₀, hσ₀, h₁⟩ := h hV hs hx
  obtain ⟨c, hc⟩ : ∃ c : Points k H F⟦X⟧,
      σ = lift σ₀ (groupPoint (A := CommAlgCat.of k F⟦X⟧) c) ≫ E.act := by
    obtain ⟨g, hg, -⟩ := E.existsUnique_translation σ₀ σ (hσ₀.trans hσ.symm)
    obtain ⟨c, rfl⟩ := (groupPoint_bijective (.of k F⟦X⟧)).2 g
    exact ⟨c, hg.symm⟩
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_residue hM (isHiggsForm_pointForm hV hs hx hσ₀ η)
  let y : F⟦X⟧ →ₐ[k] F := constantAlgHom k F
  have : FiniteDimensional k (PointDerivation k H) := inferInstance
  -- the frame of the reduction
  obtain ⟨a₀, ha₀⟩ := exists_coadjointValue_eq (traceDual M (tangentBaseChange y v))
  have h₀ : IsNilpotent (M.tangentMat (tangentBaseChange y v)) := by
    refine (hG.isNilpotentCoadjoint_iff hM ha₀).1 (hπ.isNilpotentCoadjoint hG fun d => ?_)
    rw [ha₀, ← M.coeff_trace_mul_pole v fun _ => rfl, ← hv]
    exact h₁ _ (pole k H' F d) fun _ => rfl
  -- the given frame
  obtain ⟨a, ha⟩ := exists_coadjointValue_eq
    (traceDual M (tangentBaseChange y (tangentAdjoint c⁻¹ v)))
  refine ⟨a, (hG.isNilpotentCoadjoint_iff hM ha).2 ?_, fun d => ?_⟩
  · obtain ⟨r, hr⟩ := h₀
    refine ⟨r, ?_⟩
    let g := pointsMap k H y c⁻¹
    rw [tangentMap_tangentAdjoint, M.tangentMat_tangentAdjoint]
    exact (Units.conj_pow ⟨M.mat g, M.mat g⁻¹, M.mat_mul_inv g, M.mat_inv_mul g⟩ _ r).trans
      (by rw [hr, mul_zero, zero_mul])
  · rw [ha, ← M.coeff_trace_mul_pole _ fun _ => rfl, pointForm_translate hV hs hx hσ₀ η c hσ hc,
      hv, M.trace_tangentMat_tangentAdjoint, integral, integral, tangentMap_tangentAdjoint, map_inv]

/-- **Covectors that vanish on the deformations of a reduction to a parabolic subgroup have
nilpotent residues.** -/
theorem hasNilpotentResidues_of_reduction [IsAlgClosed F] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : IsParabolic π)
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (.of k F))} {z : TorsorMapAlong π Z E}
    (h : ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual (.of k F)))}
      {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual (.of k F)))}
      (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ (.of k F))) Z W)
      (n : MapOver (X ◁ testHom (dualπ (.of k F))) E N),
      z.hom ≫ n.hom = m.hom ≫ w.hom → deformationValue η n = 0) : HasNilpotentResidues η := by
  have : Algebra.FiniteType k H' := .of_surjective (π : H →ₐ[k] H') hπ.1
  have : Algebra.FinitePresentation k H' := .of_finiteType.1 ‹_›
  refine hasNilpotentResidues_of_frames hG hπ fun V hV s hs x hx => ?_
  obtain ⟨ρ, hρ⟩ := exists_disc_frame Z (pointCover hx hV hs).discι
  have hσ : (ρ ≫ z.hom) ≫ E.proj = (pointCover hx hV hs).discι := by
    rw [Category.assoc, z.hom_proj, hρ]
  exact ⟨ρ ≫ z.hom, hσ, fun t v htv => DiscCover.residueForm_along h (C := pointCover hx hV hs)
    (laurentConst _) (𝟙 _) (pointCover_puncι_snd hV hs hx) hρ hσ rfl htv⟩

/-- Covectors have nilpotent residues if they have them over a larger field. -/
theorem HasNilpotentResidues.of_isExtension [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {F' : Type u} [Field F']
    [Algebra k F'] (φ : CommAlgCat.of k F ⟶ CommAlgCat.of k F')
    {E' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k F'))}
    (e : MapOver (X ◁ testHom φ) E' E)
    {η' : Covector (X := bunStack X (hopfGroup k H)) (bunPoint (.of k F') E')}
    (hη : η.IsExtension (bunHom φ e) η') (h : HasNilpotentResidues η') :
    HasNilpotentResidues η := by
  intro V hV s hs x hx σ hσ
  have hφ : testHom φ ≫ testHom (CommAlgCat.ofHom (Algebra.ofId k F)) ≫ x =
      testHom (CommAlgCat.ofHom (Algebra.ofId k F')) ≫ x := by
    have h₁ : CommAlgCat.ofHom (Algebra.ofId k F) ≫ φ = CommAlgCat.ofHom (Algebra.ofId k F') :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, h₁]
  have hx' : ⊤ ≤ (testHom (CommAlgCat.ofHom (Algebra.ofId k F')) ≫ x).left ⁻¹ᵁ V := by
    rw [← hφ]
    exact fun p _ => hx (trivial : (testHom φ).left p ∈ (⊤ : (testScheme _).left.Opens))
  obtain ⟨m, hm, -⟩ := exists_pointCover_hom hV hs hx hx' φ (J := ⊥) ⟨1, by simp⟩
    (fun a => by rw [Ideal.mem_bot, sub_eq_zero]; exact (map_curveValue hφ hx hx' a).symm)
    (PowerSeries.mapAlgHom φ.hom) (LaurentSeries.mapCoeffAlgHom φ.hom)
    (ofPowerSeriesAlgHom_mapAlgHom k φ) (PowerSeries.map_C φ.hom.toRingHom)
    (by rw [map_curveValue hφ hx hx' s]; exact congrArg (_ + ·) (PowerSeries.map_X φ.hom.toRingHom))
  obtain ⟨σ', hσ', hσe⟩ : ∃ σ' : discOver k F' ⟶ E'.tot,
      σ' ≫ E'.proj = (pointCover hx' hV hs).discι ∧
        σ' ≫ e.hom = algHomEquivSpec (PowerSeries.mapAlgHom φ.hom) ≫ σ :=
    ⟨e.isPullback.lift _ _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hσ).trans
      ((congrArg (· ≫ _) hm.symm).trans m.disc_comp))), IsPullback.lift_snd _ _ _ _,
      IsPullback.lift_fst _ _ _ _⟩
  obtain ⟨a', ha', h'⟩ := h hV hs x hx' hσ'
  obtain ⟨a, h₃⟩ := hG.exists_coadjointValue_eq_pole (isHiggsForm_pointForm hV hs hx hσ η)
  have h₄ : coadjointValue (φ.hom.toLinearMap.rTensor _ a) = coadjointValue a' := by
    refine LinearMap.ext fun d => (coadjointValue_rTensor φ.hom a d).trans ?_
    rw [h₃, h']
    refine (pointForm_of_isExtension hV hs hx hx' e hσ hφ hσ' hσe hη (pole k H F d)).symm.trans
      (congrArg _ ?_)
    rw [pole, tangentBaseChange_smul, tangentBaseChange_comp, Algebra.comp_ofId]
    exact congrArg (· • _) ((HahnSeries.map_single (φ.hom : ZeroHom F F')).trans
      (congrArg _ (map_one φ.hom)))
  refine ⟨a, fun j hj f hf hinv => φ.hom.toRingHom.injective ?_, h₃⟩
  refine (lift_coadjointValue_rTensor φ.hom a f).symm.trans ?_
  rw [h₄, ha' j hj f hf hinv, map_zero]

end SatakeTheory.CoarseFunctor

end
