import Canon.Lemmas.LanglandsSatake.Pinning.OppositeBorel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.BorelForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.NilpotentCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.GerbeExtensions
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.TransitionLimits

/-!
# Covectors over the constants on two charts

A covector of a nilpotent crystal over the constants vanishes on the deformations of a reduction of
its bundle to a parabolic subgroup.  If it is not irregular, this is a Borel subgroup, and the
residue form on two charts is not zero on any simple root.

## Main results

* `SatakeTheory.MainEquivalence.IsConstantCovectorOf.isNilpotent`
* `SatakeTheory.MainEquivalence.IsConstantCovectorOf.exists_isTransitionForm`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- Covectors have nilpotent residues if they have them over a larger field. -/
theorem CoarseFunctor.hasNilpotentResidues_of_isExtension [IsAlgClosed k] [CharZero k]
    [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {R R' : CommAlgCat.{u} k}
    (hR : IsField R) (hR' : IsField R') {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
    {E' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R')} (φ : R ⟶ R')
    (e : MapOver (X ◁ testHom φ) E' E)
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R E)}
    {η' : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R' E')}
    (hη : η.IsExtension (bunHom φ e) η')
    (h : letI := hR'.toField; HasNilpotentResidues (F := R') (E := E') η') :
    letI := hR.toField; HasNilpotentResidues (F := R) (E := E) η := by
  obtain ⟨F, _, _, rfl⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F), R = .of k F :=
    ⟨R, hR.toField, inferInstance, rfl⟩
  obtain ⟨F', _, _, rfl⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F), R' = .of k F :=
    ⟨R', hR'.toField, inferInstance, rfl⟩
  have h' : HasNilpotentResidues (F := F') (E := E') η' := by exact h
  have h'' := HasNilpotentResidues.of_isExtension hG φ e hη h'
  exact h''

namespace MainEquivalence

/-- A form on the tangent vectors over an algebra that is the field vanishes on a constant tangent
vector with functions if the one over the field does. -/
theorem eq_zero_of_chartLeft {D : TwoChartCover X.hom} {R : CommAlgCat.{u} k} {φ : .of k k ⟶ R}
    (hφ : Function.Surjective (overlapMap D φ).hom) {θ : tangentSpace k H (overlapAlg D R) →+ R}
    {θ' : tangentSpace k H (overlapAlg D (.of k k)) →+ k}
    (h : ∀ v, algebraMap k R (θ' v) = θ (tangentBaseChange (overlapMap D φ).hom v))
    {ξ : PointDerivation k H} (hξ : ∀ c : CurveBridge.chartAlg X.hom (D.U₀ ⊓ D.U₁),
      θ' ((BunUnipotent.chartLeft _ (.of k k)).hom c • constTangent _ ξ) = 0) (a : overlapAlg D R) :
    θ (a • constTangent _ ξ) = 0 := by
  obtain ⟨b, rfl⟩ := hφ a
  obtain ⟨c, rfl⟩ : ∃ c, (BunUnipotent.chartLeft _ (.of k k)).hom c = b := by
    refine TensorProduct.induction_on b ⟨0, map_zero _⟩ (fun x (y : k) ↦ ⟨y • x,
      (TensorProduct.smul_tmul y x (1 : k)).trans (congrArg _ (mul_one y))⟩) ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  have h1 := h ((BunUnipotent.chartLeft _ (.of k k)).hom c • constTangent _ ξ)
  rw [hξ, map_zero, tangentBaseChange_smul, tangentBaseChange_constTangent] at h1
  exact h1.symm

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))} {M : HoHalfTwisted L}
  {K : Type u} [Field K] [Algebra k K] {α : K →ₐ[k] End ((onGerbe L).obj M)}

/-- Residue forms of crystals over an algebra that is the field are those over the field. -/
theorem IsTransitionForm.exists_constants {D : TwoChartCover X.hom} {R : CommAlgCat.{u} k}
    (hR : Function.Bijective (algebraMap k R)) {g : Points k H (overlapAlg D R)}
    {θ : tangentSpace k H (overlapAlg D R) →+ R} (h : IsTransitionForm α D g θ) :
    ∃ (g' : Points k H (overlapAlg D (.of k k)))
      (θ' : tangentSpace k H (overlapAlg D (.of k k)) →+ k) (φ : .of k k ⟶ R),
      IsTransitionForm α D g' θ' ∧ Function.Bijective (overlapMap D φ).hom ∧
      HopfAlgebra.pointsMap k H (overlapMap D φ).hom g' = g ∧
      ∀ v, algebraMap k R (θ' v) = θ (tangentBaseChange (overlapMap D φ).hom v) := by
  let φ : .of k k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective _).2 hR
  have : IsIso (overlapMap D φ) := Functor.map_isIso _ _
  let e := RingEquiv.ofBijective (algebraMap k R) hR
  let g' := HopfAlgebra.pointsMap k H (inv (overlapMap D φ)).hom g
  let θ' : tangentSpace k H (overlapAlg D (.of k k)) →+ k :=
    (e.symm : R →+ k).comp (θ.comp (AddMonoidHom.mk' (tangentBaseChange (overlapMap D φ).hom)
      fun v w ↦ tangentBaseChange_add _ v w))
  have hg : HopfAlgebra.pointsMap k H (overlapMap D φ).hom g' = g :=
    Points.toAlgHom_injective (AlgHom.ext fun a ↦
      congrArg (fun f ↦ f.hom (g.toAlgHom a)) (IsIso.inv_hom_id (overlapMap D φ)))
  have hθ v : algebraMap k R (θ' v) = θ (tangentBaseChange (overlapMap D φ).hom v) :=
    e.apply_symm_apply _
  exact ⟨g', θ', φ, .of_injective (φ := φ) hR.1 (hg ▸ h) hθ,
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance, hg, hθ⟩

namespace IsConstantCovectorOf

variable [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : Pinning k H Λ)
  (hα : ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → IsNilpotent ξ)
  {y : (squareRootGerbe L).obj} {ζ : Covector y} (hζ : IsConstantCovectorOf α ζ)

include hα hζ

/-- The covectors of a nilpotent crystal over the constants come from the stack of bundles and have
nilpotent residues. -/
theorem exists_hasNilpotentResidues (hH : IsReductive k H) :
    Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj y)) ∧
    ∃ (hy : IsField ((squareRootGerbe L).p.obj y))
      (η : Covector (X := bunStack X (hopfGroup k H)) y.point),
      η.pullback (squareRootGerbeProj L) (x := y) = ζ ∧
      IsBunCovectorOf α (R := BunPoint.algebra y.point) (E := BunPoint.torsor y.point) η ∧
      letI := hy.toField
      HasNilpotentResidues (F := (squareRootGerbe L).p.obj y) (E := BunPoint.torsor y.point) η := by
  obtain ⟨hk, y', m, ζ', hext, hcov⟩ := hζ
  obtain ⟨hy', halg', -⟩ := id hcov
  let e := RingEquiv.ofBijective (algebraMap k ((squareRootGerbe L).p.obj y)) hk
  have hy : IsField ((squareRootGerbe L).p.obj y) := e.symm.isField (Field.toIsField k)
  have : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj y.point) := e.isLocalRing
  obtain ⟨η, rfl⟩ := exists_pullback_eq (x := y) hy ζ
  obtain ⟨η', rfl⟩ := exists_pullback_eq (x := y') hy' ζ'
  have hη := isExtension_of_pullback hext
  refine ⟨hk, hy, η, rfl, ⟨y', m.point, η', ?_, hη, hcov⟩,
    hasNilpotentResidues_of_isExtension hH hy hy' (BunPoint.Hom.map m.point)
      (BunPoint.Hom.torsor m.point) hη
      (hasNilpotentResidues_of_isNilpotent hH (fun _ _ _ ↦ rfl) hy' halg' (hα _ hcov))⟩
  let := hy.toField
  have := hy'.nontrivial
  exact ((squareRootGerbe L).p.map m).hom.toRingHom.injective

/-- The covectors of a nilpotent crystal over the constants are nilpotent. -/
theorem isNilpotent (hH : IsReductive k H) : IsNilpotent ζ := by
  obtain ⟨hk, hy, η, rfl, -, h⟩ := hζ.exists_hasNilpotentResidues hα hH
  exact isNilpotent_of_hasNilpotentResidues hH (fun _ _ _ ↦ rfl) hy
    (letI := hy.toField; IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ hk)) h

/-- **Regular covectors over the constants on two charts**: the bundle has a transition in the
opposite Borel subgroup, and the residue form vanishes on it, but on none of the simple roots. -/
theorem exists_isTransitionForm (hH : IsReductive k H) (hreg : ¬ IsIrregular ζ) :
    ∃ (Q : BorelTorus k H Λ) (D : TwoChartCover X.hom) (g : Points k H (overlapAlg D (.of k k)))
      (θ : tangentSpace k H (overlapAlg D (.of k k)) →+ k), Q.torus = P.torus ∧
        (∀ β, β ∈ Q.positiveRoots ↔ -β ∈ P.positiveRoots) ∧ IsTransitionForm α D g θ ∧
        (∀ f ∈ Q.borel, g.toAlgHom f = 0) ∧
        (∀ v : tangentSpace k H (overlapAlg D (.of k k)), (∀ f ∈ Q.borel, v.1 f = 0) → θ v = 0) ∧
        ∀ β ∈ P.simpleRoots, ∃ a : CurveBridge.chartAlg X.hom (D.U₀ ⊓ D.U₁),
          θ ((BunUnipotent.chartLeft _ (.of k k)).hom a • constTangent _ (P.rootVector β)) ≠ 0 := by
  obtain ⟨hk, hy, η, rfl, hη, hres⟩ := hζ.exists_hasNilpotentResidues hα hH
  obtain ⟨Q, hQ, hQ', -⟩ := LanglandsSatake.exists_oppositeBorel hH P.toBorelTorus
  obtain ⟨D, g, s, Z, z, ρ, hρ, hs, hg, hv⟩ :=
    exists_borelChartFrames hH (R := BunPoint.algebra y.point) hy hk hres Q
  obtain ⟨g', θ, φ, hθ, hφ, rfl, hθ'⟩ := IsTransitionForm.exists_constants hk (α := α)
    (θ := s.form η) ⟨_, s, η, hη, rfl⟩
  refine ⟨Q, D, g', θ, hQ, hQ', hθ, fun f hf ↦ hφ.1 ((hg f hf).trans (map_zero _).symm),
    fun v hv' ↦ hk.1 ((hθ' v).trans ((hv _ fun f hf ↦ (congrArg (overlapMap D φ).hom
      (hv' f hf)).trans (map_zero _)).trans (map_zero _).symm)), fun β hβ ↦ ?_⟩
  by_contra! h
  have hβ' : -β ∈ Q.simpleRoots :=
    ⟨(hQ' _).2 ((neg_neg β).symm ▸ hβ.1), fun γ hγ δ hδ h ↦ hβ.2 _ ((hQ' γ).1 hγ) _
      ((hQ' δ).1 hδ) (by rw [← neg_add, h, neg_neg])⟩
  have hξ : P.rootVector β ∈ Q.weightSpace (- -β) := by
    rw [neg_neg]
    refine Q.mem_weightSpace.2 fun s ↦ ?_
    rw [BorelTorus.torusPoint, hQ]
    exact P.mem_weightSpace.1 (P.rootVector_mem β) s
  obtain ⟨H', _, _, π, hπ, hsol, Z', z', hz⟩ := s.exists_minimal_reduction hH z hρ hs hv hβ' hξ
    ((P.rootVector_ne_zero_iff β).2 hβ) (eq_zero_of_chartLeft hφ.2 hθ' h)
  exact hreg ⟨H', _, _, π, hπ, hsol,
    vanishesOnReduction_of_forall_deformationValue (fun _ _ _ ↦ rfl) z' hz⟩

end SatakeTheory.MainEquivalence.IsConstantCovectorOf

end
