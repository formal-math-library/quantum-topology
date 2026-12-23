import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CollidingValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.StepValues
import Canon.Lemmas.MainEquivalence.Kernels.CommonDomains
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps

/-!
# The kernel of a Hecke colour over affine spaces

A framed bundle is modified at disjoint points by unipotent loops over a polynomial ring.  A Hecke
colour whose labels are at these points, and which has values of Satake kernels along the map of the
labels to them, then has the product of the kernels as its kernel at the modification, after an
extension of the ring of coefficients.

## Main results

* `SatakeTheory.MainEquivalence.exists_pullbackClass_labelsChainSheaf_eq_prod`: the kernel.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral InfinityCat SSet Simplicial
open SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (ofFunctorMap deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open LanglandsStatement.FactorisationOperation (identity)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
  {ι Λ' Y : Type*} [AddCommGroup Λ'] [AddCommGroup Y] {D : CellDatum k H ι Λ' Y}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s r : ℕ} {e : Fin (n + 1) → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- **The kernel of a colour over affine spaces** is the product of the kernels of its values, after
an extension of the ring of coefficients. -/
theorem exists_pullbackClass_labelsChainSheaf_eq_prod {q : Fin (n + 1) → Fin (r + 1)}
    {hq : Function.Surjective q} {W : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hW : W.1 = ⟨_, v₀, hv₀⟩)
    {l : Fin (r + 1) → SheafClasses (CrystalPoint.schemePrestack X).deRham}
    {J : Fin (r + 1) → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : HasValuesAlong hL W hq fun j =>
      pullbackClass (deRhamMap (stepPoint hL)) (l j) * sheafClass (J j).as.as)
    {V : Fin (r + 1) → ρ.SatakeCategory P} (hV : ∀ j, HasWindowsOf hL hH 𝒜 F hρ C (J j) (V j))
    {B : BunPoint X (hopfGroup k H)} [Algebra.Smooth k B.algebra] [IsDomain B.algebra]
    {G : ULift.{u} (Fin (r + 1)) → FramedPoint B} (hB : AreApart fun j => (G j).point)
    {σ : Type u} [Finite σ] {A : CommAlgCat.{u} k}
    (i : CommAlgCat.of k (MvPolynomial σ B.algebra) ≅ A)
    {M : Modification A (fun j => (G j).point) B.torsor}
    (hi : CommAlgCat.ofHom (IsScalarTower.toAlgHom k B.algebra _) ≫ i.hom = CommAlgCat.ofHom M.map)
    {g : Fin (r + 1) → LoopGroup k H B.algebra} {u : Fin (r + 1) → ι → LaurentSeries A}
    (hM : ∀ j, (G ⟨j⟩).HasClass M (loopTorsorClass k H A
      ((pointsMap k H (mapCoeffAlgHom M.map) (g j))⁻¹ * (D.lpos.map fun i => D.x i (u j i)).prod)))
    {c : (labelsActionFibre L e).obj} {φ : A ⟶ (labelsActionFibre L e).p.obj c} [IsIso φ]
    (hc : HasModification ((labelsModification L e).obj c) M φ)
    (hp : ∀ i, ((labelsModification L e).obj c).points ⟨i⟩ =
      testHom (CommAlgCat.ofHom M.map ≫ φ) ≫ (G ⟨q i⟩).point) :
    ∃ (S : CommAlgCat.{u} k) (_ : Algebra.Smooth k S) (_ : IsDomain S) (p : B.algebra ⟶ S)
      (_ : Function.Injective p.hom), ∀ {c' : (labelsActionFibre L e).obj} (m : c ⟶ c')
        {f : S ⟶ (labelsActionFibre L e).p.obj c'} {ψ : A ⟶ (labelsActionFibre L e).p.obj c'}
        (_ : φ ≫ (labelsActionFibre L e).p.map m = ψ) (_ : CommAlgCat.ofHom M.map ≫ ψ = p ≫ f),
          pullbackClass (deRhamMap (pointsTo c')) (sheafClass (labelsChainSheaf hG e hv₀)) =
            pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op)))
              (∏ j, pullbackClass (deRhamMap (pointsTo (Z := CrystalPoint.schemePrestack X)
                ⟨S, testHom p ≫ (G ⟨j⟩).point⟩)) (l j)) *
            ∏ j, toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
              ⟨_, ![pointsMap k H (mapCoeffAlgHom (p ≫ f).hom) (g j), pointsMap k H
                (mapCoeffAlgHom ψ.hom) (D.lpos.map fun i => D.x i (u j i)).prod]⟩))).obj
                  (satakeKernel C (V j))) := by
  let Q := labelsActionFibre L e
  let Δ := labelsChainDisc hL hG e
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  let ε : CommAlgCat.of k (MvPolynomial σ B.algebra) ≅ Q.p.obj c := i ≪≫ asIso φ
  -- after an extension of the coefficients there are steps
  obtain ⟨S₁, _, _, p₁, hp₁, hK⟩ := exists_collidingSteps_of_polynomial hL hH (hq := hq)
    (v := Δ.obj c) (ε ≪≫ eqToIso (Δ.w_obj c).symm)
    (φ := (CommAlgCat.ofHom M.map ≫ φ) ≫ eqToHom (Δ.w_obj c).symm) hB fun i => by
      obtain ⟨h, e⟩ := labelPoint_labelsChainDisc hL hG c i
      rw [PuncturedDiscData.testHom_comp, Category.assoc, ← hp i]
      exact e
  obtain ⟨c₁, m₁, ε₁, hm₁⟩ :=
    Q.exists_lift_iso c (ε.inv ≫ CommAlgCat.ofHom (MvPolynomial.mapAlgHom p₁.hom))
  let i₁ : S₁ ⟶ Q.p.obj c₁ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S₁ _) ≫ ε₁.hom
  have hS := CommAlgCat.isPushout_mvPolynomial p₁.hom σ
  have hw := hS.w
  have hi₀ : CommAlgCat.ofHom (IsScalarTower.toAlgHom k B.algebra _) ≫ ε.hom ≫ Q.p.map m₁ =
      p₁ ≫ i₁ := by
    rw [hm₁, Category.assoc, ε.hom_inv_id_assoc, reassoc_of% hw]
    rfl
  have hi₁ : CommAlgCat.ofHom M.map ≫ φ ≫ Q.p.map m₁ = p₁ ≫ i₁ := by
    rw [← hi₀, ← hi]
    simp [ε]
  obtain ⟨K⟩ := hK (Δ.map m₁) (i₁ ≫ eqToHom (Δ.w_obj c₁).symm) (by
    have h := map_p_map Δ m₁
    rw [← Category.assoc p₁, ← hi₀, h, imageMap]
    simp [Q])
  have hc₁ : HasModification ((labelsModification L e).obj c₁) M (φ ≫ Q.p.map m₁) :=
    hc.of_hom ((labelsModification L e).map m₁)
  have hp₁' : ∀ i, ((labelsModification L e).obj c₁).points ⟨i⟩ =
      testHom (CommAlgCat.ofHom M.map ≫ φ ≫ Q.p.map m₁) ≫ (G ⟨q i⟩).point := fun i => by
    have h : ((labelsModification L e).obj c₁).points ⟨i⟩ =
        testHom (Q.p.map m₁) ≫ ((labelsModification L e).obj c).points ⟨i⟩ :=
      HeckePoint.Hom.points_eq ((labelsModification L e).map m₁) ⟨i⟩
    rw [h, hp, ← Category.assoc, ← PuncturedDiscData.testHom_comp, Category.assoc]
  -- each of them has a value after a further extension
  choose S' hS₁ hS₂ p' hp' hS' using fun j => K.exists_pullbackClass_member hL hG hH hB hc₁ hp₁' 𝒜 F
    hρ C (hV j) ε₁ (i := i₁) rfl ((Category.assoc _ _ _).trans hi₁) (hM j) (l j)
  obtain ⟨S, _, _, p₂, hp₂, ht⟩ := exists_common_smooth_domain p' hp'
  refine ⟨S, inferInstance, inferInstance, p₁ ≫ p₂, hp₂.comp hp₁, fun {c'} m {f ψ} hψ hf => ?_⟩
  obtain ⟨T, hT₁, hT₂⟩ : ∃ T : CommAlgCat.of k (MvPolynomial σ S₁) ⟶ Q.p.obj c',
      CommAlgCat.ofHom (MvPolynomial.mapAlgHom p₁.hom) ≫ T = i.hom ≫ ψ ∧
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k S₁ _) ≫ T = p₂ ≫ f := by
    refine ⟨hS.desc (i.hom ≫ ψ) (p₂ ≫ f) ?_, hS.inl_desc _ _ _, hS.inr_desc _ _ _⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) hi).trans
      (hf.trans (Category.assoc _ _ _)))
  obtain ⟨n₁, hn, hn'⟩ := Q.exists_factor m₁ m (ε₁.inv ≫ T) (by
    rw [hm₁, Category.assoc, Category.assoc, ε₁.hom_inv_id_assoc, hT₁, ← hψ]
    simp [ε, Q])
  have hψ₁ : (φ ≫ Q.p.map m₁) ≫ Q.p.map n₁ = ψ := by
    rw [Category.assoc, ← Q.p.map_comp, hn']
    exact hψ
  choose t ht using ht
  have hj (j) := hS' j (Q.p.map n₁) (f := t j ≫ f) hψ₁ hf (by
    rw [hn, Category.assoc, ε₁.hom_inv_id_assoc, hT₂, ← ht j, Category.assoc])
  refine (K.pullbackClass_labelsChainSheaf hL hH hA hW hJ hG n₁).trans
    ((Finset.prod_congr rfl fun j _ => hj j).trans (Finset.prod_mul_distrib.trans
      (congrArg (· * _) ?_)))
  exact (Finset.prod_congr rfl fun j _ => pullbackClass_pointsAlong_comp _ _ _ _).trans
    (map_prod _ _ _).symm

end SatakeTheory.MainEquivalence

end
