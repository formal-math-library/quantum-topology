import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AbsentConstantTerms
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CellColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeVanishing
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PulledColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistClasses
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.LeftAdjointValues
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.LeftAdjointTensor
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.TruncatedValues
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.LineSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ProductDetect

/-!
# Maps from the vacuum object to the terms of the telescope of an edge

Let `e` be the left adjoint of a Langlands functor.  The direct image of a twisted restriction of
negative weight is the colimit of products of colours, functions on the cone of highest weight
vectors and characters.  The value of `e` at a product with a colour has no constant terms at
bundles of large degree, so the vacuum object has no maps to late terms.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_hom_term_eq_zero`: there are no maps to late terms.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack Limits Pretriangulated LanglandsStatement LanglandsTheory
  LanglandsSpectral LanglandsSpectral.RankOne ClassicalLanglands HopfAlgebra SatakeTheory
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic PositiveGradedBialgebra
  SatakeTheory.CoarseFunctor _root_.MainEquivalence
  MonoidalCategory

open LanglandsTheory.RanTuples (Labels)
open Triangulated.CompactThick (factorsFiniteSums telescopeMap)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Classes

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- Functors that are tensor products with a sheaf. -/
theorem nonempty_iso_of_tensorClass {F : StableHomotopy (isStableCategory_qcoh Y) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} {a : SheafClasses Y}
    (hF : F ≅ Tori.tensorClass a)
    {M N : StableHomotopy (isStableCategory_qcoh Y)} {q : SheafClasses Y}
    (h : sheafClass N.as.as = sheafClass M.as.as * q) :
    Nonempty (F.obj N ≅ (hoTensor q).obj (F.obj M)) := by
  have h₁ : sheafClass ((hoTensor a).obj N).as.as =
      sheafClass ((hoTensor q).obj ((hoTensor a).obj M)).as.as := by
    rw [sheafClass_hoTensor, sheafClass_hoTensor, sheafClass_hoTensor, h, mul_right_comm]
  obtain ⟨e⟩ := sheafClass_eq_iff.1 h₁
  exact ⟨hF.app N ≪≫ e ≪≫ (hoTensor q).mapIso (hF.symm.app M)⟩

end Classes

/-- Maps from a shift of an image of a left adjoint. -/
theorem eq_zero_of_subsingleton_adjoint {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] [HasZeroMorphisms D] {e : C ⥤ D} {c : D ⥤ C} (adj : e ⊣ c) [e.CommShift ℤ]
    {O : C} {W : D} {i : ℤ} (h : Subsingleton (O⟦i⟧ ⟶ c.obj W)) (f : (e.obj O)⟦i⟧ ⟶ W) :
    f = 0 := by
  rw [← cancel_epi ((e.commShiftIso i).hom.app O)]
  exact (adj.homEquiv _ _).injective (Subsingleton.elim _ _)

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {l : Module.Dual ℤ Λ →+ ℤ} (x : point k ⟶ schemeDeRham X)
  {μ : Module.Dual ℤ Λ} {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)}
  (hl : Pd.toBorelTorus.IsDominant l) (hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0)
  (hd : IsCellFunction Pd.torus l d g) (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
  (hlμ : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
    (l α = 0 ↔ c μ = 0))
  {BL : Prestack k} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  (hηL : IsClassifyingStack k _ ηL)

section Cone

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Z : Prestack k} {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
      g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
  (hf : IsAffineQuotient (productClassifyingMap η ηL) (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l)) g)) ζ' f)
  {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
  {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
    (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
  {D : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
  (aD : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ D)

section Terms

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t) {m : ℕ}
  {U : ℕ → FDComod.{u, u} k Hd} [∀ n, Simple (U n)]
  (hU : ∀ n : ℕ, Pd.toBorelTorus.IsHighestWeight (U n) (n • μ)) {y : ℕ → SheafClasses BG}
  (hy : ∀ n, IsRepresentationClass η (degreeZero (U n)) (y n))
  {V : Labels.{u} m → FDComod.{u, u} k Hd} {v : Labels.{u} m → SheafClasses BG}
  (hv : ∀ i, IsRepresentationClass η (degreeZero (V i)) (v i))
  {N : Labels.{u} m → StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))}
  (hN : ∀ i, factorsFiniteSums.{u} _ (N i))
  {E : Labels.{u} m → (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
  (hE : ∀ i, IsColour (Tori.universalMap X BG) (fun _ : Labels.{u} 0 => v i) (N i) (hoObj (E i)))

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hl hl₀ hd hdμ hlμ hηL hf hα aD ht hU hy hv
  hN hE

/-- There are no maps from the vacuum object to the terms of the telescope beyond the edge. -/
theorem exists_forall_hom_term_eq_zero {w : Labels.{u} m → ℤ} (hw : ∑ i, w i < 0)
    {b : Labels.{u} m → ℕ}
    (hV : ∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)
      (w i + b i * l μ) (V i).toComod) {χ : ℕ → ColoursQCoh hm BL}
    (hχ : ∀ n : ℕ, IsRepresentationClass ηL
      (degreeZero (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton (χ n)))
    {N₂ : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
    (hN₂ : factorsFiniteSums.{u} _ N₂)
    {K : StableHomotopy (isStableCategory_qcoh (localSystems X BL))}
    (hK : IsColour (Tori.universalMap X BL) (fun i => toSkeleton (χ (b i))) N₂ K)
    [e.CommShift ℤ] (i : ℤ) :
    let v := pullbackColourMap hm (evaluationAt x BL)
    let F := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ W : StableHomotopy (isStableCategory_qcoh (localSystems X BG)),
      sheafClass W.as.as = (pullbackClass (evaluationAt x BG) (y n) * ∏ i, sheafClass (E i)) *
        toSkeleton (D.obj (𝓜 ⊗ F.obj (v.obj (χ n) ⊗ (CoarseFunctor.toColours hm _).obj K))) →
      ∀ f : (e.obj (unitObject (localSystems X BG)))⟦i⟧ ⟶ e.obj W, f = 0 := by
  intro v' F
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  obtain ⟨a, ha⟩ := exists_forall_le_leftAdjoint_of_truncLT hG hGd hη hS hc hc' adj
    (fun hb p O F hF => (isZero_langlands_trunc hθω hG hGd hdual hη hL hS hcoeff hc hc' hb p O F).1
      hF) x (fun _ => (isReadOn_halfTwistedTStructure hG L).exists_isLE_of_factorsFiniteSums) hy hv
        hN hE
  obtain ⟨n₁, h₁⟩ := exists_forall_hasNoConstantTerm hθω hG hGd hdual hη hL hS hcoeff hc hc' adj x
    hl hlμ ht hU hy hv hE hw hV
  obtain ⟨n₂, h₂⟩ := exists_forall_eq_zero_of_hasNoConstantTerm hθ hθω hG hGd hdual hη hL hS hcoeff
    hc hc' x hl hl₀ hd hdμ hlμ hηL hf hα aD ht hχ b hN₂ hK a i
  obtain ⟨T, χ', ε, δ, M, _, j, -, -, hε, -, hT⟩ := id hcoeff
  obtain ⟨hF⟩ := nonempty_leftAdjoint_comp_langlands_iso hG hGd hη hS
    ((coefficient_clauses hG _ χ' hε (2 * δ)).2 coeff hT).2.2 hc' hc' adj ⟨Iso.refl _⟩
  refine ⟨max n₁ n₂, fun n hn W hW f => ?_⟩
  have key := h₂ n (by omega) _ (ha n) (h₁ n (by omega))
  obtain ⟨r⟩ := nonempty_iso_of_tensorClass (F := e ⋙ StableHomotopy.map
      (isStableCategory_halfTwisted L) (isStableCategory_qcoh (localSystems X BG)) c) hF
    (M := (hoTensor (pullbackClass (evaluationAt x BG) (y n) *
      ∏ i, sheafClass (E i))).obj (unitObject _)) (hW.trans (congrArg (· * _) (by
        rw [sheafClass_hoTensor]
        exact ((congrArg (· * _) (sheafClass_structureSheaf _)).trans (one_mul _)).symm)))
  exact eq_zero_of_subsingleton_adjoint adj
    ⟨fun p q => (cancel_mono r.hom).1 (key.elim (p ≫ r.hom) (q ≫ r.hom))⟩ f

end Terms

end Cone

end SatakeTheory.MainEquivalence
