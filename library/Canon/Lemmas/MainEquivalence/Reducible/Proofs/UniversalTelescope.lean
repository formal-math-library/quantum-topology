import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.DenseInvertiblePart
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ExteriorCharacters
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinePairings
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.LocalSystemPairs
import Canon.Lemmas.MainEquivalence.Groups.InverseTranspose
import Canon.Lemmas.MainEquivalence.Kernels.PairedVectors
import Canon.Lemmas.MainEquivalence.LinearFunctions.DeterminantVector
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.GeneralLinearFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.LabelledOpenPart
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedPointValues
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.RestrictedPairings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.IsomorphicLabels

/-!
# Functions on isomorphisms of local systems of vector spaces

Let `B` be the classifying stack of the general linear group.  The isomorphisms of two vector
bundles with a flat connection on a curve are an open part of the horizontal homomorphisms.  So the
direct image of the structure sheaf along the diagonal of the local systems with values in `B` is a
telescope of products: the labels are powers of the inverse determinant at a point of the curve, and
the other factors are integrals of linear functions.

## Main results

* `MainEquivalence.isRepresentationClass_determinantPair`: the inverse determinant of the first
  bundle with the determinant of the second.
* `MainEquivalence.exists_matrixTelescope`: the telescope, with labels on `B × B`.
* `SatakeTheory.MainEquivalence.exists_universalTelescope`: the telescope, with labels at the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence SatakeTheory.Tori HopfAlgebra Functor.LaxMonoidal Functor.OplaxMonoidal
  Limits InfinityCat Simplicial SatakeTheory.DerivedFoundations BraidRep _root_.MainEquivalence
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {C₀ : Type u} [CommRing C₀] [HopfAlgebra k C₀]
  {u : Fin n → Fin n → C₀} {BL : Prestack k} {ηL : classifyingPoints k C₀ ⟶ BL.obj}

/-- The inverse determinant and its dual, on pairs. -/
theorem isRepresentationClass_determinantPair [Algebra.FiniteType k C₀]
    (hu : IsGeneralLinear (k := k) u) (hηL : IsClassifyingStack k C₀ ηL)
    {G : _} (hG : IsRealisation ηL G) {D D' : FDComod.{u, u} k C₀} (d : Module.Basis (Fin 1) k D)
    (hd : FDComod.coeff D d 0 0 = HopfAlgebra.antipode k (Matrix.of u).det) [ExactPairing D' D] :
    IsRepresentationClass (productClassifyingMap ηL ηL) (degreeZero (characterComodule _
      hu.transpose_antipode.isGroupLikeElem_determinantRatio))
        (toSkeleton ((colourPullback (prod.fst BL BL)).obj (hG.sheaves.obj D) ⊗
          (colourPullback (prod.snd BL BL)).obj (hG.sheaves.obj D'))) ∧ IsIso (ε_ D' D) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have ha := isGroupLikeElem_det hu.transpose_antipode.isComatrix
  have hdet : antipode k (Matrix.of u).det = (Matrix.of fun i j => antipode k (u j i)).det := by
    rw [← Matrix.det_transpose]
    exact (antipodeAlgHom k C₀).map_det _
  obtain ⟨⟨i⟩, ⟨i'⟩, h⟩ := nonempty_line_iso (D' := D') d ha (hd.trans hdet)
  refine ⟨(congrArg _ ?_).mp (isRepresentationClass_exteriorCharacter hηL hηL ha ha.antipode
    hu.transpose_antipode.isGroupLikeElem_determinantRatio
    (isRepresentationClass_of_iso hηL ((toComod k _).mapIso i.symm)
      (hG.isRepresentationClass_sheaves D))
    (isRepresentationClass_of_iso hηL ((toComod k _).mapIso i'.symm)
      (hG.isRepresentationClass_sheaves D'))), h⟩
  exact ((Skeleton.toSkeleton_tensorObj _ _).trans (congrArg₂ (· * ·)
    (RK1.toSkeleton_pullbackColourMap (hq := hm) _ _)
    (RK1.toSkeleton_pullbackColourMap (hq := hm) _ _))).symm

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : point k ⟶ schemeDeRham X)

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  linearColours in
/-- Functions on isomorphisms of two local systems, with labels on the pairs. -/
theorem exists_matrixTelescope (hu : IsGeneralLinear (k := k) u)
    (hηL : IsClassifyingStack k C₀ ηL) {G : _} (hG : IsRealisation ηL G)
    {W W' D D' : FDComod.{u, u} k C₀} (b : Module.Basis (Fin n) k W)
    (hb : ∀ i j, FDComod.coeff W b i j = u i j) [ExactPairing W' W] (d : Module.Basis (Fin 1) k D)
    (hd : FDComod.coeff D d 0 0 = HopfAlgebra.antipode k (Matrix.of u).det) [ExactPairing D' D]
    {C : sheafColours (localSystems X (prod BL BL))}
    {η₁ : (colourPullback (universalMap X (prod BL BL))).obj
      ((colourPullback (prod.fst BL BL)).obj (hG.sheaves.obj W) ⊗
        (colourPullback (prod.snd BL BL)).obj (hG.sheaves.obj W')) ⟶
          (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη₁ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η₁)
    {A : sheafColours (localSystems X (prod BL BL))}
    {β : (colourPullback (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)))).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL))) β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X (prod BL BL))))] :
    let Ψ := (hG.sheaves ⋙ colourPullback (prod.fst BL BL)).prod
      (hG.sheaves ⋙ colourPullback (prod.snd BL BL)) ⋙ MonoidalCategory.tensor _
    let value {U U' : FDComod.{u, u} k C₀} (q : tensorObj U U' ⟶ 𝟙_ _) :=
      restrictFunctions (localSystemsMap_comp_evaluationAt x (prod.lift (𝟙 BL) (𝟙 BL))).symm
        (pairValue hG.sheaves (Prestack.prod.lift_fst _ _) (Prestack.prod.lift_snd _ _) q)
    ∃ (T : LabelTelescope.{u} (Ψ := Ψ ⋙ colourPullback (evaluationAt x (prod BL BL)))
        (J := (W, W')) (insertSheaf x η₁) (ofSheafColours _) ((ofSheafColours _).obj A))
      (γ : (colourPullback (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)))).obj C ⟶ 𝟙_ _),
      (colourPullback _).map (insertSheaf x η₁) ≫ γ = value (ε_ W' W) ∧
        T.HasValues (colourPullback _) β (l := (D, D')) (value (ε_ D' D)) γ := by
  intro Ψ value
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  -- the group
  have := hu.finiteType
  have := hu.connectedSpace
  have hH := hu.isReductive
  have : Algebra.FiniteType k (C₀ ⊗[k] C₀) := .trans (S := C₀) inferInstance inferInstance
  have : Algebra.Smooth k C₀ := hH.1
  obtain ⟨hH', _⟩ := isReductive_tensorProduct hH hH
  have hηB := isClassifyingStack_productClassifyingMap hηL hηL
  -- matrices up to pairs
  have hu' := hu.transpose_antipode
  obtain ⟨Z, f, ζ, hZ⟩ := exists_isAffineQuotient hηB hu'.coaction
  obtain ⟨K, S, hS, t, hK, hSK, ht, htf, hga, hdense, hline⟩ :=
    hu'.exists_densePart (hm := hm) hH hηL hZ
  let g := t ≫ subprestackMap Z hS
  have hgf : g ≫ f = prod.lift (𝟙 BL) (𝟙 BL) := (Category.assoc _ _ _).trans htf
  have hdense' {V : FDComod.{u, u} k (C₀ ⊗[k] C₀)} {E : ColoursQCoh hm (prod BL BL)}
      (hE : IsRepresentationClass (productClassifyingMap ηL ηL) (degreeZero V) (toSkeleton E))
      (κ κ' : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E)
      (h : (pullbackColourMap hm g).map κ = (pullbackColourMap hm g).map κ') : κ = κ' :=
    sub_eq_zero.1 (hdense hE (κ - κ') (by rw [Functor.map_sub, h, sub_self]))
  obtain ⟨α, e, hα, ⟨he⟩, hcoord⟩ := hu'.exists_linearFunctions hηL hG (W := W) (W' := W') b
    (fun i j => by rw [hb, Hopf.antipode_antipode_of_comm]) hZ hgf hdense'
  -- the labels
  obtain ⟨hl, _⟩ := isRepresentationClass_determinantPair hu hηL hG (D' := D') d hd
  have hφ : IsIso (pairValue hG.sheaves (Prestack.prod.lift_fst (𝟙 BL) (𝟙 BL))
      (Prestack.prod.lift_snd (𝟙 BL) (𝟙 BL)) (ε_ D' D)) := by
    unfold pairValue
    infer_instance
  obtain ⟨v, hv⟩ := exists_determinantVector (W' := W') (D' := D') b hb d hd
  obtain ⟨ξ, _, hξ⟩ := exists_pairValue_natTrans hG.sheaves (Prestack.prod.lift_fst (𝟙 BL) (𝟙 BL))
    (Prestack.prod.lift_snd (𝟙 BL) (𝟙 BL))
  have hv' := map_comp_pairing_eq_id ξ (A := (D, D')) (B := (W, W')) hv
  rw [← hξ, ← hξ] at hv'
  have hne {M : ColoursQCoh hm Z} {κ : 𝟙_ _ ⟶ M} (h : IsIso ((pullbackColourMap hm g).map κ)) :
      κ ≠ 0 := by
    rintro rfl
    obtain ⟨s, -⟩ := exists_isTrivialTorsorPoint k C₀ (isEquivalence_toAnimated k) ηL
    have h₀ := IsZero.of_mono_eq_zero _ ((pullbackColourMap hm g).map_zero (𝟙_ _) M)
    exact id_tensorUnit_ne_zero (hm := hm) (IsZero.eq_of_src
      (((pullbackColourMap hm s).map_isZero h₀).of_iso
        (Functor.Monoidal.εIso (pullbackColourMap hm g ⋙ pullbackColourMap hm s))) _ _)
  exact exists_labelTelescope_of_openPart (X := X) x hH' hηB
    hZ.leftFibrations_points (hZ.isAffineMorphism hηB) hZ.isUniversalMapTo.2.1 (Ψ := Ψ)
    (J := (W, W')) (l := (D, D')) (α := α) (I := ULift.{u} (Fin n × Fin n)) ⟨fun i => e i.down,
      ⟨Cofan.isColimitEquivOfEquiv Equiv.ulift _ he⟩, HasCoordinates.reindex hcoord Equiv.ulift⟩
    hK hS hSK ht rfl hga hgf (mem_bundleClasses_of_isRepresentationClass hηB hl)
    (fun κ hκ => hline hl κ (hne hκ)) hα v hv' hη₁ hβ

end MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : point k ⟶ schemeDeRham X) {n : ℕ} {C₀ : Type u} [CommRing C₀] [HopfAlgebra k C₀]
  {u : Fin n → Fin n → C₀} {BL : Prestack k} {ηL : classifyingPoints k C₀ ⟶ BL.obj}

/-- **Functions on isomorphisms of two local systems of vector spaces** are a telescope of products
of integrals of linear functions. -/
theorem exists_universalTelescope (hu : _root_.MainEquivalence.IsGeneralLinear (k := k) u)
    (hηL : IsClassifyingStack k C₀ ηL) {G : _} (hG : IsRealisation ηL G)
    -- the vectors and their dual, the inverse of the determinant and its dual
    {W W' D D' : FDComod.{u, u} k C₀} (b : Module.Basis (Fin n) k W)
    (hb : ∀ i j, FDComod.coeff W b i j = u i j) [ExactPairing W' W] (d : Module.Basis (Fin 1) k D)
    (hd : FDComod.coeff D d 0 0 = HopfAlgebra.antipode k (Matrix.of u).det) [ExactPairing D' D]
    -- the integral of the products of the values
    {C : sheafColours (localSystems X (prod BL BL))}
    {η : (colourPullback (familyValue (localSystemsMap X (prod.fst BL BL)))).obj
        (hG.sheaves.obj W) ⊗
      (colourPullback (familyValue (localSystemsMap X (prod.snd BL BL)))).obj (hG.sheaves.obj W') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η)
    -- the functions
    {A : sheafColours (localSystems X (prod BL BL))}
    {β : (colourPullback (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)))).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL))) β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X (prod BL BL))))] :
    ∃ (T : LabelTelescope.{u} (Ψ := valueLabels x hG.sheaves _ _) (J := (W, W')) (insertValues x η)
        (ofSheafColours _) ((ofSheafColours _).obj A))
      (c : (colourPullback (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)))).obj C ⟶ 𝟙_ _),
      (colourPullback _).map (insertValues x η) ≫ c =
        pairingFunction x hG.sheaves diagonal_fst diagonal_snd (ε_ W' W) ∧
      T.HasValues (colourPullback _) β (l := (D, D'))
        (pairingFunction x hG.sheaves diagonal_fst diagonal_snd (ε_ D' D)) c := by
  let V := hG.sheaves
  have hu₁ := (prodMap_localSystemsMap_universal X (prod.fst BL BL)).symm
  have hu₂ := (prodMap_localSystemsMap_universal X (prod.snd BL BL)).symm
  have hη' : (colourPullback (prod.fst (localSystems X (prod BL BL))
      (schemeDeRham X))).IsUniversalArrowTo (splitImage hu₁ hu₂ _ _ ≫ η) := fun N => by
    simp only [Category.assoc]
    exact (asIso (splitImage hu₁ hu₂ (V.obj W) (V.obj W'))).symm.homFromEquiv.bijective.comp (hη N)
  obtain ⟨T₀, γ, hγ, hT₀⟩ := exists_matrixTelescope x hu hηL hG b hb (D' := D') d hd hη' hβ
  obtain ⟨θ, _, hθ⟩ := exists_pairLabels_iso V
    (localSystemsMap_comp_evaluationAt x (prod.fst BL BL)).symm
    (localSystemsMap_comp_evaluationAt x (prod.snd BL BL)).symm
  have h𝒯 (m : ℕ) (hm : m ≠ 0) (M : StableHomotopy (isStableCategory_qcoh
    (localSystems X (prod BL BL)))) : IsIso (m • 𝟙 M) :=
    @isIso_nsmul_id k _ _ _ (inferInstanceAs (Preadditive (StableHomotopy
      (isStableCategory_qcoh (localSystems X (prod BL BL)))))) m hm M
  have hj : θ.hom.app (W, W') ≫ insertValues x η =
      insertSheaf x (splitImage hu₁ hu₂ (V.obj W) (V.obj W') ≫ η) :=
    (congrArg (· ≫ _) (hθ _)).trans (splitImage_comp_insertValues x η)
  have hval (U U' : FDComod.{u, u} k C₀) (q : tensorObj U U' ⟶ 𝟙_ _) :
      (colourPullback (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL)))).map (θ.hom.app (U, U')) ≫
        pairingFunction x V diagonal_fst diagonal_snd q =
      restrictFunctions (localSystemsMap_comp_evaluationAt x (prod.lift (𝟙 BL) (𝟙 BL))).symm
        (_root_.MainEquivalence.pairValue V (Prestack.prod.lift_fst _ _)
          (Prestack.prod.lift_snd _ _) q) :=
    (congrArg (fun t => (LanglandsSpectral.colourPullback _).map t ≫ _) (hθ _)).trans
      (restrictFunctions_pairValue V _ _ (localSystemsMap_comp_evaluationAt x _).symm
        (localSystemsMap_comp_evaluationAt x (prod.fst BL BL)).symm
        (localSystemsMap_comp_evaluationAt x (prod.snd BL BL)).symm
        (σ' := 𝟙 _ ≫ evaluationAt x BL) (by rw [Category.comp_id, Category.id_comp]) q).symm
  obtain ⟨T, hT⟩ := T₀.exists_of_iso θ h𝒯 hj hT₀ (hval D D' (ε_ D' D))
  refine ⟨T, γ, (((LanglandsSpectral.colourPullback _).mapIso
    (θ.app (W, W'))).cancel_iso_hom_left _ _).1 ?_, hT⟩
  refine Eq.trans ?_ (hγ.trans (hval W W' (ε_ W' W)).symm)
  rw [← hj, Functor.map_comp, Category.assoc]
  rfl

end SatakeTheory.MainEquivalence

end
