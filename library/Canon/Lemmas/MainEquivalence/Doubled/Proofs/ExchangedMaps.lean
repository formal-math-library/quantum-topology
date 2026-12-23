import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentZeroSection
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.Doubled.CentralPoints
import Canon.Lemmas.MainEquivalence.Doubled.ImageMaps
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ExchangedValues
import Canon.Lemmas.MainEquivalence.Doubled.ValueFunctors
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LeviImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.LeviWeights.CentralWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WeightClosure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint

/-!
# The exchange of values of a Langlands functor

Let `M` be a Levi subgroup and `s` an automorphism of `M` that is the conjugation by an element of
the group.  If `s` exchanges two retractions of `M` to a subgroup, then the values of the Langlands
functor at inverse images along them agree, provided that there are no values at the colours of
weights other than zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_comp_toImage_eq_of_conjugation`: the exchange of the values.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Opposite SSet InfinityCat AlgebraicGeometry ClassicalLanglands
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.CoarseFunctor _root_.MainEquivalence

open Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

/-- The maps to the direct image as maps of sections. -/
theorem exists_toImage {O : Type*} [Category* O] {Φ : Oᵒᵖ ⥤ Cat.{v, w}} {A A' : O} {d : A' ⟶ A}
    {T : Φ.obj (op A') ⥤ Φ.obj (op A)} (b : pull Φ d ⊣ T) {q₁ q₂ : A ⟶ A'} (h₁ : d ≫ q₁ = 𝟙 A')
    (h₂ : d ≫ q₂ = 𝟙 A')
    {P : ∀ N, ((pull Φ q₁).obj N ⟶ T.obj N) → ((pull Φ q₂).obj N ⟶ T.obj N) → Prop}
    (h : ∀ N, P N (toDirectImage b h₁ N) (toDirectImage b h₂ N)) :
    ∃ (i₁ : pull Φ q₁ ⋙ pull Φ d ≅ 𝟭 _) (i₂ : pull Φ q₂ ⋙ pull Φ d ≅ 𝟭 _),
      ∀ N, P N (toImage b i₁ (𝟙 N)) (toImage b i₂ (𝟙 N)) := by
  refine ⟨eqToIso (((pull_comp Φ d q₁).symm.trans (congrArg (pull Φ) h₁)).trans (pull_id Φ A')),
    eqToIso (((pull_comp Φ d q₂).symm.trans (congrArg (pull Φ) h₂)).trans (pull_id Φ A')),
    fun N => ?_⟩
  have e {q : A ⟶ A'} (h : d ≫ q = 𝟙 A') : toImage b (eqToIso (((pull_comp Φ d q).symm.trans
      (congrArg (pull Φ) h)).trans (pull_id Φ A'))) (𝟙 N) = toDirectImage b h N :=
    congrArg _ (Category.comp_id _)
  rw [e, e]
  exact h N

section Section

variable {k : Type u} [Field k] {L : Over (animatedAlgebras k) ⥤ Prestack k} {A B : Type u}
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {φ : A →ₐc[k] B} {ψ : B →ₐc[k] A}
  (h : ψ.comp φ = BialgHom.id k A)

include h

/-- A section of groups gives one of the stacks of a model. -/
theorem map_comp_map_eq_id :
    L.map (classifyingPointsMap ψ) ≫ L.map (classifyingPointsMap φ) = 𝟙 _ :=
  (L.map_comp _ _).symm.trans ((congrArg L.map ((classifyingPointsMap_comp φ ψ).trans
    ((congrArg classifyingPointsMap h).trans classifyingPointsMap_id))).trans (L.map_id _))

/-- A section of groups gives one of the stacks of local systems. -/
theorem systemMap_comp_of_comp_eq (X : Over (Spec (CommRingCat.of k))) :
    systemMap X L ψ ≫ systemMap X L φ = 𝟙 _ :=
  (localSystemsMap_comp X _ _).symm.trans
    ((congrArg (localSystemsMap X) (map_comp_map_eq_id h)).trans (localSystemsMap_id X))

end Section

/-- The maps of the stacks of a model are induced by homomorphisms. -/
theorem isInducedClassifyingMap_map {k : Type u} [Field k]
    {L : Over (animatedAlgebras k) ⥤ Prestack k} (η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _) {A B : Type u}
    [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] (φ : A →ₐc[k] B) :
    IsInducedClassifyingMap φ (η.app (classifyingPoints k B)) (η.app (classifyingPoints k A))
      (L.map (classifyingPointsMap φ)) := by
  have := (show leftFibrations (L.obj (classifyingPoints k A)).proj from
    (L.obj (classifyingPoints k A)).property).innerFibration
  have h : (classifyingPointsMap φ).left ≫ (η.app (classifyingPoints k A)).left =
      (η.app (classifyingPoints k B)).left ≫ (L.map (classifyingPointsMap φ)).hom.left :=
    congrArg (fun f => f.left) (η.naturality (classifyingPointsMap φ))
  rw [IsInducedClassifyingMap, h]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {L : Over (animatedAlgebras k) ⥤ Prestack k} {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _}
  (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H A B C : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {κ : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum T.torus l π κ ρ ζ)
  {ι : H →ₐc[k] B} {s : B →ₐc[k] B} {δ : B →ₐc[k] C} {w g : H →ₐ[k] k} {q₁ q₂ : C →ₐc[k] B}
  {K : Type u} [CommRing K] [HopfAlgebra k K] {Y : StackLine (bunStack X (hopfGroup k K))}
  {c : (halfTwisted Y : SSet.{u + 1}) ⟶ QCoh (localSystems X (stackOf L H))}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L H))) ⥤
    StableHomotopy (isStableCategory_halfTwisted Y)}

include hη hD

/-- **The exchange of values of a Langlands functor**: the inclusion `ι` of a Levi subgroup with an
automorphism `s` that is the conjugation by `w`, and two retractions `q₁`, `q₂` of `δ` that `s`
exchanges. -/
theorem exists_comp_toImage_eq_of_conjugation (hH : IsReductive k H)
    (hc : SSet.PreservesSmallColimits.{u} c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted Y)
      (isStableCategory_qcoh (localSystems X (stackOf L H))) c)
    (p : AddMonoidAlgebra k ℤ →ₐ[k] k) (hs : ι.comp (pointConjugationHom w) = s.comp ι)
    (hw : (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ)).comp
      ((ι.comp (pointConjugationHom g) : H →ₐc[k] B) : H →ₐ[k] B) = w)
    (hg : (δ.comp ι).comp (pointConjugationHom g) = δ.comp ι) (hδ : δ.comp s = δ)
    (h₁ : δ.comp q₁ = BialgHom.id k C) (h₂ : δ.comp q₂ = BialgHom.id k C) (h₁₂ : s.comp q₁ = q₂)
    (h₂₁ : s.comp q₂ = q₁)
    {R : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L B))) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L H)))}
    (a : inverseImage (systemMap X L ι) ⊣ R)
    {T : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L C))) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L B)))}
    (b : inverseImage (systemMap X L δ) ⊣ T)
    (hW : ∀ d ≠ 0, ∀ E, IsWeightColour X (η.app (classifyingPoints k B)) ζ d E →
      ∀ (i : ℤ) (f : e.obj (unitObject _) ⟶ (e.obj (R.obj E))⟦i⟧), f = 0) :
    ∃ i₁ i₂, ∀ (N : _) (i : ℤ)
      (v : e.obj (unitObject _) ⟶ (e.obj (R.obj ((inverseImage (systemMap X L q₁)).obj N)))⟦i⟧),
      ∃ v' : e.obj (unitObject _) ⟶
          (e.obj (R.obj ((inverseImage (systemMap X L q₂)).obj N)))⟦i⟧,
        v ≫ (e.map (R.map (toImage b i₁ (𝟙 N))))⟦i⟧' =
          v' ≫ (e.map (R.map (toImage b i₂ (𝟙 N))))⟦i⟧' := by
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have hζ := hD.isCentralCocharacter
  obtain ⟨z⟩ := Tori.nonempty_curvePoint (X := X)
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k B := hB.1
  have hY := isPerfectArtinStack_localSystems hH (hη (classifyingPoints k H)) (X := X)
  have hY' := isPerfectArtinStack_localSystems hB (hη (classifyingPoints k B)) (X := X)
  -- exact functors that keep coproducts
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (systemMap X L ι))
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have := a.isTriangulated_rightAdjoint
  have (J : Type u) := preservesCoproducts_of_underlyingPullback hY' hY _ a J
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted Y) (hD := isStableCategory_qcoh _) hc
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X (stackOf L H))) (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_halfTwisted Y)
    (hD := isStableCategory_qcoh _) (isCocomplete_halfTwisted Y) hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  let O : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L H))) := unitObject _
  have hO : factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh _)) O :=
    factorsFiniteSums_structureSheaf hY
  refine exists_toImage (Φ := qcohHo) b (systemMap_comp_of_comp_eq h₁ X)
    (systemMap_comp_of_comp_eq h₂ X) (P := fun N t₁ t₂ => ∀ (i : ℤ)
      (v : e.obj (unitObject _) ⟶ (e.obj (R.obj ((inverseImage (systemMap X L q₁)).obj N)))⟦i⟧),
      ∃ v' : e.obj (unitObject _) ⟶ (e.obj (R.obj ((inverseImage (systemMap X L q₂)).obj N)))⟦i⟧,
        v ≫ (e.map (R.map t₁))⟦i⟧' = v' ≫ (e.map (R.map t₂))⟦i⟧' ) fun N i v => ?_
  obtain ⟨V, E, _, _, hE⟩ := Triangulated.exists_valueFunctor k hO adj i
  have hV : ∀ d ≠ 0, ∀ E', IsWeightColour X (η.app (classifyingPoints k B)) ζ d E' →
      ∀ j : ℤ, IsZero (V.obj (R.obj (E'⟦j⟧))) := fun d hd E' hE' j => by
    let ψ : (e.obj (R.obj (E'⟦j⟧)))⟦i⟧ ≅ (e.obj (R.obj E'))⟦j + i⟧ :=
      (shiftFunctor _ i).mapIso (((R ⋙ e).commShiftIso j).app E') ≪≫
        ((shiftFunctorAdd _ j i).app _).symm
    have h (f : e.obj O ⟶ (e.obj (R.obj (E'⟦j⟧)))⟦i⟧) : f = 0 :=
      (cancel_mono ψ.hom).1 ((hW d hd E' hE' _ _).trans zero_comp.symm)
    have : Subsingleton (V.obj (R.obj (E'⟦j⟧))) :=
      ⟨fun f g => (E _).symm.injective ((h _).trans (h _).symm)⟩
    exact ModuleCat.isZero_of_subsingleton _
  obtain ⟨v', hv'⟩ := exists_map_toDirectImage_eq hη X (BasePoint.baseSection k ≫
    ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map z))) hζ p
    (by rw [hζ.pointConjugationHom_eq, BialgHom.comp_id]) hs hw hg hδ
    (systemMap_comp_of_comp_eq h₁ X) (systemMap_comp_of_comp_eq h₂ X) h₁₂ h₂₁
    (localizingClosure_isWeightColour X hH hD (hη _)) a b V hV N (E _ v)
  exact ⟨(E _).symm v', ((E _).injective ((hE _ _).trans ((congrArg _
    ((E _).apply_symm_apply v')).trans (hv'.trans (hE _ _).symm)))).symm⟩

end SatakeTheory.MainEquivalence

end
