import Canon.Lemmas.MainEquivalence.Families.Proofs.GraphSheaves
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FamilyCharts
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.PoleIdeal
import Canon.Lemmas.MainEquivalence.Separated.Proofs.IrreducibleGraph

/-!
# Crystals of families of irreducible local systems

Let `e` be left adjoint to a functor from half-twisted crystals to sheaves on the stack of local
systems that preserves colimits, and let it be linear and right exact up to a shift. Let the dual
group be semisimple. Then the value of `e` at a smooth family of irreducible local systems is finite
on charts, over the functions on the base and the differential operators.

Main result: `SatakeTheory.MainEquivalence.hasFiniteCharts_of_isIrreducible`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne AlgebraicGeometry LanglandsStatement ClassicalLanglands HopfAlgebra
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hG : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hGd : HopfAlgebra.IsReductive k Hd)
  [LieAlgebra.IsKilling k (PointDerivation k Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : A.IsIrreducible)
  [Algebra.Smooth k A.toBunPoint.algebra]

include hG hGd hη hf hA

/-- **The value at a family of irreducible local systems** is finite on charts. -/
theorem hasFiniteCharts_of_isIrreducible
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} [(e ⋙ ofHalfTwisted L).Linear k]
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) {d : ℤ}
    (hd : ∀ E, connectiveHo (localSystems X BG) E → (halfTwistedTStructure hG L).le d (e.obj E))
    {Q : StableHomotopy (isStableCategory_qcoh (pointSlice (localSystems X BG)
        (localSystemPoint f A).pt)) ⥤ StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (adjQ : hoPull (localSystemMap f A) ⊣ Q)
    (φ : A.toBunPoint.algebra ≃ₐ[k] End (CoarseFunctor.unitObject (pointSlice (localSystems X BG)
        (localSystemPoint f A).pt)))
    (β : A.toBunPoint.algebra →ₐ[k] End ((ofHalfTwisted L).obj (e.obj (Q.obj
      (CoarseFunctor.unitObject _)))))
    (hβ : ∀ a, β a = (ofHalfTwisted L).map (e.map (Q.map (φ a)))) : HasFiniteCharts β := by
  have : Algebra.Smooth k Hd := hGd.1
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨R, hR, ι, u, h, hY, hs, ha, I, hI, hIc, hId⟩ :=
    exists_poleModel_isUnitFibre (X := X) hη hGd hm
  let T := pointSlice (localSystems X BG) (localSystemPoint f A).pt
  let x := pointSlice.identityPoint (localSystems X BG) (localSystemPoint f A).pt
  have hx : IsStronglyInitial x := HomInitial.isStronglyInitial_identity _
  have hxA := (DiscretePoint.identity (localSystemPoint f A)).over
  obtain ⟨y, hy, -⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx hxA
  have hT : IsPerfectArtinStack T := CoarseFunctor.isPerfectArtinStack_pointSlice _ _
  have hW := isPerfectArtinStack_localSystems (X := X) hGd hη
  have hS := isAffineMorphism_points_of_dgPointsMap _
    (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hy (localSystems X BG))
  have hΓ {Z : Prestack k} (hZ : IsPerfectArtinStack Z) (g : T ⟶ Z) :
      IsAffineMorphism (Hom.points g) := (isAffineMorphism_pathReplacement_iff _).1
    (isAffineMorphism_pathReplacement_proj _ (isEquivalence_toAnimated k) hZ.1.2.1 ⟨x, hx⟩)
  have := isLeftAdjoint_pullbackColourMap (hm := hm) hS
  have := isLeftAdjoint_pullbackColourMap (hm := hm) (isAffineMorphism_idProdMap ha T)
  have := isLeftAdjoint_pullbackColourMap (hm := hm)
    (hΓ (isPerfectArtinStack_prod hT hW) (Prestack.prod.lift (𝟙 T) (localSystemMap f A)))
  have hΓY := hΓ (isPerfectArtinStack_prod hT hY)
    (Prestack.prod.lift (𝟙 T) (localSystemMap f A ≫ toOpenPole h))
  have := isLeftAdjoint_pullbackColourMap (hm := hm) hΓY
  let adjF := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (pullbackColourMap hm (Prestack.prod.snd T (localSystems X BG)))
  let adjI := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (pullbackColourMap hm (Prestack.prod.map (𝟙 T) (toOpenPole h)))
  let adjΓ := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (pullbackColourMap hm (Prestack.prod.lift (𝟙 T) (localSystemMap f A)))
  let adjY := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (pullbackColourMap hm (Prestack.prod.lift (𝟙 T) (localSystemMap f A ≫ toOpenPole h)))
  obtain ⟨i, ρ, hρ, hi⟩ := exists_unit_of_functions (hm := hm) φ
  obtain ⟨κ, hκ⟩ := exists_graph_iso adjΓ adjF adjQ i hi
  obtain ⟨r⟩ := nonempty_graph_comp_iso adjΓ (toOpenPole h) adjI adjY
  obtain ⟨E, ⟨_⟩⟩ := exists_exactPairing_of_isIrreducible hGd hη hf hA hR h hY hs adjY
  have hcc := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG))
    (isCocomplete_halfTwisted L) hc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := adj.left_adjoint_additive
  let j := (ofHalfTwisted L).mapIso (e.mapIso κ)
  have hj (a) : (j.symm.conjAlgHom k (β a)) ≫ j.hom = j.hom ≫ β a := by
    change (j.hom ≫ β a ≫ j.inv) ≫ j.hom = _
    simp
  refine (hasFiniteCharts_of_exactPairing hG hy (fun n hn => subsingleton_unit_shift_hom_unit hx
    hxA hn) hρ.2 adjF hY hW ha hI hIc hId adj hd adjI ((isConnective hm _).prop_of_iso
      (r.app _).symm (isConnective_pushforward hΓY adjY (isConnective_unit _)))
    ⟨E, ⟨exactPairingCongrLeft (r.app _)⟩⟩ ((j.symm.conjAlgHom k).comp β) fun a => ?_).of_iso j hj
  refine (cancel_mono j.hom).1 ((hj a).trans ?_)
  rw [hβ]
  change (ofHalfTwisted L).map _ ≫ (ofHalfTwisted L).map _ =
    (ofHalfTwisted L).map _ ≫ (ofHalfTwisted L).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ ((e.map_comp _ _).symm.trans ((congrArg e.map (hκ a).symm).trans
    (e.map_comp _ _)))

end SatakeTheory.MainEquivalence
