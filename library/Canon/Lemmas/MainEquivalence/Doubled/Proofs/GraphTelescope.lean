import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentZeroSection
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LineTelescope
import Canon.Lemmas.MainEquivalence.Doubled.CharacterGraph
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralTranslates
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.RestrictedLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorValues

/-!
# Functions on the graph of a character

Let `M` be a reductive group with a character.  Local systems with values in `M` map to those with
values in the product of `M` with the multiplicative group.  The functions on the graph are a
telescope of labels.

## Main results

* `MainEquivalence.exists_graphTelescope`: the telescope.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat HopfAlgebra FDComod LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.DerivedFoundations SatakeTheory.Tori BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {BM BT : Prestack k} {L : Type u}
  [CommRing L] [HopfAlgebra k L] [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)]
  {ηM : classifyingPoints k L ⟶ BM.obj}
  {ηT : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BT.obj}

omit [IsAlgClosed k] [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)] in
/-- The values in exterior products of labels are the exterior products of the values. -/
theorem exists_isMonoidal_exteriorValues {T : Type u} [CommRing T] [HopfAlgebra k T]
    {ηT : classifyingPoints k T ⟶ BT.obj} (hηM : IsClassifyingStack k L ηM)
    (hηT : IsClassifyingStack k T ηT) {G : _} (hG : IsRealisation ηM G) {G₂ : _}
    (hG₂ : IsRealisation ηT G₂) {GB : _} (hGB : IsRealisation (productClassifyingMap ηM ηT) GB) :
    ∃ θ : exteriorRepresentations k L T ⋙ hGB.sheaves ≅ exteriorValues hG.sheaves hG₂.sheaves,
      NatTrans.IsMonoidal θ.hom := by
  obtain ⟨i₁, _⟩ := IsRealisation.exists_sheaves_iso
    (isInducedClassifyingMap_fst (ηZ := ηT) hηM) hG hGB
  obtain ⟨i₂, _⟩ := IsRealisation.exists_sheaves_iso
    (isInducedClassifyingMap_snd (η := ηM) hηT) hG₂ hGB
  have h₁ : NatTrans.IsMonoidal i₁.symm.hom := inferInstanceAs (NatTrans.IsMonoidal i₁.inv)
  have h₂ : NatTrans.IsMonoidal i₂.symm.hom := inferInstanceAs (NatTrans.IsMonoidal i₂.inv)
  exact ⟨Joint.tensorValuesIso hGB.sheaves i₁.symm i₂.symm,
    isMonoidal_tensorValuesIso hGB.sheaves i₁.symm i₂.symm⟩

/-- Functions on the kernel of a character of a product are a telescope of pairs of labels. -/
theorem IsOpenOrbit.exists_exteriorTelescope {T : Type u} [CommRing T] [HopfAlgebra k T]
    [Algebra.FiniteType k (L ⊗[k] T)] [ConnectedSpace (PrimeSpectrum (L ⊗[k] T))]
    {ηT : classifyingPoints k T ⟶ BT.obj} (hH : HopfAlgebra.IsReductive k (L ⊗[k] T))
    (hL : HopfAlgebra.IsReductive k L) (hηM : IsClassifyingStack k L ηM)
    (hηT : IsClassifyingStack k T ηT) {G : _} (hG : IsRealisation ηM G) {G₂ : _}
    (hG₂ : IsRealisation ηT G₂) {π : L ⊗[k] T →ₐc[k] L}
    {c : AffineCoaction k (L ⊗[k] T) (MvPolynomial Unit k)} {d : BM ⟶ prod BM BT}
    (hd : IsInducedClassifyingMap π ηM (productClassifyingMap ηM ηT) d)
    (hv : IsOpenOrbit c (MvPolynomial.aeval 1) π (Ideal.span {.X ()})) {y : L ⊗[k] T}
    (hy : IsGroupLikeElem k y) (hc : c.coact (.X ()) = antipode k y ⊗ₜ .X ())
    {J l : FDComod.{u, u} k L × FDComod.{u, u} k T}
    (hJ : ∀ m : (exteriorRepresentations k L T).obj J,
      ((exteriorRepresentations k L T).obj J).coact m = m ⊗ₜ y)
    (hJ₁ : Module.finrank k ((exteriorRepresentations k L T).obj J) = 1)
    (hl : ∀ m : (exteriorRepresentations k L T).obj l,
      ((exteriorRepresentations k L T).obj l).coact m = m ⊗ₜ antipode k y)
    (hl₁ : Module.finrank k ((exteriorRepresentations k L T).obj l) = 1) (i : 𝟙_ _ ≅ l ⊗ J)
    {C : sheafColours (localSystems X (prod BM BT))}
    {η₁ : (colourPullback (universalMap X (prod BM BT))).obj
      ((exteriorValues hG.sheaves hG₂.sheaves).obj J) ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη₁ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η₁)
    {A : sheafColours (localSystems X (prod BM BT))}
    {β : (colourPullback (localSystemsMap X d)).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X d) β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X (prod BM BT))))] :
    Nonempty (LabelTelescope.{u} (Ψ := exteriorValues hG.sheaves hG₂.sheaves ⋙
      colourPullback (evaluationAt x (prod BM BT))) (J := J) (insertSheaf x η₁)
        (ofSheafColours _) ((ofSheafColours _).obj A)) := by
  have hηB := isClassifyingStack_productClassifyingMap hηM hηT
  obtain ⟨GB, hGB⟩ := exists_isRealisation hηB
  obtain ⟨θ, hθ⟩ := exists_isMonoidal_exteriorValues hηM hηT hG hG₂ hGB
  exact hv.exists_lineTelescope_of_iso x _ hH hL hηB hηM hd hGB θ hy hc hJ hJ₁ hl hl₁ i hη₁ hβ

/-- **Functions on the graph of a character** are a telescope of labels. -/
theorem exists_graphTelescope (hL : HopfAlgebra.IsReductive k L) (hηM : IsClassifyingStack k L ηM)
    (hηT : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηT) {G : _} (hG : IsRealisation ηM G)
    {G₂ : _} (hG₂ : IsRealisation ηT G₂) {χ : AddMonoidAlgebra k ℤ →ₐc[k] L} {q : BM ⟶ BT}
    (hq : IsInducedClassifyingMap χ ηM ηT q) {U : FDComod.{u, u} k L}
    (hU : Nonempty (U ≅ (corestrict χ.toCoalgHom).obj (weightLine k (-1))))
    {C : sheafColours (localSystems X (prod BM BT))}
    {η₁ : (colourPullback (universalMap X (prod BM BT))).obj
      ((exteriorValues hG.sheaves hG₂.sheaves).obj (U, weightLine k 1)) ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη₁ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η₁)
    {A : sheafColours (localSystems X (prod BM BT))}
    {β : (colourPullback (localSystemsMap X (prod.lift (𝟙 BM) q))).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X (prod.lift (𝟙 BM) q)) β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X (prod BM BT))))] :
    Nonempty (LabelTelescope.{u} (Ψ := exteriorValues hG.sheaves hG₂.sheaves ⋙
      colourPullback (evaluationAt x (prod BM BT))) (J := (U, weightLine k 1)) (insertSheaf x η₁)
        (ofSheafColours _) ((ofSheafColours _).obj A)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hH, _⟩ := isReductive_tensorProduct hL (isReductive_multiplicative (k := k))
  have : Algebra.FiniteType k (L ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := L) inferInstance inferInstance
  -- the graph is the stabiliser of a point of a line
  obtain ⟨π, c, hπ₁, hπ₂, hy, hc, hv⟩ := exists_isOpenOrbit_graph χ
  have hd : IsInducedClassifyingMap π ηM (productClassifyingMap ηM ηT) (prod.lift (𝟙 BM) q) :=
    isInducedClassifyingMap_lift (hπ₁ ▸ isInducedClassifyingMap_id ηM) (hπ₂ ▸ hq)
  obtain ⟨l, hJ, hJ₁, hl, hl₁, ⟨i⟩⟩ := exists_graphLabels χ hU
  exact hv.exists_exteriorTelescope x hH hL hηM hηT hG hG₂ hd hy hc hJ hJ₁ hl hl₁ i hη₁ hβ

end MainEquivalence

end
