import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorsAlong
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.IsogenyDatum
import Canon.Lemmas.MainEquivalence.Isogeny.IsomorphicGroups
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralClasses
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralShears
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.HalfTwistedEquivalences
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenousFunctors
import Canon.Lemmas.MainEquivalence.Torus.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ProductData

/-!
# The vacuum sheaf and central tori of the dual group

A Langlands functor after its left adjoint is the tensor product with the sheaf that it gives to the
vacuum object.  This sheaf does not see a central torus of the dual group: its pullbacks to two
families of local systems agree when the families agree for the quotient by the torus.

## Main results

* `SatakeTheory.MainEquivalence.pullbackClass_mulCentral`
* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_tensorClass_iso_forall_pullbackClass_eq`
* `SatakeTheory.MainEquivalence.exists_values_iso_sections`: values of sheaves from a fibre of the map
  to local systems of the quotient.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra
  LanglandsTheory.BunPicard SatakeTheory.CoarseFunctor _root_.MainEquivalence TensorProduct Simplicial

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Linear forms on a sum are pairs of linear forms. -/
theorem bijective_coprod_dualMap (M N : Type*) [AddCommGroup M] [AddCommGroup N] :
    Function.Bijective ((LinearMap.fst ℤ M N).dualMap.toAddMonoidHom.coprod
      (LinearMap.snd ℤ M N).dualMap.toAddMonoidHom) :=
  (LinearMap.coprodEquiv ℤ (M := M) (M₂ := N) (M₃ := ℤ)).bijective

variable {H Hd Λ L : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- **The vacuum sheaf of a Langlands functor does not see a central torus** of the dual group whose
characters are the linear forms on a lattice. -/
theorem pullbackClass_mulCentral_dual (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (D : LanglandsDatum X P Pd)
    {i : Hd →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ L)}
    (hc : ∀ (R : CommAlgCat.{u} k) (z : Points k _ R) (g : Points k Hd R),
      Commute (pointsPrecomp i R z) g) {B : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k (Module.Dual ℤ L) ⊗[k] Hd) ⟶ B.obj}
    (hη : IsClassifyingStack k _ η) {f g : B ⟶ D.BG}
    (hf : IsInducedClassifyingMap (mulCentral hc) η D.η f)
    (hg : IsInducedClassifyingMap (FDComod.includeRightBialgHom k _ Hd) η D.η g) :
    pullbackClass (localSystemsMap X f) (sheafClass (D.functor.obj D.vacuum).as.as) =
      pullbackClass (localSystemsMap X g) (sheafClass (D.functor.obj D.vacuum).as.as) := by
  have : Algebra.Smooth k Hd := hGd.1
  have := connectedSpace_addMonoidAlgebra k L
  have := finiteType_addMonoidAlgebra k L
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ L)
  have := finiteType_addMonoidAlgebra k (Module.Dual ℤ L)
  have hTr := isReductive_addMonoidAlgebra k L
  have hTdr := isReductive_addMonoidAlgebra k (Module.Dual ℤ L)
  obtain ⟨hr, _⟩ := isReductive_tensorProduct hTr hG
  obtain ⟨hrd, _⟩ := isReductive_tensorProduct hTdr hGd
  have : Algebra.Smooth k (AddMonoidAlgebra k L ⊗[k] H) := hr.1
  have : Algebra.Smooth k (AddMonoidAlgebra k (Module.Dual ℤ L) ⊗[k] Hd) := hrd.1
  obtain ⟨T, hT, -⟩ := exists_torusPinning L k
  obtain ⟨Td, hTd, -⟩ := exists_torusPinning (Module.Dual ℤ L) k
  have hT' : Function.Injective T.torus := hT ▸ Function.injective_id
  have hTdual := isDual_of_injective hT' (hTd ▸ Function.injective_id : Function.Injective Td.torus)
  obtain ⟨Q, hQ⟩ := exists_isProduct hTr hG T P (j₁ := .inl L Λ) (j₂ := .inr L Λ) <| by
    rw [AddMonoidHom.coprod_inl_inr]
    exact Function.bijective_id
  obtain ⟨Qd, hQd⟩ := exists_isProduct hTdr hGd Td Pd
    (j₁ := (LinearMap.fst ℤ L Λ).dualMap.toAddMonoidHom)
    (j₂ := (LinearMap.snd ℤ L Λ).dualMap.toAddMonoidHom) (bijective_coprod_dualMap L Λ)
  obtain ⟨φ, f, φd, hφ, hφd, hb, hbd, hm⟩ :=
    exists_isIsogeny_mulCentral hG hGd hdual hT' hTd hQ hQd hc
  have hunits : HasInvertibleUnits X T Td := hasInvertibleUnits_of_simpleRoots_eq_empty hTr hTdr
    hTdual (Set.subset_eq_empty ((T.simpleRoots_subset.trans T.positiveRoots_subset).trans
      (BorelTorus.roots_eq_empty_of_injective hT').subset) rfl)
  have hunit (E : LanglandsDatum X T Td) : IsIso E.adj.unit := hunits _ _ _ _ _ _ _
    E.isLocallyFreeOfRank E.nonempty_iso E.isClassifyingStack E.isDetLine E.isSatakeMap
    E.isVacuumCoefficient E.preservesSmallColimits E.hasLanglandsLaws _ E.adj
  obtain ⟨E, hE⟩ := exists_langlandsDatum hTr hTdr hTdual D.isLocallyFreeOfRank D.nonempty_iso
  have := hunit E
  obtain ⟨D₂, F, -⟩ := exists_productDatum hTr hTdr hTdual hG hGd hdual hQ hQd E D hE
  have hQdual := hQ.isDual hTr hG hTdr hGd hTdual hdual hQd
  obtain ⟨D₁, r, hθ, hr', hS⟩ := exists_langlandsDatum_isogeny hr hr hrd hrd hQdual hφ hφd D₂
  obtain ⟨E', D', -, F', -⟩ :=
    exists_productCoefficients hTr hTdr hTdual hG hGd hdual hQ hQd D₁
  have := hunit E'
  obtain ⟨e⟩ := nonempty_iso_pullback_isogeny (X := X) hr hr hφ D₁.isDetLine D₂.isDetLine
  obtain ⟨q, ⟨adj⟩⟩ := exists_hoPull_adjunction
    (isPerfectArtinStack_localSystems (X := X) hrd D₁.isClassifyingStack)
    (isPerfectArtinStack_localSystems (X := X) hrd D₂.isClassifyingStack) (localSystemsMap X r)
  obtain ⟨j⟩ := nonempty_iso_langlands_isogeny hr hr hrd hrd hQdual hφ hφd D₁ D₂ hθ hr' hS e adj
  have : (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).IsEquivalence :=
    isEquivalence_pullHalfTwisted (isPointEquivalence_bunStackMap X hb) e
  let G := F'.precomp hr' adj _ j
  obtain ⟨t⟩ := D₂.nonempty_comp_functor_iso hr hrd
  have h₁ := F.eq_pullbackClass hTdr hGd (bijective_pointsPair_tensor Hd) t
  have h₂ := G.eq_pullbackClass hTdr hGd (fun R => (bijective_pointsPair_tensor Hd R).comp
    (Tori.bijective_pointsPrecomp (BialgEquiv.ofBijective φd hbd) R)) t
  have hD := D.isClassifyingStack
  have hD' := D'.isClassifyingStack
  obtain ⟨q', hq', h₂'⟩ : ∃ q' : D₂.BG ⟶ D'.BG,
      IsInducedClassifyingMap (mulCentral hc) D₂.η D'.η q' ∧
        sheafClass (D₂.functor.obj D₂.vacuum).as.as = pullbackClass (localSystemsMap X q')
          (sheafClass (D'.functor.obj D'.vacuum).as.as) := ⟨G.q₂, hm ▸ G.isInduced₂, h₂⟩
  exact pullbackClass_eq_of_mulCentral hc hη D₂.isClassifyingStack hD hD' F.isInduced₂ hq'
    (h₁.symm.trans h₂') hf hg

/-- **The vacuum sheaf of a Langlands functor does not see a central torus** of the dual group: its
pullbacks along the product with the torus and along the projection agree. -/
theorem pullbackClass_mulCentral (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (D : LanglandsDatum X P Pd) {Y : Type u} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] {i : Hd →ₐc[k] AddMonoidAlgebra k Y}
    (hc : ∀ (R : CommAlgCat.{u} k) (z : Points k _ R) (g : Points k Hd R),
      Commute (pointsPrecomp i R z) g) {B : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k Y ⊗[k] Hd) ⟶ B.obj}
    (hη : IsClassifyingStack k _ η) {f g : B ⟶ D.BG}
    (hf : IsInducedClassifyingMap (mulCentral hc) η D.η f)
    (hg : IsInducedClassifyingMap (FDComod.includeRightBialgHom k _ Hd) η D.η g) :
    pullbackClass (localSystemsMap X f) (sheafClass (D.functor.obj D.vacuum).as.as) =
      pullbackClass (localSystemsMap X g) (sheafClass (D.functor.obj D.vacuum).as.as) := by
  let e := Module.evalEquiv ℤ Y
  let u : AddMonoidAlgebra k Y →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ (Module.Dual ℤ Y)) :=
    AddMonoidAlgebra.mapDomainBialgHom k e.toLinearMap.toAddMonoidHom
  let v : AddMonoidAlgebra k (Module.Dual ℤ (Module.Dual ℤ Y)) →ₐc[k] AddMonoidAlgebra k Y :=
    AddMonoidAlgebra.mapDomainBialgHom k e.symm.toLinearMap.toAddMonoidHom
  have huv : v.comp u = .id k _ := by
    rw [← AddMonoidAlgebra.mapDomainBialgHom_comp]
    exact (congrArg _ (AddMonoidHom.ext e.symm_apply_apply)).trans
      AddMonoidAlgebra.mapDomainBialgHom_id
  have hc₁ (R : CommAlgCat.{u} k) (z : Points k _ R) (g : Points k Hd R) :
      Commute (pointsPrecomp (u.comp i) R z) g := hc R (pointsPrecomp u R z) g
  obtain ⟨B', η', -, hη', -⟩ := exists_classifyingStack_point k
    (AddMonoidAlgebra k (Module.Dual ℤ (Module.Dual ℤ Y)) ⊗[k] Hd) (isEquivalence_toAnimated k)
  obtain ⟨w, hw⟩ := exists_inducedMap hη hη' (Bialgebra.TensorProduct.map v (.id k Hd))
  obtain ⟨f', hf'⟩ := exists_inducedMap hη' D.isClassifyingStack (mulCentral hc₁)
  obtain ⟨g', hg'⟩ := exists_inducedMap hη' D.isClassifyingStack
    (FDComod.includeRightBialgHom k _ Hd)
  have h := pullbackClass_mulCentral_dual hG hGd hdual D hc₁ hη' hf' hg'
  have ef := Tori.isInducedClassifyingMap_comp hw hf'
  have eg := Tori.isInducedClassifyingMap_comp hw hg'
  have em : (Bialgebra.TensorProduct.map v (.id k Hd)).comp (mulCentral hc₁) = mulCentral hc :=
    map_comp_mulCentral hc₁ (by rw [← BialgHom.comp_assoc, huv, BialgHom.id_comp]) hc
  have ei : (Bialgebra.TensorProduct.map v (.id k Hd)).comp (FDComod.includeRightBialgHom k _ Hd) =
      FDComod.includeRightBialgHom k _ Hd := BialgHom.ext fun b => congrArg (· ⊗ₜ b) (map_one v)
  rw [em] at ef
  rw [ei] at eg
  rw [pullbackClass_eq_of_isInduced hη D.isClassifyingStack hf ef,
    pullbackClass_eq_of_isInduced hη D.isClassifyingStack hg eg, pullbackClass_localSystemsMap_comp,
    h, ← pullbackClass_localSystemsMap_comp]

/-- **INV**: a Langlands functor after its left adjoint is the tensor product with a sheaf that does
not see the local systems of a central torus. -/
theorem LanglandsDatum.exists_tensorClass_iso_forall_pullbackClass_eq (hG : IsReductive k H)
    (hGd : IsReductive k Hd) (hdual : P.IsDual Pd) (D : LanglandsDatum X P Pd) {A Y : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup Y] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] {φ : A →ₐc[k] Hd} {i : Hd →ₐc[k] AddMonoidAlgebra k Y}
    (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] Hd).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : Points k _ R) (g : Points k Hd R),
      Commute (pointsPrecomp i R z) g)
    {BA : Prestack k} {ηA : classifyingPoints k A ⟶ BA.obj} (hA : IsClassifyingStack k A ηA)
    {q : D.BG ⟶ BA} (hq : IsInducedClassifyingMap φ D.η ηA q) :
    ∃ a, Nonempty (D.e ⋙ D.functor ≅ Tori.tensorClass a) ∧ ∀ {Z : Prestack k} {x y : Z ⟶ D.LS},
      AreNaturallyEquivalentOver (localSystems X BA).proj (x ≫ localSystemsMap X q).hom.left
        (y ≫ localSystemsMap X q).hom.left → pullbackClass x a = pullbackClass y a := by
  have := finiteType_addMonoidAlgebra k Y
  obtain ⟨B, η, -, hη, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k Y ⊗[k] Hd)
    (isEquivalence_toAnimated k)
  obtain ⟨f, hf⟩ := exists_inducedMap hη D.isClassifyingStack (mulCentral hc)
  obtain ⟨g, hg⟩ := exists_inducedMap hη D.isClassifyingStack
    (FDComod.includeRightBialgHom k _ Hd)
  exact ⟨_, D.nonempty_comp_functor_iso hG hGd, pullbackClass_eq_of_invariant X hφ h hc hA
    D.isClassifyingStack hη hq (mulCentral_apply hc) (fun _ => rfl) hf hg
      (pullbackClass_mulCentral hG hGd hdual D hc hη hf hg)⟩

/-- Let the dual group be a torsor under a central torus over a group `Q`.  The values at sheaves
that come from a fibre of `LS_M ⟶ LS_Q` depend on their sections alone. -/
theorem exists_values_iso_sections (hG : IsReductive k H)
    (hGd : IsReductive k Hd) (hdual : P.IsDual Pd) (D : LanglandsDatum X P Pd) {A Y : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup Y] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] {φ : A →ₐc[k] Hd} {i : Hd →ₐc[k] AddMonoidAlgebra k Y}
    (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] Hd).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : Points k _ R) (g : Points k Hd R),
      Commute (pointsPrecomp i R z) g)
    {BA : Prestack k} {ηA : classifyingPoints k A ⟶ BA.obj} (hA : IsClassifyingStack k A ηA)
    {q : D.BG ⟶ BA} (hq : IsInducedClassifyingMap φ D.η ηA q)
    {p : point k ⟶ D.LS} {Z : Prestack k} (hZ : IsPerfectArtinStack Z) {o : Z ⟶ D.LS}
    (ho : AreNaturallyEquivalentOver (localSystems X BA).proj
      (o ≫ localSystemsMap X q).hom.left (toPoint Z ≫ p ≫ localSystemsMap X q).hom.left)
    {o₁ Γ} (adj : hoPull o ⊣ o₁) (adj' : hoPull (toPoint Z) ⊣ Γ) (j : ℤ) :
    ∃ Φ, Nonempty (o₁ ⋙ D.e ⋙ coyoneda.obj (Opposite.op (D.vacuum⟦j⟧)) ≅ Γ ⋙ Φ) := by
  obtain ⟨a, ⟨t⟩, ha⟩ := D.exists_tensorClass_iso_forall_pullbackClass_eq hG hGd hdual hφ h hc hA hq
  exact D.exists_values_iso_of_constant hGd t hZ adj adj' j (b := pullbackClass p a)
    ((ha (y := toPoint Z ≫ p) (by rwa [Category.assoc])).trans
      (pullbackClass_pullbackClass _ _ _).symm)

end SatakeTheory.MainEquivalence

end
