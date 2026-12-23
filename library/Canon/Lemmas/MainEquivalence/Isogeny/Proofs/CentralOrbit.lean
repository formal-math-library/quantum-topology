import Canon.Lemmas.MainEquivalence.Isogeny.GraphFibreProduct
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralExtension
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralTranslates

/-!
# The orbit of a local system under a central subgroup

Let `K` be a central subgroup of an affine group `G`, with quotient `Q`, and let `p` be a local
system of `G` that is trivial in a commutative quotient `T` of `G`.  The translates of `p` by local
systems of `K` are the local systems of `G` with the image of `p` in `Q`, with a local system of `T`
joined to their image in `T`: the image of the one of `K`.

## Main result

* `SatakeTheory.MainEquivalence.exists_isEquivalence_translates`: the translates.
* `SatakeTheory.MainEquivalence.exists_isEquivalence_orbit`: their images in `T`.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.Tori TensorProduct
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A B C T : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [CommRing C]
  [HopfAlgebra k C] [Algebra.FiniteType k C] [CommRing T] [HopfAlgebra k T]
  [Coalgebra.IsCocomm k T] {φ : A →ₐc[k] B} {ψ : T →ₐc[k] B} {i : B →ₐc[k] C}
  {BA BB BC BT : Prestack k} {ηA : classifyingPoints k A ⟶ BA.obj}
  {ηB : classifyingPoints k B ⟶ BB.obj} {ηC : classifyingPoints k C ⟶ BC.obj}
  {ηT : classifyingPoints k T ⟶ BT.obj}

/-- **The translates of a local system** `p` of `G = Spec B` by those of a central subgroup
`K = Spec C` are the local systems of `G` with the image of `p` in `Q = Spec A`, each with a point
of `W` joined to its image under `κ`. -/
theorem exists_isEquivalence_translates (X : Over (Spec (CommRingCat.of k)))
    (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g)
    (hA : IsClassifyingStack k A ηA) (hB : IsClassifyingStack k B ηB)
    (hC : IsClassifyingStack k C ηC) {q : BB ⟶ BA} (hq : IsInducedClassifyingMap φ ηB ηA q)
    {a : prod BC BB ⟶ BB}
    (ha : IsInducedClassifyingMap (mulCentral hc) (productClassifyingMap ηC ηB) ηB a)
    {W : Prestack k} (κ : localSystems X BB ⟶ W) (p : point k ⟶ localSystems X BB) :
    ∃ (s : localSystems X BC ⟶ localSystems X (prod BC BB))
      (t : localSystems X BC ⟶ fibreProduct (prod.lift (localSystemsMap X q) κ)
        (prod.lift (toPoint W ≫ p ≫ localSystemsMap X q) (𝟙 W))),
      s ≫ localSystemsMap X (prod.fst BC BB) = 𝟙 _ ∧
        s ≫ localSystemsMap X (prod.snd BC BB) = toPoint _ ≫ p ∧
          InfinityCat.IsEquivalence t.hom.left ∧
            t ≫ fibreProduct.fst _ _ = s ≫ localSystemsMap X a := by
  obtain ⟨e, he₁, he₂, he⟩ := exists_isEquivalence_fibreProduct_localSystemsMap X hφ h hc hA hB
    (isClassifyingStack_productClassifyingMap hC hB) hq (mulCentral_apply hc) (fun _ ↦ rfl) ha
    (isInducedClassifyingMap_snd hB)
  let Φ := localSystemsProdIso X BC BB
  let s : localSystems X BC ⟶ localSystems X (prod BC BB) :=
    prod.lift (𝟙 _) (toPoint _ ≫ p) ≫ Φ.inv
  have hs₁ : s ≫ localSystemsMap X (prod.fst BC BB) = 𝟙 _ := by
    rw [show localSystemsMap X (prod.fst BC BB) = Φ.hom ≫ prod.fst _ _ from
      (Prestack.prod.lift_fst _ _).symm]
    simp [s, Prestack.prod.lift_fst]
  have hs₂ : s ≫ localSystemsMap X (prod.snd BC BB) = toPoint _ ≫ p := by
    rw [show localSystemsMap X (prod.snd BC BB) = Φ.hom ≫ prod.snd _ _ from
      (Prestack.prod.lift_snd _ _).symm]
    simp [s, Prestack.prod.lift_snd]
  have sq : IsPullback (localSystemsMap X (prod.fst BC BB)).hom.left
      (localSystemsMap X (prod.snd BC BB)).hom.left (localSystems X BC).obj.hom
      (localSystems X BB).obj.hom :=
    .of_iso_pullback ⟨(Over.w _).trans (Over.w _).symm⟩
      ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso Φ) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  obtain ⟨t, ht, ht'⟩ := exists_isEquivalence_graph κ he (p := p) (s := s)
    (by
      rw [he₂]
      refine IsPullback.of_right ?_ (congrArg (fun m ↦ m.hom.left) hs₂) sq
      have e₁ : s.hom.left ≫ (localSystemsMap X (prod.fst BC BB)).hom.left = 𝟙 _ :=
        congrArg (fun m ↦ m.hom.left) hs₁
      have e₂ : p.hom.left ≫ (localSystems X BB).obj.hom = 𝟙 _ := Over.w p.hom
      rw [e₁, e₂]
      exact IsPullback.id_horiz _)
    (he₂ ▸ MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq
      (localSystems X BC).property)
  exact ⟨s, t, hs₁, hs₂, ht, ht'.trans (congrArg (s ≫ ·) he₁)⟩

/-- **The orbit of a local system** `p` of `G = Spec B` under those of a central subgroup
`K = Spec C`, over the local systems of a commutative group `Spec T` in which `p` is trivial. -/
theorem exists_isEquivalence_orbit (X : Over (Spec (CommRingCat.of k)))
    (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g)
    (hA : IsClassifyingStack k A ηA) (hB : IsClassifyingStack k B ηB)
    (hC : IsClassifyingStack k C ηC) (hT : IsClassifyingStack k T ηT) {q : BB ⟶ BA}
    (hq : IsInducedClassifyingMap φ ηB ηA q) {κ κ₀ : BB ⟶ BT}
    (hκ : IsInducedClassifyingMap ψ ηB ηT κ)
    (hκ₀ : IsInducedClassifyingMap
      ((Bialgebra.unitBialgHom k B).comp (Bialgebra.counitBialgHom k T)) ηB ηT κ₀)
    {π : BC ⟶ BT} (hπ : IsInducedClassifyingMap (i.comp ψ) ηC ηT π)
    {p : point k ⟶ localSystems X BB}
    (hp : InfinityCat.AreNaturallyEquivalentOver (localSystems X BT).proj
      (p ≫ localSystemsMap X κ).hom.left (p ≫ localSystemsMap X κ₀).hom.left) :
    ∃ t : localSystems X BC ⟶ fibreProduct
        (prod.lift (localSystemsMap X q) (localSystemsMap X κ))
        (prod.lift (toPoint (localSystems X BT) ≫ p ≫ localSystemsMap X q) (𝟙 _)),
      InfinityCat.IsEquivalence t.hom.left ∧
        InfinityCat.AreNaturallyEquivalentOver (localSystems X BT).proj
          (t ≫ fibreProduct.snd _ _).hom.left (localSystemsMap X π).hom.left := by
  obtain ⟨a, ha⟩ := exists_inducedMap (isClassifyingStack_productClassifyingMap hC hB) hB
    (mulCentral hc)
  obtain ⟨s, t, hs₁, hs₂, ht, ht'⟩ := exists_isEquivalence_translates X hφ h hc hA hB hC hq ha
    (localSystemsMap X κ) p
  refine ⟨t, ht, ?_⟩
  have := animatedAlgebras.quasicategory k
  have hq' := leftFibrations.isCoCartesianFibration (localSystems X BT).property
  -- the path of the fibre product
  have h₁ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left t.hom.left
    (InfinityCat.areNaturallyEquivalentOver_comp_overHom (localSystems X BT).property
      (prod.snd _ _).hom (fibreProduct.areNaturallyEquivalentOver
        (prod.lift (localSystemsMap X q) (localSystemsMap X κ))
        (prod.lift (toPoint (localSystems X BT) ≫ p ≫ localSystemsMap X q) (𝟙 _))))
  have e₁ : t ≫ (fibreProduct.fst (prod.lift (localSystemsMap X q) (localSystemsMap X κ))
      (prod.lift (toPoint (localSystems X BT) ≫ p ≫ localSystemsMap X q) (𝟙 _)) ≫
        prod.lift (localSystemsMap X q) (localSystemsMap X κ)) ≫ prod.snd _ _ =
          s ≫ localSystemsMap X a ≫ localSystemsMap X κ := by
    rw [Category.assoc, Prestack.prod.lift_snd, reassoc_of% ht']
  have e₂ : t ≫ (fibreProduct.snd (prod.lift (localSystemsMap X q) (localSystemsMap X κ))
      (prod.lift (toPoint (localSystems X BT) ≫ p ≫ localSystemsMap X q) (𝟙 _)) ≫
        prod.lift (toPoint (localSystems X BT) ≫ p ≫ localSystemsMap X q) (𝟙 _)) ≫
          prod.snd _ _ = t ≫ fibreProduct.snd _ _ := by
    rw [Category.assoc, Prestack.prod.lift_snd, Category.comp_id]
  have h₂ := areNaturallyEquivalentOver_central X hc
    (fun _ _ _ ↦ Units.ext (mul_comm _ _)) hB hC hT ha hκ hκ₀ hπ (s := s) (by
      rw [reassoc_of% hs₂, reassoc_of% hs₂]
      exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left (toPoint _).hom.left hp)
  rw [reassoc_of% hs₁] at h₂
  refine InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq'
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq' ?_) h₂
  exact (congrArg₂ (AreNaturallyEquivalentOver _) (congrArg (fun m ↦ m.hom.left) e₁)
    (congrArg (fun m ↦ m.hom.left) e₂)).mp h₁

end SatakeTheory.MainEquivalence
