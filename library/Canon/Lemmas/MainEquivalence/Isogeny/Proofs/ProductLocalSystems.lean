import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentZeroSection

/-!
# Maps to the local systems of a product of groups

A map to pairs of local systems comes from one to the local systems of the product of the groups.

## Main results

* `SatakeTheory.MainEquivalence.exists_comp_lift_localSystemsMap`
* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_comp_fst`: a map whose pairs have a
  constant first component.
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry LanglandsStatement
  DerivedGeometry.Prestack LanglandsTheory LanglandsSpectral
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- The first components of a map to a product that comes from one point in it. -/
theorem areNaturallyEquivalentOver_comp_fst {M S S' T T' : Prestack k} {e : M ⟶ Prestack.prod S T}
    {b : S' ⟶ Prestack.prod S T} {a : point k ⟶ S} (hb : b ≫ Prestack.prod.fst S T = toPoint S' ≫ a)
    {m : T' ⟶ M} {m' : T' ⟶ S'}
    (h : AreNaturallyEquivalentOver (Prestack.prod S T).proj (m ≫ e).hom.left (m' ≫ b).hom.left)
    {q : M ⟶ S} (hq : e ≫ Prestack.prod.fst S T = q) :
    AreNaturallyEquivalentOver S.proj (m ≫ q).hom.left (toPoint T' ≫ a).hom.left := by
  have h₁ := InfinityCat.areNaturallyEquivalentOver_comp_overHom S.property
    (Prestack.prod.fst S T).hom h
  have e₁ : m ≫ q = (m ≫ e) ≫ Prestack.prod.fst S T := by
    rw [Category.assoc, hq]
  have e₂ : toPoint T' ≫ a = (m' ≫ b) ≫ Prestack.prod.fst S T := by
    rw [Category.assoc, hb, ← Category.assoc, toPoint_ext (m' ≫ toPoint S') (toPoint T')]
  exact (congrArg₂ (AreNaturallyEquivalentOver S.proj) (congrArg (fun m => m.hom.left) e₁)
    (congrArg (fun m => m.hom.left) e₂)).mpr h₁

variable [CharZero k]

variable {H A T : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A] [CommRing T]
  [HopfAlgebra k T] {φ : A →ₐc[k] H} {ψ : T →ₐc[k] H} {BG BA BT : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηA : classifyingPoints k A ⟶ BA.obj}
  {ηT : classifyingPoints k T ⟶ BT.obj} {q : BG ⟶ BA} {κ : BG ⟶ BT}

/-- Maps to the local systems of a product of groups. -/
theorem exists_comp_lift_localSystemsMap (X : Over (Spec (CommRingCat.of k)))
    (hη : IsClassifyingStack k H η) (hA : IsClassifyingStack k A ηA)
    (hT : IsClassifyingStack k T ηT)
    (h : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k H R =>
      (pointsPrecomp φ R p, pointsPrecomp ψ R p))
    (hq : IsInducedClassifyingMap φ η ηA q) (hκ : IsInducedClassifyingMap ψ η ηT κ) {S : Prestack k}
    (b : S ⟶ Prestack.prod (localSystems X BA) (localSystems X BT)) :
    ∃ b₀ : S ⟶ localSystems X BG, AreNaturallyEquivalentOver
      (Prestack.prod (localSystems X BA) (localSystems X BT)).proj
        (b₀ ≫ Prestack.prod.lift (localSystemsMap X q) (localSystemsMap X κ)).hom.left
          b.hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, -, hg⟩ := exists_inverse_lift_of_isInducedClassifyingMap hη hA hT h hq hκ
  let Φ := localSystemsProdIso X BA BT
  refine ⟨b ≫ Φ.inv ≫ localSystemsMap X g, ?_⟩
  have h₁ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left (b ≫ Φ.inv).hom.left
    (InfinityCat.areNaturallyEquivalentOver_comp_overHom (Prestack.prod _ _).property Φ.hom.hom
      (areNaturallyEquivalentOver_localSystemsMap (X := X) hg))
  have e₁ : b ≫ Φ.inv ≫ localSystemsMap X g ≫ Prestack.prod.lift (localSystemsMap X q)
      (localSystemsMap X κ) =
        (b ≫ Φ.inv) ≫ localSystemsMap X (g ≫ Prestack.prod.lift q κ) ≫ Φ.hom := by
    rw [lift_localSystemsMap, localSystemsMap_comp]
    simp [Φ]
  have e₂ : (b ≫ Φ.inv) ≫ localSystemsMap X (𝟙 _) ≫ Φ.hom = b := by
    rw [localSystemsMap_id]
    simp
  exact (congrArg₂ (AreNaturallyEquivalentOver (Prestack.prod _ _).proj)
    (congrArg (fun m => m.hom.left) e₁) (congrArg (fun m => m.hom.left) e₂.symm)).mpr h₁

end SatakeTheory.MainEquivalence
