import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Twist
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedKernel
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductPushforward

/-!
# Pullbacks twisted by an invertible sheaf

Pullback of sheaves along a map, tensored with an invertible sheaf, has a right adjoint as soon as
pullback has one, and the right adjoint preserves small colimits if that of pullback does.  This
holds for the projection of the product of a perfect Artin stack with any prestack.  Twisted
pullbacks compose with pullbacks.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.Tori.exists_adjunction_twistedPullback`: the right adjoint;
* `SatakeTheory.Tori.exists_adjunction_twistedPullback_prodSnd`: products with perfect stacks;
* `SatakeTheory.Tori.areNaturallyEquivalent_twistedPullback_comp`: composites.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Y D : Prestack k}

/-- The pullback of sheaves along `f`, tensored with the sheaf `O`. -/
abbrev twistedPullback (f : Y ⟶ D)
    (T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}))
    (O : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    underlyingQCat (qcohMonoidal hq D) ⟶ underlyingQCat (qcohMonoidal hq Y) :=
  ObjectProperty.homMk (underlyingPullback f ≫ lift (𝟙 _) (SSet.const O) ≫ T)

variable {f : Y ⟶ D}
  {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
  (hT : (qcohMonoidal hq Y).IsTensorProduct T) {O O' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
  (hO : sheafClass O * sheafClass O' = 1)

include hT hO in
/-- **The right adjoint of a twisted pullback** preserves small colimits if the pushforward does. -/
theorem exists_adjunction_twistedPullback
    {G : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq Y) (isSymMonFunctor_pullback hq f)) G) :
    ∃ P, Nonempty (InfinityCat.Adjunction (twistedPullback hq f T O) P) ∧
      (SSet.PreservesSmallColimits.{u} G.hom → SSet.PreservesSmallColimits.{u} P.hom) := by
  obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 hO
  have hE := LanglandsSpectral.RankOne.isEquivalence_tensor_const (C := qcohMonoidal hq Y) hT e
  obtain ⟨N, ⟨a⟩, ⟨a'⟩, -⟩ := exists_adjoints_of_isEquivalence
    (Φ := (ObjectProperty.homMk (lift (𝟙 _) (SSet.const O) ≫ T) :
      underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq Y))) hE
  obtain ⟨b⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩
  obtain ⟨b'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a'⟩
  obtain ⟨c⟩ := adj.nonempty_comp b
  have : Quasicategory (underlyingQCat (qcohMonoidal hq Y)).obj :=
    (underlyingQCat (qcohMonoidal hq Y)).property
  exact ⟨_, ⟨c⟩, fun hG => PresentableObj.preservesSmallColimits_comp
    (InfinityCat.preservesSmallColimits_of_adjunction b') hG⟩

omit hT hO in
/-- **Twisted pullbacks to a product with a perfect Artin stack** have right adjoints that preserve
small colimits. -/
theorem exists_adjunction_twistedPullback_prodSnd {W : Prestack k} (hW : IsPerfectArtinStack W)
    (D : Prestack k)
    {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
      (QCoh (prod W D) : SSet.{u + 1})} (hT : (qcohMonoidal hq (prod W D)).IsTensorProduct T)
    {O O' : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O * sheafClass O' = 1) :
    ∃ P, Nonempty (InfinityCat.Adjunction (twistedPullback hq (prod.snd W D) T O) P) ∧
      SSet.PreservesSmallColimits.{u} P.hom := by
  obtain ⟨G, adj, hG⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  obtain ⟨P, hP, h⟩ := exists_adjunction_twistedPullback hq hT hO adj
  exact ⟨P, hP, h hG⟩

include hT in
/-- **Twisted pullbacks compose with pullbacks.** -/
theorem areNaturallyEquivalent_twistedPullback_comp {Y' : Prestack k} (g : Y' ⟶ Y)
    {T' : (QCoh Y' : SSet.{u + 1}) ⊗ (QCoh Y' : SSet.{u + 1}) ⟶ (QCoh Y' : SSet.{u + 1})}
    (hT' : (qcohMonoidal hq Y').IsTensorProduct T') {N : (QCoh Y' : SSet.{u + 1}) _⦋0⦌}
    (hN : sheafClass N = pullbackClass g (sheafClass O)) :
    AreNaturallyEquivalent ((twistedPullback hq f T O).hom ≫ underlyingPullback g)
      (twistedPullback hq (g ≫ f) T' N).hom := by
  have : Quasicategory (QCoh Y' : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y')).property
  have h₁ := (LanglandsSpectral.RK1.areNaturallyEquivalent_pullback_tensor_const hq g O hT
    hT').comp_left (underlyingPullback f)
  have h₂ := (LanglandsTheory.areNaturallyEquivalent_tensor_of_sheafClass_eq hq (T := T')
    (hN.trans (pullbackClass_sheafClass g O))).comp_left (underlyingPullback (g ≫ f))
  change AreNaturallyEquivalent ((underlyingPullback f ≫ lift (𝟙 _) (SSet.const O) ≫ T) ≫
    underlyingPullback g) (underlyingPullback (g ≫ f) ≫ lift (𝟙 _) (SSet.const N) ≫ T')
  rw [underlyingPullback_comp] at h₂ ⊢
  simp only [Category.assoc] at h₁ h₂ ⊢
  exact h₁.symm.trans h₂.symm

end SatakeTheory.Tori

end
