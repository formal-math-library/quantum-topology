import Canon.Lemmas.InfinityCat.Operators.KernelSquare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# The kernel functors commute with forgetting the connection

Let `u : A ⟶ D` be any map and `π : W ⟶ V` a map of perfect Artin stacks, and let a kernel on
`W × D` restrict on `W × A` to the pullback of a dualisable kernel on `V × A`.  Then the functor
of the kernel from `QCoh(W)` to `QCoh(D)`, followed by pullback along `u`, is pushforward along
`π` followed by the functor of the kernel on `V × A`.

For `A` an abelian variety, `D` its de Rham prestack, `V` the dual variety and `W` the moduli of
line bundles with connection this says that the transform of D-modules and that of sheaves commute
with the two forgetful functors.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `DerivedGeometry.Prestack.areNaturallyEquivalent_kernel_forgetful`: the square.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W V A D : Prestack k}

include hq in
/-- **The forgetful square**: the functor of `K` followed by pullback along `u` is pushforward
along `π` followed by the functor of `K₀`, when the two kernels agree on `W × A`. -/
theorem areNaturallyEquivalent_kernel_forgetful (hW : IsPerfectArtinStack W)
    (hV : IsPerfectArtinStack V) (u : A ⟶ D) (π : W ⟶ V)
    {S : underlyingQCat (qcohMonoidal hq (Prestack.prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S)
    {S₀ : underlyingQCat (qcohMonoidal hq (Prestack.prod V A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (Prestack.prod V A)) (isSymMonFunctor_pullback hq (prod.snd V A))) S₀)
    {P : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adjP : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq V)
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)) P)
    {T : (QCoh (Prestack.prod W D) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod W D) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod W D) : SSet.{u + 1})} (hT :
      (qcohMonoidal hq (Prestack.prod W D)).IsTensorProduct T)
    {T₀ : (QCoh (Prestack.prod V A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod V A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod V A) : SSet.{u + 1})} (hT₀ :
      (qcohMonoidal hq (Prestack.prod V A)).IsTensorProduct T₀)
    (K : (QCoh (Prestack.prod W D) : SSet.{u + 1}) _⦋0⦌)
    {K₀ : (QCoh (Prestack.prod V A) : SSet.{u + 1}) _⦋0⦌}
    (hK₀ : IsDualisable (qcohProj (Prestack.prod V A)) K₀)
    (e : Edge ((underlyingPullback (prod.map (𝟙 W) u)).app _ K)
      ((underlyingPullback (prod.map π (𝟙 A))).app _ K₀))
    (he : InfinityCat.IsInvertibleEdge e) :
    AreNaturallyEquivalent
      ((underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) ≫
        underlyingPullback u)
      (P.hom ≫ underlyingPullback (prod.fst V A) ≫
        (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  obtain ⟨S₁, adjS₁, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW A
  obtain ⟨P', ⟨adjP'⟩, hp⟩ := exists_pushforward_prodMap hq hW hV π A adjP
  obtain ⟨T₁, hT₁⟩ := (qcohMonoidal hq (Prestack.prod W A)).exists_isTensorProduct_of_isPresentable
  have := hQ (Prestack.prod W A)
  refine Operators.areNaturallyEquivalent_kernel_square
    (A := qcohMonoidal hq W) (V := qcohMonoidal hq V) (W := qcohMonoidal hq (Prestack.prod W D))
    (W₁ := qcohMonoidal hq (Prestack.prod W A)) (W₀ := qcohMonoidal hq (Prestack.prod V A))
    (E := qcohMonoidal hq D) (E' := qcohMonoidal hq A)
    (isSymMonFunctor_pullback hq (prod.map (𝟙 W) u))
    (isSymMonFunctor_pullback hq (prod.map π (𝟙 A)))
    (isSymMonFunctor_pullback hq (prod.snd V A)) (isSymMonFunctor_pullback hq (prod.snd W A))
    (q := ObjectProperty.homMk (underlyingPullback (prod.fst W D)))
    (q₁ := ObjectProperty.homMk (underlyingPullback (prod.fst W A)))
    (q₀ := ObjectProperty.homMk (underlyingPullback (prod.fst V A)))
    (r := ObjectProperty.homMk (underlyingPullback u))
    adjS₁ adjS₀ adjP' ?_ ?_ (areNaturallyEquivalent_pullback_prodSnd hq hW u adjS adjS₁)
    hp.symm hT hT₁ hT₀ K hK₀ e he
  · change AreNaturallyEquivalent
      (underlyingPullback (prod.fst W D) ≫ underlyingPullback (prod.map (𝟙 W) u))
      (underlyingPullback (prod.fst W A))
    rw [← underlyingPullback_comp, prod.map_fst, Category.comp_id]
    exact areNaturallyEquivalent_refl _
  · change AreNaturallyEquivalent
      (underlyingPullback (prod.snd V A) ≫ underlyingPullback (prod.map π (𝟙 A)))
      (underlyingPullback (prod.snd W A))
    rw [← underlyingPullback_comp, prod.map_snd, Category.comp_id]
    exact areNaturallyEquivalent_refl _

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
