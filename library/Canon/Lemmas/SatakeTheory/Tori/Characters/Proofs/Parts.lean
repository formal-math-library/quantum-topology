import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterClass
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SpreadGeneration
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TwistedPullback
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.AdjointGeneration

/-!
# Parts of sheaves on a spread prestack

Let `B` be a prestack with a group of classes of invertible sheaves, as the classifying stack of a
torus with its characters.  The part of a sheaf on `B_{X^ι}` for a family of characters is its image
under the right adjoint of the functor that pulls back crystals on the tuples of points and tensors
them with these characters.  If sheaves without maps from such crystals are zero, the parts detect
isomorphisms.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.exists_jointlyConservative_adjoints`: the statement for infinity-categories.
* `SatakeTheory.Tori.exists_characterParts`: the parts.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
  MonoidalCategory CartesianMonoidalCategory
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral
open Limits (IsZero)

noncomputable section

namespace SatakeTheory.Tori

/-- **Right adjoints of functors whose values detect zero** are jointly conservative. -/
theorem exists_jointlyConservative_adjoints {C D : SSet.QCat.{u}} [Quasicategory C.obj]
    [Quasicategory D.obj] (hC : IsStableCategory C.obj) (hCp : InfinityCat.IsPresentable.{w} C.obj)
    (hD : IsStableCategory D.obj) (hDp : InfinityCat.IsPresentable.{w} D.obj) {M : Type*}
    [Small.{w} M] (f : M → (D ⟶ C)) (hf : ∀ m, SSet.PreservesSmallColimits.{w} (f m).hom)
    (h : ∀ Z : hoFunctor.obj C.obj,
      (∀ m N, Subsingleton ((hoFunctor.map (f m).hom).toFunctor.obj N ⟶ Z)) → IsZero Z) :
    ∃ G : M → (C ⟶ D), (∀ m, Nonempty (InfinityCat.Adjunction (f m) (G m))) ∧
      ∀ {x y : C.obj _⦋0⦌} (e : SSet.Edge x y),
        (∀ m, IsInvertibleEdge (e.map (G m).hom)) → IsInvertibleEdge e := by
  choose G hG using fun m => exists_adjunction_of_overObjects (f m)
    (exists_isStronglyFinal_overObjects hDp (hasSmallFillers_of_locallySmall hCp.2.1) (f m).hom
      ((preservesSmallColimits_iff _).1 (hf m)))
  refine ⟨G, hG, fun e he => Adjunction.isInvertibleEdge_of_map_of_generated_family
    (fun m => (hG m).some) {K | ∀ n, Small.{w} (K.obj n)} (fun P hP hc x => ?_) e he⟩
  refine generatesUnderColimits_of_preservesSmallColimits hC hCp hD hDp hf h (· ∈ P) ?_
    (fun K a x hK ha hk => hc K hK a x ha hk) ?_ x
  · rintro s ⟨m, N, ⟨i⟩⟩
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
    exact StableGeneration.prop_of_iso (P := (· ∈ P)) hc i (hP m y)
  · exact fun {a b} g hg ha => StableGeneration.prop_of_iso (P := (· ∈ P)) hc
      (@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class g).1 hg)) ha

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) (X : Over (Spec (CommRingCat.of k)))
  [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {B : Prestack k} {Λ : Type u} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* (SheafClasses B)ˣ) {ι : Type u} [Fintype ι]

/-- **The parts of sheaves on a spread prestack** for families of characters are jointly
conservative, if sheaves without maps from these characters are zero. -/
theorem exists_characterParts
    {hB₀ : Quasicategory (QCoh (spreadPrestack X B ι) : SSet.{u + 1})}
    (hB : InfinityCat.IsPresentable.{u} (QCoh (spreadPrestack X B ι) : SSet.{u + 1}))
    (h : ∀ Z : qcohHo.obj (op (spreadPrestack X B ι)),
      (∀ l N, Subsingleton ((characterFunctor X χ l).obj N ⟶ Z)) → IsZero Z)
    {T : (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) ⊗ (QCoh (spreadPrestack X B ι) :
      SSet.{u + 1}) ⟶ (QCoh (spreadPrestack X B ι) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (spreadPrestack X B ι)).IsTensorProduct T)
    {O : (ι → Λ) → (QCoh (spreadPrestack X B ι) : SSet.{u + 1}) _⦋0⦌}
    (hO : ∀ l, sheafClass (O l) = characterClass X χ ι (.ofAdd l)) :
    ∃ P : (ι → Λ) → (underlyingQCat (qcohMonoidal hq (spreadPrestack X B ι)) ⟶
        underlyingQCat (qcohMonoidal hq (tuplesDeRham X ι))),
      (∀ l, Nonempty (InfinityCat.Adjunction
        (twistedPullback hq (spreadProj X B ι) T (O l)) (P l))) ∧
      ∀ {x y} (e : SSet.Edge x y), (∀ l, IsInvertibleEdge (e.map (P l).hom)) →
        IsInvertibleEdge e := by
  obtain ⟨hX₀, hX⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (spreadPrestack X B ι))).obj := hB₀
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (tuplesDeRham X ι))).obj := hX₀
  refine exists_jointlyConservative_adjoints (C := underlyingQCat (qcohMonoidal hq _))
    (D := underlyingQCat (qcohMonoidal hq _)) (isStableCategory_qcoh _) hB
    (isStableCategory_qcoh _) hX _ (fun l => ?_) fun Z hZ => h Z fun l N => ?_
  · obtain ⟨O', hO'⟩ := exists_sheafClass_eq
      ((characterClass X χ ι (.ofAdd l))⁻¹ : (SheafClasses (spreadPrestack X B ι))ˣ).val
    obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 ((congrArg₂ (· * ·) (hO l) hO').trans
      (characterClass X χ ι (.ofAdd l)).mul_inv)
    exact PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_underlyingPullback_field _) (IsEquivalence.preservesSmallColimits
        (LanglandsSpectral.RankOne.isEquivalence_tensor_const
          (C := qcohMonoidal hq (spreadPrestack X B ι)) hT e))
  · obtain ⟨i⟩ := nonempty_twist_iso_tensorClass hq hT (O l)
    rw [hO] at i
    have h₁ := hZ l N
    rw [show (twistedPullback hq (spreadProj X B ι) T (O l)).hom =
      underlyingPullback (spreadProj X B ι) ≫ lift (𝟙 _) (SSet.const (O l)) ≫ T from rfl,
      hoFunctor.map_comp] at h₁
    have : Subsingleton ((LanglandsTheory.twist T (O l)).obj
      ((sheafPullback (spreadProj X B ι)).obj N) ⟶ Z) := h₁
    exact (i.app ((sheafPullback (spreadProj X B ι)).obj N)).homFromEquiv.symm.subsingleton

end SatakeTheory.Tori

end
