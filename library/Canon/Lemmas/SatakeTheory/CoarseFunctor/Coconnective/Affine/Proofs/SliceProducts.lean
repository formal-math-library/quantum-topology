import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.TensoredSlices

/-!
# Products of kernels with values at a chart

Let `F : W ⟶ V` be a map of prestacks in groupoids that is a product over the charts of `V`.  The
product of a crystal on `W` that comes from the fibre with the pullback of the value of the left
adjoint of restriction to a chart is itself a value of a left adjoint, at the slice of the chart.

## Main results

* `SatakeTheory.CoarseFunctor.exists_universal_sliceProduct`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
open DerivedGeometry.Prestack (QCoh sheafPullback pullbackClass sheafClass qcohHo
  pullbackClass_pullbackClass pullbackClass_sheafClass exists_sheafClass_eq)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- A universal arrow of monoidal homotopy categories is one of sheaves isomorphic to its ends. -/
theorem exists_isUniversalArrowTo_of_colours {X Y : Prestack k} {f : X ⟶ Y}
    {A : sheafColours X} {R : sheafColours Y} {θ : A ⟶ (colourPullback f).obj R}
    (hθ : (colourPullback f).IsUniversalArrowTo θ) {M : qcohHo.obj (op X)}
    {N : qcohHo.obj (op Y)} (i : (toSheafColours X).obj M ≅ A) (j : (toSheafColours Y).obj N ≅ R) :
    ∃ η : M ⟶ (sheafPullback f).obj N, (sheafPullback f).IsUniversalArrowTo η := by
  have : (toSheafColours X).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor X)
  let ν := Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)
  obtain ⟨η, hη⟩ := (toSheafColours X).map_surjective
    (i.hom ≫ θ ≫ (colourPullback f).map j.inv ≫ ν.hom.app N)
  refine ⟨η, (isUniversalArrowTo_colourPullback_iff f η).1 ?_⟩
  have hη' : (toSheafColours X).map η ≫ ν.inv.app N =
      (i.hom ≫ θ) ≫ (colourPullback f).map j.inv :=
    (congrArg (· ≫ ν.inv.app N) hη).trans ((Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (θ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg ((colourPullback f).map j.inv ≫ ·) (Iso.hom_inv_id_app ν N)))))).trans
          ((congrArg (fun m => i.hom ≫ θ ≫ m) (Category.comp_id _)).trans
            (Category.assoc _ _ _).symm)))
  exact (congrArg (Functor.IsUniversalArrowTo (colourPullback f)) hη').mpr
    ((Functor.IsUniversalArrowTo.postcomp_iff j.inv _).2
      ((Functor.IsUniversalArrowTo.precomp_iff i.hom _).2 hθ))

variable {W V : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {Λ : Type (u + 1)} (a : Λ → V.obj)
  (ha : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
    ∃ (i : Λ) (b : V.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))

include ha in
/-- **Products of a kernel with the value of the left adjoint of restriction to a chart** come from
the slice at the chart. -/
theorem exists_universal_sliceProduct (s : V.obj) {P : ObjectProperty V.obj} (hP : ∀ i, P (a i))
    (hpair : ∀ i b, P b → ∃ (c : V.obj) (m : a i ⟶ c) (n : b ⟶ c), P c ∧
      ∀ {y : V.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hs : ∀ b, P b → ∀ x : V.obj, ∃ (c : V.obj) (m : x ⟶ c) (n : b ⟶ c),
      (V.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : V.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {Y : Prestack k} {K : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} {S : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hprod : ∀ b, P b → ∃ Φ : (sliceTotal F b).deRham ⟶ Y,
      Prestack.IsPointwiseEquivalence (Prestack.prod.lift (deRhamMap (sliceMap F b)) Φ) ∧
        pullbackClass (deRhamMap (elementsProj W _)) (sheafClass K) =
          pullbackClass Φ (sheafClass S))
    {M : (QCoh (schemePointsPrestack (pointSpec s)).deRham : SSet.{u + 1}) _⦋0⦌}
    {B : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌} {e : SSet.Edge M ((pointRestriction V s).app _ B)}
    (he : IsUniversalArrow (pointRestriction V s) e) :
    ∃ (M' : (QCoh (sliceTotal F s).deRham : SSet.{u + 1}) _⦋0⦌)
      (Q : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌)
      (w : hoObj M' ⟶ (sheafPullback (deRhamMap (elementsProj W _))).obj (hoObj Q)),
      (sheafPullback (deRhamMap (elementsProj W _))).IsUniversalArrowTo w ∧
        sheafClass M' = pullbackClass (deRhamMap (elementsProj W _)) (sheafClass K) *
          pullbackClass (deRhamMap ((sliceMap F s).comp (chartToScheme V s))) (sheafClass M) ∧
        sheafClass Q = sheafClass K * pullbackClass (deRhamMap F) (sheafClass B) := by
  have := quasicategory_dgAlgebra k
  have := fun W : Prestack k => (Prestack.isStableCategory_qcoh W).quasicategory
  have := isEquivalence_sheafPullback_chartToScheme V s
  obtain ⟨α⟩ := (areNaturallyEquivalent_chartToScheme V s).nonempty_iso_hoFunctor
  -- the universal arrow on the chart
  let G : qcohHo.obj (op V.deRham) ⥤
      qcohHo.obj (op (schemePointsPrestack (pointSpec s)).deRham) :=
    (hoFunctor.map (pointRestriction V s)).toFunctor
  let κ : G ⋙ sheafPullback (deRhamMap (chartToScheme V s)) ≅
      𝟭 _ ⋙ sheafPullback (deRhamMap (elementsProj V (coyoneda.obj (op s)))) :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫ α
  have h₁ : G.IsUniversalArrowTo (N := hoObj B)
      (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) := fun N => he.bijective_homMk N.as.as
  have h₂ := (Functor.IsUniversalArrowTo.map_equivalence_iff κ _).2 h₁
  have h₃ := isUniversalArrowTo_tensor_slice F a ha s hP hpair hs
    (K := (toSheafColours _).obj (hoObj K)) (K₀ := (toSheafColours Y).obj (hoObj S))
    (fun b hb => (hprod b hb).imp fun Φ hΦ => ⟨hΦ.1, by
      have h := hΦ.2
      rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at h
      exact toSkeleton_eq_toSkeleton_iff.1 h.symm⟩)
    ((isUniversalArrowTo_colourPullback_iff _ _).2 h₂)
  -- sheaves of the classes of its ends
  obtain ⟨M', hM'⟩ := exists_sheafClass_eq
    (pullbackClass (deRhamMap (elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s)))) (sheafClass K) *
      pullbackClass (deRhamMap ((sliceMap F s).comp (chartToScheme V s))) (sheafClass M))
  obtain ⟨Q, hQ⟩ := exists_sheafClass_eq (sheafClass K * pullbackClass (deRhamMap F) (sheafClass B))
  have hw : deRhamMap ((sliceMap F s).comp (chartToScheme V s)) =
      deRhamMap (sliceMap F s) ≫ deRhamMap (chartToScheme V s) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  obtain ⟨w, h₄⟩ := exists_isUniversalArrowTo_of_colours h₃ (M := hoObj M') (N := hoObj Q)
    (Nonempty.some (toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, mul_comm]
      refine hM'.trans ?_
      rw [hw, ← pullbackClass_pullbackClass, pullbackClass_sheafClass, pullbackClass_sheafClass,
        pullbackClass_sheafClass]
      rfl)))
    (Nonempty.some (toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, mul_comm]
      refine hQ.trans ?_
      rw [pullbackClass_sheafClass]
      rfl)))
  exact ⟨M', Q, w, h₄, hM', hQ⟩

end SatakeTheory.CoarseFunctor

end
