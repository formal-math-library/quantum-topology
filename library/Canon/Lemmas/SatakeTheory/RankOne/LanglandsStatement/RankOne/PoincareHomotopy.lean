import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PoincareMultiplicative

/-!
# A Poincaré bundle at isomorphic families of line bundles

Homotopic maps of prestacks give isomorphic pullbacks of a sheaf, so the values of a Poincaré
bundle at isomorphic families of line bundles are isomorphic.

## Main results

* `DerivedGeometry.Prestack.nonempty_iso_underlyingPullback_of_homotopy`: homotopic maps.
* `LanglandsStatement.nonempty_iso_familyValue_deRhamMap`: isomorphic families.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {U V : Prestack k}

/-- The pullbacks of a sheaf along homotopic maps of prestacks are isomorphic. -/
theorem nonempty_iso_underlyingPullback_of_homotopy {f g : U ⟶ V}
    (h : U.points ⊗ Δ[1] ⟶ V.points) (hh : h ≫ V.proj = fst _ _ ≫ U.proj)
    (h₀ : ι₀ ≫ h = Hom.points f) (h₁ : ι₁ ≫ h = Hom.points g)
    (M : (QCoh V : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (hoObj ((underlyingPullback f).app (op ⦋0⦌) M) ≅
      hoObj ((underlyingPullback g).app (op ⦋0⦌) M)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh U
  have := quasicategory_qcoh V
  obtain ⟨e⟩ := AreNaturallyEquivalent.nonempty_iso_hoFunctor
    (⟨pullbackHomotopy h hh, lift_const_pullbackHomotopy f h hh _ h₀,
      lift_const_pullbackHomotopy g h hh _ h₁,
      isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k) h hh⟩ :
      AreNaturallyEquivalent (underlyingPullback f) (underlyingPullback g))
  exact ⟨e.app (hoObj M)⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

namespace SatakeTheory.RankOne.LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {W : Prestack k} {Y : ClassicalPrestack k}

/-- **Isomorphic families of line bundles give isomorphic values.** -/
theorem nonempty_iso_familyValue_deRhamMap (h : W ⟶ LanglandsStatement.localSystems X Z)
    (P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
      (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌)
    (T : W ⟶ Y.deRham) {F G : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (α : F ⟶ G) :
    Nonempty (hoObj (familyValue h P (T ≫ ClassicalPrestack.deRhamMap F)) ≅
      hoObj (familyValue h P (T ≫ ClassicalPrestack.deRhamMap G))) := by
  let H := Prestack.Hom.points T ▷ Δ[1] ≫ ClassicalPrestack.deRhamHomotopy α
  have hH : H ≫ (picardPrestack X).deRham.proj = fst _ _ ≫ W.proj := by
    rw [Category.assoc, ClassicalPrestack.deRhamHomotopy_proj, whiskerRight_fst_assoc,
      Prestack.Hom.points_proj]
  have hl : (fst W.points Δ[1] ≫ Prestack.Hom.points h) ≫
    (LanglandsStatement.localSystems X Z).proj =
      H ≫ (picardPrestack X).deRham.proj :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj h))).trans hH.symm
  have e₀ : ι₀ ≫ H = Prestack.Hom.points (T ≫ ClassicalPrestack.deRhamMap F) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ClassicalPrestack.deRhamHomotopy α)
      (ι₀_comp (Prestack.Hom.points T)))).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (ClassicalPrestack.ι₀_deRhamHomotopy α)))
  have e₁ : ι₁ ≫ H = Prestack.Hom.points (T ≫ ClassicalPrestack.deRhamMap G) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ClassicalPrestack.deRhamHomotopy α)
      (ι₁_comp (Prestack.Hom.points T)))).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (ClassicalPrestack.ι₁_deRhamHomotopy α)))
  -- an end of the homotopy into the product is the pair of the ends
  have key : ∀ (e : W.points ⟶ W.points ⊗ Δ[1]) (_ : e ≫ fst _ _ = 𝟙 _)
      (q : W ⟶ (picardPrestack X).deRham) (_ : e ≫ H = Prestack.Hom.points q),
      e ≫ pullback.lift (fst _ _ ≫ Prestack.Hom.points h) H hl =
        Prestack.Hom.points (Prestack.prod.lift h q) := fun e he q hq => by
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
      rw [reassoc_of% he]
      exact (pullback.lift_fst _ _ _).symm
    · exact (((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (pullback.lift_snd _ _ _))).trans
        hq).trans (pullback.lift_snd _ _ _).symm
  exact Prestack.nonempty_iso_underlyingPullback_of_homotopy
    (pullback.lift (fst _ _ ≫ Prestack.Hom.points h) H hl)
    ((pullback.lift_snd_assoc _ _ _ _).trans hH) (key ι₀ (by simp) _ e₀) (key ι₁ (by simp) _ e₁) P

end SatakeTheory.RankOne.LanglandsStatement
