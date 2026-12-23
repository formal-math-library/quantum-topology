import Canon.Lemmas.LanglandsStatement.RankOne.PointLineBundle
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Multiplication
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TorusPerfect
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PoincareHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductDetection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.PointPullback

/-!
# Line bundles on `pt/𝔾ₘ` are multiplicative

Let `μ` be an operation on a classifying stack `Z` of the multiplicative group for which the
trivial torsor `e` is a unit up to homotopy.  The pullback of a line bundle along `μ` is the
exterior product of the bundle with itself: their quotient is trivial on both axes, so it is
trivial by the seesaw principle, as functions on `Z` are constants.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `DerivedGeometry.Prestack.pullbackClass_eq_of_areNaturallyEquivalentOver`: homotopic maps.
* `LanglandsStatement.RankOne.pullbackClass_operation_eq_mul`: the bundle is multiplicative.
* `LanglandsStatement.RankOne.pullbackClass_translation_eq_mul`: for a commutative operation
  with translation at the trivial torsor homotopic to the identity.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open InfinityCat.pathFibreProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {U V : Prestack k}

/-- Homotopic maps pull classes back to the same classes. -/
theorem pullbackClass_eq_of_areNaturallyEquivalentOver {f g : U ⟶ V}
    (h : AreNaturallyEquivalentOver V.proj (Hom.points f) (Hom.points g)) :
    pullbackClass f = pullbackClass g := by
  obtain ⟨H, h₀, h₁, hH, -⟩ := h.exists_invertibleTransformation
  refine MonoidHom.ext fun c => ?_
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass]
  exact sheafClass_eq_iff.2 (nonempty_iso_underlyingPullback_of_homotopy H
    (hH.trans (congrArg (_ ≫ ·) (Hom.points_proj f))) h₀ h₁ M)

end SatakeTheory.RankOne.DerivedGeometry.Prestack

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A line bundle on `pt/𝔾ₘ` is multiplicative** for an operation with the trivial torsor as
two-sided unit. -/
theorem pullbackClass_operation_eq_mul (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {e : Prestack.point k ⟶ Z} (he : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η e)
    {μ : Prestack.prod Z Z ⟶ Z}
    (h₁ : pullbackClass (Prestack.prod.lift (𝟙 Z) (toPoint Z ≫ e) ≫ μ) = pullbackClass (𝟙 Z))
    (h₂ : pullbackClass (Prestack.prod.lift (toPoint Z ≫ e) (𝟙 Z) ≫ μ) = pullbackClass (𝟙 Z))
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Z L) :
    pullbackClass μ (sheafClass L) =
      pullbackClass (Prestack.prod.fst Z Z) (sheafClass L) * pullbackClass (Prestack.prod.snd Z Z)
        (sheafClass L) := by
  have := Comod.splitMonoCategory_monoidAlgebra k ℤ
  obtain ⟨g, hg, -⟩ := hL.exists_sheafClass_zpow
  have hg₀ : pullbackClass (toPoint Z ≫ e) (sheafClass L) = 1 := by
    rw [← pullbackClass_pullbackClass, pullbackClass_sheafClass e L,
      sheafClass_eq_iff.2 (nonempty_iso_structureSheaf_point _ (hL.pullback e)),
      sheafClass_structureSheaf, map_one]
  have hid : pullbackClass (𝟙 Z) (sheafClass L) = sheafClass L := by
    rw [pullbackClass_sheafClass, underlyingPullback_id]
    rfl
  let a := Units.map (pullbackClass μ) g
  let b := Units.map (pullbackClass (Prestack.prod.fst Z Z)) g * Units.map
    (pullbackClass (Prestack.prod.snd Z Z)) g
  -- on an axis both are the bundle itself
  have axis : ∀ j : Z ⟶ Prestack.prod Z Z,
      pullbackClass (j ≫ μ) (sheafClass L) = sheafClass L →
      pullbackClass (j ≫ Prestack.prod.fst Z Z) (sheafClass L) *
        pullbackClass (j ≫ Prestack.prod.snd Z Z) (sheafClass L) = sheafClass L →
      pullbackClass j (Units.val (a * b⁻¹)) = 1 := by
    intro j hμ hpr
    have h : Units.map (pullbackClass j) a = Units.map (pullbackClass j) b := Units.ext (by
      simp only [a, b, map_mul, Units.coe_map, Units.val_mul, pullbackClass_pullbackClass, hg]
      exact hμ.trans hpr.symm)
    change ((Units.map (pullbackClass j) (a * b⁻¹) : (SheafClasses Z)ˣ) : SheafClasses Z) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel, Units.val_one]
  suffices h : Units.val (a * b⁻¹) = 1 by
    have hab := congrArg Units.val (mul_inv_eq_one.1 (Units.ext h : a * b⁻¹ = 1))
    simpa [a, b, hg] using hab
  refine sheafClass_eq_one_of_axes
    (LanglandsSpectral.RK1.isPerfectArtinStack_classifyingStack hη)
    (faithful_pullback_trivialTorsor hη he)
    (reflectsIsomorphisms_pullback_prodMap_trivialTorsor hη he Z) ?_ ?_
  · rw [show Prestack.prod.map (𝟙 Z) e = Prestack.prod.fst Z (Prestack.point k) ≫
      Prestack.prod.lift (𝟙 Z) (toPoint Z ≫ e) from
        Prestack.prod.hom_ext
          (by rw [Prestack.prod.map_fst, Category.assoc, Prestack.prod.lift_fst])
          (by
            rw [Prestack.prod.map_snd, Category.assoc, Prestack.prod.lift_snd, ← Category.assoc]
            exact congrArg (· ≫ e) (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
              ((Category.comp_id _).symm.trans ((Over.w _).trans ((Over.w _).symm.trans
                (Category.comp_id _))))))),
      ← pullbackClass_pullbackClass, axis _ (DFunLike.congr_fun h₁ _ |>.trans hid)
        (by rw [Prestack.prod.lift_fst, Prestack.prod.lift_snd, hg₀, hid, mul_one]), map_one]
  · exact axis _ (DFunLike.congr_fun h₂ _ |>.trans hid)
      (by rw [Prestack.prod.lift_fst, Prestack.prod.lift_snd, hg₀, hid, one_mul])

/-- **A line bundle on `pt/𝔾ₘ` is multiplicative** for a commutative operation whose translation
at the trivial torsor is homotopic to the identity. -/
theorem pullbackClass_translation_eq_mul (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {m : Over.mk (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom) ⟶ Z.obj}
    {e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj}
    (he : AreNaturallyEquivalentOver Z.obj.hom (pathFibreProduct.translation m e).left
      (𝟙 Z.obj.left))
    (hc : AreNaturallyEquivalentOver Z.obj.hom (baseProd.swap Z.obj Z.obj ≫ m).left m.left)
    (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k _))
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Z L) :
    pullbackClass (ObjectProperty.homMk m : Prestack.prod Z Z ⟶ Z) (sheafClass L) =
      pullbackClass (Prestack.prod.fst Z Z) (sheafClass L) * pullbackClass (Prestack.prod.snd Z Z)
        (sheafClass L) := by
  let π : Prestack.point k ⟶ Z := ObjectProperty.homMk e
  have hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π := by
    have h := isStronglyInitial_ofAlgebraFunctor_self (k := k) (isEquivalence_toAnimated (k := k))
    obtain ⟨d⟩ := h.nonempty_edge ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
    exact ⟨(d.map e.left).ofEq ((congrArg (fun o => e.left.app (op ⦋0⦌)
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) o)) (ComposableArrows.ext₀ rfl)).trans hv)
        rfl⟩
  let μ : Prestack.prod Z Z ⟶ Z := ObjectProperty.homMk m
  let j₂ := Prestack.prod.lift (toPoint Z ≫ π) (𝟙 Z)
  let j₁ := Prestack.prod.lift (𝟙 Z) (toPoint Z ≫ π)
  have h₂ : AreNaturallyEquivalentOver Z.proj (Hom.points (j₂ ≫ μ)) (Hom.points (𝟙 Z)) := by
    refine (congrArg (fun φ => AreNaturallyEquivalentOver Z.proj φ (Hom.points (𝟙 Z))) ?_).mpr he
    refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans
        (graphSection_left_fst (pathFibreProduct.toBase Z.obj ≫ e)).symm
    · exact (pullback.lift_snd _ _ _).trans (graphSection_left_snd _).symm
  refine pullbackClass_operation_eq_mul hη hπ
    ((pullbackClass_eq_of_areNaturallyEquivalentOver ?_).trans
      (pullbackClass_eq_of_areNaturallyEquivalentOver h₂))
    (pullbackClass_eq_of_areNaturallyEquivalentOver h₂) hL
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points j₂) hc
  have hs : Hom.points j₂ ≫ (baseProd.swap Z.obj Z.obj).left = Hom.points j₁ := by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm))
  refine (congrArg (fun φ => AreNaturallyEquivalentOver Z.proj φ (Hom.points (j₂ ≫ μ))) ?_).mpr h
  exact ((congrArg (· ≫ m.left) hs).symm.trans (Category.assoc _ _ _))

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
