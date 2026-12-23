import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteCoproduct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesNerve
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartSectionsTensor

/-!
# Initial triples over ordinary algebras

Let `p` be a functor from a category to algebras, `A` an algebra, `η` a natural map under the
identity to an endofunctor `L` and `ι` a natural map from `A` to the images of `L`, so that each
`p (L x)` is the tensor product of `p x`, flat over the ground ring, and `A`.  The triples these
give are initial over their points among discrete animated algebras.

## Main results

* `DerivedGeometry.isInitialOver_tripleOfNatTrans`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits SSet Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
  InfinityCat.LeftLocalization SatakeTheory.RankOne.InfinityCat.LeftLocalization SSet.ArrowRetraction
open SSet.Truncated (HomotopyCategory)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A map out of the nerve of a category on the class of a composite. -/
theorem homMk_map_edgeMk_comp {C : Type (u + 1)} [Category.{u} C] {S : SSet.{u + 1}}
    [SSet.Quasicategory S] (w : nerve C ⟶ S) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    HomotopyCategory.homMk ((nerve.edgeMk (f ≫ g)).map w).toTruncated =
      HomotopyCategory.homMk ((nerve.edgeMk f).map w).toTruncated ≫
        HomotopyCategory.homMk ((nerve.edgeMk g).map w).toTruncated :=
  (HomotopyCategory.homMk_comp_homMk
    (((SSet.Edge.CompStruct.mk (e₀₁ := nerve.edgeMk f) (e₁₂ := nerve.edgeMk g)
      (e₀₂ := nerve.edgeMk (f ≫ g)) (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq f g)
      (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g))).map w).toTruncated).symm

section Exchange

variable {P C : Type (u + 1)} [Category.{u} P] [Category.{u} C] (p : P ⥤ C) {S : SSet.{u + 1}}
  (w : nerve C ⟶ S) {a : C} {L : P ⥤ P} (η : 𝟭 P ⟶ L) (ι : (Functor.const P).obj a ⟶ L ⋙ p)

/-- The first arrow of an exchanged triple of a natural map. -/
theorem exchange_tripleOfNatTrans_leftArrow :
    (tripleOfNatTrans p w η ι ≫ exchange (K := Over.mk (nerveMap p ≫ w)) _) ≫
        pointTriples.leftArrow _ = transformationArrows w ι := by
  rw [Category.assoc, exchange_leftArrow]
  exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans (pullback.lift_snd _ _ _)

/-- The second arrow of an exchanged triple of a natural map. -/
theorem exchange_tripleOfNatTrans_rightArrow :
    (tripleOfNatTrans p w η ι ≫
        exchange (K := Over.mk (nerveMap p ≫ w)) (w.app _ (nerveEquiv.symm a))) ≫
        pointTriples.rightArrow _ = transformationArrows (nerveMap p ≫ w) η := by
  rw [Category.assoc, exchange_rightArrow]
  exact triplesLift_arrow _ _ _ _ _ _ _

/-- The edge of the first arrow at a point. -/
theorem ihomEdge_tripleOfNatTrans_left (x : P) :
    ihomEdge ((pointTriples.leftArrow (w.app (op ⦋0⦌) (nerveEquiv.symm a))).app (op ⦋0⦌)
      ((exchange (K := Over.mk (nerveMap p ≫ w)) (w.app (op ⦋0⦌) (nerveEquiv.symm a))).app (op ⦋0⦌)
      ((tripleOfNatTrans p w η ι).app (op ⦋0⦌) (nerveEquiv.symm x)))) =
      w.app (op ⦋1⦌) (ComposableArrows.mk₁ (ι.app x)) := by
  refine Eq.trans ?_ (ihomEdge_transformationArrows w ι x)
  rw [← exchange_tripleOfNatTrans_leftArrow p w η ι]
  rfl

/-- The edge of the second arrow at a point. -/
theorem ihomEdge_tripleOfNatTrans_right (x : P) :
    ihomEdge ((pointTriples.rightArrow (w.app (op ⦋0⦌) (nerveEquiv.symm a))).app (op ⦋0⦌)
      ((exchange (K := Over.mk (nerveMap p ≫ w)) (w.app (op ⦋0⦌) (nerveEquiv.symm a))).app (op ⦋0⦌)
      ((tripleOfNatTrans p w η ι).app (op ⦋0⦌) (nerveEquiv.symm x)))) =
      w.app (op ⦋1⦌) (ComposableArrows.mk₁ (p.map (η.app x))) := by
  refine Eq.trans ?_ ((ihomEdge_transformationArrows (nerveMap p ≫ w) η x).trans
    (congrArg (w.app (op ⦋1⦌)) ?_))
  · rw [← exchange_tripleOfNatTrans_rightArrow p w η ι]
    rfl
  · exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Exchange

/-- A map out of the nerve of a category on the class of an identity. -/
theorem homMk_map_edgeMk_id {C : Type (u + 1)} [Category.{u} C] {S : SSet.{u + 1}}
    [SSet.Quasicategory S] (w : nerve C ⟶ S) (a : C) :
    HomotopyCategory.homMk ((nerve.edgeMk (𝟙 a)).map w).toTruncated = 𝟙 _ := by
  rw [nerve.edgeMk_id]
  exact (congrArg (fun e : SSet.Edge _ _ => HomotopyCategory.homMk e.toTruncated)
    (SSet.Edge.map_id (x₀ := (nerveEquiv.symm a : (nerve C) _⦋0⦌)) (f := w))).trans
      (HomotopyCategory.homMk_id _)

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Cocartesian squares of algebras give coproducts.** Two maps to an algebra that make it the
tensor product of their sources, one of them flat over the ground ring, are a coproduct of
discrete animated algebras. -/
theorem existsUnique_ofAlgebraFunctor_desc_of_iso (hE : InfinityCat.IsEquivalence (toAnimated k))
    {R A B : CommAlgCat.{u} k} [Module.Flat k R] (i : R ⟶ B) (j : A ⟶ B)
    (e : CommAlgCat.of k (R ⊗[k] A) ≅ B)
    (hi : CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ e.hom = i)
    (hj : CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫ e.hom = j)
    {y : (animatedAlgebras k) _⦋0⦌}
    (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)) ⟶ HomotopyCategory.mk y)
    (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) ⟶ HomotopyCategory.mk y) :
    ∃! u, HomotopyCategory.homMk
          ((nerve.edgeMk i).map (animatedAlgebras.ofAlgebraFunctor k)).toTruncated ≫ u = f ∧
        HomotopyCategory.homMk
          ((nerve.edgeMk j).map (animatedAlgebras.ofAlgebraFunctor k)).toTruncated ≫ u = g := by
  have := animatedAlgebras.quasicategory k
  let w := animatedAlgebras.ofAlgebraFunctor k
  have h₁ : HomotopyCategory.homMk ((nerve.edgeMk e.inv).map w).toTruncated ≫
      HomotopyCategory.homMk ((nerve.edgeMk e.hom).map w).toTruncated = 𝟙 _ := by
    rw [← homMk_map_edgeMk_comp, e.inv_hom_id, homMk_map_edgeMk_id]
  have h₂ : HomotopyCategory.homMk ((nerve.edgeMk e.hom).map w).toTruncated ≫
      HomotopyCategory.homMk ((nerve.edgeMk e.inv).map w).toTruncated = 𝟙 _ := by
    rw [← homMk_map_edgeMk_comp, e.hom_inv_id, homMk_map_edgeMk_id]
  subst hi hj
  refine existsUnique_conj (Iso.refl _) (Iso.refl _) ⟨_, _, h₁, h₂⟩
    (fun f g => existsUnique_ofAlgebraFunctor_desc hE R A f g)
    ?_ ?_ f g
  · exact (homMk_map_edgeMk_comp w _ _).trans (Category.id_comp _).symm
  · exact (homMk_map_edgeMk_comp w _ _).trans (Category.id_comp _).symm

variable {P : Type (u + 1)} [Category.{u} P] (p : P ⥤ CommAlgCat.{u} k) {A : CommAlgCat.{u} k}
  {L : P ⥤ P} (η : 𝟭 P ⟶ L) (ι : (Functor.const P).obj A ⟶ L ⋙ p)

/-- **The triples of tensor products are initial over their points.** -/
theorem isInitialOver_tripleOfNatTrans (hE : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ x, Module.Flat k (p.obj x))
    (hsq : ∀ x, ∃ e : CommAlgCat.of k (p.obj x ⊗[k] A) ≅ p.obj (L.obj x),
      CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ e.hom = p.map (η.app x) ∧
        CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫ e.hom = ι.app x)
    (v : (nerve P) _⦋0⦌) :
    IsInitialOver (triplePoint (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k)
        (sliceEnd ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))))
      ((tripleOfNatTrans p (animatedAlgebras.ofAlgebraFunctor k) η ι).app _ v) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  let w := animatedAlgebras.ofAlgebraFunctor k
  let s := w.app (op ⦋0⦌) (nerveEquiv.symm A)
  let K : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (nerveMap p ≫ w)
  refine isInitialOver_triplePoint (K := K) s _ ?_
  obtain ⟨e, hi, hj⟩ := hsq x
  have := hflat x
  refine pointTriples.isInitialOver_of_edges s
    (fun a => DerivedGeometry.exists_isStronglyInitial_underObjects_sliceEnd hE _ a)
    ((nerve.edgeMk (ι.app x)).map w) ((nerve.edgeMk (p.map (η.app x))).map w) ?_ ?_ fun f g => ?_
  · exact ihomEdge_tripleOfNatTrans_left p w η ι x
  · exact ihomEdge_tripleOfNatTrans_right p w η ι x
  · exact (existsUnique_congr fun u => and_comm).1
      (existsUnique_ofAlgebraFunctor_desc_of_iso hE (p.map (η.app x)) (ι.app x) e hi hj g f)

end SatakeTheory.RankOne.DerivedGeometry
