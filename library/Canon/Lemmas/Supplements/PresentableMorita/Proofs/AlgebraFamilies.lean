import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.AlgebraFamilies
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Lemmas.HigherCat.UnderlyingSegalZero
import Canon.Lemmas.InfinityCat.CoreEdges
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.Proofs.FullFunctorColimits
import Canon.Lemmas.Supplements.MoritaObjects.ChainStart
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.AlgebraObjects
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DegenerateCells
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ForgettingPoints

/-!
# Families of algebras

The objects of the Morita category of algebras with points are the algebras: an algebra has one
point up to equivalence.  In a cartesian structure every family of monoid diagrams, with invertible
transitions, comes from a family of algebras.

## Main definitions and results

* `Supplements.algebraFamily C n`: the algebras with `n` compatible multiplications, as a family.
* `Supplements.exists_core_algebraFamily`: families of monoid diagrams are families of algebras.
* `Supplements.PointedMorita.exists_core_algebras`: the objects of the Morita category.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat InfinityFoundations SSet.modelCategoryQuillen
open MonoidalClosed (pre uncurry curry)

noncomputable section

namespace Supplements

/-- The algebras with `n` compatible multiplications, as a family of diagrams. -/
abbrev algebraFamily (C : SymmetricMonoidalInfinityCategory.{u}) (n : ℕ) :
    (InfinityCat.core (algebraSections C n : SSet.{u}) : SSet.{u}) ⊗ NDelta.{u} n ⟶ C.total :=
  (β_ _ _).hom ≫ uncurry ((InfinityCat.core _).ι ≫ (algebraSections C n).ι)

/-! ### Families of monoid diagrams -/

section Cartesian

/-- The members of a family at an object of the shape. -/
theorem lift_const_braiding_app {X A D : SSet.{u}} (m : X ⊗ A ⟶ D) (a : A _⦋0⦌) (e : X _⦋1⦌) :
    (lift (SSet.const a) (𝟙 X) ≫ (β_ _ _).hom ≫ m).app (op ⦋1⦌) e = m.app _ (e, A.σ 0 a) :=
  congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => m.app (op ⦋1⦌) (e, A.map f.op a))
    (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const _ _ 0) (SimplexCategory.σ 0))

variable {C : SymmetricMonoidalInfinityCategory.{u}} {n : ℕ} {D : SSet.{u}} [SSet.Quasicategory D]
  {π : C.total ⟶ D} (h : SSet.IsCartesianStructure (C.proj ≫ nfinIso.hom) π) {X : SSet.{u}}
  [SSet.Quasicategory X] (m : X ⊗ NDelta.{u} n ⟶ D)

include h

/-- A map of algebras in a cartesian structure is invertible when its members are. -/
theorem isInvertibleEdge_algebraSections {e : (algebraSections C n : SSet.{u}) _⦋1⦌}
    (he : ∀ I : (NDelta.{u} n) _⦋0⦌, D.IsInvertibleEdge
      (((algebraSections C n).ι ≫ (ihom _).map π ≫ SSet.evalAt D I).app _ e)) :
    (algebraSections C n : SSet.{u}).IsInvertibleEdge e := by
  obtain ⟨f, hf, hf'⟩ := exists_isEquivalence_algebraSections n h
  refine hf'.isInvertibleEdge_of_app ((isInvertibleEdge_iff_edge _).1
    (isInvertibleEdge_fullSubcomplex_of_evalAt (f.app _ e) fun k => ?_))
  exact (congrArg (fun t => D.IsInvertibleEdge ((t ≫ SSet.evalAt D k).app _ e)) hf).mpr (he k)

/-- **A family of monoid diagrams, with invertible transitions, comes from a family of algebras.**
-/
theorem exists_core_algebraFamily
    (hm : ∀ x, IsMonoidDiagram (lift (SSet.const x) (𝟙 _) ≫ m))
    (he : ∀ (e : X _⦋1⦌) (I : (NDelta.{u} n) _⦋0⦌),
      D.IsInvertibleEdge (m.app _ (e, (NDelta.{u} n).σ 0 I))) :
    ∃ f : X ⟶ (InfinityCat.core (algebraSections C n : SSet.{u}) : SSet.{u}),
      AreNaturallyEquivalent (f ▷ _ ≫ algebraFamily C n ≫ π) m := by
  have := quasicategory_algebraSections C n
  obtain ⟨a, ha⟩ := exists_algebras_comp_cartesian h (curry ((β_ _ _).hom ≫ m)) fun x => by
    refine (congrArg IsMonoidDiagram
      ((homVertexEquiv_symm_app_eq_lift_comp_uncurry _ x).trans ?_)).mpr (hm x)
    rw [MonoidalClosed.uncurry_curry]
    rfl
  have hr : SSet.Subcomplex.range a ≤ InfinityCat.core _ := range_le_core_of_edges a fun ε => by
    refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_algebraSections h fun I => ?_)
    refine (isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent (ha.comp_right (SSet.evalAt D I))
        (SSet.Edge.mk' ε)).2 ((isInvertibleEdge_iff_edge _).2 ?_))
    rw [comp_evalAt, MonoidalClosed.uncurry_curry]
    exact (congrArg D.IsInvertibleEdge (lift_const_braiding_app m I ε)).mpr (he ε I)
  refine ⟨SSet.Subcomplex.lift a hr, ?_⟩
  have e : SSet.Subcomplex.lift a hr ▷ _ ≫ algebraFamily C n ≫ π =
      (β_ _ _).hom ≫ uncurry (a ≫ (algebraSections C n).ι ≫ (ihom _).map π) := by
    rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc, ← Category.assoc a,
      MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left_assoc]
    rfl
  rw [e]
  have h₁ := ha.uncurry.comp_left (β_ X (NDelta.{u} n)).hom
  rwa [MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc] at h₁

end Cartesian

/-! ### The objects of the Morita category -/

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}

/-- Composition, at a vertex and after a restriction. -/
theorem map_map_comp_evalAt_comp_pre {T O N X Y B : SSet.{u}} (f : X ⟶ Y) (h : Y ⟶ B)
    (t : T _⦋0⦌) (κ : N ⟶ O) :
    (ihom T).map ((ihom O).map f) ≫ SSet.evalAt _ t ≫ (pre κ).app Y ≫ (ihom N).map h =
      SSet.evalAt _ t ≫ (pre κ).app X ≫ (ihom N).map (f ≫ h) := by
  rw [← Category.assoc, map_comp_evalAt, Category.assoc, (ihom N).map_comp]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((pre κ).naturality f)).trans (Category.assoc _ _ _)))

/-- The diagram of an algebra, after a map. -/
theorem gammaAmbientMap_comp_algValue {B : SSet.{u}} (P : V ⟶ B)
    (K : Fin (n + 1) → SimplexCategory) :
    ((gammaAmbientMap w n).app (1 : ℕ)).app (op K) ≫ algValue P n K = algValue (w ≫ P) n K := by
  refine (map_map_comp_evalAt_comp_pre _ _ _ _).trans
    (congrArg (fun t => _ ≫ _ ≫ (ihom (NDelta.{u} n)).map t) ?_)
  exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P) (map_comp_evalAt w _)).trans
      (Category.assoc _ _ _))))

/-- **The objects of the Morita category are the algebras.** -/
theorem PointedMorita.exists_core_algebras (P : PointedMorita q w n) (h : IsPointing q w)
    (hn : 1 ≤ n) :
    ∃ g : P.pointedFold.core ⟶ (InfinityCat.core
        (algebraSections ⟨V, q, h.isSymmetricMonoidal⟩ n : SSet.{u}) : SSet.{u}),
      InfinityCat.IsEquivalence g ∧ g ▷ _ ≫ algebraFamily _ n = P.values := by
  have hK : ∀ K, SSet.KanComplex ((P.pointed.obj (1 : ℕ)).obj K) := fun K => by
    obtain ⟨_, _⟩ := P.fibration_forget h (1 : ℕ) K
    exact HomotopicalAlgebra.isFibrant_of_fibration ((P.forget.app (1 : ℕ)).app K)
  have hf := isWeakEquivalence_forget h P (1 : ℕ) (zeroIndex (n + 1)) ⟨0, hn⟩ rfl
  obtain ⟨v, hv, hvv⟩ := exists_isWeakEquivalence_core_algebraSections h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts P.isEmbedding_plainι (K := zeroIndex (n + 1)) rfl
  have h₁ := hvv (𝟙 V)
  rw [(ihom _).map_id, Category.comp_id] at h₁
  have h₃ := NatTrans.congr_app (NatTrans.congr_app P.forget_ι (1 : ℕ)) (op (zeroIndex (n + 1)))
  have h₄ := gammaAmbientMap_comp_algValue (w := w) (𝟙 V) (zeroIndex (n + 1))
  rw [Category.comp_id] at h₄
  have h₂ : (P.pointedι.app (1 : ℕ)).app (op (zeroIndex (n + 1))) ≫ algValue w n _ =
      ((P.forget.app (1 : ℕ)).app _ ≫ v) ≫ (InfinityCat.core _).ι ≫ (algebraSections _ n).ι :=
    (congrArg (_ ≫ ·) h₄).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₃).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm))))
  have : SSet.KanComplex P.pointedFold.core := kanComplex_underlyingSegal_obj _ _ hK _
  have := quasicategory_algebraSections ⟨V, q, h.isSymmetricMonoidal⟩ n
  have := kanComplex_core (algebraSections ⟨V, q, h.isSymmetricMonoidal⟩ n : SSet.{u})
  refine ⟨((underlyingSegalCounit (n + 1)).app _).app (op (zeroIndex (n + 1))) ≫
    (P.forget.app (1 : ℕ)).app _ ≫ v, (SSet.isEquivalence_iff_isWeakEquivalence _).2
      ((isWeakEquivalence_underlyingSegalCounit_app_zeroIndex _ _ hK).comp (hf.comp hv)), ?_⟩
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left]
  exact congrArg (fun t => (β_ _ _).hom ≫ uncurry t) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₂.symm))

end Supplements

end
