import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.HigherCategory.Morita.Model
import Canon.Other.Proofs.HigherCategory.Quasicategory.ClassifyingDiagram
import Canon.Other.Proofs.HigherCategory.Quasicategory.Good
import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.ClosedCellLoop
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointDualizable
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FieldTheory
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.UnitLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Ulift
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.LoopsAtUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Components
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.ClosedCell

/-!
# Field theories from `E_n`-algebras, proved

An `E_n`-algebra is the restriction of an algebra over little discs, whose topological chiral
homology is the field theory; the loops of the Morita category at the unit are the target.

## Main results

* `Canon.enAlgebra_framedFieldTheory_proved`

See more: Lurie, *On the classification of topological field theories*, Section 4.1.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- In a completion of framed bordisms, lifted to any universe, a closed cell is moved to a loop at
the unit: there is one component of bordisms over no point. -/
theorem PBordFr.exists_isLoopOfClosedCell {n : ℕ} {B : GammaSpace.{0} n} {η : PBordFr n ⟶ B}
    (hη : GammaSpace.IsCompletion η)
    (e : ((GammaSpace.extend (B ⋙ SSet.uliftFunctor.{u, 0})).obj
      (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    {c : ((PBordFr n).obj (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)) _⦋0⦌}
    (hc : GammaSpace.IsClosedCell (PBordFr n) c) :
    ∃ b, GammaSpace.IsLoopOfClosedCell (B ⋙ SSet.uliftFunctor.{u, 0}) e
      (ULift.up.{u} (α := (B.obj (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)) _⦋0⦌)
        ((η.app (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)).app (op ⦋0⦌) c)) b := by
  have hK : ∀ p, SSet.KanComplex (B.obj p) := fun p ↦ (hη.level p.1.card).isComplete.isKan p.2
  refine GammaSpace.IsClosedCell.exists_isLoopOfClosedCell
    (GammaSpace.mem_closedCells_iff.2 fun i j ↦ ?_)
    (fun p ↦ SSet.kanComplex_uliftFunctor _) (fun v ↦ ⟨fun x y ↦ ?_⟩) e
  · obtain ⟨d, hd⟩ := GammaSpace.mem_closedCells_iff.1 (GammaSpace.map_mem_closedCells η hc) i j
    exact ⟨ULift.up d, congrArg ULift.up hd⟩
  · obtain ⟨x, rfl⟩ := x.mk_surjective
    obtain ⟨y, rfl⟩ := y.mk_surjective
    have h₀ : Subsingleton (SSet.π₀ (((PBordFr n).level 0).obj v)) := ⟨fun a b ↦ by
      refine ((isSymmetricMonoidalNFoldSegalSpace_pBordFr n).segal 0 v).bijective_mapπ₀.1 ?_
      obtain ⟨a, rfl⟩ := a.mk_surjective
      obtain ⟨b, rfl⟩ := b.mk_surjective
      exact congrArg SSet.π₀.mk
        (SSet.yonedaEquiv.symm.injective (Limits.Pi.hom_ext _ _ fun i ↦ i.elim0))⟩
    obtain ⟨a, ha⟩ := (hη.level 0).surjective_π₀ (unop v) (SSet.π₀.mk x.down)
    obtain ⟨b, hb⟩ := (hη.level 0).surjective_π₀ (unop v) (SSet.π₀.mk y.down)
    obtain ⟨⟨g, hg₀, hg₁⟩⟩ := nonempty_edge_of_π₀_mk_eq (X := B.obj (SegalGamma.mk 0, v))
      (a := x.down) (b := y.down) (ha.symm.trans ((congrArg _ (h₀.elim a b)).trans hb))
    exact SSet.π₀.sound (.mk (ULift.up g) (congrArg ULift.up hg₀) (congrArg ULift.up hg₁))

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- An `E_n`-algebra in a good symmetric monoidal quasicategory gives a framed field theory with
values in the truncated Morita category which sends the point to the algebra, and whose values on
loops of framed bordisms are, up to equivalence, objects of the quasicategory; closed framed
manifolds give such loops.

Route: a departure from the source, which deduces the corollary from full dualizability of the
algebra (Claim 4.1.14) and the cobordism hypothesis; neither is used. The functor is built directly
by topological chiral homology (Lurie's Theorem 4.1.24): `EnAlgebra.exists_restrictsTo` (additivity)
gives an algebra over little discs and `DiscAlgebra.exists_framedFieldTheory` the functor on any
completion of framed bordisms. The source's identification of the loops at the unit is
`MoritaCategory.exists_classifyingGamma_loops`. A closed manifold has unit faces, so its cell is
moved to a loop by lifting, along an injective replacement, a path between units
(`GammaSpace.IsClosedCell.exists_isLoopOfClosedCell`); the models exist by
`GammaSpace.exists_isCompletion` and
`SymmetricMonoidalQuasicategory.IsGood.nonempty_moritaCategory`. -/
theorem enAlgebra_framedFieldTheory_proved (n : ℕ) (hn : 1 ≤ n)
    (S : SymmetricMonoidalQuasicategory.{u + 1}) (hS : S.IsGood)
    (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))) :
    (∃ (B : GammaSpace.{0} n) (η : PBordFr n ⟶ B), GammaSpace.IsCompletion η) ∧
    Nonempty (MoritaCategory S n) ∧
    ∀ (M : MoritaCategory S n) (B : GammaSpace.{0} n) (η : PBordFr n ⟶ B),
      GammaSpace.IsCompletion η →
      ∃ F : B ⋙ SSet.uliftFunctor.{u + 1, 0} ⟶ M.category.truncate,
        M.IsObjectOf (GammaSpace.mapObject (GammaSpace.intoAmbient F)
          (ULift.up.{u + 1} (α := B.Object) (GammaSpace.mapObject η (PBordFr.point n)))) A ∧
        Nonempty (((GammaSpace.extend (B ⋙ SSet.uliftFunctor.{u + 1, 0})).obj
            (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) ∧
        ∀ e : ((GammaSpace.extend (B ⋙ SSet.uliftFunctor.{u + 1, 0})).obj
            (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌,
          ∃ w : classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram) ⟶
              GammaSpace.symmetricMonoidalLoops (k := n) (n := 1) M.category
                (((GammaSpace.intoAmbient F).app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app
                  (op ⦋0⦌) e),
            IsLevelwiseWeakEquivalence w ∧
            (∀ c : ((PBordFr n).obj (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)) _⦋0⦌,
              GammaSpace.IsClosedCell (PBordFr n) c →
              ∃ b, GammaSpace.IsLoopOfClosedCell (B ⋙ SSet.uliftFunctor.{u + 1, 0}) e
                (ULift.up.{u + 1} (α := (B.obj (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)) _⦋0⦌)
                  ((η.app (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)).app (op ⦋0⦌) c)) b) ∧
            ∀ b : (GammaSpace.symmetricMonoidalLoops (k := n) (n := 1)
                (GammaSpace.extend (B ⋙ SSet.uliftFunctor.{u + 1, 0})) e).Object,
              ∃ s : (classifyingDiagram S.underlying).Object,
                SSet.π₀.mk (X := (GammaSpace.symmetricMonoidalLoops (k := n) (n := 1) M.category
                    (((GammaSpace.intoAmbient F).app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app
                      (op ⦋0⦌) e)).obj (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌))
                    ((w.app (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) s) =
                  SSet.π₀.mk (((GammaSpace.symmetricMonoidalLoopsMap (k := n) (n := 1)
                    (GammaSpace.intoAmbient F) e).app (SegalGamma.mk 1, op fun _ ↦ ⦋0⦌)).app
                      (op ⦋0⦌) b) := by
  obtain ⟨D, hD⟩ := EnAlgebra.exists_restrictsTo hn A
  refine ⟨GammaSpace.exists_isCompletion (isSymmetricMonoidalNFoldSegalSpace_pBordFr n).isNFold,
    hS.nonempty_moritaCategory n, fun M B η hη ↦ ?_⟩
  obtain ⟨F, hobj, -⟩ := D.exists_framedFieldTheory hS A hD M B η hη
  refine ⟨F, hobj, PBordFr.nonempty_extend_zero η, fun e ↦ ?_⟩
  obtain ⟨w, hw⟩ := MoritaCategory.exists_classifyingGamma_loops hS M
    (((GammaSpace.intoAmbient F).app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)
  exact ⟨w, hw, fun c hc ↦ PBordFr.exists_isLoopOfClosedCell hη e hc,
    fun b ↦ exists_object_of_classifyingGamma w hw _⟩

end Canon
