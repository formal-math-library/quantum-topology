import Canon.Other.Proofs.HigherCategory.Morita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.MoritaLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ModelExistence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ClassifyingComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Components
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Inner
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.LoopsUniversal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.UnderlyingFold

/-!
# The loops of the Morita category at a unit

The `n`-fold loops of every model of the Morita category of `E_n`-algebras in a good symmetric
monoidal quasicategory, at every point over the empty pointed set, are the quasicategory. The
composite algebras have these loops at one unit and a single component of units. Passing to the
underlying fold Segal spaces does not change them, and completion does not either as they are
already complete.

## Main results

* `Canon.MoritaCategory.exists_classifyingGamma_loops`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open MultiSimplicialSpace

variable {k : ℕ}

namespace GammaSpace

variable {A B : GammaSpace.{u} (k + 1)}

/-- If at each level an injectively fibrant diagram maps with a weak equivalence on loops, so do
the replacements. -/
theorem isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap_of_underlying (F : A ⟶ B)
    (hF : IsUnderlyingNFold F) (hB : ∀ m, ((B.levels.obj m)).IsNUpleSegalSpace)
    (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    IsLevelwiseWeakEquivalence (symmetricMonoidalLoopsMap (k := k) (n := 1) F e) := by
  have hRA : IsInjectivelyFibrant (InjectiveReplacement.obj A) :=
    InjectiveReplacement.isInjectivelyFibrant fun p ↦
      (hF.level p.1.card).fibrant_source.kanComplex_obj p.2
  have hRB : IsInjectivelyFibrant (InjectiveReplacement.obj B) :=
    InjectiveReplacement.isInjectivelyFibrant fun p ↦
      (hF.level p.1.card).fibrant_target.kanComplex_obj p.2
  refine isLevelwiseWeakEquivalence_strictLoopsMap_of_level (InjectiveReplacement.map F)
    (replacedPoint e) (map_replacedPoint F e) fun m ↦ ?_
  have hι : MultiSimplicialSpace.IsUnderlyingNFold ((Functor.curry.map F).app m) := hF.level m.card
  have h := isLevelwiseWeakEquivalence_loopsMap_of_square
    (f := (Functor.curry.map F).app m)
    (f' := (Functor.curry.map (InjectiveReplacement.map F)).app m)
    (p := (Functor.curry.map (InjectiveReplacement.unit A)).app m)
    (q := (Functor.curry.map (InjectiveReplacement.unit B)).app m)
    hι.fibrant_source (hRA.gammaLevel m) hι.fibrant_target (hRB.gammaLevel m)
    (fun v ↦ InjectiveReplacement.isLevelwiseWeakEquivalence_unit A (m, v))
    (fun v ↦ InjectiveReplacement.isLevelwiseWeakEquivalence_unit B (m, v))
    (NatTrans.congr_app (congrArg Functor.curry.map (InjectiveReplacement.unit_map F)) m)
    (A.levelUnit e m) (hι.isLevelwiseWeakEquivalence_loopsMap (hB m) _)
  rwa [map_levelUnit (InjectiveReplacement.unit A) e m] at h

/-- A completion does not change loops at the unit which are complete. -/
theorem isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap_of_completion (F : A ⟶ B)
    (hF : IsCompletion F) (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    (hc : ∀ m, ((symmetricMonoidalLoops (k := k) (n := 1) A e).levels.obj
      m).IsCompleteNFoldSegalSpace) :
    IsLevelwiseWeakEquivalence (symmetricMonoidalLoopsMap (k := k) (n := 1) F e) := by
  have hRA : IsInjectivelyFibrant (InjectiveReplacement.obj A) :=
    InjectiveReplacement.isInjectivelyFibrant fun p ↦ (hF.level p.1.card).isNFold.isKan p.2
  have hRB : IsInjectivelyFibrant (InjectiveReplacement.obj B) :=
    InjectiveReplacement.isInjectivelyFibrant fun p ↦ (hF.level p.1.card).isComplete.isKan p.2
  refine isLevelwiseWeakEquivalence_strictLoopsMap_of_level (InjectiveReplacement.map F)
    (replacedPoint e) (map_replacedPoint F e) fun m ↦ ?_
  have h := (hF.level m.card).of_square
    (f' := (Functor.curry.map (InjectiveReplacement.map F)).app m)
    (p := (Functor.curry.map (InjectiveReplacement.unit A)).app m)
    (q := (Functor.curry.map (InjectiveReplacement.unit B)).app m)
    (fun v ↦ InjectiveReplacement.isLevelwiseWeakEquivalence_unit A (m, v))
    (fun v ↦ InjectiveReplacement.isLevelwiseWeakEquivalence_unit B (m, v))
    (congrArg (fun G ↦ (Functor.curry.map G).app m) (InjectiveReplacement.unit_map F))
    (hRA.gammaLevel m).kanComplex_obj (hRB.gammaLevel m).kanComplex_obj
  exact h.isLevelwiseWeakEquivalence_loopsMap (hRA.gammaLevel m) (hRB.gammaLevel m) _ (hc m)

end GammaSpace

namespace MoritaCategory

variable {S : SymmetricMonoidalQuasicategory.{u + 1}} {n : ℕ}

open GammaSpace in
/-- The `n`-fold loops of a model of the Morita category of a good symmetric monoidal
quasicategory at any point over the empty pointed set receive a levelwise weak equivalence from
its classifying diagram. -/
theorem exists_classifyingGamma_loops (hS : S.IsGood) (M : MoritaCategory S n)
    (e : (M.category.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    ∃ w : classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram) ⟶
        GammaSpace.symmetricMonoidalLoops (k := n) (n := 1) M.category e,
      IsLevelwiseWeakEquivalence w := by
  let x₀ : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ := (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)
  have hG : ∀ p, SSet.KanComplex ((S.moritaGamma n).obj p) := fun p ↦
    (hS.isNUpleSegalSpace_moritaGamma n p.1.card).isKan p.2
  have hU : ∀ p, SSet.KanComplex (M.uple.obj p) := fun p ↦
    (M.fromFold_universal.level p.1.card).fibrant_target.kanComplex_obj p.2
  have hP : ∀ p, SSet.KanComplex (M.fold.obj p) := fun p ↦
    (M.fromFold_universal.level p.1.card).fibrant_source.kanComplex_obj p.2
  have hC : ∀ p, SSet.KanComplex (M.completion.obj p) := fun p ↦
    (M.toCompletion_universal.level p.1.card).isComplete.isKan p.2
  have hZ : ∀ p, SSet.KanComplex (M.category.obj p) :=
    fun p ↦ M.category_fibrant.kanComplex_obj p
  -- a unit of the fold Segal spaces over the given one
  obtain ⟨c, hc⟩ := (M.toCategory_equivalence x₀).bijective_mapπ₀.2 (SSet.π₀.mk e)
  obtain ⟨c₁, rfl⟩ := (M.toCompletion_universal.level 0).surjective_π₀
    (MultiSimplex.zero (n + 1)) c
  obtain ⟨a, rfl⟩ := c₁.mk_surjective
  obtain ⟨e₀, w₀, hw₀, -⟩ := S.exists_classifyingGamma_moritaLoops n hG
  -- the units of the composite algebras form one component
  have hsub : SSet.π₀.mk ((M.toUple.app x₀).app (op ⦋0⦌) e₀) =
      SSet.π₀.mk ((M.fromFold.app x₀).app (op ⦋0⦌) a) := by
    obtain ⟨d, hd⟩ := (M.toUple_equivalence x₀).bijective_mapπ₀.2
      (SSet.π₀.mk ((M.fromFold.app x₀).app (op ⦋0⦌) a))
    have := S.subsingleton_π₀_moritaGamma_zero (n := n)
    exact ((congrArg (SSet.mapπ₀ (M.toUple.app x₀))
      (Subsingleton.elim (SSet.π₀.mk e₀) d)).trans hd)
  have unit : ∀ {A : GammaSpace.{u + 1} (n + 1)} {x y : (A.obj x₀) _⦋0⦌},
      SSet.π₀.mk x = SSet.π₀.mk y →
      SSet.π₀.mk (replacedPoint x) = SSet.π₀.mk (replacedPoint y) := fun {A x y} h ↦
    congrArg (SSet.mapπ₀ ((InjectiveReplacement.unit A).app x₀)) h
  obtain ⟨t, ht⟩ := exists_strictLoops_equiv_of_π₀_eq (k := n)
    (InjectiveReplacement.isInjectivelyFibrant hU) (unit hsub)
  have hι := isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap_of_underlying M.fromFold
    M.fromFold_universal (fun m ↦ (hS.isNUpleSegalSpace_moritaGamma n m.card).of_levelwise
      (F := (Functor.curry.map M.toUple).app m) (fun v ↦ M.toUple_equivalence (m, v))
      fun v ↦ hU (m, v)) a
  have hL := GammaSpace.isInjectivelyFibrant_strictLoops (k := n) (n := 1) _ (replacedPoint a)
    (InjectiveReplacement.isInjectivelyFibrant hP)
  obtain ⟨g, hg, -⟩ := exists_levelwise_inverse hι hL
  let w₁ : classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram) ⟶
      symmetricMonoidalLoops (k := n) (n := 1) M.fold a :=
    w₀ ≫ symmetricMonoidalLoopsMap M.toUple e₀ ≫ t ≫ g
  have hw₁ : IsLevelwiseWeakEquivalence w₁ := fun p ↦ (hw₀ p).comp
    ((isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap M.toUple M.toUple_equivalence
      hG hU e₀ p).comp ((ht p).comp (hg p)))
  have hη := isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap_of_completion M.toCompletion
    M.toCompletion_universal a fun m ↦
      (S.isCompleteNFoldSegalSpace_classifyingGamma m).of_levelwise
        (F := (Functor.curry.map w₁).app m) (fun v ↦ hw₁ (m, v))
        fun v ↦ hL.kanComplex_obj (m, v)
  obtain ⟨t', ht'⟩ := exists_strictLoops_equiv_of_π₀_eq (k := n)
    (InjectiveReplacement.isInjectivelyFibrant hZ) (unit hc)
  exact ⟨w₁ ≫ symmetricMonoidalLoopsMap M.toCompletion a ≫
    symmetricMonoidalLoopsMap M.toCategory _ ≫ t',
    fun p ↦ (hw₁ p).comp ((hη p).comp
      ((isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap M.toCategory
        M.toCategory_equivalence hC hZ _ p).comp (ht' p)))⟩

end MoritaCategory

end Canon
