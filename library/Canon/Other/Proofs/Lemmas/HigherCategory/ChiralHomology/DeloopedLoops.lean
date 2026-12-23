import Canon.Other.Proofs.HigherCategory.SegalSpace.Stabilisation
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.GeneratedFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerParts
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Fibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Objects

/-!
# The cells of the delooped classifying diagram

The delooped classifying diagram is contractible where one of the first indices vanishes, and at
the unit cubes it is the classifying diagram, as `⟨m⟩ ∧ ⟨1⟩ ≅ ⟨m⟩`.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isWeakEquivalence_terminal_deloopedClassifying`
* `Canon.SymmetricMonoidalQuasicategory.kanComplex_deloopedClassifying`
* `Canon.SymmetricMonoidalQuasicategory.isLevelwiseWeakEquivalence_classifyingCells`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

namespace SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u})

/-- The core of the maps into the value at a set without points besides the base point is
contractible. -/
theorem isWeakEquivalence_terminal_core_ihom (A : SSet.{u}) {a : SegalGamma} (ha : a.card = 0) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (SSet.core ((ihom A).obj (S.diagram.obj a)) : SSet.{u})) := by
  obtain ⟨N⟩ := a
  obtain rfl : N = 0 := ha
  let P := ∏ᶜ fun _ : Fin 0 ↦ S.diagram.obj (SegalGamma.mk 1)
  have : SSet.Quasicategory (S.diagram.obj (SegalGamma.mk 0)) := S.isQuasicategory _
  have : SSet.Quasicategory P := @SSet.quasicategory_pi _ _ _ fun _ ↦ S.isQuasicategory _
  have hP : IsTerminal P := IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i : Fin 0 ↦ i.elim0)
    fun _ _ ↦ Pi.hom_ext _ _ fun i ↦ i.elim0
  have hT : IsTerminal ((ihom A).obj P) := IsTerminal.ofUniqueHom
    (fun W ↦ MonoidalClosed.curry (hP.from (A ⊗ W)))
    fun W f ↦ MonoidalClosed.uncurry_injective (hP.hom_ext _ _)
  let T := (ihom A).obj P
  let x : Δ[0] ⟶ (SSet.core T : SSet.{u}) := SSet.Subcomplex.lift (hT.from _) fun l ↦ by
    rintro _ ⟨t, rfl⟩ φ
    rw [← NatTrans.naturality_apply]
    refine SSet.isEquivalenceEdge_mk'_app ?_ (hT.from _)
    rw [show (Δ[0] : SSet.{u}).map φ.op t =
        (Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0) from
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)]
    exact SSet.isEquivalenceEdge_σ _
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (SSet.core T : SSet.{u})) :=
    ⟨x, (cancel_mono (SSet.core T).ι).1 (hT.hom_ext _ _),
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.coreMap ((ihom A).map (Pi.lift fun β : Fin 0 ↦ S.diagram.map (SegalGamma.proj 0 β))) ≫
      SSet.stdSimplex.isTerminalObj₀.from (SSet.core T : SSet.{u}))]
  exact (SSet.isWeakEquivalence_coreMap (S.segal 0)).comp (IsWeakEquivalence.of_isIso _)

variable (n : ℕ)

/-- The spaces of the delooped classifying diagram are Kan complexes. -/
theorem kanComplex_deloopedClassifying (p : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) :
    SSet.KanComplex ((S.deloopedClassifying n).obj p) := by
  have : SSet.Quasicategory (S.diagram.obj ((deloopPair n).obj p).1) := S.isQuasicategory _
  exact inferInstanceAs (SSet.KanComplex (SSet.core ((ihom
    (SSet.stdSimplex.{u}.obj (p.2.unop (Fin.last n)))).obj
      (S.diagram.obj ((deloopPair n).obj p).1)) : SSet.{u}))

/-- The delooped classifying diagram is contractible at `⟨0⟩` and where one of the first indices
vanishes. -/
theorem isWeakEquivalence_terminal_deloopedClassifying (m : SegalGamma) (v : MultiSimplex (n + 1))
    (h : m.card = 0 ∨ ∃ b : Fin n, v b.castSucc = ⦋0⦌) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      ((S.deloopedClassifying n).obj (m, op v))) := by
  refine S.isWeakEquivalence_terminal_core_ihom (SSet.stdSimplex.obj (v (Fin.last n))) ?_
  show m.card * ∏ i : Fin n, (v i.castSucc).len = 0
  rcases h with h | ⟨b, hb⟩
  · rw [h, Nat.zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ b) (congrArg SimplexCategory.len hb), Nat.mul_zero]

end SymmetricMonoidalQuasicategory

namespace SegalGamma

/-- The smash product with `⟨1⟩` does not change finite pointed sets. -/
def smashUnitIso : 𝟭 SegalGamma ≅ CategoryTheory.Prod.sectL SegalGamma (mk 1) ⋙ smash :=
  NatIso.ofComponents
    (fun a ↦ isoOfEquiv ((Equiv.prodUnique (Fin a.card) (Fin 1)).symm.trans finProdFinEquiv))
    fun {a b} f ↦ Hom.ext (funext fun i ↦ by
      show (f.toFun i).bind (fun j ↦ some (finProdFinEquiv (j, (default : Fin 1)))) =
        (some (finProdFinEquiv (i, (default : Fin 1)))).bind fun z ↦
          (f.toFun (finProdFinEquiv.symm z).1).bind fun j ↦
            (some (finProdFinEquiv.symm z).2).map fun y ↦ finProdFinEquiv (j, y)
      rw [Option.bind_some, Equiv.symm_apply_apply]
      cases f.toFun i <;> rfl)

end SegalGamma

namespace MultiSimplex

variable (n : ℕ)

/-- The first indices of a cell of loops are ones. -/
def firstIndicesCellIso :
    (innerIncl (k := n) (n := 1) fun _ ↦ ⦋1⦌) ⋙ firstIndices n ≅
      (Functor.const (MultiSimplex 1)).obj (one n) :=
  innerInclOuterIso (n := 1) fun _ : Fin n ↦ ⦋1⦌

end MultiSimplex

namespace SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u}) (n : ℕ)

/-- The index of a delooped cell of a unit cube is, up to isomorphism, the index of the object or
chain of maps that it is. -/
noncomputable def cellIndexIso (n : ℕ) : 𝟭 (SegalGamma × (MultiSimplex 1)ᵒᵖ) ≅
    (𝟭 SegalGamma).prod (innerIncl (n := 1) fun _ : Fin n ↦ ⦋1⦌).op ⋙ deloopPair n :=
  let cell := (𝟭 SegalGamma).prod (innerIncl (n := 1) fun _ : Fin n ↦ ⦋1⦌).op
  have hN : (SegalGamma.mk 1 : SegalGamma) = (SegalGamma.ofSimplices n).obj (op (one n)) :=
    congrArg SegalGamma.mk (Finset.prod_eq_one fun _ _ ↦ rfl).symm
  let β : ∀ j : (MultiSimplex 1)ᵒᵖ, SegalGamma.mk 1 ≅ (SegalGamma.ofSimplices n).obj
      (op ((firstIndices n).obj ((innerIncl fun _ : Fin n ↦ ⦋1⦌).obj j.unop))) := fun j ↦
    eqToIso hN ≪≫ (SegalGamma.ofSimplices n).mapIso ((firstIndicesCellIso n).app j.unop).op
  NatIso.ofComponents (fun p ↦ Iso.prod
    (SegalGamma.smashUnitIso.app p.1 ≪≫
      SegalGamma.smash.mapIso (Iso.prod (Iso.refl p.1) (β p.2)))
    ((innerInclInnerIso (n := 1) fun _ : Fin n ↦ ⦋1⦌).app p.2.unop).op) fun {p q} f ↦ by
    refine Prod.ext ?_ (congrArg Quiver.Hom.op
      ((innerInclInnerIso (n := 1) fun _ : Fin n ↦ ⦋1⦌).hom.naturality f.2.unop).symm)
    show f.1 ≫ SegalGamma.smashUnitIso.hom.app q.1 ≫ SegalGamma.smash.map
        ((𝟙 q.1, (β q.2).hom) : (q.1, SegalGamma.mk 1) ⟶ (q.1, _)) =
      (SegalGamma.smashUnitIso.hom.app p.1 ≫ SegalGamma.smash.map
        ((𝟙 p.1, (β p.2).hom) : (p.1, SegalGamma.mk 1) ⟶ (p.1, _))) ≫
        SegalGamma.smash.map ((f.1, (SegalGamma.ofSimplices n).map
          ((innerIncl (fun _ : Fin n ↦ ⦋1⦌) ⋙ firstIndices n).map f.2.unop).op) :
            (p.1, _) ⟶ (q.1, _))
    have hβ : (β p.2).hom ≫ (SegalGamma.ofSimplices n).map
        ((innerIncl (fun _ : Fin n ↦ ⦋1⦌) ⋙ firstIndices n).map f.2.unop).op = (β q.2).hom := by
      refine (Category.assoc _ _ _).trans (congrArg (eqToHom hN ≫ ·) ?_)
      refine ((SegalGamma.ofSimplices n).map_comp _ _).symm.trans
        (congrArg (SegalGamma.ofSimplices n).map ?_)
      exact congrArg Quiver.Hom.op (((firstIndicesCellIso n).hom.naturality f.2.unop).trans
        (Category.comp_id _))
    rw [← Category.assoc, Category.assoc (SegalGamma.smashUnitIso.hom.app p.1)]
    refine (congrArg (· ≫ _) (SegalGamma.smashUnitIso.hom.naturality f.1)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (SegalGamma.smashUnitIso.hom.app p.1 ≫ ·) ?_)
    refine (SegalGamma.smash.map_comp _ _).symm.trans
      (Eq.trans ?_ (SegalGamma.smash.map_comp _ _))
    refine congrArg SegalGamma.smash.map (Prod.ext ((Category.comp_id f.1).trans
      (Category.id_comp f.1).symm) ((Category.id_comp _).trans hβ.symm))

/-- The classifying diagram is sent to the delooped one at the unit cubes. -/
noncomputable def classifyingCells :
    classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram) ⟶
      GammaSpace.cellFunctor n 1 ⋙ S.deloopedClassifying n :=
  Functor.whiskerRight (cellIndexIso n).hom
    (classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram))

/-- At the unit cubes the delooped classifying diagram is the classifying diagram. -/
theorem isLevelwiseWeakEquivalence_classifyingCells :
    IsLevelwiseWeakEquivalence (S.classifyingCells n) := fun p ↦
  @IsWeakEquivalence.of_isIso _ _ _ ((Functor.isoWhiskerRight (cellIndexIso n)
    (classifyingGamma (m := 0) (CategoryTheory.Prod.fst _ _ ⋙ S.diagram))).app p).isIso_hom

end SymmetricMonoidalQuasicategory

end Canon
