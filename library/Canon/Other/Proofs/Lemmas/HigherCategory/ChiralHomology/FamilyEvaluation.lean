import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.CocartesianFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices

/-!
# Evaluation of cocartesian families at the identity

The value at the identity of `k` of a family of composite algebras in the cocartesian components
is a simplex of the classifying diagram at `⟨m⟩ ∧ ⟨k⟩`, and a generated family has the generating
one as value.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.cocartesianPart`
* `Canon.SymmetricMonoidalQuasicategory.evaluation`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.toCocartesianPart_evaluation`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Opposite
  Simplicial

universe u

namespace Canon

open MultiSimplex

/-- The value of a family at a simplex of the parameters. -/
theorem familyValue_app {l q : SimplexCategory} {X : SSet.{u}}
    (x : ((ihom (SSet.stdSimplex.{u}.obj l)).obj X).obj (op q)) {r : SimplexCategoryᵒᵖ}
    (a : (SSet.stdSimplex.{0}.obj l).obj r) (θ : r.unop ⟶ q) :
    (familyValue x).app r ⟨(a, SSet.stdSimplex.objEquiv.symm θ)⟩ =
      ((ihom.ev (SSet.stdSimplex.{u}.obj l)).app X).app r
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a),
          ((ihom (SSet.stdSimplex.obj l)).obj X).map θ.op x) := by
  have hy : (SSet.yonedaEquiv.symm x).app r (SSet.stdSimplex.objEquiv.symm θ) =
      ((ihom (SSet.stdSimplex.obj l)).obj X).map θ.op x := by
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  rw [← hy]
  show (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)).app r _ = _
  rw [MonoidalClosed.uncurry_eq]
  rfl

namespace SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (m : SegalGamma)
  (v : MultiSimplex (n + 1))

/-- The components of the cocartesian points. -/
noncomputable def cocartesianPart : ((S.moritaGamma n).obj (m, op v)).Subcomplex :=
  componentsSubcomplex _ {c | ∃ x, IsCocartesianObject x ∧ SSet.π₀.mk x = c}

variable {S m v}

theorem π₀_mk_mem_cocartesianPart {x : ((S.moritaGamma n).obj (m, op v)) _⦋0⦌} :
    SSet.π₀.mk x ∈ {c | ∃ y, IsCocartesianObject y ∧ SSet.π₀.mk y = c} ↔
      IsCocartesianObject x :=
  ⟨fun ⟨_, hy, e⟩ ↦ (isCocartesianObject_iff_of_π₀_eq (fun _ ↦ S.isQuasicategory _) e).1 hy,
    fun h ↦ ⟨x, h, rfl⟩⟩

/-- Restrictions of families read off the family. -/
theorem moritaGamma_map_app {q q' : SimplexCategoryᵒᵖ} (h : q ⟶ q')
    (s : ((S.moritaGamma n).obj (m, op v)).obj q) {r : SimplexCategoryᵒᵖ}
    (y : (moritaDomain v q'.unop).obj r) :
    (((S.moritaGamma n).obj (m, op v)).map h s).1.app y =
      s.1.app ((moritaDomainMap (𝟙 v) h.unop).app r y) := by
  show (((S.gridDiagram n).map (𝟙 m)).app _).app r _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- A family is cocartesian at all vertices exactly when its edges are equivalences at all
vertices of the parameters. -/
theorem isAlgebra_atVertex_of_mem {q : SimplexCategoryᵒᵖ}
    (s : (S.cocartesianPart (n := n) m v : SSet).obj q) (i : Fin ((v (Fin.last n)).len + 1))
    (r : Fin (q.unop.len + 1)) : (s.1.1.atVertex i r).PreservesCocartesian ⊤ := by
  have h := π₀_mk_mem_cocartesianPart.1 (s.2 r) i
  refine (iff_of_eq (congrArg (fun a ↦ NerveSection.PreservesCocartesian a ⊤) ?_)).1 h
  refine (IsMoritaFamily.atVertex_transport s.1.1 ((S.gridDiagram n).map (𝟙 m)) (𝟙 v)
    (SimplexCategory.const ⦋0⦌ q.unop r) i 0).trans ?_
  rw [CategoryTheory.Functor.map_id, NerveSection.transport_id]
  rfl

variable (v) in
/-- The chain constant at the identity. -/
def identityChain (r : SimplexCategoryᵒᵖ) :
    (nerve (Over ((firstIndices n).obj v))ᵒᵖ).obj r :=
  (Functor.const _).obj (op (Over.mk (𝟙 ((firstIndices n).obj v))))

variable (S m v) in
/-- The value at the identity, on the product with the parameters of the last index. -/
noncomputable def identityValue :
    SSet.stdSimplex.{u}.obj (v (Fin.last n)) ⊗ (S.cocartesianPart (n := n) m v : SSet) ⟶
      ((S.gridDiagram n).obj m).obj (op ((firstIndices n).obj v)) where
  app r := ↾fun x ↦ x.2.1.1.app (m := r) (identityChain v r,
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1),
      SSet.stdSimplex.objEquiv.symm (𝟙 r.unop)))
  naturality r r' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    let y : (moritaDomain v r.unop).obj r := (identityChain v r,
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1),
        SSet.stdSimplex.objEquiv.symm (𝟙 r.unop)))
    refine Eq.trans (moritaGamma_map_app g x.2.1 _) ?_
    refine Eq.trans ?_ (x.2.1.1.compat g y)
    have hy : (moritaDomain v r.unop).map g y = (moritaDomainMap (𝟙 v) g.unop).app r'
        ((identityChain v r', (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv
          ((SSet.stdSimplex.{u}.obj (v (Fin.last n))).map g x.1)),
          SSet.stdSimplex.objEquiv.symm (𝟙 r'.unop))) : (moritaDomain v r'.unop).obj r') := by
      refine Prod.ext rfl (Prod.ext (SSet.stdSimplex.objEquiv.injective ?_)
        (SSet.stdSimplex.objEquiv.injective ?_))
      · exact (Category.comp_id _).symm
      · exact (Category.comp_id g.unop).trans (Category.id_comp g.unop).symm
    show _ = ((((S.gridDiagram n).obj m).map (𝟙 _ ≫ 𝟙 _)).app r') _
    rw [Category.id_comp, CategoryTheory.Functor.map_id]
    exact (eq_of_heq (NerveSection.app_heq x.2.1.1 hy)).symm

/-- Evaluation sends the components of cocartesian families into the core. -/
theorem range_curry_identityValue :
    SSet.Subcomplex.range (MonoidalClosed.curry (S.identityValue (n := n) m v)) ≤
      SSet.core ((ihom (SSet.stdSimplex.{u}.obj (v (Fin.last n)))).obj
        (((S.gridDiagram n).obj m).obj (op ((firstIndices n).obj v)))) := by
  have : SSet.Quasicategory (((S.gridDiagram n).obj m).obj (op ((firstIndices n).obj v))) :=
    S.isQuasicategory _
  refine SSet.range_le_core_ihom _ fun a c ↦ c.1.2.2.1 _ ⟨identityChain v (op ⦋0⦌), rfl⟩
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a), ?_⟩
  exact SSet.stdSimplex.objEquiv.injective
    (congrArg (· ≫ SSet.stdSimplex.objEquiv a) (Subsingleton.elim _ _))

variable (S m v) in
/-- Evaluation at the identity. -/
noncomputable def evaluation :
    (S.cocartesianPart (n := n) m v : SSet) ⟶ (S.deloopedClassifying n).obj (m, op v) :=
  SSet.Subcomplex.lift (MonoidalClosed.curry (S.identityValue m v)) range_curry_identityValue

variable (S m v) in
/-- The generated families as a map into the components of the cocartesian ones. -/
noncomputable def toCocartesianPart :
    (S.deloopedClassifying n).obj (m, op v) ⟶ (S.cocartesianPart (n := n) m v : SSet) :=
  componentsLift _ ((S.generatedFamilies n).app (m, op v)) fun x ↦
    ⟨_, isCocartesianObject_generatedFamily x, rfl⟩

/-- The value at the identity of a generated family is its generating simplex. -/
theorem toCocartesianPart_evaluation :
    toCocartesianPart S m v ≫ evaluation S m v = 𝟙 ((S.deloopedClassifying n).obj (m, op v)) := by
  let X := ((S.gridDiagram n).obj m).obj (op ((firstIndices n).obj v))
  let A := SSet.stdSimplex.{u}.obj (v (Fin.last n))
  refine (cancel_mono (SSet.core ((ihom A).obj X)).ι).1 ?_
  show toCocartesianPart S m v ≫ MonoidalClosed.curry (S.identityValue m v) =
    𝟙 _ ≫ (SSet.core ((ihom A).obj X)).ι
  rw [Category.id_comp, ← MonoidalClosed.curry_natural_left]
  refine (MonoidalClosed.curry_eq_iff _ _).2 ?_
  refine SSet.hom_ext fun r ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.uncurry_eq (SSet.core ((ihom A).obj X)).ι) r) x).symm
  show (((S.gridDiagram n).obj m).map (𝟙 ((firstIndices n).obj v) ≫ 𝟙 _).op).app r
    ((deloopedValue (q := r.unop) x.2).app r
      ⟨(SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1),
        SSet.stdSimplex.objEquiv.symm (𝟙 r.unop))⟩) = _
  rw [Category.comp_id, op_id, CategoryTheory.Functor.map_id]
  refine (familyValue_app (l := v (Fin.last n)) x.2.1
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1)) (𝟙 r.unop)).trans ?_
  show ((ihom.ev A).app X).app r (x.1, ((ihom A).obj X).map (𝟙 r.unop).op x.2.1) = _
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

end SymmetricMonoidalQuasicategory

end Canon
