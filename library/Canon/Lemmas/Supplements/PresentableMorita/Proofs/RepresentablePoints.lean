import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorColimits
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.AlgebraFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ClassifyingParts
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.OppositeCompletions
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Pointing
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.RigidCategories
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SegalPoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.TensorColimits

/-!
# Representable points

The points of the algebra of presheaves on a rigid braided category are presheaves.  The objects of
the category are atomic among them.  If the idempotents of the category split, these are all atomic
points.

## Main results

* `Supplements.PresheafObjects.isAtomic`: the objects of the category are atomic points.
* `Supplements.PresheafObjects.mk_mem_range_b_of_isAtomic`: atomic points are objects.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite HigherCat
  InfinityCat HigherFusion

noncomputable section

namespace Supplements

/-- A family with one presentable member has small colimits. -/
theorem hasSmallColimits_of_prLTensor {y : PrLTensor.{w, u} _⦋0⦌}
    (hy : PrLTensor.proj.app _ y = NFin.pt 1) {D : SSet.{u}}
    {ψ : D ⟶ (CatInfty.obj (PrLTensor.toCatInfty.app _ y)).obj}
    (hψ : InfinityCat.IsEquivalence ψ) : HasSmallColimits.{w} D := by
  obtain ⟨⟨n, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
  obtain rfl : n = 1 := congrArg (fun v : NFin.{u + 1} _⦋0⦌ => (nerveEquiv v).card) hy
  have := hψ.1
  have := hψ.2.1
  exact (hψ.isPresentable_iff.2 (ProductOperators.isPresentable_product_single C)).1

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} {P : PresentableMorita S T}

/-- Presentable infinity-categories form an infinity-category. -/
theorem PrLModel.quasicategory (S : PrLModel) : Quasicategory S.V := by
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve _))
  exact quasicategory_of_innerFibration S.proj

/-- The points over a vertex form an infinity-category. -/
theorem PrLModel.quasicategory_fibre_pointsProj (S : PrLModel) (v : S.V _⦋0⦌) :
    Quasicategory (fibre (S.pointsProj T) v : SSet.{1}) := by
  have := S.quasicategory
  have := (isCoCartesianFibration_catElementsProj (S.categories ≫ T)).1
  infer_instance

namespace PresheafObjects

variable (X : PresheafObjects P) (C : RigidBraided) (v : S.V _⦋0⦌)

/-- The objects of a rigid braided category among the points over a vertex. -/
abbrev objects : Set ((fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌) :=
  {p | ∃ z : ((X.M.obj ⟨op ⦋0⦌, C.vertex⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌,
    memberPoint _ _ C.vertex (((X.b.app _).app _).app _ z) = p.1}

variable (hT : IsOpposite T)

include hT

/-- The category contains the chains of its objects. -/
theorem mk_mem_range_b {x} {k : SimplexCategory}
    (z : (((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj x).obj
      (op ![⦋1⦌, ⦋1⦌, k])) _⦋0⦌)
    (hz : ∀ θ : ⦋0⦌ ⟶ k, π₀.mk ((((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj x).map
      (entriesMap (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) θ).op).app _ z) ∈
        Set.range (mapπ₀ ((X.b.app x).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])))) :
    π₀.mk z ∈ Set.range (mapπ₀ ((X.b.app x).app (op ![⦋1⦌, ⦋1⦌, k]))) :=
  X.isFull_b x _ z (mk_map_mem_range_of_members (X.b.app x) (fun _ hK _ _ =>
    (P.isWeakEquivalence_toUnit_chainLifts (S.isPointing hT) X.r x hK).bijective_mapπ₀.1 rfl) z hz)

variable {C v} (hv : v = (X.r ▷ _ ≫ P.values).app _ (C.vertex, NDelta.pt ![⦋1⦌, ⦋1⦌]))

include hv

/-- The value of the algebra at one point is a family with one member. -/
theorem proj_eq_pt_one : S.proj.app _ v = NFin.pt 1 := by
  obtain ⟨g, -, hg⟩ := P.exists_core_algebras (S.isPointing hT) one_le_two
  let s := g.app _ (X.r.app _ C.vertex)
  obtain ⟨hs, -⟩ := sectionsWith_vertex (m := NDelta.cut 2) (P := fun A =>
    ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge S.proj (A.app _ e)) s.1
  let i := (InfinityCat.core
    (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2 : SSet.{1})).ι ≫
      (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2).ι
  let U := MonoidalClosed.uncurry i
  let p : (NDelta.{1} 2) _⦋0⦌ := NDelta.pt ![⦋1⦌, ⦋1⦌]
  have e₁ : ((homVertexEquiv _ _).symm s.1.1).app _ p = U.app _ (p, s) :=
    (congrArg (fun t => t.app (op ⦋0⦌) p) (homVertexEquiv_symm_app_eq_lift_comp_uncurry i s)).trans
      (congrArg (fun t => U.app (op ⦋0⦌) (p, t)) (SSet.const_app_vertex s p))
  have e₂ : v = U.app _ (p, s) := by
    rw [hv, ← hg]
    rfl
  rw [e₂, ← e₁]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) p).trans (NDelta.cut_pt _)

/-- The points of the algebra have small colimits. -/
theorem hasSmallColimits :
    HasSmallColimits.{0} (opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1})) := by
  obtain ⟨ψ, hψ, -⟩ := hT.exists_isEquivalence_fibre S.categories
  exact hasSmallColimits_of_prLTensor (y := S.toPrL.app _ ⟨v⟩)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app S.comp_proj (op ⦋0⦌)) ⟨v⟩).trans
      (congrArg (fun t => NFin.ofULift.app (op ⦋0⦌) ⟨t⟩) (X.proj_eq_pt_one hT hv))) (hψ v)

/-- The category consists of the chains of its objects, and it contains the points equivalent to one
of these. -/
theorem exists_map_objects :
    (∃ t : (lastShapes ⦋1⦌ ⦋1⦌).op ⋙ X.M.obj ⟨op ⦋0⦌, C.vertex⟩ ⟶
      classifyingDiagram (InfinityCat.fullSubcomplex _ (X.objects C v) : SSet.{1}),
        ∀ k, HigherCat.IsWeakEquivalence (t.app k)) ∧
    ∀ (z : (((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj ⟨op ⦋0⦌, C.vertex⟩).obj
      (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌) (p : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌),
      p.1 = memberPoint _ _ C.vertex z →
        p ∈ (essentialImage (InfinityCat.fullSubcomplex _ (X.objects C v)).ι).obj (op ⦋0⦌) →
          π₀.mk z ∈ Set.range (mapπ₀ ((X.b.app _).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))) := by
  have := S.quasicategory
  have := S.quasicategory_fibre_pointsProj (T := T) v
  have hw : IsCoCartesianFibration (S.pointsProj T) := isCoCartesianFibration_catElementsProj _
  let x : (nerve RigidBraided).Elements := ⟨op ⦋0⦌, C.vertex⟩
  let s := (lastShapes ⦋1⦌ ⦋1⦌).op
  let h := memberChains hw (I := ⦋1⦌) (J := ⦋1⦌) hv.symm
  have hh (z p) (hp : p.1 = memberPoint _ _ C.vertex z) : soleObject ((h.app _).app _ z) = p :=
    Subtype.ext ((memberChains_value hw hv.symm z).trans hp.symm)
  obtain ⟨ht, hr⟩ := exists_map_classifyingDiagram_fullSubcomplex
    (b := Functor.whiskerLeft s (X.b.app x)) (h := h) (O := X.objects C v)
    (fun k => X.isComponentEquivalence_b x _) (isWeakEquivalence_memberChains hw hv.symm)
    (fun k z hz => X.mk_mem_range_b hT z fun θ => hz θ.op) fun p => exists_congr fun m =>
      ⟨fun hp => hh _ p hp.symm, fun hp => hp ▸ (memberChains_value hw hv.symm _).symm⟩
  exact ⟨ht, fun z p hp hpO => hr z (hh z p hp ▸ hpO)⟩

/-- The objects of the category form a small infinity-category among the points. -/
theorem exists_category : ∃ (E : CatObj.{0}) (φ : SSet.uliftFunctor.{1}.obj E.carrier ⟶
    (InfinityCat.fullSubcomplex _ (X.objects C v) : SSet.{1})), InfinityCat.IsEquivalence φ ∧
      (splitIdempotents C → IsCondensationComplete (classifying.obj E).obj) := by
  have := S.quasicategory_fibre_pointsProj (T := T) v
  have := InfinityCat.quasicategory_fullSubcomplex (X.objects C v)
  obtain ⟨⟨t, ht⟩, -⟩ := X.exists_map_objects hT hv
  obtain ⟨E, hE, hE'⟩ := C.exists_category
  have : Quasicategory (SSet.uliftFunctor.{1}.obj E.carrier) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  obtain ⟨φ, hφ⟩ := exists_isEquivalence_of_classifyingDiagram (.trans _ _ _ (.rel _ _
    ⟨Functor.whiskerLeft (lastShapes ⦋1⦌ ⦋1⦌).op (X.a.app ⟨op ⦋0⦌, C.vertex⟩), fun k =>
      X.isWeakEquivalence_a _ _⟩) hE) ht
  exact ⟨E, φ, hφ, hE'⟩

/-- **The objects of a rigid braided category are atomic** among the points of the algebra of
presheaves. -/
theorem isAtomic (m : ((X.M.obj ⟨op ⦋0⦌, C.vertex⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌)
    (p : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌)
    (hp : p.1 = memberPoint _ _ C.vertex (((X.b.app _).app _).app _ m)) :
    IsAtomic.{0} (C := opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
      (opObjEquiv.symm p) := by
  have := S.quasicategory_fibre_pointsProj (T := T) v
  obtain ⟨E, φ, hφ, -⟩ := X.exists_category hT hv
  have := hφ.1
  have := hφ.2.1
  have (n : SimplexCategoryᵒᵖ) : Small.{0} ((SSet.uliftFunctor.{1}.obj E.carrier).obj n) :=
    small_ulift _
  have hj := (IsFreeCocompletion.comp_left_iff hφ.op).2 (X.isFreeCocompletion C v hv)
  rw [← Functor.map_comp] at hj
  obtain ⟨-, -, G, -, hG⟩ := id hφ
  obtain ⟨i⟩ := nonempty_hoIso_map (InfinityCat.fullSubcomplex _ (X.objects C v)).ι
    (vertexIso_app_of_areNaturallyEquivalent hG
      ⟨p, (vertex_mem_fullSubcomplex_iff _).2 ⟨m, hp.symm⟩⟩)
  exact isAtomic_op_of_iso hj (X.hasSmallColimits hT hv) i

/-- **Atomic points are objects of the category**, if its idempotents split. -/
theorem mk_mem_range_b_of_isAtomic (hC : splitIdempotents C)
    (z : (((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj ⟨op ⦋0⦌, C.vertex⟩).obj
      (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌)
    (p : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌) (hp : p.1 = memberPoint _ _ C.vertex z)
    (ha : IsAtomic.{0} (C := opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
      (opObjEquiv.symm p)) :
    π₀.mk z ∈ Set.range (mapπ₀ ((X.b.app _).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))) := by
  have := S.quasicategory_fibre_pointsProj (T := T) v
  obtain ⟨E, φ, hφ, hE⟩ := X.exists_category hT hv
  have := hφ.1
  have := hφ.2.1
  have (n : SimplexCategoryᵒᵖ) : Small.{0} ((SSet.uliftFunctor.{1}.obj E.carrier).obj n) :=
    small_ulift _
  have hj := (IsFreeCocompletion.comp_left_iff hφ.op).2 (X.isFreeCocompletion C v hv)
  rw [← Functor.map_comp] at hj
  have hD := X.hasSmallColimits hT hv
  obtain ⟨c, ⟨r⟩⟩ := exists_retract_of_isAtomic_op hj hD ha
  obtain ⟨c, ⟨i⟩⟩ := exists_iso_of_retract (hE hC) (hasSmallFillers_of_isFreeCocompletion_op hj hD)
    (isFullyFaithful_comp_of_quasicategory hφ.isFullyFaithful_mapSpace
      (isFullyFaithful_fullSubcomplex_ι _)) r
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i.symm
  exact (X.exists_map_objects hT hv).2 z p hp ((vertex_mem_fullSubcomplex_iff _).2 ⟨_, e, he⟩)

end PresheafObjects

end Supplements

end
