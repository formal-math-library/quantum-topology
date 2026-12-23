import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SourceTarget
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Family
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertibleVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Objects

/-!
# Components of the objects of a classification

Every object of a classification is that of an object, and objects joined by an equivalence along
the direction give objects in one component. In an injectively fibrant diagram objects in one
component are so joined, since the ends of arrows along a direction form a Kan fibration.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace SSet

/-- An equivalence lies in the core. -/
theorem edge_mem_core {S : SSet.{u}} [Quasicategory S] {g : S _⦋1⦌}
    (hg : IsEquivalenceEdge_o (Edge.mk' g)) : g ∈ S.core.obj (op ⦋1⦌) := fun f ↦ by
  by_cases h : f = 𝟙 _
  · subst h
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' g) (S.map_id_apply _ g).symm hg
  · have e : f = SimplexCategory.σ (0 : Fin 1) ≫
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (f.toOrderHom 0) := by
      have : f.toOrderHom (1 : Fin 2) = f.toOrderHom (0 : Fin 2) := by
        by_contra hne
        refine h (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_)))
        have hle : f.toOrderHom (0 : Fin 2) ≤ f.toOrderHom (1 : Fin 2) :=
          f.toOrderHom.monotone (by decide)
        have h₁ : (f.toOrderHom (1 : Fin 2)).val < 2 := (f.toOrderHom (1 : Fin 2)).isLt
        have h₀ : (f.toOrderHom (0 : Fin 2)).val < 2 := (f.toOrderHom (0 : Fin 2)).isLt
        have hv : (f.toOrderHom (1 : Fin 2)).val ≠ (f.toOrderHom (0 : Fin 2)).val :=
          fun h ↦ hne (Fin.ext h)
        rw [Fin.le_def] at hle
        fin_cases j
        · exact Fin.ext (show (f.toOrderHom (0 : Fin 2)).val = 0 by omega)
        · exact Fin.ext (show (f.toOrderHom (1 : Fin 2)).val = 1 by omega)
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
      fin_cases j
      exacts [rfl, this]
    rw [e, op_comp, Functor.map_comp_apply]
    exact isEquivalenceEdge_σ _

end SSet

namespace Canon

theorem constantFamilyMaps_app_vertex {P S : SSet.{u}} (v : S _⦋0⦌) :
    (constantFamilyMaps P S).app _ v = ihomVertex (SSet.const (X := P) v) := by
  rw [ihomVertex, SSet.comp_const, ← Equiv.apply_symm_apply SSet.yonedaEquiv v,
    ← SSet.yonedaEquiv_comp]
  refine congrArg _ ?_
  rw [constantFamilyMaps, ← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd,
    Equiv.apply_symm_apply]
  refine congrArg curry ?_
  rw [show SSet.yonedaEquiv.symm v = SSet.const (X := (Δ[0] : SSet.{u})) v from
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]),
    SSet.comp_const]

namespace SimplicialSpace

/-- A simplicial space as a multi-simplicial space in one index is injectively fibrant with it. -/
theorem isInjectivelyFibrant_oneIndex {L : SimplicialSpace.{u}} (hL : IsInjectivelyFibrant L) :
    IsInjectivelyFibrant
      ((Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0).op ⋙ L : MultiSimplicialSpace.{u} 1) := by
  intro A B c hc hw u
  let F : SimplexCategoryᵒᵖ ⥤ (MultiSimplex 1)ᵒᵖ :=
    (Functor.pi' fun _ : Fin 1 ↦ 𝟭 SimplexCategory).op
  have : ∀ j, Mono ((Functor.whiskerLeft F c).app j) := fun j ↦
    inferInstanceAs (Mono (c.app (F.obj j)))
  obtain ⟨v, hv⟩ := hL (Functor.whiskerLeft F c) (NatTrans.mono_of_mono_app _)
    (fun j ↦ hw (F.obj j)) ({ app := fun j ↦ u.app (F.obj j)
                              naturality := fun _ _ f ↦ u.naturality (F.map f) } :
      F ⋙ A ⟶ L)
  let e : ∀ k : (MultiSimplex 1)ᵒᵖ, k ⟶ F.obj (op (k.unop 0)) := fun k ↦
    Quiver.Hom.op fun j ↦ eqToHom (congrArg k.unop (Subsingleton.elim 0 j))
  have he : ∀ {k k' : (MultiSimplex 1)ᵒᵖ} (f : k ⟶ k'),
      f ≫ e k' = e k ≫ F.map (f.unop 0).op := fun {k k'} f ↦
    Quiver.Hom.unop_inj (funext fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (Category.id_comp (f.unop 0)).trans (Category.comp_id (f.unop 0)).symm)
  refine ⟨{ app := fun k ↦ B.map (e k) ≫ v.app (op (k.unop 0))
            naturality := fun k k' f ↦ ?_ }, NatTrans.ext (funext fun k ↦ ?_)⟩
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v.app _)
      ((B.map_comp _ _).symm.trans ((congrArg B.map (he f)).trans (B.map_comp _ _))))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (B.map (e k) ≫ ·)
      (v.naturality (f.unop 0).op)).trans (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v.app (op (k.unop 0)))
      (c.naturality (e k)).symm).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (A.map (e k) ≫ ·) (NatTrans.congr_app hv (op (k.unop 0)))).trans ?_
    exact (u.naturality (e k)).trans
      ((congrArg (u.app k ≫ ·) (L.map_id _)).trans (Category.comp_id _))

/-- In an injectively fibrant simplicial space the pair of ends of the arrows is a Kan
fibration. -/
theorem fibration_ends {L : SimplicialSpace.{u}} (hL : IsInjectivelyFibrant L) :
    Fibration (lift (L.δ (1 : Fin 2)) (L.δ (0 : Fin 2))) :=
  MultiSimplicialSpace.fibration_source_target (isInjectivelyFibrant_oneIndex hL)
    (MultiSimplex.zero 0)

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} {i : Fin n} {X : MultiSimplicialSpace.{u} n}

variable [∀ k, SSet.Quasicategory ((directionVertices i X).obj k)]

/-- Objects joined by an equivalence along the direction give objects in one component of the
classification. -/
theorem π₀_mk_classifyObject_eq {x y : X.Object}
    (g : ((directionVertices i X).obj (op (MultiSimplex.zero n))) _⦋1⦌)
    (hg : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' g))
    (h₁ : ((directionVertices i X).obj (op (MultiSimplex.zero n))).δ 1 g =
      objectVertex i x (op (MultiSimplex.zero n)))
    (h₀ : ((directionVertices i X).obj (op (MultiSimplex.zero n))).δ 0 g =
      objectVertex i y (op (MultiSimplex.zero n))) :
    SSet.π₀.mk (classifyObject i x) = SSet.π₀.mk (classifyObject i y) := by
  let S := (directionVertices i X).obj (op (MultiSimplex.zero n))
  let T := directionObjects i X (op (MultiSimplex.zero n))
  let P : SSet.{u} := SSet.stdSimplex.obj (MultiSimplex.zero n i)
  let c : (T : SSet.{u}) ⟶ (pinnedMaps T P : SSet.{u}) :=
    SSet.Subcomplex.lift (T.ι ≫ constantFamilyMaps P S) (by
      rintro m _ ⟨s, rfl⟩
      refine (mem_pinnedMaps_iff T P _).2 fun p ↦ ?_
      refine (congrArg (· ∈ T.obj m) ?_).mpr s.2
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (constantFamilyMaps_evalVertex p S) m) s.1)
  have hmem : g ∈ T.obj (op ⦋1⦌) := by
    rw [show T = _ from directionObjects_eq_core (MultiSimplex.zero n) fun _ _ ↦ rfl]
    exact SSet.edge_mem_core hg
  let E : (T : SSet.{u}) _⦋1⦌ := ⟨g, hmem⟩
  have hv : ∀ (j : Fin 2) (z : X.Object), S.δ j g = objectVertex i z _ →
      ((classify i X).obj (op (MultiSimplex.zero n))).δ j (c.app _ E) = classifyObject i z :=
    fun j z hz ↦ by
      refine (NatTrans.naturality_apply c _ E).symm.trans (Subtype.ext ?_)
      exact (congrArg ((constantFamilyMaps P S).app _) hz).trans (constantFamilyMaps_app_vertex _)
  exact SSet.π₀.sound (SSet.Edge.mk (c.app _ E) (hv 1 x h₁) (hv 0 y h₀))

/-- Every object of a classification is that of an object. -/
theorem exists_classifyObject (z : (classify i X).Object) :
    ∃ x : X.Object, classifyObject i x = z := by
  obtain ⟨u, hu⟩ := ihomVertex_surjective z.1
  let k := (directionFunctor i (MultiSimplex.zero n)).obj ⦋0⦌
  let p : (SSet.stdSimplex.obj (MultiSimplex.zero n i) : SSet.{u}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ _ 0)
  let v : (X.obj (op k)) _⦋0⦌ := u.app _ p
  let back : MultiSimplex.zero n ⟶ k := fun j ↦ SimplexCategory.const _ _ 0
  refine ⟨(X.map back.op).app _ v, Subtype.ext (Eq.trans ?_ hu)⟩
  refine congrArg ihomVertex ?_
  have hv : objectVertex i ((X.map back.op).app _ v : X.Object) (op (MultiSimplex.zero n)) = v := by
    change (X.map _ ≫ X.map _).app _ v = v
    rw [← Functor.map_comp, ← op_comp]
    have e : MultiSimplex.toZero k ≫ back = 𝟙 k := funext fun j ↦ by
      have : Subsingleton (k j ⟶ k j) := by
        by_cases hj : j = i
        · subst hj
          simp only [k, directionFunctor_obj_self]
          infer_instance
        · simp only [k, directionFunctor_obj_of_ne hj]
          infer_instance
      exact Subsingleton.elim _ _
    rw [e, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [hv]
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans ?_)
  exact congrArg (u.app _) (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- Objects joined by an invertible edge along the direction give objects in one component of
the classification. -/
theorem π₀_mk_classifyObject_eq_of_isInvertibleEdge (hX : IsSegalAlong i X) {x y : X.Object}
    (g : ((X.direction i (MultiSimplex.zero n)) _⦋1⦌) _⦋0⦌)
    (hg : (X.direction i (MultiSimplex.zero n)).IsInvertibleEdge g)
    (h₁ : ((X.direction i (MultiSimplex.zero n)).δ 1).app _ g =
      objectVertex i x (op (MultiSimplex.zero n)))
    (h₀ : ((X.direction i (MultiSimplex.zero n)).δ 0).app _ g =
      objectVertex i y (op (MultiSimplex.zero n))) :
    SSet.π₀.mk (classifyObject i x) = SSet.π₀.mk (classifyObject i y) :=
  π₀_mk_classifyObject_eq g
    ((hX.isDiscretelyFibrant _).isEquivalenceEdge_of_isInvertibleEdge (hX.isSegalSpace _) hg) h₁ h₀

end MultiSimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} {i : Fin n} {Y : MultiSimplicialSpace.{u} n}

/-- Objects in one component give objects in one component of the classification. -/
theorem π₀_mk_classifyObject_of_π₀ [∀ k, SSet.Quasicategory ((directionVertices i Y).obj k)]
    (hY : IsInjectivelyFibrant Y) (hS : IsSegalAlong i Y) {x y : Y.Object}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (classifyObject i x) = SSet.π₀.mk (classifyObject i y) := by
  let k := MultiSimplex.zero n
  let L := Y.direction i k
  have : SSet.KanComplex (Y.obj (op k)) := IsInjectivelyFibrant.kanComplex_obj hY _
  have := SimplicialSpace.fibration_ends (isInjectivelyFibrant_direction hY i k)
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq h
  let d := Y.map (MultiSimplex.toZero ((directionFunctor i k).obj ⦋0⦌)).op
  let z : (L _⦋1⦌) _⦋0⦌ := (L.σ 0).app _ (objectVertex i x (op k))
  have hz : ∀ j : Fin 2, (L.δ j).app _ z = objectVertex i x (op k) := fun j ↦
    (congrArg ((L.δ j).app _) (map_degenerate_self x _)).trans (map_degenerate_self x _)
  obtain ⟨G, hG, hG'⟩ := exists_lift_edge (lift (L.δ (1 : Fin 2)) (L.δ (0 : Fin 2))) z 1
    (((SSet.Edge.id x).map d).edge, (E.map d).edge) (Prod.ext
      (((SSet.Edge.id x).map d).src_eq.trans (hz 1).symm) ((E.map d).src_eq.trans (hz 0).symm))
  have hend : ∀ (q : L _⦋1⦌ ⟶ L _⦋0⦌) (e : (L _⦋0⦌) _⦋1⦌), q.app _ G = e →
      q.app _ ((L _⦋1⦌).δ 0 G) = (L _⦋0⦌).δ 0 e := fun q e he ↦
    (NatTrans.naturality_apply q _ G).trans (congrArg _ he)
  exact π₀_mk_classifyObject_eq ((L _⦋1⦌).δ 0 G)
    ((hS.isDiscretelyFibrant _).isEquivalenceEdge_of_π₀_eq_σ (hS.isSegalSpace _)
      (SSet.π₀.sound (SSet.Edge.mk G hG rfl)).symm)
    ((hend _ _ (congrArg Prod.fst hG')).trans ((SSet.Edge.id x).map d).tgt_eq)
    ((hend _ _ (congrArg Prod.snd hG')).trans (E.map d).tgt_eq)

end MultiSimplicialSpace

end Canon
