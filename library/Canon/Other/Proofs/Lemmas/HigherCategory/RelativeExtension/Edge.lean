import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Slices
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# Edges sent to equivalences by a section

The simplices of a slice over an edge restrict to the slices over its two vertices. If a map into
them restricts to colimit cocones of a section at both vertices, the section sends the edge to an
equivalence.

## Main definitions

* `Canon.RelativeExtension.toSlice`

## Main results

* `Canon.RelativeExtension.isEquivalenceEdge_val`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.overVertex (collapseMap)

universe u

namespace Canon.RelativeExtension

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}} {c : I}
  (P : X _⦋0⦌ → Prop)

/-- Simplices over an object agree if their simplices and their last vertices do. -/
theorem eq_of_map_last {m : SimplexCategoryᵒᵖ} {x y : (over p c : SSet.{u}).obj m}
    (h : under x = under y)
    (h' : (over p c : SSet.{u}).map (vertexMap (Fin.last m.unop.len)).op x =
      (over p c : SSet.{u}).map (vertexMap (Fin.last m.unop.len)).op y) : x = y := by
  obtain ⟨σ, φ, rfl⟩ : ∃ σ φ, x = mk p σ φ := ⟨_, _, eq_mk x⟩
  obtain ⟨σ', φ', rfl⟩ : ∃ σ' φ', y = mk p σ' φ' := ⟨_, _, eq_mk y⟩
  obtain rfl : σ = σ' := h
  refine congrArg (mk p σ) ?_
  rw [map_mk, map_mk] at h'
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p
    (vertexMap (Fin.last m.unop.len)).op σ rfl
  have key : ∀ {τ : X _⦋0⦌} {α β : (baseChain p τ).obj (Fin.last 0) ⟶ c},
      mk p (m := op ⦋0⦌) τ α = mk p τ β → α = β := fun {τ α β} e ↦ by
    rw [← lastHom_mk (p := p) (m := op ⦋0⦌) τ α, ← lastHom_mk (p := p) (m := op ⦋0⦌) τ β]
    exact eq_of_heq (congr_arg_heq (fun z ↦ lastHom z) e)
  have := key h'
  rwa [hq, cancel_epi] at this

variable (e : X _⦋1⦌)

/-- Restriction of the slice over an edge to the slice over one of its vertices. -/
def toSlice (v : Fin 2) :
    (overSimplex P e : SSet.{u}) ⟶ slice P (X.map (vertexMap v).op e) where
  app a := ↾fun σ ↦
    ⟨⟨X.map (rightMap (vertexMap v) a.unop).op σ.1, by
      refine (map_vertexMap (rightMap (vertexMap v) a.unop) _ _).trans ?_
      refine Eq.trans ?_ (congrArg (X.map (vertexMap v).op) σ.2.1)
      refine Eq.trans ?_ (map_op_map_op (vertexMap v) (rightIncl 1 a.unop) _).symm
      refine congrArg (fun θ ↦ X.map θ σ.1) (congrArg Quiver.Hom.op (hom_ext fun _ ↦ ?_))
      exact rightFun_right (a := a.unop) (vertexMap v) 0⟩,
    fun i ↦ by
      refine (congrArg P ?_).mpr (σ.2.2 i)
      refine (congrArg ((SSet.overVertex.forget _).app (op ⦋0⦌)) (Subtype.ext rfl)).trans ?_
      show X.map (SSet.overVertex.initialFace ⦋0⦌).op
        (X.map (SSet.overVertex.extendLast (SimplexCategory.const ⦋0⦌ a.unop i)).op
          (X.map (rightMap (vertexMap v) a.unop).op σ.1)) = _
      refine (map_op_map_op _ _ _).trans ((map_op_map_op _ _ _).trans ?_)
      refine congrArg (fun θ ↦ X.map θ σ.1) (congrArg Quiver.Hom.op (hom_ext fun j ↦ ?_))
      show rightFun (vertexMap v) ((SSet.overVertex.extendLast _).toOrderHom j.castSucc) = left i
      rw [SSet.overVertex.extendLast_castSucc]
      exact rightFun_left (vertexMap v) i⟩
  naturality a b g := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (Subtype.ext (by
    show X.map (rightMap (vertexMap v) b.unop).op (X.map (joinMap 1 g.unop).op σ.1) =
      X.map (SSet.overVertex.extendLast g.unop).op
        (X.map (rightMap (vertexMap v) a.unop).op σ.1)
    refine (map_op_map_op _ _ _).trans (Eq.trans ?_ (map_op_map_op _ _ _).symm)
    rw [rightMap_joinMap]
    refine congrArg (fun θ ↦ X.map θ σ.1) (congrArg Quiver.Hom.op
      (congrArg (· ≫ rightMap (vertexMap v) a.unop) (hom_ext fun z ↦ ?_)))
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := b.unop.len) (n := 0) z
    · exact (joinFun_left g.unop i).trans (SSet.overVertex.extendLast_castSucc g.unop i).symm
    · obtain rfl : i = 0 := Fin.ext (by omega)
      exact (joinFun_right g.unop 0).trans (SSet.overVertex.extendLast_last g.unop).symm))

variable {P e} (h : (baseChain p e).obj (Fin.last 1) ⟶ c)

/-- A simplex of the slice over an edge ends at the last object of the edge. -/
theorem joinLast_eq {a : SimplexCategoryᵒᵖ} (σ : (overSimplex P e : SSet.{u}).obj a) :
    (baseChain p σ.1).obj (Fin.last (a.unop.len + 1 + 1)) = (baseChain p e).obj (Fin.last 1) := by
  conv_rhs => rw [← σ.2.1]
  exact (Functor.congr_obj (baseChain_map p (rightIncl 1 a.unop).op σ.1) (Fin.last 1)).symm

/-- A simplex of the slice over an edge, over an object. -/
def joinOver {a : SimplexCategoryᵒᵖ} (σ : (overSimplex P e : SSet.{u}).obj a) :
    (over p c : SSet.{u}).obj (op (joinObj 1 a.unop)) :=
  mk p σ.1 (eqToHom (joinLast_eq σ) ≫ h)

/-- The simplices over an object of the slice over an edge are natural. -/
theorem map_joinOver {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b)
    (σ : (overSimplex P e : SSet.{u}).obj a) :
    (over p c : SSet.{u}).map (joinMap 1 g.unop).op (joinOver h σ) =
      joinOver h ((overSimplex P e : SSet.{u}).map g σ) := by
  refine (map_mk _ _ _).trans (congrArg (mk p (m := op (joinObj 1 b.unop)) _) ?_)
  have hl : ∀ m : ℕ, (Fin.last (m + 1 + 1) : Fin (m + 1 + 1 + 1)) = right (m := m) (n := 1) 1 :=
    fun m ↦ Fin.ext rfl
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p (joinMap 1 g.unop).op σ.1
    ((congrArg (joinFun g.unop) (hl _)).trans ((joinFun_right g.unop 1).trans (hl _).symm))
  exact (congrArg (· ≫ eqToHom (joinLast_eq σ) ≫ h) hq).trans (eqToHom_trans_assoc _ _ _)

/-- Over an object the simplices of the slice over an edge end in the edge. -/
theorem map_rightIncl_joinOver {a : SimplexCategoryᵒᵖ} (σ : (overSimplex P e : SSet.{u}).obj a) :
    (over p c : SSet.{u}).map (rightIncl 1 a.unop).op (joinOver h σ) = mk p e h := by
  refine (map_mk _ _ _).trans ?_
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p (rightIncl 1 a.unop).op σ.1 rfl
  refine (congrArg (fun u ↦ mk p (m := op ⦋1⦌) _ u)
    ((congrArg (· ≫ eqToHom (joinLast_eq σ) ≫ h) hq).trans (eqToHom_trans_assoc _ _ _))).trans ?_
  have key : ∀ {τ : X _⦋1⦌} (h' : τ = e) (r), mk p (m := op ⦋1⦌) τ (eqToHom r ≫ h) = mk p e h := by
    rintro _ rfl r
    rw [eqToHom_refl, Category.id_comp]
  exact key σ.2.1 _

/-- The triangle over a simplex of the slice over an edge: the simplex, collapsed onto the two
vertices. -/
def edgeTriangle : (overSimplex P e : SSet.{u}) ⊗ Δ[2] ⟶ over p c where
  app a := ↾fun q ↦ (over p c : SSet.{u}).map
    (collapse (SSet.stdSimplex.objEquiv q.2 ≫ SimplexCategory.σ 0)
      (SSet.stdSimplex.objEquiv q.2 ≫ SimplexCategory.σ 1)).op (joinOver h q.1)
  naturality a b g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    show (over p c : SSet.{u}).map
        (collapse ((g.unop ≫ SSet.stdSimplex.objEquiv q.2) ≫ SimplexCategory.σ 0)
          ((g.unop ≫ SSet.stdSimplex.objEquiv q.2) ≫ SimplexCategory.σ 1)).op
        (joinOver h ((overSimplex P e : SSet.{u}).map g q.1)) =
      (over p c : SSet.{u}).map g ((over p c : SSet.{u}).map _ (joinOver h q.1))
    rw [← map_joinOver h g q.1, Category.assoc, Category.assoc]
    refine ((over p c : SSet.{u}).map_comp_apply _ _ _).symm.trans
      (Eq.trans ?_ ((over p c : SSet.{u}).map_comp_apply _ _ _))
    refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ _) (Quiver.Hom.unop_inj ?_)
    exact collapse_naturality g.unop _ _

/-- Restricted to an end of the edge they are the extended simplices of the slice there. -/
theorem map_rightMap_joinOver (v : Fin 2) {a : SimplexCategoryᵒᵖ}
    (σ : (overSimplex P e : SSet.{u}).obj a) :
    (over p c : SSet.{u}).map (rightMap (vertexMap v) a.unop).op (joinOver h σ) =
      extendOver p (restrictHom p (vertexMap v).op e ≫ h) ((toSlice P e v).app a σ) := by
  refine eq_of_map_last rfl ?_
  have h₂ := map_mk (p := p) (vertexMap v).op e h
  refine Eq.trans ?_ (b := mk p (m := op ⦋0⦌) (X.map (vertexMap v).op e)
    (restrictHom p (vertexMap v).op e ≫ h)) ?_
  · rw [← h₂, ← map_rightIncl_joinOver h σ]
    refine ((over p c : SSet.{u}).map_comp_apply _ _ _).symm.trans
      (Eq.trans ?_ ((over p c : SSet.{u}).map_comp_apply _ _ _))
    refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ _)
      (congrArg Quiver.Hom.op (hom_ext fun _ ↦ ?_))
    exact rightFun_right (a := a.unop) (vertexMap v) 0
  · refine Eq.symm ((map_mk _ _ _).trans ?_)
    obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p
      (vertexMap (Fin.last (a.unop.len + 1))).op ((toSlice P e v).app a σ).1.1 rfl
    refine (congrArg (fun u ↦ mk p (m := op ⦋0⦌) _ (u ≫ _)) hq).trans ?_
    have key : ∀ {τ : X _⦋0⦌} (h' : τ = X.map (vertexMap v).op e) (r)
        (k : (baseChain p (X.map (vertexMap v).op e)).obj (Fin.last 0) ⟶ c),
        mk p (m := op ⦋0⦌) τ (eqToHom r ≫ k) = mk p (X.map (vertexMap v).op e) k := by
      rintro _ rfl r k
      rw [eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, eqToHom_trans]
    exact key ((toSlice P e v).app a σ).1.2 _ _

variable (P) in
/-- If a map into the slice over an edge restricts to colimit cocones at both vertices, the
section sends the edge to an equivalence. -/
theorem isEquivalenceEdge_val [SSet.Quasicategory (F.obj c)]
    (Φ : PartialSection p F fun {_} _ ↦ True) (e : X _⦋1⦌)
    (h : (baseChain p e).obj (Fin.last 1) ⟶ c) {K : SSet.{u}}
    (T : K ⟶ overSimplex P e)
    (h₀ : SSet.IsColimitCylinder ((T ≫ toSlice P e 0) ▷ Δ[1] ≫
      sliceCocone p Φ _ (restrictHom p (vertexMap (0 : Fin 2)).op e ≫ h))
      (vertexValue p Φ _ (restrictHom p (vertexMap (0 : Fin 2)).op e ≫ h)))
    (h₁ : SSet.IsColimitCylinder ((T ≫ toSlice P e 1) ▷ Δ[1] ≫
      sliceCocone p Φ _ (restrictHom p (vertexMap (1 : Fin 2)).op e ≫ h))
      (vertexValue p Φ _ (restrictHom p (vertexMap (1 : Fin 2)).op e ≫ h))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c (mk p (m := op ⦋1⦌) e h) trivial)) := by
  let Tr : K ⊗ Δ[2] ⟶ F.obj c := T ▷ Δ[2] ≫ Φ.lift p (edgeTriangle h) fun _ _ ↦ trivial
  have hv : ∀ v : Fin 2, (F.obj c).map (vertexMap v).op (Φ.val c (mk p (m := op ⦋1⦌) e h) trivial) =
      vertexValue p Φ _ (restrictHom p (vertexMap v).op e ≫ h) := fun v ↦
    (Φ.val_map _ _ trivial trivial).symm.trans (Φ.val_congr (map_mk _ _ _) _ trivial)
  have side : ∀ (j : Fin 3) (v : Fin 2),
      (∀ i, (SimplexCategory.σ 0).toOrderHom ((SimplexCategory.δ j).toOrderHom i) =
        (if i = 0 then (SimplexCategory.σ 0).toOrderHom ((SimplexCategory.δ j).toOrderHom i)
          else v)) →
      (∀ i, (SimplexCategory.σ 1).toOrderHom ((SimplexCategory.δ j).toOrderHom i) = i) →
      K ◁ SSet.stdSimplex.δ j ≫ Tr = (T ≫ toSlice P e v) ▷ Δ[1] ≫
        sliceCocone p Φ _ (restrictHom p (vertexMap v).op e ≫ h) := by
    intro j v hs ht
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Φ.val_congr ?_ _ trivial
    show (over p c : SSet.{u}).map _ (joinOver h (T.app a q.1)) =
      (over p c : SSet.{u}).map (collapseMap a.unop (SSet.stdSimplex.objEquiv q.2)).op
        (extendOver p _ ((toSlice P e v).app a (T.app a q.1)))
    rw [← map_rightMap_joinOver h v]
    refine Eq.trans ?_ ((over p c : SSet.{u}).map_comp_apply _ _ _)
    refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ _)
      (congrArg Quiver.Hom.op (hom_ext fun i ↦ ?_))
    show (if (SimplexCategory.σ 1).toOrderHom ((SimplexCategory.δ j).toOrderHom
          ((SSet.stdSimplex.objEquiv q.2).toOrderHom i)) = 0 then left i
        else right ((SimplexCategory.σ 0).toOrderHom ((SimplexCategory.δ j).toOrderHom
          ((SSet.stdSimplex.objEquiv q.2).toOrderHom i)))) =
      rightFun (vertexMap v) (if (SSet.stdSimplex.objEquiv q.2).toOrderHom i = 0 then i.castSucc
        else Fin.last _)
    rw [ht, hs]
    split_ifs with hi
    · exact (rightFun_left (vertexMap v) i).symm
    · exact (rightFun_right (a := a.unop) (vertexMap v) 0).symm
  refine SSet.IsColimitCylinder.isEquivalenceEdge_of_triangle Tr _ ?_ ?_ ?_
  · have hd : SimplexCategory.δ (1 : Fin 2) = vertexMap (0 : Fin 2) :=
      hom_ext (a := ⦋0⦌) fun x ↦ by
        obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
    rw [side 2 0 (by decide) (by decide)]
    refine (congrArg (SSet.IsColimitCylinder _) ?_).mpr h₀
    exact (congrArg (fun θ ↦ (F.obj c).map θ.op
      (Φ.val c (mk p (m := op ⦋1⦌) e h) trivial)) hd).trans (hv 0)
  · have hd : SimplexCategory.δ (0 : Fin 2) = vertexMap (1 : Fin 2) :=
      hom_ext (a := ⦋0⦌) fun x ↦ by
        obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
    rw [side 1 1 (by decide) (by decide)]
    refine (congrArg (SSet.IsColimitCylinder _) ?_).mpr h₁
    exact (congrArg (fun θ ↦ (F.obj c).map θ.op
      (Φ.val c (mk p (m := op ⦋1⦌) e h) trivial)) hd).trans (hv 1)
  · refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
    refine Eq.trans ?_ (Φ.val_map (SSet.stdSimplex.objEquiv q.2).op _ trivial trivial)
    refine Φ.val_congr ?_ _ trivial
    rw [← map_rightIncl_joinOver h (T.app a q.1)]
    show (over p c : SSet.{u}).map _ (joinOver h (T.app a q.1)) = _
    refine Eq.trans ?_ ((over p c : SSet.{u}).map_comp_apply _ _ _)
    refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ _)
      (congrArg Quiver.Hom.op (hom_ext fun i ↦ ?_))
    show (if (SimplexCategory.σ 1).toOrderHom ((SimplexCategory.δ 0).toOrderHom
          ((SSet.stdSimplex.objEquiv q.2).toOrderHom i)) = 0 then left i
        else right ((SimplexCategory.σ 0).toOrderHom ((SimplexCategory.δ 0).toOrderHom
          ((SSet.stdSimplex.objEquiv q.2).toOrderHom i)))) =
      right ((SSet.stdSimplex.objEquiv q.2).toOrderHom i)
    generalize (SSet.stdSimplex.objEquiv q.2).toOrderHom i = b
    fin_cases b <;> rfl

end Canon.RelativeExtension
