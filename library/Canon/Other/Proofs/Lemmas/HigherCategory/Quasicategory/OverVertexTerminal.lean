import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointCocone
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right

/-!
# The identity as terminal vertex of a slice

A slice over a vertex moves forward into the vertex given by the degenerate edge at it, also
inside the full part on the vertices with a property, if the vertex has it. A cocone on such a
part is a colimit cocone as soon as its edge at that vertex is an equivalence.

## Main results

* `SSet.overVertex.isColimitCylinder_fullSlice`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd)

universe u

namespace SSet.overVertex

variable {X : SSet.{u}} (x : X _⦋0⦌)

/-- The degenerate edge at the vertex, as a vertex of the slice over it. -/
def idVertex : (overVertex x) _⦋0⦌ :=
  ⟨X.map (SimplexCategory.σ 0).op x, by
    rw [← X.map_comp_apply, ← op_comp]
    exact (congrArg (fun g ↦ X.map (Quiver.Hom.op g) x)
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (X.map_id_apply _ x)⟩

/-- The simplices sending the last vertex to itself and the others where a switch is `1` to it. -/
def collapseExtend {a : SimplexCategory} (t : a ⟶ ⦋1⦌) : ⦋a.len + 1⦌ ⟶ ⦋a.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last _) (collapseMap a t).toOrderHom
      monotone' := fun i j hij ↦ by
        induction j using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
          | cast i => simpa using
              (collapseMap a t).toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 hij) }

theorem collapseExtend_last {a : SimplexCategory} (t : a ⟶ ⦋1⦌) :
    (collapseExtend t).toOrderHom (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (a.len + 2))

theorem collapseExtend_castSucc {a : SimplexCategory} (t : a ⟶ ⦋1⦌) (i : Fin (a.len + 1)) :
    (collapseExtend t).toOrderHom i.castSucc =
      if t.toOrderHom i = 0 then i.castSucc else Fin.last _ :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (a.len + 2)) i

theorem extendLast_comp_collapseExtend {a b : SimplexCategory} (g : b ⟶ a) (t : a ⟶ ⦋1⦌) :
    extendLast g ≫ collapseExtend t = collapseExtend (g ≫ t) ≫ extendLast g := by
  ext i : 3
  induction i using Fin.lastCases with
  | last =>
    show (collapseExtend t).toOrderHom ((extendLast g).toOrderHom (Fin.last _)) =
      (extendLast g).toOrderHom ((collapseExtend (g ≫ t)).toOrderHom (Fin.last _))
    rw [extendLast_last, collapseExtend_last, collapseExtend_last, extendLast_last]
  | cast i =>
    show (collapseExtend t).toOrderHom ((extendLast g).toOrderHom i.castSucc) =
      (extendLast g).toOrderHom ((collapseExtend (g ≫ t)).toOrderHom i.castSucc)
    rw [extendLast_castSucc, collapseExtend_castSucc, collapseExtend_castSucc]
    show (if t.toOrderHom (g.toOrderHom i) = 0 then _ else _) =
      (extendLast g).toOrderHom (if t.toOrderHom (g.toOrderHom i) = 0 then _ else _)
    split_ifs
    · rw [extendLast_castSucc]
    · rw [extendLast_last]

/-- The deformation of the slice into the degenerate edge at the vertex. -/
noncomputable def collapse : overVertex x ⊗ Δ[1] ⟶ overVertex x where
  app _ := ↾fun p ↦ ⟨X.map (collapseExtend (stdSimplex.objEquiv p.2)).op p.1.1, by
    rw [← X.map_comp_apply, ← op_comp, SimplexCategory.const_comp, collapseExtend_last]
    exact p.1.2⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (by
    show X.map _ (X.map _ p.1.1) = X.map _ (X.map _ p.1.1)
    rw [← X.map_comp_apply, ← X.map_comp_apply, ← op_comp, ← op_comp]
    exact congrArg (fun f ↦ X.map (Quiver.Hom.op f) p.1.1)
      (extendLast_comp_collapseExtend g.unop (stdSimplex.objEquiv p.2)).symm)

theorem collapse_app_one {a : SimplexCategoryᵒᵖ} (σ : (overVertex x).obj a)
    (e : (Δ[1] : SSet.{u}).obj a) (he : ∀ i, (stdSimplex.objEquiv e).toOrderHom i = 1) :
    (collapse x).app a (σ, e) =
      (overVertex x).map (SimplexCategory.const a.unop ⦋0⦌ 0).op (idVertex x) := by
  refine Subtype.ext ?_
  show X.map _ σ.1 = X.map _ (X.map _ x)
  conv_rhs => rw [← σ.2]
  rw [← X.map_comp_apply, ← X.map_comp_apply, ← op_comp, ← op_comp]
  refine congrArg (fun f ↦ X.map (Quiver.Hom.op f) σ.1) ?_
  ext i : 3
  show (collapseExtend _).toOrderHom i = Fin.last _
  induction i using Fin.lastCases with
  | last => exact collapseExtend_last _
  | cast i => rw [collapseExtend_castSucc, if_neg (by rw [he i]; decide)]

variable (Q : X _⦋0⦌ → Prop)

/-- The part of the slice on the vertices with a property. -/
abbrev fullSlice : (overVertex x).Subcomplex :=
  (overVertex x).fullSubcomplex_o fun w ↦ Q ((forget x).app _ w)

theorem forget_idVertex : (forget x).app _ (idVertex x) = x := by
  show X.map _ (X.map _ x) = x
  rw [← X.map_comp_apply, ← op_comp]
  exact (congrArg (fun g ↦ X.map (Quiver.Hom.op g) x)
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (X.map_id_apply _ x)

variable {x Q}

theorem forget_map_const {a : SimplexCategoryᵒᵖ} (σ : (overVertex x).obj a)
    (i : Fin (a.unop.len + 1)) :
    (forget x).app _ ((overVertex x).map (SimplexCategory.const ⦋0⦌ a.unop i).op σ) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋a.unop.len + 1⦌ i.castSucc).op σ.1 := by
  show X.map _ (X.map _ σ.1) = _
  rw [← X.map_comp_apply]
  refine congrArg (fun f ↦ X.map f σ.1) (Quiver.Hom.unop_inj ?_)
  ext j : 3
  exact extendLast_castSucc _ _

theorem idVertex_mem (hx : Q x) : idVertex x ∈ (fullSlice x Q).obj (op ⦋0⦌) := fun i ↦ by
  refine Eq.mpr (congrArg Q ?_) hx
  exact (congrArg ((forget x).app _) ((congrArg (fun g ↦ (overVertex x).map (Quiver.Hom.op g)
    (idVertex x)) (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
      ((overVertex x).map_id_apply _ _))).trans (forget_idVertex x)

/-- The point at the degenerate edge, in the part of the slice. -/
noncomputable def idPoint (hx : Q x) : (Δ[0] : SSet.{u}) ⟶ (fullSlice x Q : SSet.{u}) :=
  yonedaEquiv.symm (⟨idVertex x, idVertex_mem hx⟩ : (fullSlice x Q : SSet.{u}).obj (op ⦋0⦌))

theorem collapse_mem (hx : Q x) {m : SimplexCategoryᵒᵖ} {w : (overVertex x).obj m}
    (hw : w ∈ (fullSlice x Q).obj m) (e : (Δ[1] : SSet.{u}).obj m) :
    (collapse x).app m (w, e) ∈ (fullSlice x Q).obj m := fun i ↦ by
  have hc : ((collapse x).app m (w, e)).1 =
      X.map (collapseExtend (stdSimplex.objEquiv e)).op w.1 := rfl
  show Q _
  rw [forget_map_const, hc, ← X.map_comp_apply, ← op_comp, SimplexCategory.const_comp,
    collapseExtend_castSucc]
  split_ifs
  · rw [← forget_map_const]
    exact hw i
  · exact (congrArg Q w.2).mpr hx

/-- The degenerate edge at the vertex is right anodyne in the part of the slice. -/
theorem rightAnodyne_idPoint (hx : Q x) :
    rightAnodyne (Subcomplex.range (idPoint (x := x) hx)).ι := by
  let W : (overVertex x).Subcomplex := fullSlice x Q
  let H : (W : SSet.{u}) ⊗ Δ[1] ⟶ W := Subfunctor.lift (W.ι ▷ _ ≫ collapse x) (by
    rintro m - ⟨⟨w, e⟩, rfl⟩
    exact collapse_mem hx w.2 e)
  have hH : H ≫ W.ι = W.ι ▷ _ ≫ collapse x := rfl
  refine rightAnodyne_of_deformation _ H ?_ ?_
  · refine (cancel_mono W.ι).1 ?_
    rw [Category.assoc, hH, ι₀_comp_assoc]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext ?_
    show X.map _ w.1.1 = w.1.1
    refine (congrArg (fun f ↦ X.map (Quiver.Hom.op f) w.1.1) ?_).trans (X.map_id_apply _ _)
    ext i : 3
    induction i using Fin.lastCases with
    | last => exact collapseExtend_last _
    | cast i =>
      show (collapseExtend _).toOrderHom i.castSucc = i.castSucc
      rw [collapseExtend_castSucc]
      exact if_pos rfl
  · rintro m ⟨w, e⟩ (⟨-, he⟩ | ⟨⟨p, hp⟩, -⟩)
    · refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), Subtype.ext ?_⟩
      refine Eq.symm (collapse_app_one x w.1 e fun i ↦ ?_)
      by_contra hne
      refine he (Set.eq_univ_of_forall fun j ↦ ?_)
      fin_cases j
      · exact Or.inl ⟨i, ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right hne).trans rfl⟩
      · exact Or.inr rfl
    · refine ⟨p, ?_⟩
      subst hp
      refine Subtype.ext (Subtype.ext ?_)
      show X.map _ (X.map _ x) = X.map _ (X.map _ (X.map _ x))
      rw [← X.map_comp_apply, ← X.map_comp_apply]
      exact congrArg (fun f ↦ X.map f x)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A cocone on the part of the slice whose edge at the degenerate edge is an equivalence is a
colimit cocone. -/
theorem isColimitCylinder_fullSlice {Y : SSet.{u}} [Quasicategory Y] (hx : Q x)
    {h : (fullSlice x Q : SSet.{u}) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌} (hh : ι₁ ≫ h = const z)
    (he : IsEquivalenceEdge_o (Edge.mk' (h.app (op ⦋1⦌)
      ((fullSlice x Q : SSet.{u}).map (SimplexCategory.σ 0).op ⟨idVertex x, idVertex_mem hx⟩,
        stdSimplex.objMk₁ 1)))) :
    IsColimitCylinder h z := by
  let R : (fullSlice x Q : SSet.{u}).Subcomplex := Subcomplex.range (idPoint (x := x) hx)
  rw [← IsColimitCylinder.precomp_iff_rightAnodyne hh R.ι (rightAnodyne_idPoint hx)]
  have hepi : Epi (Subcomplex.toRange (idPoint (x := x) hx)) := inferInstance
  have hmono : Mono (idPoint (x := x) hx) := by
    have : ∀ m, Mono ((idPoint (x := x) hx).app m) := fun m ↦ (mono_iff_injective _).2
      fun a b _ ↦ stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  let k : (R : SSet.{u}) _⦋0⦌ := (Subcomplex.toRange (idPoint (x := x) hx)).app _
    (stdSimplex.objEquiv.symm (𝟙 _))
  have t : ι₁ ≫ R.ι ▷ Δ[1] ≫ h = const z := by rw [ι₁_comp_assoc, hh, comp_const]
  let H : Homotopy (ι₀ ≫ R.ι ▷ Δ[1] ≫ h) (const z) := Homotopy.ofCylinder _ rfl t
  refine ⟨_, H, rfl, isColimitCocone_ofHomotopy_of_isTerminal ?_ H k ?_⟩
  · exact Limits.IsTerminal.ofIso stdSimplex.isTerminalObj₀
      (asIso (Subcomplex.toRange (idPoint (x := x) hx)))
  · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ he
    show h.app _ _ = h.app _ _
    let p₀ : (fullSlice x Q : SSet.{u}).obj (op ⦋0⦌) := ⟨idVertex x, idVertex_mem hx⟩
    have hk : k.1 = p₀ := yonedaEquiv.apply_symm_apply p₀
    refine congrArg (h.app _) (Prod.ext ?_ rfl)
    exact (congrArg ((fullSlice x Q : SSet.{u}).map (SimplexCategory.σ 0).op) hk).symm.trans
      (congrArg Subtype.val (SSet.Edge.id_edge k)).symm

end SSet.overVertex
