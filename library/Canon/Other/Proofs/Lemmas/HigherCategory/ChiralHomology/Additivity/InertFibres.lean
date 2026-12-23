import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.GridSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsInert
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Retract

/-!
# Inert arrows into partial grids are known by their pointed maps

Over a pointed map the arrows from discs into a partial grid are the families of rectilinear
embeddings with this map. For an inert map these are contractible, so the inert arrows form a
trivial fibration over the inert pointed maps.

## Main results

* `Canon.PartialGrid.rlp_fromPreimage_toPointedMaps`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd)

namespace Canon.PartialGrid

open coherentNerve

variable {n : ℕ} {m : SegalGamma}

/-- The families into the discs of a partial grid, in the fibre of the arrows over it. -/
noncomputable def toFibre (A : PartialGrid n) : LittleDiscs.homSpace n m A.size ⟶
    (SSet.vertexFibre (gridSliceBase n m) (SSet.yonedaEquiv.symm (nerveEquiv.symm (op A))) :
      SSet.{0}) :=
  fibrePoint (toLittleDiscs n).op (discsVertex n m) (op A)

/-- The pointed map of the arrow of a family is that of the family. -/
theorem pointedMap_toFibre (A : PartialGrid n) {k : SimplexCategoryᵒᵖ}
    (z : (LittleDiscs.homSpace n m A.size).obj k) (i : Fin (k.unop.len + 1)) :
    pointedMap ((toFibre A).app k z).1 i ≍ RectilinearFamily.map z := by
  have h₀ : ∀ z : (LittleDiscs.homSpace n m A.size).obj (op ⦋0⦌),
      pointedMap ((toFibre A).app _ z).1 0 = RectilinearFamily.map z := fun z ↦ by
    refine Quiver.Hom.op_inj ?_
    show eqToHom _ ≫ (gammaChain ((toFibre A).app _ z).1).map (homOfLE _) ≫ eqToHom _ = _
    refine eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_)
    exact heq_of_eq rfl
  let g : k ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ k.unop i).op
  have hg := congrArg Subtype.val (NatTrans.naturality_apply (toFibre A) g z)
  have key : ∀ {x x' : (gridSlice n m : SSet.{0}).obj (op ⦋0⦌)}, x = x' →
      pointedMap x 0 ≍ pointedMap x' 0 := by
    rintro x _ rfl
    rfl
  refine ((pointedMap_map g ((toFibre A).app k z).1 0).symm.trans ?_).trans
    (heq_of_eq (h₀ ((LittleDiscs.homSpace n m A.size).map g z)))
  exact (key hg).symm

/-- The families into the discs of a partial grid model the arrows over it. -/
theorem isWeakEquivalence_toFibre (A : PartialGrid n) :
    IsWeakEquivalence (toFibre (m := m) A) :=
  isWeakEquivalence_fibrePoint

/-- A vertex of a nerve is constant on simplices. -/
theorem app_point_eq_const {D : Type} [SmallCategory D] (σ : (Δ[0] : SSet.{0}) ⟶ nerve D)
    {k : SimplexCategoryᵒᵖ} (y : (Δ[0] : SSet.{0}).obj k) :
    σ.app k y = (Functor.const _).obj ((SSet.yonedaEquiv σ).obj 0) := by
  have h : σ.app k y = (nerve D).map (SimplexCategory.const k.unop ⦋0⦌ 0).op (SSet.yonedaEquiv σ) :=
    (congrArg (σ.app k) (SSet.eq_of_stdSimplex_zero y _)).trans
      (NatTrans.naturality_apply σ (SimplexCategory.const k.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  refine h.trans (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b u ↦ ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (SSet.yonedaEquiv σ).map (Subsingleton.elim _ (𝟙 _))).trans
    ((SSet.yonedaEquiv σ).map_id _)

variable {k k' : SimplexCategoryᵒᵖ} (x : (gridSlice n m : SSet.{0}).obj k) {A : PartialGrid n}

/-- Over a constant chain the pointed maps at the vertices agree. -/
theorem pointedMap_heq_zero (hx : x.1.2 = (Functor.const _).obj (op A))
    (i : Fin (k.unop.len + 1)) : pointedMap x i ≍ pointedMap x 0 := by
  have key : ∀ (c : Fin (k.unop.len + 1) ⥤ (PartialGrid n)ᵒᵖ)
      (p : ∀ i, m ⟶ (c.obj i).unop.size), c = (Functor.const _).obj (op A) →
      (p i ≫ (occupied n).map (c.map (homOfLE (Fin.zero_le i))).unop = p 0) → p i ≍ p 0 := by
    rintro _ p rfl h
    refine heq_of_eq ((Category.comp_id _).symm.trans (Eq.trans ?_ h))
    exact congrArg (p i ≫ ·) ((occupied n).map_id A).symm
  exact key x.1.2 (pointedMap x) hx (pointedMap_comp x (homOfLE (Fin.zero_le i)))

theorem pointedMap_map_zero (g : k ⟶ k') (hx : x.1.2 = (Functor.const _).obj (op A)) :
    pointedMap ((gridSlice n m : SSet.{0}).map g x) 0 ≍ pointedMap x 0 :=
  (pointedMap_map g x 0).trans (pointedMap_heq_zero x hx _)

/-- Over a constant chain the chain of pointed maps is that of the first one. -/
theorem pointedChain_eq_const (t : PointedMaps n m)
    (hx : x.1.2 = (Functor.const _).obj (op t.unop.right))
    (h : pointedMap x 0 ≍ t.unop.hom) : pointedChain x = (Functor.const _).obj t := by
  have key : ∀ (c : Fin (k.unop.len + 1) ⥤ (PartialGrid n)ᵒᵖ)
      (p : ∀ i, m ⟶ (c.obj i).unop.size), c = (Functor.const _).obj (op t.unop.right) →
      ∀ i, p i ≍ t.unop.hom → op (StructuredArrow.mk (T := occupied n) (p i)) = t := by
    rintro _ p rfl i e
    exact congrArg (fun q ↦ op (StructuredArrow.mk (T := occupied n) (Y := t.unop.right) q))
      (eq_of_heq e)
  refine pointedMaps_ext
    (fun i ↦ key x.1.2 (pointedMap x) hx i ((pointedMap_heq_zero x hx i).trans h)) fun {i j} u ↦ ?_
  show (x.1.2.map u).unop ≍ 𝟙 t.unop.right
  rw [hx]
  rfl

variable (t : PointedMaps n m)

/-- The pointed map as a vertex. -/
noncomputable abbrev pointedVertex : (Δ[0] : SSet.{0}) ⟶ nerve (PointedMaps n m) :=
  SSet.yonedaEquiv.symm (nerveEquiv.symm t)

/-- The partial grid of a pointed map as a vertex. -/
noncomputable abbrev gridPoint : (Δ[0] : SSet.{0}) ⟶ nerve (PartialGrid n)ᵒᵖ :=
  SSet.yonedaEquiv.symm (nerveEquiv.symm (op t.unop.right))

theorem yonedaEquiv_symm_app_eq_const {D : Type} [SmallCategory D] (d : D) {k : SimplexCategoryᵒᵖ}
    (y : (Δ[0] : SSet.{0}).obj k) :
    (SSet.yonedaEquiv.symm (nerveEquiv.symm d) : (Δ[0] : SSet.{0}) ⟶ nerve D).app k y =
      (Functor.const _).obj d :=
  (app_point_eq_const _ y).trans (congrArg (Functor.const _).obj
    (congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0) (Equiv.apply_symm_apply _ _)))

theorem chain_of_mem_fibre
    (x : (SSet.vertexFibre (gridSliceBase n m) (gridPoint t) : SSet.{0}).obj k) :
    x.1.1.2 = (Functor.const _).obj (op t.unop.right) := by
  obtain ⟨y, hy⟩ := x.2
  exact hy.symm.trans (yonedaEquiv_symm_app_eq_const _ y)

theorem pointedChain_of_mem_fibre
    (x : (SSet.vertexFibre (toPointedMaps n m) (pointedVertex t) : SSet.{0}).obj k) :
    pointedChain x.1 = (Functor.const _).obj t := by
  obtain ⟨y, hy⟩ := x.2
  exact hy.symm.trans (yonedaEquiv_symm_app_eq_const _ y)

/-- The arrows over a pointed map among those over its partial grid. -/
noncomputable def fibreIncl : (SSet.vertexFibre (toPointedMaps n m) (pointedVertex t) : SSet.{0}) ⟶
    (SSet.vertexFibre (gridSliceBase n m) (gridPoint t) : SSet.{0}) where
  app k := ↾fun x ↦ ⟨x.1, SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const k.unop ⦋0⦌ 0), by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (NatTrans.congr_app toPointedMaps_proj k) x.1)
      refine (yonedaEquiv_symm_app_eq_const _ _).trans ?_
      show _ = pointedChain x.1 ⋙ pointedMapsBase n m
      rw [pointedChain_of_mem_fibre t x]
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
          ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  naturality _ _ _ := rfl

/-- An arrow over the partial grid of a pointed map with this map lies over it. -/
theorem mem_fibre_of_heq
    (x : (SSet.vertexFibre (gridSliceBase n m) (gridPoint t) : SSet.{0}).obj k)
    (e : pointedMap x.1 0 ≍ t.unop.hom) :
    x.1 ∈ (SSet.vertexFibre (toPointedMaps n m) (pointedVertex t)).obj k :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⦋0⦌ 0),
    (yonedaEquiv_symm_app_eq_const _ _).trans
      (pointedChain_eq_const _ t (chain_of_mem_fibre t x) e).symm⟩

/-- The families with the map of a pointed map. -/
noncomputable abbrev familiesOver : (LittleDiscs.homSpace n m t.unop.right.size).Subcomplex :=
  LittleDiscs.mapPart n m t.unop.right.size (· = t.unop.hom)

variable (f : LittleDiscs.homSpace n m t.unop.right.size ⟶
    (SSet.vertexFibre (gridSliceBase n m) (gridPoint t) : SSet.{0}))
  (hf : ∀ {k} (z : (LittleDiscs.homSpace n m t.unop.right.size).obj k),
    pointedMap (f.app k z).1 0 ≍ RectilinearFamily.map z)

/-- The families over a pointed map as arrows over it. -/
noncomputable def fibreMap : (familiesOver t : SSet.{0}) ⟶
    (SSet.vertexFibre (toPointedMaps n m) (pointedVertex t) : SSet.{0}) where
  app k := ↾fun z ↦ ⟨(f.app k z.1).1, mem_fibre_of_heq t _
    ((hf z.1).trans (heq_of_eq z.2))⟩
  naturality k k' u := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext ?_
    show (f.app k' ((LittleDiscs.homSpace n m _).map u z.1)).1 =
      (gridSlice n m : SSet.{0}).map u (f.app k z.1).1
    exact congrArg Subtype.val (NatTrans.naturality_apply f u z.1)

variable (h : SegalGamma.IsInert t.unop.hom)

open scoped Classical in
/-- The families with an inert map as a retract: the others go to the whole discs. -/
noncomputable def retractFamily (z : (LittleDiscs.homSpace n m t.unop.right.size).obj k) :
    (familiesOver t : SSet.{0}).obj k :=
  if e : RectilinearFamily.map z = t.unop.hom then ⟨z, e⟩
  else ⟨RectilinearFamily.whole n t.unop.hom h k.unop.len, rfl⟩

open scoped Classical in
/-- The arrows over an inert pointed map as a retract: the others go to the whole discs. -/
noncomputable def retractArrow
    (x : (SSet.vertexFibre (gridSliceBase n m) (gridPoint t) : SSet.{0}).obj k) :
    (SSet.vertexFibre (toPointedMaps n m) (pointedVertex t) : SSet.{0}).obj k :=
  if e : pointedMap x.1 0 ≍ t.unop.hom then ⟨x.1, mem_fibre_of_heq t x e⟩
  else (fibreMap t f hf).app k ⟨RectilinearFamily.whole n t.unop.hom h k.unop.len, rfl⟩

theorem map_retractFamily (g : k ⟶ k')
    (z : (LittleDiscs.homSpace n m t.unop.right.size).obj k) :
    retractFamily t h ((LittleDiscs.homSpace n m t.unop.right.size).map g z) =
      (familiesOver t : SSet.{0}).map g (retractFamily t h z) := by
  have hm : RectilinearFamily.map ((LittleDiscs.homSpace n m t.unop.right.size).map g z) =
      RectilinearFamily.map z := rfl
  unfold retractFamily
  by_cases e : RectilinearFamily.map z = t.unop.hom
  · refine (dif_pos (hm.trans e)).trans (Eq.trans ?_
      (congrArg ((familiesOver t : SSet.{0}).map g) (dif_pos e).symm))
    rfl
  · refine (dif_neg (hm.trans_ne e)).trans (Eq.trans ?_
      (congrArg ((familiesOver t : SSet.{0}).map g) (dif_neg e).symm))
    rfl

theorem map_retractArrow (g : k ⟶ k')
    (x : (SSet.vertexFibre (gridSliceBase n m) (gridPoint t) : SSet.{0}).obj k) :
    retractArrow t f hf h ((SSet.vertexFibre (gridSliceBase n m) (gridPoint t) :
        SSet.{0}).map g x) =
      (SSet.vertexFibre (toPointedMaps n m) (pointedVertex t) : SSet.{0}).map g
        (retractArrow t f hf h x) := by
  have hu := pointedMap_map_zero x.1 g (chain_of_mem_fibre t x)
  unfold retractArrow
  by_cases e : pointedMap x.1 0 ≍ t.unop.hom
  · refine (dif_pos (hu.trans e)).trans (Eq.trans ?_ (congrArg _ (dif_pos e).symm))
    rfl
  · refine (dif_neg fun e' ↦ e (hu.symm.trans e')).trans
      (Eq.trans ?_ (congrArg _ (dif_neg e).symm))
    exact NatTrans.naturality_apply (fibreMap t f hf) g
      ⟨RectilinearFamily.whole n t.unop.hom h k.unop.len, rfl⟩

theorem retractArrow_app (z : (LittleDiscs.homSpace n m t.unop.right.size).obj k) :
    (fibreMap t f hf).app k (retractFamily t h z) =
      retractArrow t f hf h (f.app k z) := by
  have hz : pointedMap (f.app k z).1 0 ≍ RectilinearFamily.map z :=
    hf z
  unfold retractFamily retractArrow
  by_cases e : RectilinearFamily.map z = t.unop.hom
  · refine (congrArg _ (dif_pos e)).trans (Eq.trans ?_ (dif_pos (hz.trans (heq_of_eq e))).symm)
    rfl
  · refine (congrArg _ (dif_neg e)).trans (Eq.trans ?_
      (dif_neg fun e' ↦ e (eq_of_heq (hz.symm.trans e'))).symm)
    rfl

include h in
/-- The families over an inert pointed map model the arrows over it. -/
theorem isWeakEquivalence_fibreMap (w : IsWeakEquivalence f) :
    IsWeakEquivalence (fibreMap t f hf) :=
  IsWeakEquivalence.of_retract (g' := f)
    { i := Arrow.homMk (familiesOver t).ι (fibreIncl t)
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by exact Subtype.ext rfl)
      r := Arrow.homMk
        { app := fun _ ↦ ↾retractFamily t h
          naturality := fun _ _ g ↦
            ConcreteCategory.hom_ext _ _ fun z ↦ map_retractFamily t h g z }
        { app := fun _ ↦ ↾retractArrow t f hf h
          naturality := fun _ _ g ↦
            ConcreteCategory.hom_ext _ _ fun x ↦ map_retractArrow t f hf h g x }
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ retractArrow_app t f hf h z)
      retract := Arrow.hom_ext _ _
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ dif_pos z.2)
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ dif_pos
          (congr_arg_heq (fun c ↦ (c.obj 0).unop.hom) (pointedChain_of_mem_fibre t x))) }
    w

/-- **The arrows over an inert pointed map are contractible.** -/
theorem isContractibleSSet_vertexFibre_toPointedMaps (σ : (Δ[0] : SSet.{0}) ⟶
    nerve (PointedMaps n m))
    (h : SegalGamma.IsInert ((SSet.yonedaEquiv σ).obj 0).unop.hom) :
    IsContractibleSSet (SSet.vertexFibre (toPointedMaps n m) σ : SSet.{0}) := by
  obtain ⟨t, rfl⟩ : ∃ t, pointedVertex t = σ := ⟨nerveEquiv (SSet.yonedaEquiv σ),
    (congrArg SSet.yonedaEquiv.symm (Equiv.symm_apply_apply nerveEquiv _)).trans
      (Equiv.symm_apply_apply _ σ)⟩
  have ht : (SSet.yonedaEquiv (pointedVertex t)).obj 0 = t :=
    congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) (Equiv.apply_symm_apply _ _)
  have h' : SegalGamma.IsInert t.unop.hom := ht ▸ h
  exact IsContractibleSSet.of_isWeakEquivalence _ (isWeakEquivalence_fibreMap t
      (toFibre t.unop.right)
      (fun z ↦ pointedMap_toFibre _ z 0) h' (isWeakEquivalence_toFibre _))
    (LittleDiscs.isContractibleSSet_mapPart_eq n h')

/-- **Inert arrows are a trivial fibration over their pointed maps.** -/
theorem rlp_fromPreimage_toPointedMaps :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((inertMaps n m).fromPreimage (toPointedMaps n m)) := by
  refine (isRightFibration_toPointedMaps.fromPreimage _).rlp_of_isWeakEquivalence_vertexFibre
    fun τ ↦ ?_
  have hc := isContractibleSSet_vertexFibre_toPointedMaps (τ ≫ (inertMaps n m).ι)
    (by rw [SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv τ).2 0)
  let e : (SSet.vertexFibre (toPointedMaps n m) (τ ≫ (inertMaps n m).ι) : SSet.{0}) ⟶
      (SSet.vertexFibre ((inertMaps n m).fromPreimage (toPointedMaps n m)) τ : SSet.{0}) :=
    { app := fun k ↦ ↾fun x ↦ ⟨⟨x.1, by
        obtain ⟨y, hy⟩ := x.2
        show (toPointedMaps n m).app k x.1 ∈ (inertMaps n m).obj k
        exact hy ▸ (τ.app k y).2⟩, by
        obtain ⟨y, hy⟩ := x.2
        exact ⟨y, Subtype.ext hy⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso e := ⟨⟨
    { app := fun k ↦ ↾fun x ↦ ⟨x.1.1, by
        obtain ⟨y, hy⟩ := x.2
        exact ⟨y, congrArg Subtype.val hy⟩⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have hpt : IsWeakEquivalence (terminal.from (Δ[0] : SSet.{0})) :=
    have := isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal
      (terminal.from (Δ[0] : SSet.{0}))
    IsWeakEquivalence.of_isIso _
  have := (IsContractibleSSet.of_isWeakEquivalence e (.of_isIso e) hc).comp hpt
  rwa [terminal.comp_from] at this

end Canon.PartialGrid
