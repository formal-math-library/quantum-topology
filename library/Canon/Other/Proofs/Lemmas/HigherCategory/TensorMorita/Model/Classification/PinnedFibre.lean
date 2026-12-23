import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.PinnedPair

/-!
# The fibre of the pinned powers over two objects

The fibre of the pinned power at an edge in a direction over two objects with degenerate vertices
is the fibre of the power of the line by the interval over these objects. So in an injectively
fibrant space it is discretely fibrant, and the families of restrictions make the edges between
the objects weakly equivalent to each of its levels.

## Main results

* `Canon.MultiSimplicialSpace.isPullback_pinnedFibre`
* `Canon.MultiSimplicialSpace.isDiscretelyFibrant_pinnedFibre`
* `Canon.MultiSimplicialSpace.isWeakEquivalence_pinnedFibre`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

section

variable {A B B' C : SimplicialSpace.{u}} {h : A ⟶ B} {f : B ⟶ B'} {j : A ⟶ C} {g : C ⟶ B'}

private theorem pre_map_comp_pre (e : h ≫ f = j ≫ g) {Z Z' W : SimplicialSpace.{u}}
    (a : Z ⟶ Z') (b : Z' ⟶ W) :
    ((pre f).app Z ≫ (ihom B).map (a ≫ b)) ≫ (pre h).app W =
      ((pre g).app Z ≫ (ihom C).map a) ≫ (pre j).app Z' ≫ (ihom A).map b := by
  rw [Category.assoc, (pre h).naturality, ← Category.assoc, ← NatTrans.comp_app, ← pre_map, e,
    pre_map, NatTrans.comp_app, Functor.map_comp, Category.assoc, Category.assoc,
    (pre j).naturality_assoc a]

private theorem pre_comp_pre_map (e : h ≫ f = j ≫ g) {Z W : SimplicialSpace.{u}} (a : Z ⟶ W) :
    (pre f).app Z ≫ (pre h).app Z ≫ (ihom A).map a =
      ((pre g).app Z ≫ (ihom C).map a) ≫ (pre j).app W := by
  rw [← Category.assoc, ← NatTrans.comp_app, ← pre_map, e, pre_map, NatTrans.comp_app,
    Category.assoc, Category.assoc, (pre j).naturality]

private theorem map_pre_map (g : C ⟶ B') {Z Z' W W' : SimplicialSpace.{u}} {a : Z ⟶ W}
    {b : W ⟶ W'} {a' : Z ⟶ Z'} {b' : Z' ⟶ W'} (e : a ≫ b = a' ≫ b') :
    (ihom B').map a ≫ (pre g).app W ≫ (ihom C).map b =
      ((pre g).app Z ≫ (ihom C).map a') ≫ (ihom C).map b' := by
  rw [← Category.assoc, (pre g).naturality, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, e]

private theorem discreteSpaceMap_comp {K L M : SSet.{u}} (a : K ⟶ L) (b : L ⟶ M) :
    discreteSpaceMap (a ≫ b) = discreteSpaceMap a ≫ discreteSpaceMap b :=
  Functor.whiskerRight_comp _ _ _

private theorem discreteSpaceMap_square {K L L' M : SSet.{u}} {a : K ⟶ L} {b : L ⟶ M}
    {a' : K ⟶ L'} {b' : L' ⟶ M} (e : a ≫ b = a' ≫ b') :
    discreteSpaceMap a ≫ discreteSpaceMap b = discreteSpaceMap a' ≫ discreteSpaceMap b' := by
  rw [← discreteSpaceMap_comp, e, discreteSpaceMap_comp]

end

variable {n : ℕ} (i : Fin n) (k : MultiSimplex n)

/-- The interval as the shape at an edge in a direction. -/
private noncomputable abbrev intervalShape :
    (Δ[1] : SSet.{u}) ⟶ (directionShape.{u} i).obj ((directionFunctor i k).obj ⦋1⦌) :=
  SSet.stdSimplex.map (eqToHom (C := SimplexCategory)
    (directionFunctor_obj_self (i := i) (k := k) ⦋1⦌).symm)

/-- The ends of the interval as the vertices of the shape at an edge in a direction. -/
private noncomputable def boundaryShape :
    ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) ⟶
      (vertexPart ((directionShape.{u} i).obj ((directionFunctor i k).obj ⦋1⦌)) : SSet.{u}) :=
  SSet.Subcomplex.lift ((∂Δ[1] : SSet.Subcomplex.{u} _).ι ≫ intervalShape i k) (by
    rintro l _ ⟨f, rfl⟩
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌
      (SSet.stdSimplex.asOrderHom f.1 0) ≫ eqToHom (directionFunctor_obj_self ⦋1⦌).symm), ?_⟩
    refine SSet.stdSimplex.objEquiv.injective ?_
    change SimplexCategory.const l.unop ⦋0⦌ 0 ≫ (_ ≫ _) = SSet.stdSimplex.objEquiv f.1 ≫ _
    rw [← Category.assoc]
    refine congrArg (· ≫ _) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_)))
    by_contra hne
    refine f.2 fun b ↦ ?_
    have : ∀ a b j : Fin 2, a ≠ b → j = a ∨ j = b := by decide
    rcases this _ _ b (fun h ↦ hne h.symm) with h | h
    · exact ⟨j, h.symm⟩
    · exact ⟨0, h.symm⟩)

private theorem isIso_boundaryShape : IsIso (boundaryShape.{u} i k) := by
  have : ∀ l, IsIso ((boundaryShape.{u} i k).app l) := fun l ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun f g h ↦ Subtype.ext ?_, ?_⟩
    · exact SSet.stdSimplex.objEquiv.injective ((cancel_mono (eqToHom
        (directionFunctor_obj_self (i := i) (k := k) ⦋1⦌).symm)).1
          (congrArg (fun w ↦ SSet.stdSimplex.objEquiv w.1) h :))
    · rintro ⟨_, p, rfl⟩
      let v : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv p ≫
        eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋1⦌)
      let g : (Δ[1] : SSet.{u}).obj l :=
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0 ≫ v)
      have hg : g ∈ (∂Δ[1] : SSet.Subcomplex.{u} _).obj l := fun hs ↦ by
        obtain ⟨a, ha⟩ := hs 0
        obtain ⟨b, hb⟩ := hs 1
        exact absurd (ha.symm.trans hb :) (by decide)
      refine ⟨⟨g, hg⟩, Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)⟩
      change (SimplexCategory.const l.unop ⦋0⦌ 0 ≫ SSet.stdSimplex.objEquiv p ≫
          eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋1⦌)) ≫
          eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋1⦌).symm =
        SimplexCategory.const l.unop ⦋0⦌ 0 ≫ SSet.stdSimplex.objEquiv p
      exact (Category.assoc _ _ _).trans (congrArg (SimplexCategory.const l.unop ⦋0⦌ 0 ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (SSet.stdSimplex.objEquiv p ≫ ·)
          ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans (Category.comp_id _))))
  exact NatIso.isIso_of_isIso_app _

/-- The ends of the interval are disjoint and cover its boundary. -/
private theorem bijective_boundary_ι (l : SimplexCategoryᵒᵖ) :
    Function.Bijective (Sum.elim ((SSet.boundary.ι.{u} (0 : Fin 2)).app l)
      ((SSet.boundary.ι.{u} (1 : Fin 2)).app l)) := by
  have val : ∀ (t : Fin 2) (s : (Δ[0] : SSet.{u}).obj l) (a : Fin (l.unop.len + 1)),
      SSet.stdSimplex.asOrderHom ((SSet.boundary.ι.{u} t).app l s).1 a = t.succAbove 0 :=
    fun t s a ↦ congrArg t.succAbove (Subsingleton.elim (α := Fin 1) _ _)
  constructor
  · have hne : ∀ s t, (SSet.boundary.ι.{u} (0 : Fin 2)).app l s ≠
        (SSet.boundary.ι.{u} (1 : Fin 2)).app l t := fun s t h ↦
      absurd ((val 0 s 0).symm.trans ((congrArg (fun w : ((∂Δ[1] : SSet.Subcomplex.{u} _) :
        SSet.{u}).obj l ↦ SSet.stdSimplex.asOrderHom w.1 0) h :).trans (val 1 t 0))) (by decide)
    rintro (s | s) (t | t) h
    · exact congrArg Sum.inl (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
    · exact (hne _ _ h).elim
    · exact (hne _ _ h.symm).elim
    · exact congrArg Sum.inr (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  · rintro ⟨f, hf⟩
    let s : (Δ[0] : SSet.{u}).obj l :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0)
    have hc : ∀ a, SSet.stdSimplex.asOrderHom f a = SSet.stdSimplex.asOrderHom f 0 := fun a ↦ by
      by_contra hne
      refine hf fun b ↦ ?_
      have : ∀ a b j : Fin 2, a ≠ b → j = a ∨ j = b := by decide
      rcases this _ _ b hne with h | h
      · exact ⟨a, h.symm⟩
      · exact ⟨0, h.symm⟩
    have key : ∀ t : Fin 2, SSet.stdSimplex.asOrderHom f 0 = t.succAbove 0 →
        (SSet.boundary.ι.{u} t).app l s = ⟨f, hf⟩ := fun t ht ↦
      Subtype.ext (SSet.stdSimplex.ext _ _ fun a ↦
        (val t s a).trans (ht.symm.trans (hc a).symm))
    have : ∀ c : Fin 2, c = (0 : Fin 2).succAbove 0 ∨ c = (1 : Fin 2).succAbove 0 := by decide
    rcases this (SSet.stdSimplex.asOrderHom f 0) with h | h
    · exact ⟨Sum.inl s, key 0 h⟩
    · exact ⟨Sum.inr s, key 1 h⟩

variable (X : MultiSimplicialSpace.{u} n)

/-- The power at an edge in a direction as the power of the line by the interval. -/
noncomputable def intervalPowerHom :
    (((directions i).obj X).obj (op ((directionFunctor i k).obj ⦋1⦌))).power
        ((directionShape.{u} i).obj ((directionFunctor i k).obj ⦋1⦌)) ⟶
      (X.direction i k).power (Δ[1] : SSet.{u}) :=
  (MonoidalClosed.pre (discreteSpaceMap (intervalShape.{u} i k))).app _ ≫
    (ihom _).map (lineIso i k X ⦋1⦌).hom

/-- The power by the vertices at an edge in a direction as the power of the line by the ends. -/
private noncomputable def boundaryPowerHom :
    (((directions i).obj X).obj (op ((directionFunctor i k).obj ⦋1⦌))).power
        (vertexPart ((directionShape.{u} i).obj ((directionFunctor i k).obj ⦋1⦌)) : SSet.{u}) ⟶
      (X.direction i k).power ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) :=
  (MonoidalClosed.pre (discreteSpaceMap (boundaryShape.{u} i k))).app _ ≫
    (ihom _).map (lineIso i k X ⦋1⦌).hom

private theorem isIso_intervalPowerHom : IsIso (intervalPowerHom i k X) := by
  have : IsIso (discreteSpaceMap (intervalShape.{u} i k)) :=
    have : IsIso (intervalShape.{u} i k) := (SSet.stdSimplex.mapIso
      (eqToIso (C := SimplexCategory) (directionFunctor_obj_self ⦋1⦌).symm)).isIso_hom
    Functor.isIso_whiskerRight _ _
  exact IsIso.comp_isIso' (isIso_pre_app _ _) (Functor.map_isIso _ _)

private theorem isIso_boundaryPowerHom : IsIso (boundaryPowerHom i k X) := by
  have := isIso_boundaryShape.{u} i k
  have : IsIso (discreteSpaceMap (boundaryShape.{u} i k)) := Functor.isIso_whiskerRight _ _
  exact IsIso.comp_isIso' (isIso_pre_app _ _) (Functor.map_isIso _ _)

private theorem boundary_ends_eq (t : Fin 2) :
    ∃ j : (Δ[0] : SSet.{u}) ⟶
        (vertexPart ((directionShape.{u} i).obj ((directionFunctor i k).obj ⦋0⦌)) : SSet.{u}),
      SSet.boundary.ι t ≫ boundaryShape i k =
        j ≫ directionShapeVerticesMap i ((directionFunctor i k).map (SimplexCategory.δ t)) := by
  let e₀ := eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋0⦌).symm
  refine ⟨SSet.Subcomplex.lift (SSet.stdSimplex.map e₀) ?_, ?_⟩
  · rintro l _ ⟨a, rfl⟩
    refine ⟨SSet.stdSimplex.objEquiv.symm e₀, SSet.stdSimplex.objEquiv.injective ?_⟩
    exact congrArg (· ≫ e₀) (Subsingleton.elim (α := l.unop ⟶ ⦋0⦌) _ (SSet.stdSimplex.objEquiv a))
  · refine (cancel_mono (vertexPart _).ι).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans (congrArg (SSet.boundary.ι t ≫ ·) (SSet.Subcomplex.lift_ι _ _)) ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans (congrArg (· ≫ _) (SSet.boundary.ι_ι t)) ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (directionShapeVerticesMap_ι i _)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _)).symm
    change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
      SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
    refine (SSet.stdSimplex.map_comp _ _).symm.trans
      (Eq.trans (congrArg SSet.stdSimplex.map ?_) (SSet.stdSimplex.map_comp _ _))
    change _ = e₀ ≫ ((directionFunctor i k).map (SimplexCategory.δ t)) i
    rw [directionFunctor_map_self]
    simp [e₀]
    rfl

/-- An object with degenerate vertices read in the power of the line by a point. -/
private theorem pinnedSelf_power_point
    (x : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌)
    (j : (Δ[0] : SSet.{u}) ⟶
      (vertexPart ((directionShape.{u} i).obj ((directionFunctor i k).obj ⦋0⦌)) : SSet.{u})) :
    ((Functor.const SimplexCategoryᵒᵖ).map (SSet.const x) ≫
        pinnedSelfApp i X (op ((directionFunctor i k).obj ⦋0⦌)) ≫
          pinnedPowerToPower i X (op ((directionFunctor i k).obj ⦋0⦌))) ≫
      (MonoidalClosed.pre (discreteSpaceMap (j ≫ (vertexPart _).ι))).app _ ≫
        (ihom _).map (lineIso i k X ⦋0⦌).hom =
      curry (fst _ SimplicialSpace.point ≫
        (discreteHomEquiv (Δ[0] : SSet.{u}) (X.direction i k)).symm (SSet.const x.1)) := by
  rw [pinnedSelfApp_toPower]
  refine uncurry_injective ?_
  refine ((congrArg uncurry (Category.assoc _ _ _).symm).trans
    (uncurry_natural_right _ _)).trans ?_
  refine Eq.trans ?_ (uncurry_curry _).symm
  refine Eq.trans (congrArg (· ≫ _) (uncurry_pre_app _ _ _)) ?_
  refine Eq.trans (congrArg (fun φ ↦ (_ ≫ φ) ≫ _) ((uncurry_natural_left _ _).trans
    (congrArg (_ ≫ ·) ((uncurry_natural_left _ _).trans
      (congrArg (_ ≫ ·) (uncurry_curry _)))))) ?_
  refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨f, o⟩
  let v := SSet.stdSimplex.objEquiv ((j ≫ (vertexPart _).ι).app a f)
  change (X.map ((directionIndexIso i k ⦋0⦌).inv.app a.unop).op).app m
      ((X.map (directionVertex i _ v).op).app m
        ((X.obj _).map (SimplexCategory.const m.unop ⦋0⦌ 0).op x.1)) =
    (((X.direction i k).obj a)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      ((X.direction i k).levelVertices.map (SimplexCategory.const a.unop ⦋0⦌ 0).op x.1)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  refine congrArg (((X.direction i k).obj a).map _) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) x.1).symm.trans
    ?_
  refine congrArg (fun g ↦ (X.map g).app (op ⦋0⦌) x.1) (Quiver.Hom.unop_inj ?_)
  change (directionIndexIso i k ⦋0⦌).inv.app a.unop ≫ directionVertex i _ v =
    (directionFunctor i k).map (SimplexCategory.const a.unop ⦋0⦌ 0)
  refine (congrArg (_ ≫ ·) (directionVertex_directionFunctor i k ⦋0⦌ v)).trans
    ((Iso.inv_hom_id_app_assoc (directionIndexIso i k ⦋0⦌) a.unop _).trans ?_)
  exact congrArg _ (Subsingleton.elim _ _)

variable {X}

/-- The fibre of the pinned power at an edge over two objects is that of the power of the line by
the interval. -/
theorem isPullback_pinnedFibre
    (x y : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌) :
    IsPullback (pullback.fst (pinnedPair i k X) (pinnedPoints i k X x y) ≫
        pinnedPowerToPower i X (op ((directionFunctor i k).obj ⦋1⦌)) ≫ intervalPowerHom i k X)
      (pullback.snd (pinnedPair i k X) (pinnedPoints i k X x y))
      ((MonoidalClosed.pre (discreteSpaceMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι)).app
        (X.direction i k))
      (endsPower (L := X.direction i k) x.1 y.1) := by
  obtain ⟨π, hπ, hpair, hπ₀, hπ₁⟩ := exists_pinnedPair_eq i k X
  have hI := isIso_intervalPowerHom i k X
  have hB := isIso_boundaryPowerHom i k X
  let z := pinnedPoints i k X x y
  let wD := z ≫ inv π
  have t₁ : IsPullback (pullback.fst (pinnedPair i k X) z) (pullback.snd (pinnedPair i k X) z)
      ((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app
        (op ((directionFunctor i k).obj ⦋1⦌))) wD :=
    (IsPullback.of_hasPullback (pinnedPair i k X) z).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso π).symm (Category.id_comp _).symm (Category.id_comp _).symm
      ((congrArg (· ≫ _) hpair.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.hom_inv_id π)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))))
      (by rw [Iso.refl_hom, Category.id_comp]; rfl)
  let w' := wD ≫ (ihom _).map (objectsLineι i X (op ((directionFunctor i k).obj ⦋1⦌)))
  have t₂ := t₁.paste_horiz (isPullback_pinnedPower i X (op ((directionFunctor i k).obj ⦋1⦌)))
  have comp : ∀ (t : Fin 2) (p₀ : ((pinnedEnds i X).obj
        (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌)
      (pr : (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) ⊗
        (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌)) ⟶
          (pinnedPower i X).obj (op ((directionFunctor i k).obj ⦋0⦌))),
      π ≫ pr ≫ (pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app _ =
        (powerFamily (directionShapeVertices i) (objectsLines i X)).map
          ((directionFunctor i k).map (SimplexCategory.δ t)).op →
      z ≫ pr = (Functor.const SimplexCategoryᵒᵖ).map (SSet.const p₀) ≫
        (pinnedSelf i X).app _ →
      (w' ≫ boundaryPowerHom i k X) ≫
          (MonoidalClosed.pre (discreteSpaceMap (SSet.boundary.ι.{u} t))).app (X.direction i k) =
        curry (fst _ SimplicialSpace.point ≫
          (discreteHomEquiv (Δ[0] : SSet.{u}) (X.direction i k)).symm (SSet.const p₀.1)) := by
    intro t p₀ pr hpr hz
    obtain ⟨j, hj⟩ := boundary_ends_eq.{u} i k t
    rw [← pinnedSelf_power_point i k X p₀ j]
    let g := directionShapeVerticesMap.{u} i ((directionFunctor i k).map (SimplexCategory.δ t))
    let D := (directions i).obj X
    let u₁ := ((directionFunctor i k).map (SimplexCategory.δ t)).op
    have hτ : (lineIso i k X ⦋1⦌).hom = D.map u₁ ≫ (lineIso i k X ⦋0⦌).hom :=
      (map_lineIso i k X (SimplexCategory.δ t)).symm
    have e₁ : boundaryPowerHom i k X ≫
        (MonoidalClosed.pre (discreteSpaceMap (SSet.boundary.ι.{u} t))).app (X.direction i k) =
        ((MonoidalClosed.pre (discreteSpaceMap g)).app _ ≫ (ihom _).map (D.map u₁)) ≫
          (MonoidalClosed.pre (discreteSpaceMap j)).app _ ≫
            (ihom _).map (lineIso i k X ⦋0⦌).hom := by
      rw [boundaryPowerHom, hτ]
      exact pre_map_comp_pre (discreteSpaceMap_square hj) _ _
    have e₂ : (ihom _).map (objectsLineι i X (op ((directionFunctor i k).obj ⦋1⦌))) ≫
        (MonoidalClosed.pre (discreteSpaceMap g)).app _ ≫ (ihom _).map (D.map u₁) =
        (powerFamily (directionShapeVertices i) (objectsLines i X)).map u₁ ≫
          (ihom _).map (objectsLineι i X (op ((directionFunctor i k).obj ⦋0⦌))) :=
      map_pre_map (discreteSpaceMap g) (objectsLineMap_ι i X u₁).symm
    have e₃ := (isPullback_pinnedPower i X (op ((directionFunctor i k).obj ⦋0⦌))).w
    have key : w' ≫ (MonoidalClosed.pre (discreteSpaceMap g)).app _ ≫ (ihom _).map (D.map u₁) =
        ((Functor.const SimplexCategoryᵒᵖ).map (SSet.const p₀) ≫
          pinnedSelfApp i X (op ((directionFunctor i k).obj ⦋0⦌)) ≫
            pinnedPowerToPower i X (op ((directionFunctor i k).obj ⦋0⦌))) ≫
          (MonoidalClosed.pre (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj
            ((directionFunctor i k).obj ⦋0⦌))).ι)).app _ := by
      refine (Category.assoc _ _ _).trans ((congrArg (wD ≫ ·) e₂).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((congrArg (wD ≫ ·) hpr.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (z ≫ ·) (IsIso.inv_hom_id_assoc π _)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hz)))))).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₃.symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _))
    refine (Category.assoc _ _ _).trans ((congrArg (w' ≫ ·) e₁).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) key)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    rw [discreteSpaceMap_comp, pre_map, NatTrans.comp_app, Category.assoc]
  have hends : ∀ t : Fin 2,
      SSet.boundary.ι.{u} t ≫ SimplicialSpace.endsMap (X := X.direction i k) x.1 y.1 =
      (SSet.const (![x.1, y.1] (t.succAbove 0)) :
        (Δ[0] : SSet.{u}) ⟶ (X.direction i k).levelVertices) := fun t ↦
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦
      congrArg (fun c ↦ (X.direction i k).levelVertices.map
        (SimplexCategory.const l.unop ⦋0⦌ 0).op (![x.1, y.1] c))
          (congrArg t.succAbove
            (Subsingleton.elim (α := Fin 1) (SSet.stdSimplex.asOrderHom s 0) 0))
  have hw : w' ≫ boundaryPowerHom i k X = endsPower (L := X.direction i k) x.1 y.1 := by
    have := isIso_lift_pre_of_bijective (SSet.boundary.ι.{u} (0 : Fin 2))
      (SSet.boundary.ι.{u} (1 : Fin 2)) (bijective_boundary_ι) (X.direction i k)
    rw [← cancel_mono (lift ((MonoidalClosed.pre (discreteSpaceMap
      (SSet.boundary.ι.{u} (0 : Fin 2)))).app (X.direction i k))
      ((MonoidalClosed.pre (discreteSpaceMap (SSet.boundary.ι.{u} (1 : Fin 2)))).app
        (X.direction i k)))]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd]
    · refine (comp 0 y (fst _ _) hπ₀ (CartesianMonoidalCategory.lift_fst _ _)).trans
        (Eq.trans ?_ (curry_pre_app _ _).symm)
      refine congrArg curry (NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦
        ConcreteCategory.hom_ext _ _ ?_))
      rintro ⟨f, o⟩
      exact congrArg (fun φ ↦ ((fst _ SimplicialSpace.point ≫
        (discreteHomEquiv (Δ[0] : SSet.{u}) (X.direction i k)).symm φ).app a).app m (f, o))
        (hends 0).symm
    · refine (comp 1 x (snd _ _) hπ₁ (CartesianMonoidalCategory.lift_snd _ _)).trans
        (Eq.trans ?_ (curry_pre_app _ _).symm)
      refine congrArg curry (NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦
        ConcreteCategory.hom_ext _ _ ?_))
      rintro ⟨f, o⟩
      exact congrArg (fun φ ↦ ((fst _ SimplicialSpace.point ≫
        (discreteHomEquiv (Δ[0] : SSet.{u}) (X.direction i k)).symm φ).app a).app m (f, o))
        (hends 1).symm
  have hc : (MonoidalClosed.pre (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj
        ((directionFunctor i k).obj ⦋1⦌))).ι)).app _ ≫ boundaryPowerHom i k X =
      intervalPowerHom i k X ≫ (MonoidalClosed.pre (discreteSpaceMap
        (∂Δ[1] : SSet.Subcomplex.{u} _).ι)).app (X.direction i k) := by
    rw [boundaryPowerHom, intervalPowerHom]
    exact pre_comp_pre_map (discreteSpaceMap_square (SSet.Subcomplex.lift_ι _ _)) _
  exact t₂.of_iso (Iso.refl _) (@asIso _ _ _ _ _ hI) (Iso.refl _) (@asIso _ _ _ _ _ hB)
    ((Category.assoc _ _ _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) hc
    (hw.trans (Category.id_comp _).symm)

variable {i k}

/-- The fibre of the pinned power over two objects is discretely fibrant. -/
theorem isDiscretelyFibrant_pinnedFibre (hX : IsInjectivelyFibrant X)
    (x y : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌) :
    (pullback (pinnedPair i k X) (pinnedPoints i k X x y)).IsDiscretelyFibrant :=
  isDiscretelyFibrant_edgeFibre (isInjectivelyFibrant_direction hX i k)
    (isPullback_pinnedFibre i k x y)

/-- The families of restrictions make the edges between two objects weakly equivalent to the
levels of the fibre of the pinned power over them. -/
theorem isWeakEquivalence_pinnedFibre (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong i X)
    (x y : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌)
    (j : (edgesBetween (X := X.direction i k) x.1 y.1 : SSet.{u}) ⟶
      (pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋1⦌)))
    (hj : j ≫ (pinnedEndsι i X).app _ = (edgesBetween (X := X.direction i k) x.1 y.1).ι)
    (ρ : (Functor.const SimplexCategoryᵒᵖ).obj
        (edgesBetween (X := X.direction i k) x.1 y.1 : SSet.{u}) ⟶
      pullback (pinnedPair i k X) (pinnedPoints i k X x y))
    (hρ : ρ ≫ pullback.fst _ _ = (Functor.const _).map j ≫ (pinnedSelf i X).app _)
    (p : SimplexCategoryᵒᵖ) : IsWeakEquivalence (ρ.app p) := by
  refine isWeakEquivalence_edgeFibre (isDiscretelyFibrant_direction hX i k) (hS.isSegalSpace k)
    (isPullback_pinnedFibre i k x y) ρ ?_ p
  rw [← Category.assoc, hρ, Category.assoc, ← Category.assoc ((pinnedSelf i X).app _)]
  change _ ≫ (pinnedSelfApp i X _ ≫ pinnedPowerToPower i X _) ≫ _ = _
  rw [pinnedSelfApp_toPower]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans (congrArg _ hj))).trans
    (congrArg (_ ≫ ·) ?_)
  change curry _ ≫ _ ≫ (ihom _).map _ = _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (curry_pre_app _ _)).trans ?_
  refine (curry_natural_right _ _).symm.trans ?_
  rw [edgePower]
  refine congrArg curry (NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun z : (Δ[1] : SSet.{u}).obj a × ((X.direction i k) _⦋1⦌).obj m ↦
      ?_))
  change (X.map ((directionIndexIso i k ⦋1⦌).inv.app a.unop).op).app m
      ((X.map (directionVertex i _ (SSet.stdSimplex.objEquiv z.1 ≫
        eqToHom (directionFunctor_obj_self ⦋1⦌).symm)).op).app m z.2) =
    (X.map ((directionFunctor i k).map (SSet.stdSimplex.objEquiv z.1)).op).app m z.2
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) m) z.2).symm.trans ?_
  refine congrArg (fun g ↦ (X.map g).app m z.2) (Quiver.Hom.unop_inj ?_)
  change (directionIndexIso i k ⦋1⦌).inv.app a.unop ≫ directionVertex i _ _ = _
  rw [directionVertex_directionFunctor, Iso.inv_hom_id_app_assoc]
  simp

end Canon.MultiSimplicialSpace
