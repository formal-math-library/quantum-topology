import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SourceTarget
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Spaces of morphisms of injectively fibrant multi-simplicial spaces

A diagram `B` of spaces over the last indices gives one over all indices, in degree `a` of the
first one copy of `B` for each map `[a] ⟶ [1]`; maps out of it with prescribed constant values on
the copies at the two ends are maps from `B` to a space of morphisms. Hence spaces of morphisms
in an injectively fibrant multi-simplicial space are injectively fibrant, and their source and
target are Kan fibrations again.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- The last indices of a multi-simplex. -/
private abbrev rest (j : MultiSimplex (n + 1)) : MultiSimplex n := fun i ↦ j i.succ

/-- The maps of the last indices. -/
private abbrev restMap {j j' : MultiSimplex (n + 1)} (a : j' ⟶ j) : rest j' ⟶ rest j :=
  fun i ↦ a i.succ

/-- A map to the interval is constant. -/
private def IsConst {a : SimplexCategory} (f : a ⟶ ⦋1⦌) : Prop :=
  ∀ p, f.toOrderHom p = f.toOrderHom 0

/-- A map to the interval as one to the multi-simplex with the interval as first index. -/
private def spreadMap {j : MultiSimplex (n + 1)} (f : j 0 ⟶ ⦋1⦌) :
    j ⟶ (MultiSimplex.cons n).obj (⦋1⦌, rest j) :=
  Fin.cases (motive := fun i ↦ j i ⟶ (MultiSimplex.cons n).obj (⦋1⦌, rest j) i) f fun _ ↦ 𝟙 _

private lemma comp_spreadMap {j j' : MultiSimplex (n + 1)} (a : j' ⟶ j) (f : j 0 ⟶ ⦋1⦌) :
    a ≫ spreadMap f = spreadMap (a 0 ≫ f) ≫ (MultiSimplex.cons n).map (𝟙 ⦋1⦌, restMap a) := by
  funext i
  cases i using Fin.cases with
  | zero => exact (Category.comp_id (a 0 ≫ f)).symm
  | succ i => exact (Category.comp_id (a i.succ)).trans (Category.id_comp (a i.succ)).symm

private lemma isConst_comp {a b : SimplexCategory} (g : b ⟶ a) {f : a ⟶ ⦋1⦌} (h : IsConst f) :
    IsConst (g ≫ f) ∧ (g ≫ f).toOrderHom 0 = f.toOrderHom 0 :=
  ⟨fun p ↦ (h (g.toOrderHom p)).trans (h (g.toOrderHom 0)).symm, h _⟩

variable {X : MultiSimplicialSpace.{u} (n + 1)} (x y : X.Object)

/-- The two ends. -/
private def endPoint (e : Fin 2) : X.Object := ![x, y] e

/-- The copies at the two ends. -/
private def constMaps (j : MultiSimplex (n + 1)) :
    (discreteSSet (ULift.{u} (j 0 ⟶ ⦋1⦌))).Subcomplex where
  obj _ := {f | IsConst f.down}
  map _ _ h := h

/-- A simplex of a space of morphisms restricts to a degenerate object along a constant map. -/
private lemma map_spreadMap_of_isConst {j : MultiSimplex (n + 1)} {f : j 0 ⟶ ⦋1⦌} (hf : IsConst f)
    {l : SimplexCategoryᵒᵖ} (σ : ((Hom x y).obj (op (rest j))).obj l) :
    (X.map (spreadMap f).op).app l (((homι x y).app _).app l σ) =
      (X.obj (op j)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        (degenerate (endPoint x y (f.toOrderHom 0)) j) := by
  let e : Fin 2 := f.toOrderHom 0
  let toEnd : j ⟶ (MultiSimplex.cons n).obj (⦋0⦌, rest j) :=
    Fin.cases (motive := fun i ↦ j i ⟶ (MultiSimplex.cons n).obj (⦋0⦌, rest j) i)
      (SimplexCategory.const (j 0) ⦋0⦌ 0) fun _ ↦ 𝟙 _
  have fac : toEnd ≫ (MultiSimplex.cons n).map
      (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 (rest j))) = spreadMap f := by
    funext i
    cases i using Fin.cases with
    | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p ↦ (hf p).symm))
    | succ i => exact Category.id_comp (𝟙 (j i.succ))
  have key : ∀ e : Fin 2,
      ((X.slice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app (op (rest j))).app l σ.1 ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex (endPoint x y e) (rest j))).obj l := by
    have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
    have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [e₀]; exact σ.2.1
    · rw [e₁]; exact σ.2.2
  obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (key e)
  obtain rfl : g = SimplexCategory.const l.unop ⦋0⦌ 0 := Subsingleton.elim _ _
  refine (congrArg (fun q ↦ (X.map (Quiver.Hom.op q)).app l σ.1) fac).symm.trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ toEnd.op) l) σ.1).trans ?_
  refine (congrArg ((X.map toEnd.op).app l) hg.symm).trans ?_
  refine (NatTrans.naturality_apply (X.map toEnd.op) _ _).trans ?_
  refine congrArg ((X.obj (op j)).map _) ?_
  change (X.map _ ≫ X.map _).app _ (endPoint x y e) = (X.map _).app _ (endPoint x y e)
  rw [← Functor.map_comp]
  rfl

/-- In an injectively fibrant multi-simplicial space the spaces of morphisms are injectively
fibrant. -/
theorem isInjectivelyFibrant_hom (hX : IsInjectivelyFibrant X) :
    IsInjectivelyFibrant (Hom x y) := by
  classical
  intro A B i hi hw u
  have hinj : ∀ k l, Function.Injective ((i.app k).app l) := fun k l ↦
    (mono_iff_injective _).1 inferInstance
  -- the spread of `B`, and its part over `A` and the two ends
  let W : (MultiSimplex (n + 1))ᵒᵖ ⥤ SSet.{u} :=
    { obj := fun j ↦ discreteSSet (ULift.{u} (j.unop 0 ⟶ ⦋1⦌)) ⊗ B.obj (op (rest j.unop))
      map := fun {j j'} a ↦ (Functor.const SimplexCategoryᵒᵖ).map (↾fun f ↦
          ULift.up (a.unop 0 ≫ f.down)) ⊗ₘ
        B.map (restMap a.unop).op
      map_id := fun j ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨f⟩, b⟩
        exact Prod.ext (ULift.ext _ _ (Category.id_comp f))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id _) l) b :)
      map_comp := fun {j j' j''} a a' ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨f⟩, b⟩
        exact Prod.ext (ULift.ext _ _ (Category.assoc (a'.unop 0) (a.unop 0) f))
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (B.map_comp (restMap a.unop).op (restMap a'.unop).op) l) b :) }
  let S : ∀ j : (MultiSimplex (n + 1))ᵒᵖ, (W.obj j).Subcomplex := fun j ↦
    (constMaps j.unop).unionProd (SSet.Subcomplex.range (i.app (op (rest j.unop))))
  have hS : ∀ {j j' : (MultiSimplex (n + 1))ᵒᵖ} (a : j ⟶ j') {l : SimplexCategoryᵒᵖ}
      (z : (W.obj j).obj l), z ∈ (S j).obj l → (W.map a).app l z ∈ (S j').obj l := by
    rintro j j' a l ⟨⟨f⟩, b⟩ (⟨-, ⟨c, hc⟩⟩ | ⟨hz, -⟩)
    · refine Or.inl ⟨trivial, (A.map (restMap a.unop).op).app l c, ?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (i.naturality (restMap a.unop).op) l) c).trans ?_
      exact congrArg ((B.map (restMap a.unop).op).app l) hc
    · exact Or.inr ⟨(isConst_comp _ hz).1, trivial⟩
  let S' : (MultiSimplex (n + 1))ᵒᵖ ⥤ SSet.{u} :=
    { obj := fun j ↦ (S j).toSSet
      map := fun {j j'} a ↦ SSet.Subcomplex.lift ((S j).ι ≫ W.map a) (by
        rintro l _ ⟨⟨z, hz⟩, rfl⟩
        exact hS a z hz)
      map_id := fun j ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id j) l) z.1
      map_comp := fun a a' ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_comp a a') l) z.1 }
  let ι : S' ⟶ W := { app := fun j ↦ (S j).ι, naturality := fun _ _ _ ↦ rfl }
  let pt : ∀ (j : (MultiSimplex (n + 1))ᵒᵖ) (l : SimplexCategoryᵒᵖ), (j.unop 0 ⟶ ⦋1⦌) →
      (X.obj j).obj l := fun j l f ↦
    (X.obj j).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (degenerate (endPoint x y (f.toOrderHom 0)) j.unop)
  let spread : ∀ (j : (MultiSimplex (n + 1))ᵒᵖ) (l : SimplexCategoryᵒᵖ) (f : j.unop 0 ⟶ ⦋1⦌),
      (A.obj (op (rest j.unop))).obj l → (X.obj j).obj l := fun j l f c ↦
    (X.map (spreadMap f).op).app l (((homι x y).app _).app l ((u.app _).app l c))
  let val : ∀ (j : (MultiSimplex (n + 1))ᵒᵖ) (l : SimplexCategoryᵒᵖ),
      (S'.obj j).obj l → (X.obj j).obj l := fun j l z ↦
    if hz : IsConst z.1.1.down then pt j l z.1.1.down
    else spread j l z.1.1.down
      (z.2.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hz :
        z.1.2 ∈ (SSet.Subcomplex.range (i.app (op (rest j.unop)))).obj l).choose
  have val_pos : ∀ {j l} (z : (S'.obj j).obj l), IsConst z.1.1.down → val j l z =
      pt j l z.1.1.down :=
    fun z hz ↦ dif_pos hz
  have key : ∀ {j : (MultiSimplex (n + 1))ᵒᵖ} {l : SimplexCategoryᵒᵖ} (f : j.unop 0 ⟶ ⦋1⦌)
      (c : (A.obj (op (rest j.unop))).obj l), IsConst f → spread j l f c = pt j l f :=
    fun f c hf ↦ map_spreadMap_of_isConst x y hf _
  have val_of : ∀ {j : (MultiSimplex (n + 1))ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (S'.obj j).obj l)
      (c : (A.obj (op (rest j.unop))).obj l),
      (i.app _).app l c = z.1.2 → val j l z = spread j l z.1.1.down c := by
    intro j l z c hc
    by_cases hz : IsConst z.1.1.down
    · exact (val_pos z hz).trans (key _ c hz).symm
    · refine (dif_neg hz).trans (congrArg (spread j l z.1.1.down) (hinj _ _ ?_))
      exact Eq.trans (Exists.choose_spec (p := fun c ↦ (i.app _).app l c = z.1.2) _) hc.symm
  have pt_map : ∀ {j j' : (MultiSimplex (n + 1))ᵒᵖ} (a : j ⟶ j') (l : SimplexCategoryᵒᵖ)
      {f : j.unop 0 ⟶ ⦋1⦌}, IsConst f →
      pt j' l (a.unop 0 ≫ f) = (X.map a).app l (pt j l f) := by
    intro j j' a l f hf
    refine Eq.trans ?_ (NatTrans.naturality_apply (X.map a) _ _).symm
    refine congrArg ((X.obj j').map _) ?_
    rw [(isConst_comp _ hf).2]
    change (X.map _).app _ _ = (X.map _ ≫ X.map a).app _ _
    rw [← Functor.map_comp]
    rfl
  let w : S' ⟶ X :=
    { app := fun j ↦
        { app := fun l ↦ ↾val j l
          naturality := fun l l' g ↦ by
            ext z
            change val j l' ((S'.obj j).map g z) = (X.obj j).map g (val j l z)
            by_cases hz : IsConst z.1.1.down
            · refine (val_pos ((S'.obj j).map g z) hz).trans ?_
              rw [val_pos z hz]
              exact (congrArg (fun q ↦ (X.obj j).map q _) (Subsingleton.elim _ _)).trans
                ((X.obj j).map_comp_apply _ g _)
            · obtain ⟨c, hc⟩ : z.1.2 ∈ (SSet.Subcomplex.range (i.app (op (rest j.unop)))).obj l :=
                z.2.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hz
              rw [val_of z c hc, val_of ((S'.obj j).map g z) ((A.obj _).map g c)
                ((NatTrans.naturality_apply (i.app _) g c).trans
                  (congrArg ((B.obj _).map g) hc))]
              refine Eq.trans ?_ (NatTrans.naturality_apply (X.map (spreadMap z.1.1.down).op) g _)
              refine congrArg ((X.map (spreadMap z.1.1.down).op).app l') ?_
              exact (congrArg _ (NatTrans.naturality_apply (u.app _) g c)).trans
                (NatTrans.naturality_apply ((homι x y).app _) g _) }
      naturality := fun j j' a ↦ by
        ext l z
        change val j' l ((S'.map a).app l z) = (X.map a).app l (val j l z)
        by_cases hz : IsConst z.1.1.down
        · refine (val_pos ((S'.map a).app l z) (isConst_comp _ hz).1).trans ?_
          rw [val_pos z hz]
          exact pt_map a l hz
        · obtain ⟨c, hc⟩ : z.1.2 ∈ (SSet.Subcomplex.range (i.app (op (rest j.unop)))).obj l :=
            z.2.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hz
          rw [val_of z c hc, val_of ((S'.map a).app l z) ((A.map (restMap a.unop).op).app l c)
            ((ConcreteCategory.congr_hom (NatTrans.congr_app
              (i.naturality (restMap a.unop).op) l) c).trans
                (congrArg ((B.map (restMap a.unop).op).app l) hc))]
          have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
            ((u ≫ homι x y).naturality (restMap a.unop).op) l) c
          refine (congrArg ((X.map (spreadMap (a.unop 0 ≫ z.1.1.down)).op).app l) e₁).trans ?_
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) l)
              _).symm.trans ?_
          refine Eq.trans ?_
            (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) l) _)
          exact congrArg (fun q ↦ (X.map (Quiver.Hom.op q)).app l
            (((homι x y).app _).app l ((u.app _).app l c))) (comp_spreadMap a.unop
            z.1.1.down).symm }
  have : Mono ι := by
    have : ∀ j, Mono (ι.app j) := fun j ↦ inferInstanceAs (Mono (S j).ι)
    exact NatTrans.mono_of_mono_app _
  have hι : IsLevelwiseWeakEquivalence ι := fun j ↦ by
    let T := SSet.Subcomplex.range (i.app (op (rest j.unop)))
    have hT : IsWeakEquivalence T.ι :=
      (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
        (SSet.Subcomplex.toRange (i.app (op (rest j.unop)))))).1
        ((SSet.Subcomplex.toRange_ι _).symm ▸ hw _)
    have : Mono ((constMaps j.unop : SSet) ◁ T.ι) :=
      ⟨fun g h e ↦ CartesianMonoidalCategory.hom_ext _ _ (by simpa using e =≫ fst _ _)
        ((cancel_mono T.ι).1 (by simpa using e =≫ snd _ _))⟩
    have h₁ := IsWeakEquivalence.of_isPushout
      (SSet.Subcomplex.unionProd.isPushout (constMaps j.unop) T) (hT.whiskerLeft _)
    refine (IsWeakEquivalence.comp_iff_right h₁).1 ?_
    exact hT.whiskerLeft _
  obtain ⟨v, hv⟩ := hX ι this hι w
  have hv' : ∀ j l (z : (S'.obj j).obj l), (v.app j).app l z.1 = val j l z := fun j l z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv j) l) z
  -- read off the extension over the identity of the interval
  let v₁ : B ⟶ X.slice.obj (op ⦋1⦌) :=
    { app := fun k ↦ lift (SSet.const (X := B.obj k) (Y := discreteSSet
        (ULift.{u} (⦋1⦌ ⟶ ⦋1⦌))) ⟨𝟙 ⦋1⦌⟩)
        (𝟙 _) ≫ v.app (op ((MultiSimplex.cons n).obj (⦋1⦌, k.unop)))
      naturality := fun k k' g ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext b
        exact (congrArg ((v.app _).app l)
          (Prod.ext (ULift.ext _ _ (Category.id_comp (𝟙 ⦋1⦌)).symm) rfl)).trans
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app
              (v.naturality ((MultiSimplex.cons n).map (Prod.mkHom (𝟙 ⦋1⦌) g.unop)).op) l)
                (((⟨𝟙 ⦋1⦌⟩, b)) : (ULift.{u} (⦋1⦌ ⟶ ⦋1⦌) × _))) }
  have hend : ∀ (k : (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ) (b : (B.obj k).obj l) (e : Fin 2),
      ((X.slice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app k).app l ((v₁.app k).app l b) ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex (endPoint x y e) k.unop)).obj l := by
    intro k l b e
    let a := (MultiSimplex.cons n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 k.unop))
    have hc : IsConst (a 0 ≫ (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌)) := fun _ ↦ rfl
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const l.unop ⦋0⦌ 0, ?_⟩
    refine Eq.symm ((ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality a.op) l)
      (((⟨𝟙 ⦋1⦌⟩, b)) : (ULift.{u} (⦋1⦌ ⟶ ⦋1⦌) × _))).symm.trans ?_)
    refine (hv' (op ((MultiSimplex.cons n).obj (⦋0⦌, k.unop))) l
      ⟨((⟨a 0 ≫ (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌)⟩, (B.map (restMap a).op).app l b) : (ULift.{u} (_ ⟶ ⦋1⦌) × _)),
        Or.inr ⟨hc, trivial⟩⟩).trans ?_
    exact val_pos _ hc
  let v' : B ⟶ Hom x y :=
    { app := fun k ↦ SSet.Subcomplex.lift (v₁.app k) (by
        rintro l _ ⟨b, rfl⟩
        have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
        have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
        have h₀ := hend k l b 0
        have h₁ := hend k l b 1
        rw [e₀] at h₀
        rw [e₁] at h₁
        exact ⟨h₀, h₁⟩)
      naturality := fun k k' g ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext b
        refine Subtype.ext ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (v₁.naturality g) l) b }
  refine ⟨v', NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_)⟩
  ext c
  refine Subtype.ext ?_
  refine (hv' (op ((MultiSimplex.cons n).obj (⦋1⦌, k.unop))) l
    ⟨((⟨𝟙 ⦋1⦌⟩, (i.app k).app l c) : (ULift.{u} (⦋1⦌ ⟶ ⦋1⦌) × _)),
        Or.inl ⟨trivial, c, rfl⟩⟩).trans ?_
  refine (val_of _ c rfl).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) l)
    (((homι x y).app _).app l ((u.app k).app l c)))
  refine congrArg (fun q ↦ (X.map (Quiver.Hom.op q)).app l
    (((homι x y).app _).app l ((u.app k).app l c))) ?_
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

end Canon.MultiSimplicialSpace
