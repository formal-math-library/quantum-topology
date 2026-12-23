import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerParts
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Membership
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Subdiagram

/-!
# Strict loops of injectively fibrant diagrams are injectively fibrant

A map into the strict loops at the unit extends along an injective trivial cofibration: it is a
map out of the copies of the source over the maps of the first indices to the interval, constant
on the copies which collapse, and these form a trivial cofibration into those of the target.

## Main definitions

* `Canon.GammaSpace.loopsι`: the loops inside the cells of the diagram.

## Main results

* `Canon.GammaSpace.isInjectivelyFibrant_strictLoops`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.GammaSpace

open MultiSimplicialSpace MultiSimplex

variable {k n : ℕ}

/-- The index of a simplex of loops: intervals in the first directions. -/
abbrev cellFunctor (k n : ℕ) :
    SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ SegalGamma × (MultiSimplex (k + n))ᵒᵖ :=
  (𝟭 SegalGamma).prod (innerIncl fun _ : Fin k ↦ ⦋1⦌).op

/-- The last indices. -/
private abbrev innerFunctor (k n : ℕ) :
    SegalGamma × (MultiSimplex (k + n))ᵒᵖ ⥤ SegalGamma × (MultiSimplex n)ᵒᵖ :=
  (𝟭 SegalGamma).prod (innerProj k n).op

/-- Maps of the first indices to intervals. -/
private abbrev OuterMap (p : MultiSimplex (k + n)) : Type :=
  (outerProj k n).obj p ⟶ fun _ : Fin k ↦ ⦋1⦌

/-- A map of the first indices to intervals with one constant component. -/
private def IsCollapsed {p : MultiSimplex (k + n)} (f : OuterMap p) : Prop :=
  ∃ i, ∀ q, (f i).toOrderHom q = (f i).toOrderHom 0

private theorem IsCollapsed.precomp {p p' : MultiSimplex (k + n)} (a : p' ⟶ p) {f : OuterMap p}
    (hf : IsCollapsed f) : IsCollapsed ((outerProj k n).map a ≫ f) := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨i, fun q ↦ (hi _).trans (hi _).symm⟩

/-- A map of the first indices to intervals, completed by the identity. -/
private def joinHom {p : MultiSimplex (k + n)} (f : OuterMap p) :
    p ⟶ (innerIncl fun _ : Fin k ↦ ⦋1⦌).obj ((innerProj k n).obj p) := fun l ↦
  Fin.addCases (motive := fun l ↦
      p l ⟶ (innerIncl fun _ : Fin k ↦ ⦋1⦌).obj ((innerProj k n).obj p) l)
    (fun i ↦ f i ≫
      eqToHom (innerIncl_obj_castAdd (fun _ : Fin k ↦ ⦋1⦌) ((innerProj k n).obj p) i).symm)
    (fun i ↦ eqToHom (show p (Fin.natAdd k i) = _ from
      (innerIncl_obj_natAdd (fun _ : Fin k ↦ ⦋1⦌) ((innerProj k n).obj p) i).symm)) l

private theorem joinHom_castAdd {p : MultiSimplex (k + n)} (f : OuterMap p) (i : Fin k) :
    joinHom f (Fin.castAdd n i) =
      f i ≫ eqToHom (innerIncl_obj_castAdd (fun _ : Fin k ↦ ⦋1⦌) _ i).symm := by
  simp [joinHom]
  rfl

private theorem joinHom_natAdd {p : MultiSimplex (k + n)} (f : OuterMap p) (i : Fin n) :
    joinHom f (Fin.natAdd k i) = eqToHom (show p (Fin.natAdd k i) = _ from
      (innerIncl_obj_natAdd (fun _ : Fin k ↦ ⦋1⦌) ((innerProj k n).obj p) i).symm) := by
  simp [joinHom]

private theorem eqToHom_cancel {C : Type} [Category C] {a b c d : C} (p : a = b) (q : b = a)
    (g : a ⟶ c) (r : c = d) : g ≫ eqToHom r = eqToHom p ≫ eqToHom q ≫ g ≫ eqToHom r := by
  simp

private theorem eqToHom_cycle {C : Type} [Category C] {a b c : C} (p : a = b) (q : b = c)
    (r : c = a) : (eqToHom p ≫ eqToHom q) ≫ eqToHom r = 𝟙 a := by
  simp

private theorem comp_joinHom {p p' : MultiSimplex (k + n)} (a : p' ⟶ p) (f : OuterMap p) :
    a ≫ joinHom f = joinHom ((outerProj k n).map a ≫ f) ≫
      (innerIncl fun _ : Fin k ↦ ⦋1⦌).map ((innerProj k n).map a) := by
  funext l
  induction l using Fin.addCases with
  | left i =>
    rw [Pi.comp_apply, Pi.comp_apply, joinHom_castAdd, joinHom_castAdd, innerIncl_map_castAdd]
    show a _ ≫ f i ≫ _ = ((a (Fin.castAdd n i) ≫ f i) ≫ _) ≫ _
    simp
    exact (Category.assoc _ _ _).symm
  | right i =>
    rw [Pi.comp_apply, Pi.comp_apply, joinHom_natAdd, joinHom_natAdd, innerIncl_map_natAdd]
    show a _ ≫ _ = _ ≫ _ ≫ a (Fin.natAdd k i) ≫ _
    simp
    exact eqToHom_cancel _ _ _ _

private theorem collapsesOuter_joinHom {p : MultiSimplex (k + n)} {f : OuterMap p}
    (hf : IsCollapsed f) : CollapsesOuter (joinHom f) := by
  obtain ⟨i, hi⟩ := hf
  refine ⟨i, (joinHom f (Fin.castAdd n i)).toOrderHom 0, ?_⟩
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
  rw [joinHom_castAdd]
  exact congrArg (SimplexCategory.Hom.toOrderHom
    (eqToHom (innerIncl_obj_castAdd (fun _ : Fin k ↦ ⦋1⦌) ((innerProj k n).obj p) i).symm)) (hi q)

/-- At a cell of loops the identity of the first indices is completed to the identity. -/
private theorem joinHom_outer (j : MultiSimplex n) :
    joinHom ((innerInclOuterIso (fun _ : Fin k ↦ ⦋1⦌)).hom.app j) ≫
      (innerIncl fun _ : Fin k ↦ ⦋1⦌).map ((innerInclInnerIso _).hom.app j) = 𝟙 _ := by
  funext l
  induction l using Fin.addCases with
  | left i =>
    rw [Pi.comp_apply, joinHom_castAdd, innerIncl_map_castAdd]
    simp [innerInclOuterIso]
    exact eqToHom_cycle _ _ _
  | right i =>
    rw [Pi.comp_apply, joinHom_natAdd, innerIncl_map_natAdd]
    simp [innerInclInnerIso]
    exact (Category.assoc _ _ _).symm.trans (eqToHom_cycle _ _ _)

variable (A : GammaSpace.{u} (k + n))
  (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)

/-- The map from the index of the unit. -/
private def fromUnit (x : SegalGamma × (MultiSimplex (k + n))ᵒᵖ) :
    ((SegalGamma.mk 0, op (MultiSimplex.zero (k + n))) :
      SegalGamma × (MultiSimplex (k + n))ᵒᵖ) ⟶ x :=
  (⟨Fin.elim0⟩, (MultiSimplex.toZero x.2.unop).op)

private theorem fromUnit_unique {x : SegalGamma × (MultiSimplex (k + n))ᵒᵖ}
    (f : ((SegalGamma.mk 0, op (MultiSimplex.zero (k + n))) :
      SegalGamma × (MultiSimplex (k + n))ᵒᵖ) ⟶ x) : f = fromUnit x :=
  Prod.ext (SegalGamma.Hom.ext (funext fun i ↦ i.elim0))
    (Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))))

/-- The unit at an index. -/
private def unitAt (x : SegalGamma × (MultiSimplex (k + n))ᵒᵖ) : (A.obj x) _⦋0⦌ :=
  (A.map (fromUnit x)).app (op ⦋0⦌) e

private theorem map_unitAt {x y : SegalGamma × (MultiSimplex (k + n))ᵒᵖ} (a : x ⟶ y) :
    (A.map a).app (op ⦋0⦌) (unitAt A e x) = unitAt A e y := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ a) (op ⦋0⦌)) e).symm.trans ?_
  rw [fromUnit_unique (fromUnit x ≫ a)]
  rfl

private theorem degenerate_levelUnit (m : SegalGamma) (p : MultiSimplex (k + n)) :
    degenerate (A.levelUnit e m) p = unitAt A e (m, op p) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _) (op ⦋0⦌)) e).symm.trans
    (congrArg (fun f ↦ (A.map f).app (op ⦋0⦌) e) (fromUnit_unique _))

/-- The loops inside the diagram. -/
def loopsι : strictLoops (k := k) (n := n) A e ⟶ cellFunctor k n ⋙ A where
  app y := (loopsSubcomplex (A.levels.obj y.1) (A.levelUnit e y.1) y.2.unop).ι
  naturality y y' a := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _) l) σ.1).symm.trans ?_
    exact congrArg (fun f ↦ (A.map f).app l σ.1)
      (Prod.ext (Category.comp_id _) (Category.id_comp _))

private theorem loopsι_collapse (y : SegalGamma × (MultiSimplex n)ᵒᵖ) {p : MultiSimplex (k + n)}
    {f : p ⟶ (innerIncl fun _ : Fin k ↦ ⦋1⦌).obj y.2.unop} (hf : CollapsesOuter f) :
    (loopsι A e).app y ≫ A.map (Prod.mkHom (𝟙 y.1) f.op) =
      SSet.const (unitAt A e (y.1, op p)) :=
  (loopsSubcomplex_ι_comp (X := A.levels.obj y.1) hf).trans
    (congrArg SSet.const (degenerate_levelUnit A e y.1 p))

/-- The strict loops at the unit of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_strictLoops (hA : IsInjectivelyFibrant A) :
    IsInjectivelyFibrant (strictLoops (k := k) (n := n) A e) := by
  classical
  intro P Q i hi hw u
  have : ∀ y, Mono ((loopsι A e).app y) := fun y ↦
    inferInstanceAs (Mono (loopsSubcomplex _ _ _).ι)
  let J' := SegalGamma × (MultiSimplex (k + n))ᵒᵖ
  let R := innerFunctor k n
  let W : J' ⥤ SSet.{u} :=
    { obj := fun x ↦ discreteSSet (ULift.{u} (OuterMap x.2.unop)) ⊗ Q.obj (R.obj x)
      map := fun {x x'} a ↦ (Functor.const SimplexCategoryᵒᵖ).map
          (↾fun f ↦ ULift.up ((outerProj k n).map a.2.unop ≫ f.down)) ⊗ₘ Q.map (R.map a)
      map_id := fun x ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨f⟩, b⟩
        refine Prod.ext (ULift.ext _ _ ?_)
          ((congrArg (fun g ↦ (Q.map g).app l b) (R.map_id x)).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_id _) l) b))
        exact (congrArg (· ≫ f) ((outerProj k n).map_id _)).trans (Category.id_comp f)
      map_comp := fun {x x' x''} a a' ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨f⟩, b⟩
        refine Prod.ext (ULift.ext _ _ ?_)
          ((congrArg (fun g ↦ (Q.map g).app l b) (R.map_comp a a')).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_comp _ _) l) b))
        exact (congrArg (· ≫ f) ((outerProj k n).map_comp a'.2.unop a.2.unop)).trans
          (Category.assoc _ _ f) }
  let C : ∀ x : J', (discreteSSet (ULift.{u} (OuterMap x.2.unop))).Subcomplex := fun x ↦
    { obj := fun _ ↦ {f | IsCollapsed f.down}, map := fun _ _ h ↦ h }
  let S : ∀ x : J', (W.obj x).Subcomplex := fun x ↦
    (C x).unionProd (SSet.Subcomplex.range (i.app (R.obj x)))
  have hS : ∀ {x x' : J'} (a : x ⟶ x') {l : SimplexCategoryᵒᵖ} (z : (W.obj x).obj l),
      z ∈ (S x).obj l → (W.map a).app l z ∈ (S x').obj l := by
    rintro x x' a l ⟨⟨f⟩, b⟩ (⟨-, ⟨c, hc⟩⟩ | ⟨hz, -⟩)
    · refine Or.inl ⟨trivial, (P.map (R.map a)).app l c, ?_⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality (R.map a)) l) c).trans ?_
      exact congrArg ((Q.map (R.map a)).app l) hc
    · exact Or.inr ⟨IsCollapsed.precomp _ hz, trivial⟩
  let spread : ∀ (x : J'), OuterMap x.2.unop → (P.obj (R.obj x) ⟶ A.obj x) := fun x f ↦
    u.app (R.obj x) ≫ (loopsι A e).app (R.obj x) ≫
      A.map (Prod.mkHom (𝟙 x.1) (joinHom f).op)
  have key : ∀ (x : J') {f : OuterMap x.2.unop}, IsCollapsed f →
      spread x f = SSet.const (unitAt A e x) := fun x f hf ↦
    (congrArg (u.app (R.obj x) ≫ ·) (loopsι_collapse A e (R.obj x)
        (collapsesOuter_joinHom hf))).trans
      (SSet.comp_const _ _)
  have spread_map : ∀ {x x' : J'} (a : x ⟶ x') (f : OuterMap x.2.unop),
      P.map (R.map a) ≫ spread x' ((outerProj k n).map a.2.unop ≫ f) =
        spread x f ≫ A.map a := by
    intro x x' a f
    have h := (u ≫ loopsι A e).naturality (R.map a)
    refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans h)).trans ?_
    simp only [spread, NatTrans.comp_app, Category.assoc, Functor.comp_map]
    refine congrArg (u.app _ ≫ ·) (congrArg ((loopsι A e).app _ ≫ ·) ?_)
    rw [← A.map_comp, ← A.map_comp]
    refine congrArg A.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
    exact Quiver.Hom.unop_inj (comp_joinHom a.2.unop f).symm
  let pt : ∀ (x : J') (l : SimplexCategoryᵒᵖ), (A.obj x).obj l := fun x l ↦
    (A.obj x).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (unitAt A e x)
  let val : ∀ (x : J') (l : SimplexCategoryᵒᵖ), (S x).toSSet.obj l → (A.obj x).obj l :=
    fun x l z ↦ if hz : IsCollapsed z.1.1.down then pt x l
      else (spread x z.1.1.down).app l
        (z.2.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hz :
          z.1.2 ∈ (SSet.Subcomplex.range (i.app (R.obj x))).obj l).choose
  have hinj : ∀ y l, Function.Injective ((i.app y).app l) := fun y l ↦
    (mono_iff_injective _).1 inferInstance
  have val_pos : ∀ {x l} (z : (S x).toSSet.obj l), IsCollapsed z.1.1.down → val x l z = pt x l :=
    fun z hz ↦ dif_pos hz
  have val_of : ∀ {x l} (z : (S x).toSSet.obj l) (c : (P.obj (R.obj x)).obj l),
      (i.app _).app l c = z.1.2 → val x l z = (spread x z.1.1.down).app l c := by
    intro x l z c hc
    by_cases hz : IsCollapsed z.1.1.down
    · exact (val_pos z hz).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (key x hz) l) c).symm
    · refine (dif_neg hz).trans (congrArg ((spread x z.1.1.down).app l) (hinj _ _ ?_))
      exact Eq.trans (Exists.choose_spec (p := fun c ↦ (i.app _).app l c = z.1.2) _) hc.symm
  have range_of : ∀ {x l} (z : (S x).toSSet.obj l), ¬ IsCollapsed z.1.1.down →
      ∃ c, (i.app (R.obj x)).app l c = z.1.2 := fun z hz ↦
    z.2.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hz
  let w : subdiagram W S hS ⟶ A :=
    { app := fun x ↦
        { app := fun l ↦ ↾val x l
          naturality := fun l l' g ↦ by
            ext z
            change val x l' ((S x).toSSet.map g z) = (A.obj x).map g (val x l z)
            by_cases hz : IsCollapsed z.1.1.down
            · refine (val_pos ((S x).toSSet.map g z) hz).trans ?_
              rw [val_pos z hz]
              exact (congrArg (fun q ↦ (A.obj x).map q _) (Subsingleton.elim _ _)).trans
                ((A.obj x).map_comp_apply _ g _)
            · obtain ⟨c, hc⟩ := range_of z hz
              rw [val_of z c hc, val_of ((S x).toSSet.map g z) ((P.obj _).map g c)
                ((NatTrans.naturality_apply (i.app _) g c).trans (congrArg ((Q.obj _).map g) hc))]
              exact NatTrans.naturality_apply (spread x z.1.1.down) g c }
      naturality := fun x x' a ↦ by
        ext l z
        change val x' l (((subdiagram W S hS).map a).app l z) = (A.map a).app l (val x l z)
        by_cases hz : IsCollapsed z.1.1.down
        · refine (val_pos _ (IsCollapsed.precomp _ hz)).trans ?_
          rw [val_pos z hz]
          refine Eq.trans ?_ (NatTrans.naturality_apply (A.map a) _ _).symm
          exact congrArg ((A.obj x').map _) (map_unitAt A e a).symm
        · obtain ⟨c, hc⟩ := range_of z hz
          rw [val_of z c hc, val_of (((subdiagram W S hS).map a).app l z)
              ((P.map (R.map a)).app l c)
            ((ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality (R.map a)) l) c).trans
              (congrArg ((Q.map (R.map a)).app l) hc))]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app (spread_map a z.1.1.down) l) c }
  have hι : IsLevelwiseWeakEquivalence (subdiagramι W S hS) := fun x ↦ by
    let T := SSet.Subcomplex.range (i.app (R.obj x))
    have hT : IsWeakEquivalence T.ι :=
      (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
        (SSet.Subcomplex.toRange (i.app (R.obj x))))).1
        ((SSet.Subcomplex.toRange_ι _).symm ▸ hw _)
    have : Mono ((C x : SSet) ◁ T.ι) :=
      ⟨fun g h e ↦ CartesianMonoidalCategory.hom_ext _ _ (by simpa using e =≫ fst _ _)
        ((cancel_mono T.ι).1 (by simpa using e =≫ snd _ _))⟩
    have h₁ := IsWeakEquivalence.of_isPushout
      (SSet.Subcomplex.unionProd.isPushout (C x) T) (hT.whiskerLeft _)
    refine (IsWeakEquivalence.comp_iff_right h₁).1 ?_
    exact hT.whiskerLeft _
  obtain ⟨v, hv⟩ := hA _ (mono_subdiagramι W S hS) hι w
  have hv' : ∀ x l (z : (S x).toSSet.obj l), (v.app x).app l z.1 = val x l z := fun x l z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv x) l) z
  -- read off the extension at the cells of loops
  let F := cellFunctor k n
  let θ : F ⋙ R ≅ 𝟭 _ := NatIso.ofComponents
    (fun y ↦ Iso.prod (Iso.refl _) ((innerInclInnerIso _).symm.app y.2.unop).op) fun {y y'} a ↦
      Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Quiver.Hom.unop_inj ((innerInclInnerIso _).inv.naturality a.2.unop).symm)
  let idOuter : ∀ y : SegalGamma × (MultiSimplex n)ᵒᵖ, OuterMap (F.obj y).2.unop := fun y ↦
    (innerInclOuterIso (fun _ : Fin k ↦ ⦋1⦌)).hom.app y.2.unop
  let v₁ : Q ⟶ F ⋙ A :=
    { app := fun y ↦ lift (SSet.const (Y := discreteSSet (ULift.{u} (OuterMap (F.obj y).2.unop)))
        ⟨idOuter y⟩) (Q.map (θ.inv.app y)) ≫ v.app (F.obj y)
      naturality := fun y y' a ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext b
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality (F.map a))
          l) ((⟨idOuter y⟩, (Q.map (θ.inv.app y)).app l b) : (ULift.{u} (OuterMap _) × _)))
        refine congrArg ((v.app _).app l) (Prod.ext (ULift.ext _ _ ?_) ?_)
        · exact (((innerInclOuterIso _).hom.naturality a.2.unop).trans (Category.comp_id _)).symm
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app ((Q.map_comp _ _).symm.trans
            ((congrArg Q.map (θ.inv.naturality a)).trans (Q.map_comp _ _))) l) b }
  have hend : ∀ (y : SegalGamma × (MultiSimplex n)ᵒᵖ) (p : MultiSimplex (k + n))
      (f : p ⟶ (innerIncl fun _ : Fin k ↦ ⦋1⦌).obj y.2.unop), CollapsesOuter f →
      v₁.app y ≫ A.map (Prod.mkHom (𝟙 y.1) f.op) = SSet.const (unitAt A e (y.1, op p)) := by
    intro y p f hf
    refine SSet.hom_ext fun l ↦ ?_
    ext b
    let a : F.obj y ⟶ ((y.1, op p) : J') := Prod.mkHom (𝟙 y.1) f.op
    have hc : IsCollapsed ((outerProj k n).map f ≫ idOuter y) := by
      obtain ⟨i, e', he⟩ := hf
      refine ⟨i, fun q ↦ ?_⟩
      show (f (Fin.castAdd n i) ≫ idOuter y i).toOrderHom q =
        (f (Fin.castAdd n i) ≫ idOuter y i).toOrderHom 0
      rw [he]
      rfl
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality a) l)
      ((⟨idOuter y⟩, (Q.map (θ.inv.app y)).app l b) : (ULift.{u} (OuterMap _) × _))).symm.trans ?_
    refine (hv' ((y.1, op p) : J') l ⟨((⟨(outerProj k n).map f ≫ idOuter y⟩,
      (Q.map (R.map a)).app l ((Q.map (θ.inv.app y)).app l b)) : (ULift.{u} (OuterMap _) × _)),
        Or.inr ⟨hc, trivial⟩⟩).trans ?_
    exact val_pos _ hc
  let v' : Q ⟶ strictLoops (k := k) (n := n) A e :=
    { app := fun y ↦ SSet.Subcomplex.lift (v₁.app y)
        (range_le_loopsSubcomplex (X := A.levels.obj y.1) (v₁.app y) fun p f hf ↦
          (hend y p f hf).trans
            (congrArg SSet.const (degenerate_levelUnit A e y.1 p).symm))
      naturality := fun y y' a ↦ (cancel_mono ((loopsι A e).app y')).1 <| by
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        rw [(loopsι A e).naturality a]
        exact v₁.naturality a }
  refine ⟨v', NatTrans.ext (funext fun y ↦ (cancel_mono ((loopsι A e).app y)).1 ?_)⟩
  refine (Category.assoc _ _ _).trans (SSet.hom_ext fun l ↦ ?_)
  ext c
  refine (hv' (F.obj y) l ⟨((⟨idOuter y⟩, (Q.map (θ.inv.app y)).app l ((i.app y).app l c)) :
      (ULift.{u} (OuterMap _) × _)),
    Or.inl ⟨trivial, (P.map (θ.inv.app y)).app l c,
      ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality (θ.inv.app y)) l) c⟩⟩).trans ?_
  refine (val_of _ ((P.map (θ.inv.app y)).app l c)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality (θ.inv.app y)) l) c)).trans ?_
  refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
    P.map (θ.inv.app y) ≫ spread (F.obj y) (idOuter y) = u.app y ≫ (loopsι A e).app y) l) c
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    ((u ≫ loopsι A e).naturality (θ.inv.app y)))).trans ?_
  simp only [NatTrans.comp_app, Category.assoc, Functor.comp_map]
  rw [← A.map_comp]
  refine congrArg (u.app y ≫ ·) ((congrArg ((loopsι A e).app y ≫ ·) ?_).trans (Category.comp_id _))
  refine Eq.trans (congrArg A.map ?_) (A.map_id _)
  refine Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj ?_)
  exact joinHom_outer y.2.unop

end Canon.GammaSpace
