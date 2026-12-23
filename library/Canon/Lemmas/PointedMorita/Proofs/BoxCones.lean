import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.SentBoxes
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.OpensDiagram
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Unions
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.Lemmas.ComplementaryLemmas.FactorizationModule.PlacedModule
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.KanExtension.Single
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.PointwiseCone
import Canon.Lemmas.PointedMorita.BoxOpens

/-!
# Factorization algebras are left Kan extensions from boxes

Let `A` be an algebra on the families of open subsets of `ℝⁿ` that is multiplicative for disjoint
unions and whose value at each open is the colimit of its values at the unions of disjoint boxes of
a set `L` inside.  Then `A` is a left Kan extension from the families of boxes of `L`, relative to
the families of open subsets.

## Main results

* `FactorizationHomology.isCoCartesianEdge_of_le_iSup`: covers by disjoint members go to coCartesian
  arrows.
* `FactorizationHomology.isColimitCocone_unionsTo`: colimits over the boxes that go to an open.
* `FactorizationHomology.isColimitOver_cone_boxes`: left Kan extension from boxes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open TopologicalSpace InfinityCat

noncomputable section

namespace InfinityCat

/-- The chains of a functor to a category in the lowest universe. -/
def nerveToLift {K : Type u} [Category.{0} K] {J : Type} [Category.{0} J] (Ψ : K ⥤ J) :
    nerve K ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve J) where
  app _ := ↾fun x => ⟨(x ⋙ Ψ : ComposableArrows _ _)⟩

attribute [local instance] uliftCategory

/-- The nerve of a lifted category. -/
def nerveULiftIso (J : Type) [Category.{0} J] :
    nerve (ULift.{u} J) ≅ SSet.uliftFunctor.{u, 0}.obj (nerve J) where
  hom := nerveToLift ULift.downFunctor
  inv := { app := fun _ => ↾fun x => (x.down ⋙ ULift.upFunctor : ComposableArrows _ _) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The chains of a right adjoint are cofinal. -/
theorem isCofinal_nerveToLift {K : Type u} [Category.{0} K] {J : Type} [Category.{0} J] (Ψ : K ⥤ J)
    [Ψ.IsRightAdjoint] : IsCofinal (nerveToLift Ψ) := by
  have : (ULift.upFunctor.{0, 0, u} (C := J)).IsEquivalence :=
    ULift.equivalence.isEquivalence_functor
  exact isCofinal_nerveMap_comp_iso_of_adjunction
    (Adjunction.ofIsRightAdjoint (Ψ ⋙ ULift.upFunctor.{0, 0, u})) (nerveULiftIso J)

/-- A cone in a preordered set over a functor that factors. -/
theorem cylinder_nerveToLift {K : Type u} [Category.{0} K] {J P : Type} [Category.{0} J]
    [Preorder P] {Y : SSet.{u}} (G : SSet.uliftFunctor.{u, 0}.obj (nerve P) ⟶ Y)
    (Γ : Join K (Fin 1) ⥤ P) (Ψ : K ⥤ J) (j : J ⥤ P) {d : P} (h : ∀ s, j.obj s ≤ d)
    (hl : ∀ k, Γ.obj (.left k) = j.obj (Ψ.obj k)) (hr : Γ.obj (.right 0) = d) :
    NerveCone.cylinder K ≫ nerveToLift Γ ≫ G = nerveToLift Ψ ▷ Δ[1] ≫ Canon.coneCylinder G j h := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_
  refine congrArg (G.app m) (ULift.ext _ _ (Canon.functor_ext_thin fun c => ?_))
  refine Eq.trans ?_ (Canon.coneFunctor_obj j h _ (Ψ.obj (x.obj c))).symm
  show Γ.obj ((NerveCone.Cyl.topIncl (K := K) (r := 0) ⋙ NerveCone.Cyl.foldFirst).obj ((x.obj c, 0),
    (SSet.stdSimplex.objEquiv t).toOrderHom c)) = ![j.obj (Ψ.obj (x.obj c)), d]
      ((SSet.stdSimplex.objEquiv t).toOrderHom c)
  generalize (SSet.stdSimplex.objEquiv t).toOrderHom c = b
  fin_cases b
  exacts [hl _, hr]

end InfinityCat

namespace FactorizationHomology

/-- An algebra that is multiplicative for disjoint unions sends a family of opens to each union of
disjoint members by a coCartesian arrow. -/
theorem isCoCartesianEdge_of_le_iSup {X : Type u} [TopologicalSpace X] {V : SSet.{u}}
    {q : V ⟶ NFin.{u}} (hq : InnerFibration q) {A : nerve (OpenFam X) ⟶ V}
    (hA : IsOperadMap (OpenFam.proj X) q A)
    (hm : ∀ (U : OpenFam X) (hU : Pairwise fun a a' => Disjoint (U.mem a : Set X) (U.mem a')),
      IsCoCartesianEdge q (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (U.toUnion hU))))
    {x : OpenFam X} {W : Opens X} (f : x ⟶ OpenFam.single.obj W)
    (hf : W ≤ ⨆ a : {a // f.1 a = some (0 : Fin 1)}, x.mem a.1) :
    IsCoCartesianEdge q (A.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  classical
  let S := {a // f.1 a = some (0 : Fin 1)}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let y : OpenFam X := ⟨Fintype.card S, fun j => x.mem (e.symm j).1⟩
  have hy : Pairwise fun a a' => Disjoint (y.mem a : Set X) (y.mem a') := fun j j' hne =>
    f.2.2 _ _ (0 : Fin 1) (e.symm j).2 (e.symm j').2 fun h => hne (e.symm.injective (Subtype.ext h))
  have hW : ⨆ j, y.mem j = W := le_antisymm
    (iSup_le fun j => f.2.1 _ (0 : Fin 1) (e.symm j).2) (hf.trans (iSup_le fun a => by
      refine le_trans (le_of_eq ?_) (le_iSup y.mem (e a))
      exact congrArg (fun a : S => x.mem a.1) (e.symm_apply_apply a).symm))
  have key : ∀ {W'} (_ : ⨆ j, y.mem j = W') (φ : y ⟶ OpenFam.single.obj W'),
      (∀ a, φ.1 a = some (0 : Fin 1)) →
        IsCoCartesianEdge q (A.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
    rintro _ rfl φ hφ
    rw [show φ = y.toUnion hy from Subtype.ext (funext hφ)]
    exact hm y hy
  have hr (a : Fin x.card) (j : Fin y.card) :
      (if h : f.1 a = some (0 : Fin 1) then some (e ⟨a, h⟩) else none) = some j ↔
        a = (e.symm j).1 := by
    split_ifs with h
    · rw [Option.some_inj, ← e.eq_symm_apply, Subtype.ext_iff]
    · exact ⟨nofun, fun h' => absurd (h' ▸ (e.symm j).2) h⟩
  let r : x ⟶ y := ⟨fun a => if h : f.1 a = some (0 : Fin 1) then some (e ⟨a, h⟩) else none,
    fun a j h => (congrArg x.mem ((hr a j).1 h)).le,
    fun a a' j h h' hne => absurd (((hr a j).1 h).trans ((hr a' j).1 h').symm) hne⟩
  let g : y ⟶ OpenFam.single.obj W := ⟨fun _ => some (0 : Fin 1),
    fun j _ _ => hW ▸ le_iSup y.mem j, fun _ _ _ _ _ hne => hy hne⟩
  have hrg : r ≫ g = f := Subtype.ext (funext fun a => by
    show (r.1 a).bind (fun _ => some (0 : Fin 1)) = f.1 a
    rcases h : f.1 a with _ | i
    · rw [show r.1 a = none from dif_neg (h ▸ nofun)]
      rfl
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [show r.1 a = some (e ⟨a, h⟩) from dif_pos h]
      rfl)
  rw [← hrg]
  refine ComplementaryLemmas.isCoCartesianEdge_comp hq A (hA.2 _ ?_).2 (key hW g fun _ => rfl)
  exact OpenFam.isInertEdgeOver_of_keeps r
    (fun j => ⟨(e.symm j).1, (hr _ j).2 rfl, fun a h => (hr a j).1 h⟩)
    fun a j h => (congrArg x.mem ((hr a j).1 h)).symm

variable {n : ℕ} {L : Set (RnBox n)}

variable (L) in
/-- The families of boxes below a family of opens. -/
def boxesBelow (b : OpenFam (ULift.{u} (Fin n → ℝ))) :
    KanExtension.Below (BoxTuple.opensWith.{u} (BoxTuple.allIn L)) b ⥤
      CostructuredArrow (BoxTuple.toOpens.{u} L) b :=
  (CostructuredArrow.mapNatIso (BoxTuple.boxesOfCompIso (BoxTuple.allIn L)).symm).functor ⋙
    CostructuredArrow.pre (BoxTuple.boxesOf _) (BoxTuple.toOpens L) b

instance (b : OpenFam (ULift.{u} (Fin n → ℝ))) : (boxesBelow L b).IsEquivalence := by
  unfold boxesBelow
  infer_instance

variable {b : OpenFam (ULift.{u} (Fin n → ℝ))} {U : Opens (Fin n → ℝ)}
  (f : b ⟶ (BoxesIn.singleOpen.{u} n).obj U)

variable (L) in
/-- The boxes below a family of opens that go to one open. -/
def boxesTo : KanExtension.Below (BoxTuple.opensWith.{u} (BoxTuple.allIn L)) b ⥤
    BoxesIn (boxesInside L (U : Set (Fin n → ℝ))) :=
  boxesBelow L b ⋙ ActiveBoxes.sentBoxes f

variable (L) in
/-- The unions of these boxes, with the open itself at the apex. -/
def unionsTo : Join (KanExtension.Below (BoxTuple.opensWith.{u} (BoxTuple.allIn L)) b) (Fin 1) ⥤
    Opens (Fin n → ℝ) :=
  NerveCone.coneOfCocone (F := boxesTo L f ⋙ BoxesIn.spanFunctor _) (Y := U)
    { app := fun _ => homOfLE (BoxesIn.span_le U _)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

/-- A box that goes to the open lies in the union. -/
theorem mem_le_span (k : KanExtension.Below (BoxTuple.opensWith.{u} (BoxTuple.allIn L)) b)
    {a : Fin k.left.obj.card} (h : (k.hom ≫ f).1 a = some (0 : Fin 1)) :
    k.left.obj.mem a ≤ BoxesIn.liftOpens n (BoxesIn.span ((boxesTo L f).obj k)) := by
  let d := (CostructuredArrow.map f).obj ((boxesBelow L b).obj k)
  let j := (ActiveBoxes.sentEquiv d (0 : Fin 1)).symm ⟨a, h⟩
  intro y hy
  rw [← k.left.property.choose_spec.1 a] at hy
  refine Set.mem_iUnion.2 ⟨j, ?_⟩
  show y.down ∈ (d.left.obj.box (ActiveBoxes.sentEquiv d (0 : Fin 1) j).1).set
  rw [Equiv.apply_symm_apply]
  exact hy

/-- The union consists of the boxes that go to the open. -/
theorem span_le_iSup (k : KanExtension.Below (BoxTuple.opensWith.{u} (BoxTuple.allIn L)) b) :
    BoxesIn.liftOpens n (BoxesIn.span ((boxesTo L f).obj k)) ≤
      ⨆ a : {a // (k.hom ≫ f).1 a = some (0 : Fin 1)}, k.left.obj.mem a.1 := fun y hy => by
  let d := (CostructuredArrow.map f).obj ((boxesBelow L b).obj k)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
  refine Opens.mem_iSup.2 ⟨ActiveBoxes.sentEquiv d (0 : Fin 1) j, ?_⟩
  rw [← k.left.property.choose_spec.1]
  exact hj

/-- A diagram extended from boxes is a colimit over the boxes that go to an open, if the members
sent there cover it. -/
theorem isColimitCocone_unionsTo {Y : SSet.{u}} [SSet.Quasicategory Y]
    {G : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ Y}
    (hG : BoxesIn.IsExtendedFromBoxes L G) (hf : Covers f) : IsColimitCocone
      (NerveCone.cylinder _ ≫ nerveToLift (unionsTo L f) ≫ G) (Canon.valueAt G U) := by
  have : (boxesTo L f).IsRightAdjoint := @Functor.isRightAdjoint_comp _ _ _ _ _ _
    (boxesBelow L b) _ inferInstance (ActiveBoxes.isRightAdjoint_sentBoxes (L := L) hf)
  rw [cylinder_nerveToLift G (unionsTo L f) (boxesTo L f) (BoxesIn.spanFunctor _)
    (BoxesIn.span_le U) (fun _ => rfl) rfl]
  exact ((isCofinal_nerveToLift (boxesTo L f)).isColimitCocone_precomp_iff
    (Canon.ι₁_coneCylinder _ _ _)).2 (isColimitCocone_iff_isColimitCylinder.2 (hG U))

/-- The arrows of the cone over a family of opens. -/
theorem arrowsToApex_cone_left {Q : Type u} [Category.{0} Q] {Y : Q → Prop} {b : Q}
    (k : KanExtension.Below Y b) :
    (NerveCone.arrowsToApex (KanExtension.cone Y (ComposableArrows.mk₀ b))).app (.left k) = k.hom :=
  Category.comp_id k.hom

variable (L) in
/-- The arrows from a cone of boxes to the cone of its unions. -/
def toUnions : KanExtension.cone (BoxTuple.opensWith.{u} (BoxTuple.allIn L))
    (ComposableArrows.mk₀ b) ⟶ unionsTo L f ⋙ BoxesIn.singleOpen n where
  app z := ⟨((NerveCone.arrowsToApex (KanExtension.cone (BoxTuple.opensWith.{u} (BoxTuple.allIn L))
      (ComposableArrows.mk₀ b))).app z ≫ f).1, by
    refine ⟨fun a i h => ?_, fun a a' i => (_ ≫ f).2.2 a a' i⟩
    rcases z with k | j
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact mem_le_span f k ((congrFun (congrArg (fun ψ => (ψ ≫ f).1)
        (arrowsToApex_cone_left k)) a).symm.trans h)
    · exact (_ ≫ f).2.1 a i h⟩
  naturality z z' m := Subtype.ext (by
    have h := (NerveCone.arrowsToApex (KanExtension.cone (BoxTuple.opensWith.{u}
      (BoxTuple.allIn L)) (ComposableArrows.mk₀ b))).naturality m
    refine (congrArg Subtype.val ((Category.assoc _ _ f).symm.trans (congrArg (· ≫ f)
      (h.trans (Category.comp_id _))))).trans (funext fun a => ?_)
    exact (Option.bind_fun_some _).symm)

/-- The map `ρ^i` keeps the point `i` only. -/
theorem bind_rho_eq_some_iff {m : ℕ} (x : Option (Fin m)) (i : Fin m) (k : Fin 1) :
    x.bind (FinPtd.rho.{u} m i) = some k ↔ x = some i := by
  rcases x with _ | a
  · exact ⟨nofun, nofun⟩
  · show (if a = i then some (0 : Fin 1) else none) = some k ↔ some a = some i
    rw [Option.some_inj]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => congrArg some (Subsingleton.elim _ _)⟩
    · exact ⟨nofun, fun h' => absurd h' h⟩

/-- **Multiplicative algebras that are extended from boxes at each open** are left Kan extensions
from the families of boxes, relative to the families of opens. -/
theorem isColimitOver_cone_boxes {C : SymmetricMonoidalInfinityCategory.{u}}
    {A : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}
    (hA : IsOperadMap (OpenFam.proj _) C.proj A)
    (hm : ∀ (U : OpenFam (ULift.{u} (Fin n → ℝ)))
      (hU : Pairwise fun a a' => Disjoint (U.mem a : Set (ULift.{u} (Fin n → ℝ))) (U.mem a')),
      IsCoCartesianEdge C.proj (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (U.toUnion hU))))
    (hL : BoxesIn.IsExtendedFromBoxes L (BoxesIn.opensDiagram A hA.1))
    {X : SSet.{u}} {top : X ⟶ C.total} {p : X ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ)))}
    (sq : IsPullback top p C.proj (OpenFam.proj _))
    {E : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ X} (hE : E ≫ top = A) (hEp : E ≫ p = 𝟙 _)
    (b : OpenFam (ULift.{u} (Fin n → ℝ))) :
    NerveCone.IsColimitOver p (nerveMap (KanExtension.cone
      (BoxTuple.opensWith.{u} (BoxTuple.allIn L)) (ComposableArrows.mk₀ b)) ≫ E) := by
  have := C.isSymmetricMonoidal
  refine isColimitOver_of_points (g := OpenFam.index _) (γ := KanExtension.cone
    (BoxTuple.opensWith.{u} (BoxTuple.allIn L)) (ComposableArrows.mk₀ b)) sq
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hEp).trans (Category.comp_id _)))
    fun {c} φ i => ?_
  have hi (j : Fin b.card) (k : Fin 1) :
      (φ.1 j).bind (FinPtd.rho.{u} c.card i) = some k ↔ φ.1 j = some i :=
    bind_rho_eq_some_iff _ i k
  let U : Opens (Fin n → ℝ) :=
    (BoxesIn.liftOpens.{u} n).symm (⨆ j : {j // φ.1 j = some i}, b.mem j.1)
  have hU : BoxesIn.liftOpens.{u} n U = ⨆ j : {j // φ.1 j = some i}, b.mem j.1 :=
    OrderIso.apply_symm_apply _ _
  let f : b ⟶ (BoxesIn.singleOpen n).obj U := ⟨fun j => (φ.1 j).bind (FinPtd.rho.{u} c.card i),
    fun j k h => (le_iSup (fun j : {j // φ.1 j = some i} => b.mem j.1) ⟨j, (hi j k).1 h⟩).trans
      hU.ge, fun j j' k h h' hne => φ.2.2 j j' i ((hi j k).1 h) ((hi j' k).1 h') hne⟩
  refine ⟨nerveToLift (unionsTo L f) ≫ BoxesIn.opensDiagram A hA.1,
    ⟨nerveHomotopy (toUnions L f) ≫ A, ?_, ?_, ?_, fun z => ?_⟩, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hA.1).trans
      ((nerveHomotopy_whiskerRight (toUnions L f) (OpenFam.index _)).trans
        (nerveHomotopy_congr rfl ?_ fun z => ?_)))
    · refine CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq ?_
      rfl
    · rcases z with k | j <;> exact HEq.rfl
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A) (ι₀_nerveHomotopy _)).trans ?_)
    exact (congrArg (nerveMap _ ≫ ·) hE.symm).trans (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A) (ι₁_nerveHomotopy _)).trans ?_)
    rfl
  · obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
    refine isCoCartesianEdge_of_le_iSup C.isSymmetricMonoidal.isCoCartesianFibration.1 hA hm _ ?_
    rcases z with k | j
    · exact (span_le_iSup f k).trans (iSup_le fun a => le_iSup_of_le (ι := {a // _})
        ⟨a.1, (congrFun (congrArg (fun ψ => (ψ ≫ f).1) (arrowsToApex_cone_left k)) a.1).trans a.2⟩
        le_rfl)
    · exact hU.le.trans (iSup_le fun a => le_iSup_of_le (ι := {a // _}) ⟨a.1, (hi a.1 0).2 a.2⟩
        le_rfl)
  · refine isColimitCocone_unionsTo f hL fun k y hy => ?_
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU.le hy)
    exact Set.mem_iUnion.2 ⟨⟨j.1, (hi j.1 k).2 j.2⟩, hj⟩

end FactorizationHomology
