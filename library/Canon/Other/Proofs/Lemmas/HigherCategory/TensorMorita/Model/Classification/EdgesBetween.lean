import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TrianglesOverObject
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Vertices

/-!
# Families of edges between two objects

For two objects of a simplicial space, the maps out of the product of the interval with a shape
which are constant at them on the two ends. In a discretely fibrant Segal space their spaces do
not change with a simplex as shape: a square of edges between the two objects is two triangles
over identities glued along the diagonal.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}} (x y : (X _⦋0⦌) _⦋0⦌)

private theorem eq_of_mem_boundary {p : SimplexCategoryᵒᵖ} {f : (Δ[1] : SSet.{u}).obj p}
    (hf : f ∈ (∂Δ[1] : SSet.Subcomplex.{u} _).obj p) (i : Fin (p.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom f i = SSet.stdSimplex.asOrderHom f 0 := by
  by_contra hne
  refine hf fun j ↦ ?_
  have : ∀ a b j : Fin 2, a ≠ b → j = a ∨ j = b := by decide
  rcases this _ _ j hne with h | h
  · exact ⟨i, h.symm⟩
  · exact ⟨0, h.symm⟩

/-- The two objects, as a map out of the ends of the interval. -/
def endsMap : ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) ⟶ X.levelVertices where
  app p := ↾fun f ↦ X.levelVertices.map (SimplexCategory.const p.unop ⦋0⦌ 0).op
    (![x, y] (SSet.stdSimplex.asOrderHom f.1 0))
  naturality p q g := ConcreteCategory.hom_ext _ _ fun f ↦ by
    refine Eq.trans ?_ (X.levelVertices.map_comp_apply _ g _)
    exact congrArg₂ (fun (u : op ⦋0⦌ ⟶ q) i ↦ X.levelVertices.map u (![x, y] i))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) (eq_of_mem_boundary f.2 _)

/-- The point of the ends constant at the two objects. -/
noncomputable def endsPoint (A : SSet.{u}) :
    (mapSpace (discreteSpace (((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) ⊗ A)) X) _⦋0⦌ :=
  mapPoint (fst _ _ ≫ endsMap x y)

/-- The maps out of the product of the interval and a shape constant at the two objects on the
ends. -/
noncomputable def endsFixed (A : SSet.{u}) :
    (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ A)) X).Subcomplex :=
  (SSet.Subcomplex.ofSimplex (endsPoint x y A)).preimage
    (mapSpace.precomp (discreteSpaceMap ((∂Δ[1] : SSet.Subcomplex.{u} _).ι ▷ A)) X)

private theorem mem_ofSimplex_iff {S : SSet.{u}} (s : S _⦋0⦌) {l : SimplexCategoryᵒᵖ}
    (σ : S.obj l) : σ ∈ (SSet.Subcomplex.ofSimplex s).obj l ↔
      σ = S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact congrArg (fun g : l.unop ⟶ ⦋0⦌ ↦ S.map g.op s) (Subsingleton.elim _ _)
  · exact fun h ↦ ⟨SimplexCategory.const _ _ 0, h.symm⟩

/-- The point constant at an object. -/
noncomputable abbrev constPoint (z : (X _⦋0⦌) _⦋0⦌) (A : SSet.{u}) :
    (mapSpace (discreteSpace A) X) _⦋0⦌ :=
  mapPoint (SSet.const (X := A) (Y := X.levelVertices) z)

/-- Being constant on the ends is being constant at each time. -/
theorem mem_endsFixed_iff {A : SSet.{u}} {l : SimplexCategoryᵒᵖ}
    (φ : (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ A)) X).obj l) :
    φ ∈ (endsFixed x y A).obj l ↔ ∀ t : Fin 2,
      (mapSpace.precomp (discreteSpaceMap (SSet.atTime t A)) X).app l φ ∈
        (SSet.Subcomplex.ofSimplex (constPoint (![x, y] t) A)).obj l := by
  constructor
  · intro h t
    obtain ⟨g, hg⟩ := h
    let c : A ⟶ ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) ⊗ A :=
      lift (SSet.const ⟨SSet.stdSimplex.obj₀Equiv.symm t,
        (SSet.boundary_obj_eq_univ 0 1).symm ▸ trivial⟩) (𝟙 A)
    have hu : c ≫ fst _ _ ≫ endsMap x y =
        SSet.const (X := A) (Y := X.levelVertices) (![x, y] t) := by
      refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_
      rfl
    refine ⟨g, ?_⟩
    rw [constPoint, ← hu, ← precomp_mapPoint, ← NatTrans.naturality_apply]
    exact congrArg ((mapSpace.precomp (discreteSpaceMap c) X).app l) hg
  · intro h
    refine (mem_ofSimplex_iff _ _).2 (NatTrans.ext (funext fun p ↦ SSet.hom_ext fun q ↦
      ConcreteCategory.hom_ext _ _ ?_))
    rintro ⟨⟨⟨f, hf⟩, a⟩, s⟩
    have hf' : f = (Δ[1] : SSet.{u}).map (SimplexCategory.const p.unop ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (SSet.stdSimplex.asOrderHom f 0)) :=
      SSet.stdSimplex.ext _ _ fun i ↦ eq_of_mem_boundary hf i
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((mem_ofSimplex_iff _ _).1 (h (SSet.stdSimplex.asOrderHom f 0))) p) q)
        (show A.obj p × (SSet.stdSimplex.{u}.obj l.unop).obj q from (a, s))
    change (φ.app p).app q ((f, a), s) = _
    exact (congrArg (fun f ↦ (φ.app p).app q ((f, a), s)) hf').trans e

variable {x y}

/-- Restriction of such maps along a map of shapes. -/
noncomputable def endsFixedRestrict {A B : SSet.{u}} (g : A ⟶ B) :
    (endsFixed x y B : SSet.{u}) ⟶ (endsFixed x y A : SSet.{u}) :=
  SSet.Subcomplex.lift
    ((endsFixed x y B).ι ≫ mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ g)) X) (by
      rintro l _ ⟨⟨φ, f, hf⟩, rfl⟩
      let D : SSet.{u} := ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})
      refine ⟨f, Eq.trans ?_ (congrArg ((mapSpace.precomp (discreteSpaceMap (D ◁ g)) X).app l) hf)⟩
      exact (NatTrans.naturality_apply (mapSpace.precomp (discreteSpaceMap (D ◁ g)) X) f
        (endsPoint x y B)).symm)

@[reassoc (attr := simp)]
theorem endsFixedRestrict_ι {A B : SSet.{u}} (g : A ⟶ B) :
    endsFixedRestrict (x := x) (y := y) g ≫ (endsFixed x y A).ι =
      (endsFixed x y B).ι ≫ mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ g)) X :=
  rfl

/-- Restriction is functorial. -/
theorem endsFixedRestrict_comp {A B C : SSet.{u}} (g : A ⟶ B) (g' : B ⟶ C) :
    endsFixedRestrict (x := x) (y := y) (g ≫ g') = endsFixedRestrict g' ≫ endsFixedRestrict g := by
  rw [← cancel_mono (endsFixed x y A).ι, Category.assoc, endsFixedRestrict_ι, endsFixedRestrict_ι,
    endsFixedRestrict_ι_assoc, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
    MonoidalCategory.whiskerLeft_comp]

/-- Restriction along the identity is the identity. -/
theorem endsFixedRestrict_id (A : SSet.{u}) :
    endsFixedRestrict (x := x) (y := y) (𝟙 A) = 𝟙 _ := by
  rw [← cancel_mono (endsFixed x y A).ι, endsFixedRestrict_ι, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, show discreteSpaceMap (𝟙 ((Δ[1] : SSet.{u}) ⊗ A)) = 𝟙 _ from
      Functor.whiskerRight_id' _]
  rfl

instance {A B : SSet.{u}} (g : A ⟶ B) [IsIso g] :
    IsIso (endsFixedRestrict (x := x) (y := y) g) :=
  ⟨endsFixedRestrict (inv g), by
    rw [← endsFixedRestrict_comp, IsIso.inv_hom_id, endsFixedRestrict_id], by
    rw [← endsFixedRestrict_comp, IsIso.hom_inv_id, endsFixedRestrict_id]⟩

/-- Maps out of a union of shapes are compatible pairs. -/
theorem isPullback_endsFixed {P Q R S : SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S}
    {d : R ⟶ S} (sq : IsPushout a b c d) :
    IsPullback (endsFixedRestrict (x := x) (y := y) c) (endsFixedRestrict d)
      (endsFixedRestrict a) (endsFixedRestrict b) := by
  have pP := mapSpace.isPullback_precomp
    (isPushout_discreteSpaceMap (sq.map (tensorLeft (Δ[1] : SSet.{u})))) X
  have pA := mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq) X
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← endsFixedRestrict_comp,
      ← endsFixedRestrict_comp, sq.w]
  · intro s t h
    exact Subtype.ext (((Types.isPullback_iff _ _ _ _).1
      (pP.map ((evaluation _ _).obj l))).2.1 _ _
        ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩)
  · intro s t h
    obtain ⟨φ, hs, ht⟩ := ((Types.isPullback_iff _ _ _ _).1 (pP.map ((evaluation _ _).obj l))).2.2
      s.1 t.1 (congrArg Subtype.val h)
    refine ⟨⟨φ, (mem_endsFixed_iff x y φ).2 fun i ↦ (mem_ofSimplex_iff _ _).2 ?_⟩,
      Subtype.ext hs, Subtype.ext ht⟩
    have key : ∀ {U : SSet.{u}} (g : U ⟶ S) (r : (endsFixed x y U : SSet.{u}).obj l),
        (mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ g)) X).app l φ = r.1 →
        (mapSpace.precomp (discreteSpaceMap g) X).app l
          ((mapSpace.precomp (discreteSpaceMap (SSet.atTime i S)) X).app l φ) =
        (mapSpace.precomp (discreteSpaceMap g) X).app l
          ((mapSpace (discreteSpace S) X).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
            (constPoint (![x, y] i) S)) := fun {U} g r hr ↦ by
      have hn : mapSpace.precomp (discreteSpaceMap (SSet.atTime i S)) X ≫
          mapSpace.precomp (discreteSpaceMap g) X =
          mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ g)) X ≫
            mapSpace.precomp (discreteSpaceMap (SSet.atTime i U)) X := by
        rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
          ← Functor.whiskerRight_comp]
        rfl
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hn l) φ).trans ?_
      refine (congrArg ((mapSpace.precomp (discreteSpaceMap (SSet.atTime i U))
          X).app l) hr).trans ?_
      refine ((mem_ofSimplex_iff _ _).1 ((mem_endsFixed_iff x y r.1).1 r.2 i)).trans ?_
      rw [NatTrans.naturality_apply, constPoint, constPoint, precomp_mapPoint, SSet.comp_const]
    exact ((Types.isPullback_iff _ _ _ _).1 (pA.map ((evaluation _ _).obj l))).2.1 _ _
      ⟨key c s hs, key d t ht⟩

variable (hF : X.IsDiscretelyFibrant)

include hF

/-- The space of such maps is a Kan complex. -/
theorem kanComplex_endsFixed (A : SSet.{u}) : SSet.KanComplex (endsFixed x y A : SSet.{u}) := by
  have : Mono ((∂Δ[1] : SSet.Subcomplex.{u} _).ι ▷ A) :=
    ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono (∂Δ[1] : SSet.Subcomplex.{u} _).ι).1 (by simpa using w =≫ fst _ _))
      (by simpa using w =≫ snd _ _)⟩
  have := hF _ this
  exact kanComplex_preimage_ofSimplex _ _

/-- Restriction along a map of shapes is a weak equivalence if restriction along its products
with the interval and with its ends is. -/
theorem isWeakEquivalence_endsFixedRestrict {A B : SSet.{u}} (g : A ⟶ B)
    (h₁ : IsWeakEquivalence (mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ g)) X))
    (h₂ : IsWeakEquivalence (mapSpace.precomp
      (discreteSpaceMap (((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) ◁ g)) X)) :
    IsWeakEquivalence (endsFixedRestrict (x := x) (y := y) g) := by
  let D := (∂Δ[1] : SSet.Subcomplex.{u} _)
  have hm : ∀ C : SSet.{u}, Mono (D.ι ▷ C) := fun C ↦
    ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono D.ι).1 (by simpa using w =≫ fst _ _)) (by simpa using w =≫ snd _ _)⟩
  have := hF _ (hm A)
  have := hF _ (hm B)
  have := hF.kanComplex_mapSpace ((D : SSet.{u}) ⊗ A)
  have := hF.kanComplex_mapSpace ((D : SSet.{u}) ⊗ B)
  have := kanComplex_point
  have w₂ : SSet.const (endsPoint x y B) ≫
      mapSpace.precomp (discreteSpaceMap ((D : SSet.{u}) ◁ g)) X =
      𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (endsPoint x y A) := by
    rw [Category.id_comp, SSet.const_comp]
    rfl
  have w₁ : mapSpace.precomp (discreteSpaceMap (D.ι ▷ B)) X ≫
      mapSpace.precomp (discreteSpaceMap ((D : SSet.{u}) ◁ g)) X =
      mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ g)) X ≫
        mapSpace.precomp (discreteSpaceMap (D.ι ▷ A)) X := by
    rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
      ← Functor.whiskerRight_comp, whisker_exchange]
  have h := IsWeakEquivalence.pullback_map w₁ w₂ h₁ (IsWeakEquivalence.id _) h₂
  have pA : IsPullback (endsFixed x y A).ι (SSet.stdSimplex.isTerminalObj₀.from _)
      (mapSpace.precomp (discreteSpaceMap (D.ι ▷ A)) X) (SSet.const (endsPoint x y A)) :=
    isPullback_preimage_ofSimplex _ _
  have pB : IsPullback (endsFixed x y B).ι (SSet.stdSimplex.isTerminalObj₀.from _)
      (mapSpace.precomp (discreteSpaceMap (D.ι ▷ B)) X) (SSet.const (endsPoint x y B)) :=
    isPullback_preimage_ofSimplex _ _
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso pA.isoPullback.hom)).1 ?_
  have e : endsFixedRestrict g ≫ pA.isoPullback.hom =
      pB.isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ w₁ w₂ := by
    apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
      pullback.lift_fst, pullback.lift_snd]
    · exact endsFixedRestrict_ι g
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp h

/-- Restriction to a subcomplex is a Kan fibration. -/
theorem fibration_endsFixedRestrict {B : SSet.{u}} (C : B.Subcomplex) :
    Fibration (endsFixedRestrict (x := x) (y := y) C.ι) := by
  let D := (∂Δ[1] : SSet.Subcomplex.{u} _)
  let U := D.unionProd C
  have pb := mapSpace.isPullback_precomp
    (isPushout_discreteSpaceMap (SSet.Subcomplex.unionProd.isPushout D C)) X
  have hpt : ∀ A : SSet.{u}, (endsFixed x y A).ι ≫
      mapSpace.precomp (discreteSpaceMap (D.ι ▷ A)) X =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (endsPoint x y A) := fun A ↦
    (isPullback_preimage_ofSimplex (mapSpace.precomp (discreteSpaceMap (D.ι ▷ A)) X)
      (endsPoint x y A)).w
  let q := mapSpace.precomp (discreteSpaceMap U.ι) X
  have : Fibration q := hF U.ι inferInstance
  refine (SSet.modelCategoryQuillen.fibration_iff _).2 fun A A' i hi ↦ ⟨fun {u v} w ↦ ?_⟩
  let a := v ≫ (endsFixed x y (C : SSet.{u})).ι
  let b := SSet.stdSimplex.isTerminalObj₀.from A' ≫ SSet.const (endsPoint x y B)
  have hab : b ≫ mapSpace.precomp (discreteSpaceMap ((D : SSet.{u}) ◁ C.ι)) X =
      a ≫ mapSpace.precomp (discreteSpaceMap (D.ι ▷ (C : SSet.{u}))) X := by
    rw [Category.assoc, Category.assoc, hpt, SSet.const_comp, ← Category.assoc v]
    congr 1
  have sq : CommSq (u ≫ (endsFixed x y B).ι) i q (pb.lift a b hab.symm) := ⟨by
    refine pb.hom_ext ?_ ?_
    · simp only [Category.assoc, IsPullback.lift_fst, q, ← mapSpace.precomp_comp,
        ← Functor.whiskerRight_comp, U, SSet.Subcomplex.unionProd.ι₁_ι]
      exact (congrArg (· ≫ (endsFixed x y (C : SSet.{u})).ι) w.w).trans (Category.assoc _ _ _)
    · simp only [Category.assoc, IsPullback.lift_snd, q, ← mapSpace.precomp_comp,
        ← Functor.whiskerRight_comp, U, SSet.Subcomplex.unionProd.ι₂_ι]
      rw [hpt, ← Category.assoc, ← Category.assoc]
      congr 1⟩
  have := (SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance i hi
  have hl : sq.lift ≫ mapSpace.precomp (discreteSpaceMap (D.ι ▷ B)) X = b := by
    have := congrArg (· ≫ mapSpace.precomp (discreteSpaceMap
      (SSet.Subcomplex.unionProd.ι₂ D C)) X) sq.fac_right
    simpa only [Category.assoc, IsPullback.lift_snd, q, ← mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, U, SSet.Subcomplex.unionProd.ι₂_ι] using this
  let L := (isPullback_preimage_ofSimplex (mapSpace.precomp (discreteSpaceMap (D.ι ▷ B)) X)
    (endsPoint x y B)).lift sq.lift (SSet.stdSimplex.isTerminalObj₀.from A') hl
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · rw [← cancel_mono (endsFixed x y B).ι]
    exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans
      sq.fac_left)
  · rw [← cancel_mono (endsFixed x y (C : SSet.{u})).ι]
    refine (Category.assoc _ _ _).trans
      ((congrArg (L ≫ ·) (endsFixedRestrict_ι C.ι)).trans ((Category.assoc _ _ _).symm.trans ?_))
    have := congrArg (· ≫ mapSpace.precomp (discreteSpaceMap
      (SSet.Subcomplex.unionProd.ι₁ D C)) X) sq.fac_right
    simp only [Category.assoc, IsPullback.lift_fst, q, ← mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, U, SSet.Subcomplex.unionProd.ι₁_ι] at this
    exact (congrArg (· ≫ mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ C.ι)) X)
      (IsPullback.lift_fst _ _ _ _)).trans this

omit hF

/-- The value of a map out of the interval times a point. -/
noncomputable abbrev edgeValue (X : SimplicialSpace.{u}) :
    mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}))) X ⟶ X _⦋1⦌ :=
  mapSpace.precomp (discreteSpaceMap intervalTensorIso.hom) X ≫ (evalStd ⦋1⦌ X).hom

variable (x y) in
/-- The edges between two objects. -/
abbrev edgesBetween : (X _⦋1⦌).Subcomplex :=
  (SSet.Subcomplex.ofSimplex x).preimage (X.face₁ 1) ⊓
    (SSet.Subcomplex.ofSimplex y).preimage (X.face₁ 0)

private theorem mem_ofSimplex_evalStd {a : SimplexCategory} (z : (X _⦋0⦌) _⦋0⦌)
    {l : SimplexCategoryᵒᵖ} (φ : (mapSpace (discreteSpace (SSet.stdSimplex.obj a)) X).obj l) :
    φ ∈ (SSet.Subcomplex.ofSimplex (constPoint z (SSet.stdSimplex.obj a))).obj l ↔
      (evalStd a X).hom.app l φ ∈ (SSet.Subcomplex.ofSimplex (X := X.obj (op a))
        (X.levelVertices.map (SimplexCategory.const a ⦋0⦌ 0).op z)).obj l := by
  have e : (evalStd a X).hom.app _ (constPoint z (SSet.stdSimplex.obj a)) =
      X.levelVertices.map (SimplexCategory.const a ⦋0⦌ 0).op z :=
    (evalStd_app_mapPoint a _).trans (congrArg (fun f : a ⟶ ⦋0⦌ ↦ X.levelVertices.map f.op z)
      (Subsingleton.elim _ _))
  rw [mem_ofSimplex_iff, mem_ofSimplex_iff, ← e,
    ← NatTrans.naturality_apply (evalStd a X).hom]
  exact ((isIso_iff_bijective _).1 (inferInstance : IsIso ((evalStd a X).hom.app l))).1.eq_iff.symm

private theorem evalStd_precomp {a b : SimplexCategory} (f : a ⟶ b) {l : SimplexCategoryᵒᵖ}
    (ψ : (mapSpace (discreteSpace (SSet.stdSimplex.obj b)) X).obj l) :
    (evalStd a X).hom.app l
        ((mapSpace.precomp (discreteSpaceMap (SSet.stdSimplex.map f)) X).app l ψ)
      = (X.map f.op).app l ((evalStd b X).hom.app l ψ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (evalStd_naturality f X) l) ψ

/-- Maps out of the interval times a point with constant ends are the edges between the
objects. -/
theorem edgeValue_mem_iff {l : SimplexCategoryᵒᵖ}
    (φ : (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}))) X).obj l) :
    φ ∈ (endsFixed x y (Δ[0] : SSet.{u})).obj l ↔
      (edgeValue X).app l φ ∈ (edgesBetween x y).obj l := by
  have e : ∀ (t : Fin 2) (i : Fin 2), i = 1 - t →
      SSet.atTime t (Δ[0] : SSet.{u}) =
        SSet.stdSimplex.map (SimplexCategory.δ i) ≫ intervalTensorIso.hom := by
    intro t i hi
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
    subst hi
    fin_cases t <;> simp only [intervalTensorIso, CartesianMonoidalCategory.lift_fst,
      Category.comp_id]
    · exact (SSet.stdSimplex.δ_one_eq_const).symm
    · exact (SSet.stdSimplex.δ_zero_eq_const).symm
  have h₀ : X.levelVertices.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      X.levelVertices.map_id_apply]
  have h₁ : X.levelVertices.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      X.levelVertices.map_id_apply]
  rw [mem_endsFixed_iff, Fin.forall_fin_two, mem_ofSimplex_evalStd, mem_ofSimplex_evalStd,
    e 0 1 rfl, e 1 0 rfl]
  simp only [Functor.whiskerRight_comp, mapSpace.precomp_comp, NatTrans.comp_app,
    ConcreteCategory.comp_apply, evalStd_precomp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h₀, h₁]
  rfl

/-- The first triangle of the square. -/
private noncomputable abbrev firstTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
    (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))

/-- The last triangle of the square. -/
private noncomputable abbrev lastTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
    (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))

private noncomputable abbrev triangleValue (X : SimplicialSpace.{u})
    (τ : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
    mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) X ⟶ X _⦋2⦌ :=
  mapSpace.precomp (discreteSpaceMap τ) X ≫ (evalStd ⦋2⦌ X).hom

private theorem isPullback_triangleValue (X : SimplicialSpace.{u}) :
    IsPullback (triangleValue X firstTriangle) (triangleValue X lastTriangle)
      (X.face₂ 1) (X.face₂ 1) :=
  (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap isPushout_squareTriangles) X).of_iso
    (Iso.refl _) (evalStd ⦋2⦌ X) (evalStd ⦋2⦌ X) (evalStd ⦋1⦌ X) (by simp)
    (by simp) (evalStd_naturality _ X) (evalStd_naturality _ X)

private theorem atTime_interval :
    SSet.atTime 0 (Δ[1] : SSet.{u}) =
        SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ firstTriangle ∧
      SSet.atTime 1 (Δ[1] : SSet.{u}) =
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ lastTriangle := by
  constructor <;> refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd] <;>
    refine SSet.yonedaEquiv.injective ?_ <;> decide

private theorem mem_endsFixed_interval_iff {l : SimplexCategoryᵒᵖ}
    (φ : (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))) X).obj l) :
    φ ∈ (endsFixed x y (Δ[1] : SSet.{u})).obj l ↔
      (triangleValue X firstTriangle).app l φ ∈
          ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ x)).preimage (X.face₂ 2)).obj l ∧
        (triangleValue X lastTriangle).app l φ ∈
          ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ y)).preimage (X.face₂ 0)).obj l := by
  rw [mem_endsFixed_iff, Fin.forall_fin_two, mem_ofSimplex_evalStd, mem_ofSimplex_evalStd,
    atTime_interval.1, atTime_interval.2,
    Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ (0 : Fin 1))]
  simp only [Functor.whiskerRight_comp, mapSpace.precomp_comp, NatTrans.comp_app,
    ConcreteCategory.comp_apply, evalStd_precomp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- The long edge of a triangle over an identity at the start starts there. -/
private theorem longEdge_mem_first {l : SimplexCategoryᵒᵖ} (σ : (X _⦋2⦌).obj l)
    (h : σ ∈ ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ x)).preimage (X.face₂ 2)).obj l) :
    (X.face₂ 1).app l σ ∈ ((SSet.Subcomplex.ofSimplex x).preimage (X.face₁ 1)).obj l := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  change (X _⦋0⦌).map g x = (X.face₂ 1 ≫ X.face₁ 1).app l σ
  rw [← δ_two_δ_one]
  exact (congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_one _) x).symm).trans
    ((NatTrans.naturality_apply (X.face₁ 1) g _).symm.trans
      (congrArg ((X.face₁ 1).app l) hg))

/-- The long edge of a triangle over an identity at the end ends there. -/
private theorem longEdge_mem_last {l : SimplexCategoryᵒᵖ} (σ : (X _⦋2⦌).obj l)
    (h : σ ∈ ((SSet.Subcomplex.ofSimplex (X.deg₀.app _ y)).preimage (X.face₂ 0)).obj l) :
    (X.face₂ 1).app l σ ∈ ((SSet.Subcomplex.ofSimplex y).preimage (X.face₁ 0)).obj l := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  change (X _⦋0⦌).map g y = (X.face₂ 1 ≫ X.face₁ 0).app l σ
  rw [δ_one_δ_zero]
  exact (congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app σ_δ_zero _) y).symm).trans
    ((NatTrans.naturality_apply (X.face₁ 0) g _).symm.trans
      (congrArg ((X.face₁ 0).app l) hg))

/-- A trivial fibration of preimages restricts to one over a smaller subcomplex. -/
private theorem rlp_inf {S T : SSet.{u}} (f : T ⟶ S) (H K : S.Subcomplex) (G : T.Subcomplex)
    (hHK : H ≤ K) (ψ : (G : SSet.{u}) ⟶ (K : SSet.{u})) (hψ : ψ ≫ K.ι = G.ι ≫ f)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (ρ : ((H.preimage f ⊓ G : T.Subcomplex) : SSet.{u}) ⟶ (H : SSet.{u}))
    (hρ : ρ ≫ H.ι = (H.preimage f ⊓ G).ι ≫ f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ρ := by
  refine MorphismProperty.of_isPullback
    (f' := SSet.Subcomplex.homOfLE (inf_le_right : H.preimage f ⊓ G ≤ G))
    (f := SSet.Subcomplex.homOfLE hHK) ?_ h
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun s t h ↦ Subtype.ext (congrArg Subtype.val h.1 :), fun s t h' ↦ ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ l) _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hρ l) s).symm)
  · have e : f.app l s.1 = t.1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ l) s).symm.trans
        (congrArg Subtype.val h')
    exact ⟨⟨s.1, (congrArg (· ∈ H.obj l) e).mpr t.2, s.2⟩, rfl, Subtype.ext
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hρ l) _).trans e)⟩

private theorem val_eq {S T : SSet.{u}} {A : T.Subcomplex} {a : S ⟶ (A : SSet.{u})} {c : S ⟶ T}
    (h : a ≫ A.ι = c) (l : SimplexCategoryᵒᵖ) (s : S.obj l) :
    (a.app l s).1 = c.app l s := by
  subst h
  rfl

/-- The value at a point identifies the families of edges over a point with the edges. -/
private theorem isIso_edgeValue
    (ev : (endsFixed x y (Δ[0] : SSet.{u}) : SSet.{u}) ⟶ (edgesBetween x y : SSet.{u}))
    (hev : ev ≫ (edgesBetween x y).ι = (endsFixed x y (Δ[0] : SSet.{u})).ι ≫ edgeValue X) :
    IsIso ev := by
  have hb : ∀ l, Function.Bijective ((edgeValue X).app l) := fun l ↦
    have : IsIso (mapSpace.precomp (discreteSpaceMap intervalTensorIso.hom) X) :=
      ⟨mapSpace.precomp (discreteSpaceMap intervalTensorIso.inv) X,
        by rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp,
        by rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]; simp⟩
    (isIso_iff_bijective _).1 inferInstance
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  have hv : ∀ s : (endsFixed x y (Δ[0] : SSet.{u}) : SSet.{u}).obj l,
      (ev.app l s).1 = (edgeValue X).app l s.1 := fun s ↦
    val_eq hev l s
  refine (isIso_iff_bijective _).2
    ⟨fun s t h ↦ Subtype.ext ((hb l).1 ((hv s).symm.trans
      ((congrArg Subtype.val h).trans (hv t)))), fun e ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := (hb l).2 e.1
  exact ⟨⟨φ, (edgeValue_mem_iff φ).2 ((congrArg (· ∈ (edgesBetween x y).obj l) hφ).mpr
      e.2)⟩, Subtype.ext
    ((hv _).trans hφ)⟩

/-- A fibre product restricts to subcomplexes. -/
private theorem isPullback_of_subcomplexes {P A B C : SSet.{u}} {p₁ : P ⟶ A} {p₀ : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (pb : IsPullback p₁ p₀ f g) {E : P.Subcomplex} {G₁ : A.Subcomplex}
    {G₀ : B.Subcomplex} {H : C.Subcomplex} {q₁ : (E : SSet.{u}) ⟶ (G₁ : SSet.{u})}
    {q₀ : (E : SSet.{u}) ⟶ (G₀ : SSet.{u})} {ρ₁ : (G₁ : SSet.{u}) ⟶ (H : SSet.{u})}
    {ρ₀ : (G₀ : SSet.{u}) ⟶ (H : SSet.{u})} (hq₁ : q₁ ≫ G₁.ι = E.ι ≫ p₁)
    (hq₀ : q₀ ≫ G₀.ι = E.ι ≫ p₀) (hρ₁ : ρ₁ ≫ H.ι = G₁.ι ≫ f) (hρ₀ : ρ₀ ≫ H.ι = G₀.ι ≫ g)
    (hE : ∀ {l} (φ : P.obj l), p₁.app l φ ∈ G₁.obj l → p₀.app l φ ∈ G₀.obj l → φ ∈ E.obj l) :
    IsPullback q₁ q₀ ρ₁ ρ₀ := by
  have w : q₁ ≫ ρ₁ = q₀ ≫ ρ₀ := by
    rw [← cancel_mono H.ι, Category.assoc, Category.assoc, hρ₁, hρ₀, reassoc_of% hq₁,
      reassoc_of% hq₀, pb.w]
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w l, ?_, ?_⟩
  · intro s t h
    refine Subtype.ext (((Types.isPullback_iff _ _ _ _).1
      (pb.map ((evaluation _ _).obj l))).2.1 _ _ ⟨?_, ?_⟩)
    · exact (val_eq hq₁ l s).symm.trans
        ((congrArg Subtype.val h.1).trans (val_eq hq₁ l t))
    · exact (val_eq hq₀ l s).symm.trans
        ((congrArg Subtype.val h.2).trans (val_eq hq₀ l t))
  · intro s t h
    have h' : f.app l s.1 = g.app l t.1 :=
      (val_eq hρ₁ l s).symm.trans
        ((congrArg Subtype.val h).trans (val_eq hρ₀ l t))
    obtain ⟨φ, hs, ht⟩ := ((Types.isPullback_iff _ _ _ _).1
      (pb.map ((evaluation _ _).obj l))).2.2 s.1 t.1 h'
    let e : (E : SSet.{u}).obj l :=
      ⟨φ, hE φ ((congrArg (· ∈ G₁.obj l) hs).mpr s.2) ((congrArg (· ∈ G₀.obj l) ht).mpr t.2)⟩
    exact ⟨e, Subtype.ext ((val_eq hq₁ l e).trans hs),
      Subtype.ext ((val_eq hq₀ l e).trans ht)⟩

/-- The diagonal of a square over identities is an edge between the objects. -/
private theorem diagonal_mem {l : SimplexCategoryᵒᵖ}
    (φ : (endsFixed x y (Δ[1] : SSet.{u}) : SSet.{u}).obj l) :
    (X.face₂ 1).app l ((triangleValue X firstTriangle).app l φ.1) ∈
        (edgesBetween x y).obj l ∧
      (X.face₂ 1).app l ((triangleValue X lastTriangle).app l φ.1) ∈
        (edgesBetween x y).obj l := by
  have h := (mem_endsFixed_interval_iff φ.1).1 φ.2
  have e : (X.face₂ 1).app l ((triangleValue X firstTriangle).app l φ.1) =
      (X.face₂ 1).app l ((triangleValue X lastTriangle).app l φ.1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_triangleValue X).w l) φ.1
  have h₁ := longEdge_mem_first _ h.1
  have h₀ := longEdge_mem_last _ h.2
  exact ⟨⟨h₁, e.symm ▸ h₀⟩, ⟨e ▸ h₁, h₀⟩⟩

variable (hX : X.IsSegalSpace)

include hF hX

/-- Squares of edges between two objects restrict to their diagonals by a weak equivalence. -/
private theorem isWeakEquivalence_diagonal
    (d : (endsFixed x y (Δ[1] : SSet.{u}) : SSet.{u}) ⟶ (edgesBetween x y : SSet.{u}))
    (hd' : d ≫ (edgesBetween x y).ι = (endsFixed x y (Δ[1] : SSet.{u})).ι ≫
      triangleValue X firstTriangle ≫ X.face₂ 1) :
    IsWeakEquivalence d := by
  have hS := hF.isStrictSegal hX
  let H := edgesBetween x y
  let T₁ := (SSet.Subcomplex.ofSimplex (X.deg₀.app _ x)).preimage (X.face₂ 2)
  let T₀ := (SSet.Subcomplex.ofSimplex (X.deg₀.app _ y)).preimage (X.face₂ 0)
  let p₁ := triangleValue X firstTriangle
  let p₀ := triangleValue X lastTriangle
  have pb : IsPullback p₁ p₀ (X.face₂ 1) (X.face₂ 1) := isPullback_triangleValue X
  let G₁ := (H.preimage (X.face₂ 1)) ⊓ T₁
  let G₀ := (H.preimage (X.face₂ 1)) ⊓ T₀
  let ρ₁ : (G₁ : SSet.{u}) ⟶ (H : SSet.{u}) := SSet.Subcomplex.lift (G₁.ι ≫ X.face₂ 1)
    (by rintro l _ ⟨σ, rfl⟩; exact σ.2.1)
  let ρ₀ : (G₀ : SSet.{u}) ⟶ (H : SSet.{u}) := SSet.Subcomplex.lift (G₀.ι ≫ X.face₂ 1)
    (by rintro l _ ⟨σ, rfl⟩; exact σ.2.1)
  have hρ₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp ρ₁ :=
    rlp_inf (X.face₂ 1) H _ T₁ inf_le_left
      (SSet.Subcomplex.lift (T₁.ι ≫ X.face₂ 1)
        (by rintro l _ ⟨σ, rfl⟩; exact longEdge_mem_first σ.1 σ.2)) rfl
      (hS.rlp_longEdge_first x _ rfl) ρ₁ rfl
  have hρ₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp ρ₀ :=
    rlp_inf (X.face₂ 1) H _ T₀ inf_le_right
      (SSet.Subcomplex.lift (T₀.ι ≫ X.face₂ 1)
        (by rintro l _ ⟨σ, rfl⟩; exact longEdge_mem_last σ.1 σ.2)) rfl
      (hS.rlp_longEdge_last y _ rfl) ρ₀ rfl
  let E := endsFixed x y (Δ[1] : SSet.{u})
  let q₁ : (E : SSet.{u}) ⟶ (G₁ : SSet.{u}) := SSet.Subcomplex.lift (E.ι ≫ p₁)
    (by rintro l _ ⟨φ, rfl⟩; exact ⟨(diagonal_mem φ).1, ((mem_endsFixed_interval_iff φ.1).1 φ.2).1⟩)
  let q₀ : (E : SSet.{u}) ⟶ (G₀ : SSet.{u}) := SSet.Subcomplex.lift (E.ι ≫ p₀)
    (by rintro l _ ⟨φ, rfl⟩; exact ⟨(diagonal_mem φ).2, ((mem_endsFixed_interval_iff φ.1).1 φ.2).2⟩)
  have pE : IsPullback q₁ q₀ ρ₁ ρ₀ :=
    isPullback_of_subcomplexes (q₁ := q₁) (q₀ := q₀) pb rfl rfl rfl rfl
      fun φ h₁ h₀ ↦ (mem_endsFixed_interval_iff φ).2 ⟨h₁.2, h₀.2⟩
  have hd : IsWeakEquivalence (q₁ ≫ ρ₁) :=
    .of_rlp (MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback pE.flip hρ₀) hρ₁)
  rwa [show d = q₁ ≫ ρ₁ from (cancel_mono H.ι).1 hd']

/-- Identities of edges between two objects are a weak equivalence to the squares. -/
theorem isWeakEquivalence_endsConst_interval :
    IsWeakEquivalence (endsFixedRestrict (x := x) (y := y)
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) := by
  let ev : (endsFixed x y (Δ[0] : SSet.{u}) : SSet.{u}) ⟶ (edgesBetween x y : SSet.{u}) :=
    SSet.Subcomplex.lift ((endsFixed x y (Δ[0] : SSet.{u})).ι ≫ edgeValue X)
      (by rintro l _ ⟨φ, rfl⟩; exact (edgeValue_mem_iff φ.1).1 φ.2)
  have := isIso_edgeValue ev rfl
  let d : (endsFixed x y (Δ[1] : SSet.{u}) : SSet.{u}) ⟶ (edgesBetween x y : SSet.{u}) :=
    SSet.Subcomplex.lift ((endsFixed x y (Δ[1] : SSet.{u})).ι ≫
      triangleValue X firstTriangle ≫ X.face₂ 1) (by
      rintro l _ ⟨φ, rfl⟩
      exact (diagonal_mem φ).1)
  refine (IsWeakEquivalence.comp_iff_left (isWeakEquivalence_diagonal hF hX d rfl)).1 ?_
  have : endsFixedRestrict (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫ d = ev := by
    have h : d ≫ (edgesBetween x y).ι = (endsFixed x y (Δ[1] : SSet.{u})).ι ≫
        triangleValue X firstTriangle ≫ X.face₂ 1 := rfl
    rw [← cancel_mono (edgesBetween x y).ι, Category.assoc, h, endsFixedRestrict_ι_assoc]
    change _ = (endsFixed x y (Δ[0] : SSet.{u})).ι ≫ edgeValue X
    refine congrArg ((endsFixed x y (Δ[0] : SSet.{u})).ι ≫ ·) ?_
    change _ ≫ (mapSpace.precomp (discreteSpaceMap firstTriangle) X ≫ (evalStd ⦋2⦌ X).hom) ≫
      X.map (SimplexCategory.δ (1 : Fin 3)).op = _
    rw [Category.assoc, ← evalStd_naturality, ← Category.assoc, ← Category.assoc,
      ← mapSpace.precomp_comp, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
      ← Functor.whiskerRight_comp]
    refine congrArg (fun g ↦ mapSpace.precomp (discreteSpaceMap g) X ≫ _)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst, firstTriangle,
      CartesianMonoidalCategory.lift_fst, intervalTensorIso]
    refine SSet.yonedaEquiv.injective ?_
    decide
  rw [this]
  exact .of_isIso ev

/-- Over a shape which is a simplex the constant families are a weak equivalence. -/
theorem isWeakEquivalence_endsConst (a : ℕ) :
    IsWeakEquivalence (endsFixedRestrict (x := x) (y := y)
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[a] : SSet.{u}))) := by
  induction a with
  | zero =>
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      endsFixedRestrict_id]
    exact .id _
  | succ a ih =>
    have := fun A ↦ kanComplex_endsFixed (x := x) (y := y) hF A
    let c := fun A : SSet.{u} ↦
      endsFixedRestrict (x := x) (y := y) (SSet.stdSimplex.isTerminalObj₀.from A)
    have hc : ∀ {A B : SSet.{u}} (g : A ⟶ B), c B ≫ endsFixedRestrict g = c A := fun g ↦ by
      rw [← endsFixedRestrict_comp]
      exact congrArg endsFixedRestrict (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hiso : ∀ {A B : SSet.{u}} (g : A ⟶ B) [IsIso g],
        IsWeakEquivalence (c B) → IsWeakEquivalence (c A) := fun g _ h ↦
      hc g ▸ h.comp (.of_isIso _)
    let u := frontIncl a 1
    let v := backIncl a 1
    have : Mono u := SimplexCategory.mono_iff_injective.2 fun i j h ↦
      Fin.ext (congrArg Fin.val h :)
    have : Mono v := SimplexCategory.mono_iff_injective.2 fun i j h ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : a + (i : ℕ) = a + (j : ℕ)))
    have := mono_stdSimplexMap u
    have := mono_stdSimplexMap v
    let A := SSet.Subcomplex.range (SSet.stdSimplex.{u}.map u)
    let B := SSet.Subcomplex.range (SSet.stdSimplex.{u}.map v)
    have hA : IsWeakEquivalence (c (A : SSet.{u})) :=
      hiso (inv (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map u))) ih
    have hB : IsWeakEquivalence (c (B : SSet.{u})) :=
      hiso (inv (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map v)))
        (isWeakEquivalence_endsConst_interval hF hX)
    have hI : A ⊓ B = SSet.stdSimplex.face {(⟨a, by omega⟩ : Fin (a + 1 + 1))} := by
      simp only [A, B, range_stdSimplexMap, SSet.stdSimplex.face_inter_face]
      congr 1
      ext j
      simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, rfl⟩, k, hk⟩
        have h₁ : a + (k : ℕ) = (i : ℕ) := congrArg Fin.val hk
        have := i.isLt
        exact Fin.ext (show (i : ℕ) = a by omega)
      · rintro rfl
        exact ⟨⟨Fin.last a, rfl⟩, 0, rfl⟩
    have hAB : IsWeakEquivalence (c ((A ⊓ B : (Δ[a + 1] : SSet.{u}).Subcomplex) : SSet.{u})) := by
      rw [hI]
      let e := SSet.stdSimplex.isoOfRepresentableBy (SSet.stdSimplex.faceRepresentableBy
        ({(⟨a, by omega⟩ : Fin (a + 1 + 1))} : Finset _) 0
        (Finset.orderIsoOfFin _ (Finset.card_singleton _)))
      refine hiso e.inv ?_
      change IsWeakEquivalence (endsFixedRestrict _)
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        endsFixedRestrict_id]
      exact .id _
    have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
    have pb := isPullback_endsFixed (x := x) (y := y) sq.isPushout
    let g := endsFixedRestrict (x := x) (y := y) (SSet.Subcomplex.homOfLE sq.le₁₃)
    have hg : IsWeakEquivalence g :=
      (IsWeakEquivalence.comp_iff_right hB).1 (by rw [hc]; exact hAB)
    have : Fibration g := by
      let C := SSet.Subcomplex.range (SSet.Subcomplex.homOfLE sq.le₁₃)
      have := fibration_endsFixedRestrict (x := x) (y := y) hF C
      have e : g = endsFixedRestrict C.ι ≫
          endsFixedRestrict (SSet.Subcomplex.toRange (SSet.Subcomplex.homOfLE sq.le₁₃)) := by
        rw [← endsFixedRestrict_comp, SSet.Subcomplex.toRange_ι]
      rw [e]
      infer_instance
    have hp : IsWeakEquivalence (endsFixedRestrict (x := x) (y := y)
        (SSet.Subcomplex.homOfLE sq.le₂₄)) :=
      .of_rlp (MorphismProperty.of_isPullback pb.flip hg.rlp_of_fibration)
    have hAuB : IsWeakEquivalence (c ((A ⊔ B : (Δ[a + 1] : SSet.{u}).Subcomplex) : SSet.{u})) :=
      (IsWeakEquivalence.comp_iff_left hp).1 (by rw [hc]; exact hA)
    have hsp : IsWeakEquivalence (endsFixedRestrict (x := x) (y := y) (pairShape u v).ι) := by
      refine isWeakEquivalence_endsFixedRestrict hF _ ?_ ?_ <;>
        exact .of_rlp (restrictionEquivalences_of_innerAnodyne hF hX
          ((SSet.innerAnodyneExtensions.whiskerLeft (innerAnodyne_spine a 1)) _))
    exact (IsWeakEquivalence.comp_iff_left hsp).1 (by rw [hc]; exact hAuB)

end Canon.SimplicialSpace
