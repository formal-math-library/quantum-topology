import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SplitFirst
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgesBetween
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# The diagram of families of edges between two objects

For two objects of a multi-simplicial space the families of edges between them parametrised by a
simplex form a diagram in the simplex and the later indices. In an injectively fibrant space it is
injectively fibrant: a map to it is a map out of the product with the interval which is constant
on the ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

namespace SimplicialSpace

variable {X X' X'' : SimplicialSpace.{u}} (x y : (X _⦋0⦌) _⦋0⦌)

/-- The simplicial space of families of edges between two objects. -/
noncomputable def endsFixedSpace : SimplicialSpace.{u} where
  obj p := endsFixed x y (SSet.stdSimplex.obj p.unop)
  map g := endsFixedRestrict (SSet.stdSimplex.map g.unop)
  map_id p := by
    erw [SSet.stdSimplex.map_id, endsFixedRestrict_id]
  map_comp f g := by
    erw [SSet.stdSimplex.map_comp, endsFixedRestrict_comp]

variable {x y}

private theorem postcomp_mem (F : X ⟶ X') {x' y' : (X' _⦋0⦌) _⦋0⦌}
    (hx : (F.app (op ⦋0⦌)).app _ x = x') (hy : (F.app (op ⦋0⦌)).app _ y = y') {A : SSet.{u}}
    {l : SimplexCategoryᵒᵖ} (φ : (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ A)) X).obj l)
    (h : φ ∈ (endsFixed x y A).obj l) :
    (discretePostcomp F _).app l φ ∈ (endsFixed x' y' A).obj l := by
  refine (mem_endsFixed_iff _ _ _).2 fun t ↦ ?_
  obtain ⟨g, hg⟩ := (mem_endsFixed_iff _ _ _).1 h t
  refine ⟨g, ?_⟩
  have e : (discretePostcomp F A).app _ (constPoint (![x, y] t) A) =
      constPoint (![x', y'] t) A := by
    rw [constPoint, postcomp_mapPoint, SSet.const_comp]
    fin_cases t
    · exact congrArg (fun z ↦ mapPoint (SSet.const (X := A) (Y := X'.levelVertices) z)) hx
    · exact congrArg (fun z ↦ mapPoint (SSet.const (X := A) (Y := X'.levelVertices) z)) hy
  rw [← e]
  exact (NatTrans.naturality_apply (discretePostcomp F A) g _).symm.trans
    (congrArg ((discretePostcomp F A).app l) hg)

/-- A map of simplicial spaces carries families of edges between two objects to such families
between their images. -/
noncomputable def endsFixedPostcomp (F : X ⟶ X') {x' y' : (X' _⦋0⦌) _⦋0⦌}
    (hx : (F.app (op ⦋0⦌)).app _ x = x') (hy : (F.app (op ⦋0⦌)).app _ y = y') :
    endsFixedSpace x y ⟶ endsFixedSpace x' y' where
  app p := SSet.Subcomplex.lift
    ((endsFixed x y _).ι ≫ discretePostcomp F _)
    (by rintro l _ ⟨φ, rfl⟩; exact postcomp_mem F hx hy φ.1 φ.2)
  naturality p q g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext rfl

/-- The constant families at the edges between two objects. -/
noncomputable def constFamily (x y : (X _⦋0⦌) _⦋0⦌) (p : SimplexCategoryᵒᵖ) :
    (edgesBetween x y : SSet.{u}) ⟶ (endsFixedSpace x y).obj p :=
  SSet.Subcomplex.lift ((edgesBetween x y).ι ≫ (evalStd ⦋1⦌ X).inv ≫
      mapSpace.precomp (discreteSpaceMap (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}))) X) (by
    rintro l _ ⟨e, rfl⟩
    refine (edgeValue_mem_iff _).2 ((congrArg (· ∈ (edgesBetween x y).obj l) ?_).mpr e.2)
    change ((evalStd ⦋1⦌ X).inv ≫
      mapSpace.precomp (discreteSpaceMap (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}))) X ≫
        edgeValue X).app l e.1 = e.1
    rw [edgeValue, ← Category.assoc (mapSpace.precomp _ X), ← mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, show intervalTensorIso.hom ≫ fst _ _ = 𝟙 _ from
        CartesianMonoidalCategory.lift_fst _ _, Functor.whiskerRight_id']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (evalStd ⦋1⦌ X).inv_hom_id l) e.1) ≫
    endsFixedRestrict (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj p.unop))

/-- In a discretely fibrant Segal space the constant families are a weak equivalence. -/
theorem isWeakEquivalence_constFamily (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace)
    (x y : (X _⦋0⦌) _⦋0⦌) (p : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (constFamily x y p) := by
  induction p using Opposite.rec with | op p =>
  induction p using SimplexCategory.rec with | _ a =>
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_endsConst hF hX a)
  refine @IsWeakEquivalence.of_isIso _ _ _ ?_
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  let i := intervalTensorIso
  have hv : ∀ φ, (mapSpace.precomp (discreteSpaceMap i.inv) X).app l
      ((evalStd ⦋1⦌ X).inv.app l ((edgeValue X).app l φ)) = φ := fun φ ↦ by
    change (edgeValue X ≫ (evalStd ⦋1⦌ X).inv ≫
      mapSpace.precomp (discreteSpaceMap i.inv) X).app l φ = φ
    rw [edgeValue, Category.assoc, Iso.hom_inv_id_assoc, ← mapSpace.precomp_comp,
      ← Functor.whiskerRight_comp, i.inv_hom_id,
      Functor.whiskerRight_id']
    rfl
  refine (isIso_iff_bijective _).2 ⟨fun s t h ↦ ?_, fun φ ↦ ?_⟩
  · have h₁ := congrArg (fun ψ : (endsFixed x y (Δ[0] : SSet.{u}) : SSet.{u}).obj l ↦
      (edgeValue X).app l ψ.1) h
    have hs : ∀ e : (edgesBetween x y : SSet.{u}).obj l,
        (edgeValue X).app l ((mapSpace.precomp (discreteSpaceMap
          (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}))) X).app l
            ((evalStd ⦋1⦌ X).inv.app l e.1)) = e.1 := fun e ↦ by
      change ((evalStd ⦋1⦌ X).inv ≫
        mapSpace.precomp (discreteSpaceMap (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}))) X ≫
          edgeValue X).app l e.1 = e.1
      rw [edgeValue, ← Category.assoc (mapSpace.precomp _ X), ← mapSpace.precomp_comp,
        ← Functor.whiskerRight_comp, show intervalTensorIso.hom ≫ fst _ _ = 𝟙 _ from
          CartesianMonoidalCategory.lift_fst _ _,
        Functor.whiskerRight_id']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (evalStd ⦋1⦌ X).inv_hom_id l) e.1
    exact Subtype.ext ((hs s).symm.trans (h₁.trans (hs t)))
  · exact ⟨⟨_, (edgeValue_mem_iff φ.1).1 φ.2⟩, Subtype.ext (hv φ.1)⟩

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)}

/-- An injectively fibrant multi-simplicial space is one in the first direction and the others. -/
theorem isInjectivelyFibrant_uncurry_slice (hX : IsInjectivelyFibrant X) :
    IsInjectivelyFibrant (Functor.uncurry.obj X.slice) :=
  (hX.comp_equivalence ((prodOpEquiv SimplexCategory).symm.trans
    (MultiSimplex.splitFirst n).symm.op)).of_diagramIso (Functor.currying.counitIso.app _).symm

/-- The line in the first direction of an injectively fibrant multi-simplicial space is
discretely fibrant. -/
theorem isDiscretelyFibrant_slice (hX : IsInjectivelyFibrant X) (k : (MultiSimplex n)ᵒᵖ) :
    SimplicialSpace.IsDiscretelyFibrant (X.slice.flip.obj k) := fun _ _ c hc ↦
  haveI := hc
  haveI := mono_discreteSpaceMap c
  mapSpace.fibration_precomp _ ((isInjectivelyFibrant_uncurry_slice hX).flip_obj k)

variable (x y : X.Object)

/-- The families of edges between two objects, by their later indices. -/
noncomputable def edgeFamilies : (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u} where
  obj k := SimplicialSpace.endsFixedSpace (X := X.slice.flip.obj k) (objectSimplex x k.unop)
    (objectSimplex y k.unop)
  map {k k'} g := SimplicialSpace.endsFixedPostcomp (X.slice.flip.map g)
    (objectSimplex_map x g.unop) (objectSimplex_map y g.unop)
  map_id k := by
    refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun φ ↦ Subtype.ext ?_)
    change φ.1 ≫ X.slice.flip.map (𝟙 k) = φ.1
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  map_comp {k k' k''} f g := by
    refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun φ ↦ Subtype.ext ?_)
    change φ.1 ≫ X.slice.flip.map (f ≫ g) = (φ.1 ≫ X.slice.flip.map f) ≫ X.slice.flip.map g
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm

private abbrev PairIndex (n : ℕ) := SimplexCategoryᵒᵖ × (MultiSimplex n)ᵒᵖ

/-- The product of a shape in the first index with a diagram. -/
private def spread (S : SSet.{u}) (A : PairIndex n ⥤ SSet.{u}) : PairIndex n ⥤ SSet.{u} where
  obj q := (discreteSpace S).obj q.1 ⊗ A.obj q
  map f := (discreteSpace S).map f.1 ⊗ₘ A.map f
  map_id q := by
    rw [prod_id_fst, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id]
  map_comp f g := by
    rw [prod_comp_fst, Functor.map_comp, Functor.map_comp,
      MonoidalCategory.tensorHom_comp_tensorHom]

private def spreadMap {S T : SSet.{u}} (j : S ⟶ T) {A B : PairIndex n ⥤ SSet.{u}} (a : A ⟶ B) :
    spread S A ⟶ spread T B where
  app q := (discreteSpaceMap j).app q.1 ⊗ₘ a.app q
  naturality q r f := by
    simp only [spread, MonoidalCategory.tensorHom_comp_tensorHom]
    rw [(discreteSpaceMap j).naturality, a.naturality]

/-- The constant values at the two ends. -/
private noncomputable def endsValue (B : PairIndex n ⥤ SSet.{u}) :
    spread ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) B ⟶ Functor.uncurry.obj X.slice where
  app q := fst _ _ ≫ ((SimplicialSpace.discreteHomEquiv _ (X.slice.flip.obj q.2)).symm
    (SimplicialSpace.endsMap (objectSimplex x q.2.unop) (objectSimplex y q.2.unop))).app q.1
  naturality q r f := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun z : ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}).obj q.1 × (B.obj q).obj l ↦ by
    let D : SSet.{u} := ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})
    let e := fun k : (MultiSimplex n)ᵒᵖ ↦
      (SimplicialSpace.discreteHomEquiv D (X.slice.flip.obj k)).symm
        (SimplicialSpace.endsMap (objectSimplex x k.unop) (objectSimplex y k.unop))
    have he : e q.2 ≫ X.slice.flip.map f.2 = e r.2 := by
      refine (SimplicialSpace.discreteHomEquiv D _).injective ?_
      rw [Equiv.apply_symm_apply]
      have h : SimplicialSpace.discreteHomEquiv D _ (e q.2 ≫ X.slice.flip.map f.2) =
          SimplicialSpace.discreteHomEquiv D _ (e q.2) ≫
            SimplicialSpace.levelVerticesMap (X.slice.flip.map f.2) := rfl
      rw [h, Equiv.apply_symm_apply]
      refine NatTrans.ext (funext fun p ↦ ConcreteCategory.hom_ext _ _ fun d : D.obj p ↦ ?_)
      refine (NatTrans.naturality_apply
        (SimplicialSpace.levelVerticesMap (X.slice.flip.map f.2)) _ _).trans
        (congrArg ((SimplicialSpace.levelVertices (X.slice.flip.obj r.2)).map _) ?_)
      have : ∀ i : Fin 2, ((X.slice.flip.map f.2).app (op ⦋0⦌)).app (op ⦋0⦌)
          (![objectSimplex x q.2.unop, objectSimplex y q.2.unop] i) =
          ![objectSimplex x r.2.unop, objectSimplex y r.2.unop] i :=
        Fin.forall_fin_two.2 ⟨objectSimplex_map x f.2.unop, objectSimplex_map y f.2.unop⟩
      exact this _
    change ((e r.2).app r.1).app l (D.map f.1 z.1) =
      ((X.slice.obj r.1).map f.2).app l (((X.slice.map f.1).app q.2).app l
        (((e q.2).app q.1).app l z.1))
    rw [← he]
    exact congrArg (((X.slice.obj r.1).map f.2).app l)
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((e q.2).naturality f.1) l) z.1)

variable {x y}

/-- Evaluation of a family at the simplex itself. -/
private noncomputable def spreadValue {A : PairIndex n ⥤ SSet.{u}}
    (u : A ⟶ Functor.uncurry.obj (edgeFamilies x y).flip) :
    spread (Δ[1] : SSet.{u}) A ⟶ Functor.uncurry.obj X.slice where
  app q :=
    { app := fun l ↦ ↾fun z : (Δ[1] : SSet.{u}).obj q.1 × (A.obj q).obj l ↦
        ((((u.app q).app l z.2).1).app q.1).app l
          ((z.1, SSet.stdSimplex.objEquiv.symm (𝟙 q.1.unop)),
            SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))
      naturality := fun l m g ↦ ConcreteCategory.hom_ext _ _
        fun z : (Δ[1] : SSet.{u}).obj q.1 × (A.obj q).obj l ↦ by
          refine Eq.trans ?_ (NatTrans.naturality_apply ((((u.app q).app l z.2).1).app q.1) g _)
          refine (congrArg (fun ψ : (((edgeFamilies x y).obj q.2).obj q.1).obj m ↦
            (ψ.1.app q.1).app m ((z.1, SSet.stdSimplex.objEquiv.symm (𝟙 q.1.unop)),
              SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)))
            (NatTrans.naturality_apply (u.app q) g z.2)).trans ?_
          exact congrArg ((((u.app q).app l z.2).1.app q.1).app m) (Prod.ext rfl
            (SSet.stdSimplex.objEquiv.injective
              ((Category.id_comp g.unop).trans (Category.comp_id g.unop).symm))) }
  naturality q r f := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun z : (Δ[1] : SSet.{u}).obj q.1 × (A.obj q).obj l ↦ by
    let φ := ((u.app q).app l z.2).1
    have e : ((u.app r).app l ((A.map f).app l z.2)).1 =
        (mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f.1.unop))
          (X.slice.flip.obj q.2)).app l φ ≫ X.slice.flip.map f.2 :=
      congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality f) l) z.2)
    change (((u.app r).app l ((A.map f).app l z.2)).1.app r.1).app l
        (((Δ[1] : SSet.{u}).map f.1 z.1, SSet.stdSimplex.objEquiv.symm (𝟙 r.1.unop)),
          SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)) = _
    rw [e]
    refine congrArg (((X.slice.obj r.1).map f.2).app l) ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f.1) l)
      (show ((Δ[1] : SSet.{u}).obj q.1 × (SSet.stdSimplex.{u}.obj q.1.unop).obj q.1) ×
          (SSet.stdSimplex.{u}.obj l.unop).obj l from
        ((z.1, SSet.stdSimplex.objEquiv.symm (𝟙 q.1.unop)),
          SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))))
    exact congrArg ((φ.app r.1).app l) (Prod.ext (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
      ((Category.id_comp f.1.unop).trans (Category.comp_id f.1.unop).symm))) rfl)

private theorem endsValue_comp {A B : PairIndex n ⥤ SSet.{u}} (i : A ⟶ B)
    (u : A ⟶ Functor.uncurry.obj (edgeFamilies x y).flip) :
    spreadMap (𝟙 _) i ≫ endsValue x y B =
      spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 A) ≫ spreadValue u := by
  refine NatTrans.ext (funext fun q ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨f, c⟩
  obtain ⟨g, hg⟩ := ((u.app q).app l c).2
  obtain rfl : g = (SimplexCategory.const l.unop ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hg q.1) l)
    (show (((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}).obj q.1 ×
        (SSet.stdSimplex.{u}.obj q.1.unop).obj q.1) × (SSet.stdSimplex.{u}.obj l.unop).obj l from
      ((f, SSet.stdSimplex.objEquiv.symm (𝟙 q.1.unop)),
        SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)))

private theorem mono_desc_app {A B : PairIndex n ⥤ SSet.{u}} (i : A ⟶ B) [Mono i]
    {P : PairIndex n ⥤ SSet.{u}}
    {inl : spread ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) B ⟶ P}
    {inr : spread (Δ[1] : SSet.{u}) A ⟶ P}
    (sq : IsPushout (spreadMap (𝟙 _) i) (spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 A)) inl inr)
    (d : P ⟶ spread (Δ[1] : SSet.{u}) B)
    (hl : inl ≫ d = spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 B))
    (hr : inr ≫ d = spreadMap (𝟙 _) i) (q : PairIndex n) : Mono (d.app q) := by
  have h : ∀ l, Mono ((d.app q).app l) := fun l ↦ by
    let ev := (evaluation (PairIndex n) SSet.{u}).obj q ⋙ (evaluation _ (Type u)).obj l
    have hi : Function.Injective ((i.app q).app l) := (mono_iff_injective _).1 inferInstance
    have : Mono (((spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 B)).app q).app l) :=
      (mono_iff_injective _).2 fun a b e ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
    refine Types.mono_of_isPushout_of_isPullback (sq.map ev)
      (r' := ((spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 B)).app q).app l)
      (b' := ((spreadMap (𝟙 _) i).app q).app l) ?_
      (NatTrans.congr_app (NatTrans.congr_app hl q) l)
      (NatTrans.congr_app (NatTrans.congr_app hr q) l) ?_
    · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
      · exact fun a b e ↦ Prod.ext (congrArg Prod.fst e.1 :) (congrArg Prod.snd e.2 :)
      · rintro ⟨f, b⟩ ⟨f', a⟩ e
        refine ⟨(f, a), Prod.ext rfl ?_, Prod.ext (congrArg Prod.fst e :) rfl⟩
        exact (congrArg Prod.snd e :).symm
    · exact fun a b _ _ e ↦ Prod.ext (congrArg Prod.fst e :) (hi (congrArg Prod.snd e :))
  exact NatTrans.mono_of_mono_app _

private theorem isWeakEquivalence_spreadMap_app (S : SSet.{u}) {A B : PairIndex n ⥤ SSet.{u}}
    (i : A ⟶ B) (q : PairIndex n) (h : IsWeakEquivalence (i.app q)) :
    IsWeakEquivalence ((spreadMap (𝟙 S) i).app q) := by
  change IsWeakEquivalence ((discreteSpaceMap (𝟙 S)).app q.1 ⊗ₘ i.app q)
  rw [show (discreteSpaceMap (𝟙 S)).app q.1 = 𝟙 _ from
    congrArg (fun φ ↦ NatTrans.app φ q.1) (Functor.whiskerRight_id' _),
    MonoidalCategory.id_tensorHom]
  exact h.whiskerLeft _

/-- A vertex of a simplex as a map of indices. -/
private abbrev shift (q : PairIndex n) {a : SimplexCategoryᵒᵖ}
    (t : (SSet.stdSimplex.{u}.obj q.1.unop).obj a) : q ⟶ ((a, q.2) : PairIndex n) :=
  Prod.mkHom (SSet.stdSimplex.objEquiv t).op (𝟙 q.2)

/-- The family of a simplex under an extended map. -/
private noncomputable def familyOf {B : PairIndex n ⥤ SSet.{u}}
    (v : spread (Δ[1] : SSet.{u}) B ⟶ Functor.uncurry.obj X.slice) (q : PairIndex n)
    (l : SimplexCategoryᵒᵖ) (b : (B.obj q).obj l) :
    (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.{u}.obj q.1.unop))
      (X.slice.flip.obj q.2)).obj l where
  app := fun a ↦
    { app := fun m ↦ ↾fun z : ((Δ[1] : SSet.{u}).obj a ×
          (SSet.stdSimplex.{u}.obj q.1.unop).obj a) × (SSet.stdSimplex.{u}.obj l.unop).obj m ↦
        (v.app (a, q.2)).app m (z.1.1,
          (B.map (shift q z.1.2)).app m ((B.obj q).map (SSet.stdSimplex.objEquiv z.2).op b))
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _
        fun z : ((Δ[1] : SSet.{u}).obj a ×
          (SSet.stdSimplex.{u}.obj q.1.unop).obj a) × (SSet.stdSimplex.{u}.obj l.unop).obj m ↦ by
          refine Eq.trans ?_ (NatTrans.naturality_apply (v.app (a, q.2)) g _)
          refine congrArg ((v.app (a, q.2)).app m') (Prod.ext rfl ?_)
          refine Eq.trans ?_ (NatTrans.naturality_apply (B.map (shift q z.1.2)) g _)
          exact congrArg ((B.map (shift q z.1.2)).app m') ((B.obj q).map_comp_apply
              (SSet.stdSimplex.objEquiv z.2).op g b) }
  naturality := fun a a' g ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
    fun z : ((Δ[1] : SSet.{u}).obj a ×
      (SSet.stdSimplex.{u}.obj q.1.unop).obj a) × (SSet.stdSimplex.{u}.obj l.unop).obj m ↦ by
      let f : ((a, q.2) : PairIndex n) ⟶ (a', q.2) := Prod.mkHom g (𝟙 q.2)
      let b' := (B.obj q).map (SSet.stdSimplex.objEquiv z.2).op b
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality f) m)
        (show (Δ[1] : SSet.{u}).obj a × (B.obj (a, q.2)).obj m from
          (z.1.1, (B.map (shift q z.1.2)).app m b'))
      refine Eq.trans ?_ (e.trans ?_)
      · refine congrArg ((v.app (a', q.2)).app m) (Prod.ext rfl ?_)
        change (B.map (shift q _)).app m b' = (B.map (shift q z.1.2) ≫ B.map f).app m b'
        rw [← Functor.map_comp]
        exact congrArg (fun φ ↦ (B.map φ).app m b')
          (Prod.ext rfl (Category.comp_id (𝟙 q.2)).symm)
      · change (((X.slice.map g).app q.2) ≫ (X.slice.obj a').map (𝟙 q.2)).app m _ = _
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
        rfl

private theorem familyOf_mem {B : PairIndex n ⥤ SSet.{u}}
    (v : spread (Δ[1] : SSet.{u}) B ⟶ Functor.uncurry.obj X.slice)
    (hvl : spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 B) ≫ v = endsValue x y B)
    (q : PairIndex n) (l : SimplexCategoryᵒᵖ) (b : (B.obj q).obj l) :
    familyOf v q l b ∈ (SimplicialSpace.endsFixed (X := X.slice.flip.obj q.2)
      (objectSimplex x q.2.unop) (objectSimplex y q.2.unop)
      (SSet.stdSimplex.{u}.obj q.1.unop)).obj l := by
  refine ⟨(SimplexCategory.const l.unop ⦋0⦌ 0).op, NatTrans.ext (funext fun a ↦
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)⟩
  rintro ⟨⟨f, t⟩, s⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hvl (a, q.2)) m)
    (show ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}).obj a × (B.obj (a, q.2)).obj m from
      (f, (B.map (shift q t)).app m
        ((B.obj q).map (SSet.stdSimplex.objEquiv s).op b)))).symm

private theorem familyOf_map {B : PairIndex n ⥤ SSet.{u}}
    (v : spread (Δ[1] : SSet.{u}) B ⟶ Functor.uncurry.obj X.slice) (q : PairIndex n)
    {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l') (b : (B.obj q).obj l) :
    familyOf v q l' ((B.obj q).map g b) =
      (mapSpace _ (X.slice.flip.obj q.2)).map g (familyOf v q l b) := by
  refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨f, t⟩, s⟩
  refine congrArg (fun b' ↦ (v.app (a, q.2)).app m (f, (B.map (shift q t)).app m b')) ?_
  exact ((B.obj q).map_comp_apply g _ b).symm

private theorem familyOf_naturality {B : PairIndex n ⥤ SSet.{u}}
    (v : spread (Δ[1] : SSet.{u}) B ⟶ Functor.uncurry.obj X.slice) {q r : PairIndex n}
    (f : q ⟶ r) {l : SimplexCategoryᵒᵖ} (b : (B.obj q).obj l) :
    familyOf v r l ((B.map f).app l b) =
      (mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f.1.unop))
        (X.slice.flip.obj q.2)).app l (familyOf v q l b) ≫ X.slice.flip.map f.2 := by
  refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨z, t⟩, s⟩
  let t' := (SSet.stdSimplex.{u}.map f.1.unop).app a t
  let h : ((a, q.2) : PairIndex n) ⟶ (a, r.2) := Prod.mkHom (𝟙 a) f.2
  let b' := (B.obj q).map (SSet.stdSimplex.objEquiv s).op b
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality h) m)
    (show (Δ[1] : SSet.{u}).obj a × (B.obj (a, q.2)).obj m from
      (z, (B.map (shift q t')).app m b'))).trans ?_)
  · refine congrArg ((v.app (a, r.2)).app m) (Prod.ext ((Δ[1] : SSet.{u}).map_id_apply a z).symm ?_)
    refine (congrArg ((B.map (shift r t)).app m)
      (NatTrans.naturality_apply (B.map f) (SSet.stdSimplex.objEquiv s).op b).symm).trans ?_
    change (B.map f ≫ B.map (shift r t)).app m b' = (B.map (shift q t') ≫ B.map h).app m b'
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun φ ↦ (B.map φ).app m b') (Prod.ext
      ((Category.comp_id _).symm) ((Category.comp_id f.2).trans (Category.id_comp f.2).symm))
  · change (((X.slice.map (𝟙 a)).app q.2) ≫ (X.slice.obj a).map f.2).app m _ = _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl

private theorem map_edgeFamilies_val {q r : PairIndex n} (g : q ⟶ r) {m : SimplexCategoryᵒᵖ}
    (ψ : ((Functor.uncurry.obj (edgeFamilies x y).flip).obj q).obj m) :
    (((Functor.uncurry.obj (edgeFamilies x y).flip).map g).app m ψ).1 =
      (mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g.1.unop))
        (X.slice.flip.obj q.2)).app m ψ.1 ≫ X.slice.flip.map g.2 :=
  rfl

private theorem mapSpace_map_app {K : SSet.{u}} {Y : SimplicialSpace.{u}}
    {l m : SimplexCategoryᵒᵖ} (φ : (mapSpace (discreteSpace K) Y).obj l)
    (s : (SSet.stdSimplex.{u}.obj l.unop).obj m) (a : SimplexCategoryᵒᵖ) (z : K.obj a) :
    (((mapSpace (discreteSpace K) Y).map (SSet.stdSimplex.objEquiv s).op φ).app a).app m
        (show K.obj a × (SSet.stdSimplex.{u}.obj m.unop).obj m from
          (z, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))) =
      (φ.app a).app m (show K.obj a × (SSet.stdSimplex.{u}.obj l.unop).obj m from (z, s)) :=
  congrArg ((φ.app a).app m)
    (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv s))))

private theorem precomp_postcomp_id_app {Y : SimplicialSpace.{u}} {p : SimplexCategory}
    {a m : SimplexCategoryᵒᵖ}
    (φ : (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.{u}.obj p)) Y).obj m)
    (f : (Δ[1] : SSet.{u}).obj a) (t : (SSet.stdSimplex.{u}.obj p).obj a) :
    ((((mapSpace.precomp (discreteSpaceMap ((Δ[1] : SSet.{u}) ◁
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv t))) Y).app m φ) ≫ 𝟙 Y).app a).app m
      (show ((Δ[1] : SSet.{u}).obj a × (SSet.stdSimplex.{u}.obj a.unop).obj a) ×
          (SSet.stdSimplex.{u}.obj m.unop).obj m from
        ((f, SSet.stdSimplex.objEquiv.symm (𝟙 a.unop)), SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))) =
    (φ.app a).app m (show ((Δ[1] : SSet.{u}).obj a × (SSet.stdSimplex.{u}.obj p).obj a) ×
        (SSet.stdSimplex.{u}.obj m.unop).obj m from
      ((f, t), SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))) :=
  congrArg ((φ.app a).app m) (Prod.ext (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv t)))) rfl)

private theorem spreadValue_shift {A : PairIndex n ⥤ SSet.{u}}
    (u : A ⟶ Functor.uncurry.obj (edgeFamilies x y).flip) (q : PairIndex n)
    {a m : SimplexCategoryᵒᵖ} (f : (Δ[1] : SSet.{u}).obj a)
    (t : (SSet.stdSimplex.{u}.obj q.1.unop).obj a) (c : (A.obj q).obj m) :
    ((spreadValue u).app (a, q.2)).app m
        (show (Δ[1] : SSet.{u}).obj a × (A.obj (a, q.2)).obj m from
          (f, (A.map (shift q t)).app m c)) =
      ((((u.app q).app m c).1).app a).app m
        (show ((Δ[1] : SSet.{u}).obj a × (SSet.stdSimplex.{u}.obj q.1.unop).obj a) ×
            (SSet.stdSimplex.{u}.obj m.unop).obj m from
          ((f, t), SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))) := by
  let ψ : ((Functor.uncurry.obj (edgeFamilies x y).flip).obj q).obj m := (u.app q).app m c
  have e₁ : (u.app (a, q.2)).app m ((A.map (shift q t)).app m c) =
      ((Functor.uncurry.obj (edgeFamilies x y).flip).map (shift q t)).app m ψ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality (shift q t)) m) c
  have e₂ := (congrArg Subtype.val e₁).trans (map_edgeFamilies_val (shift q t) ψ)
  refine (congrArg (fun ψ : (mapSpace (discreteSpace ((Δ[1] : SSet.{u}) ⊗
      SSet.stdSimplex.{u}.obj a.unop)) (X.slice.flip.obj q.2)).obj m ↦ (ψ.app a).app m
    (show ((Δ[1] : SSet.{u}).obj a × (SSet.stdSimplex.{u}.obj a.unop).obj a) ×
        (SSet.stdSimplex.{u}.obj m.unop).obj m from
      ((f, SSet.stdSimplex.objEquiv.symm (𝟙 a.unop)),
        SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)))) e₂).trans ?_
  rw [CategoryTheory.Functor.map_id]
  exact precomp_postcomp_id_app _ f t

private theorem familyOf_comp {A B : PairIndex n ⥤ SSet.{u}} (i : A ⟶ B)
    (u : A ⟶ Functor.uncurry.obj (edgeFamilies x y).flip)
    (v : spread (Δ[1] : SSet.{u}) B ⟶ Functor.uncurry.obj X.slice)
    (hvr : spreadMap (𝟙 (Δ[1] : SSet.{u})) i ≫ v = spreadValue u) (q : PairIndex n)
    {l : SimplexCategoryᵒᵖ} (c : (A.obj q).obj l) :
    familyOf v q l ((i.app q).app l c) = ((u.app q).app l c).1 := by
  refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨f, t⟩, s⟩
  let g := shift q t
  let c' := (A.obj q).map (SSet.stdSimplex.objEquiv s).op c
  have e₁ : (B.map g).app m ((B.obj q).map (SSet.stdSimplex.objEquiv s).op ((i.app q).app l c)) =
      (i.app (a, q.2)).app m ((A.map g).app m c') := by
    rw [← NatTrans.naturality_apply (i.app q)]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality g) m) c').symm
  refine (congrArg (fun b' ↦ (v.app (a, q.2)).app m (f, b')) e₁).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hvr (a, q.2)) m)
    (show (Δ[1] : SSet.{u}).obj a × (A.obj (a, q.2)).obj m from
      (f, (A.map g).app m c'))).trans ((spreadValue_shift u q f t c').trans ?_)
  have e₃ : ((u.app q).app m c').1 =
      (mapSpace _ (X.slice.flip.obj q.2)).map (SSet.stdSimplex.objEquiv s).op
        ((u.app q).app l c).1 :=
    congrArg Subtype.val (NatTrans.naturality_apply (u.app q) (SSet.stdSimplex.objEquiv s).op c)
  rw [e₃]
  exact mapSpace_map_app ((u.app q).app l c).1 s a _

private theorem isWeakEquivalence_of_corner {A B : PairIndex n ⥤ SSet.{u}} {i : A ⟶ B} [Mono i]
    (hw : IsLevelwiseWeakEquivalence i) {P : PairIndex n ⥤ SSet.{u}}
    {inl : spread ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}) B ⟶ P}
    {inr : spread (Δ[1] : SSet.{u}) A ⟶ P}
    (sq : IsPushout (spreadMap (𝟙 _) i) (spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 A)) inl inr)
    (d : P ⟶ spread (Δ[1] : SSet.{u}) B) (hr : inr ≫ d = spreadMap (𝟙 _) i) :
    IsLevelwiseWeakEquivalence d := fun q ↦ by
  have : Mono ((spreadMap (𝟙 ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})) i).app q) := by
    have : ∀ l, Mono (((spreadMap (𝟙 ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u}))
        i).app q).app l) :=
      fun l ↦ (mono_iff_injective _).2 fun a b e ↦ Prod.ext (congrArg Prod.fst e :)
        ((mono_iff_injective _).1 (inferInstanceAs (Mono ((i.app q).app l)))
          (congrArg Prod.snd e :))
    exact NatTrans.mono_of_mono_app _
  have sq' : IsPushout ((spreadMap (𝟙 ((∂Δ[1] : SSet.Subcomplex.{u} _) : SSet.{u})) i).app q)
      ((spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 A)).app q) (inl.app q) (inr.app q) :=
    sq.map ((evaluation _ SSet.{u}).obj q)
  have h := IsWeakEquivalence.of_isPushout sq'.flip (isWeakEquivalence_spreadMap_app _ i q (hw q))
  refine (IsWeakEquivalence.comp_iff_right h).1 ?_
  change IsWeakEquivalence ((inr ≫ d).app q)
  rw [hr]
  exact isWeakEquivalence_spreadMap_app _ i q (hw q)

/-- The map to the families of an extended map which is constant on the ends. -/
private noncomputable def liftExtension {B : PairIndex n ⥤ SSet.{u}}
    (v : spread (Δ[1] : SSet.{u}) B ⟶ Functor.uncurry.obj X.slice)
    (hvl : spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 B) ≫ v = endsValue x y B) :
    B ⟶ Functor.uncurry.obj (edgeFamilies x y).flip where
  app q :=
    { app := fun l ↦ ↾fun b ↦ ⟨familyOf v q l b, familyOf_mem v hvl q l b⟩
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun b ↦
        Subtype.ext (familyOf_map v q g b) }
  naturality q r f := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun b ↦ by
      let ψ : ((Functor.uncurry.obj (edgeFamilies x y).flip).obj q).obj l :=
        ⟨familyOf v q l b, familyOf_mem v hvl q l b⟩
      change (⟨familyOf v r l ((B.map f).app l b), familyOf_mem v hvl r l _⟩ :
          ((Functor.uncurry.obj (edgeFamilies x y).flip).obj r).obj l) =
        ((Functor.uncurry.obj (edgeFamilies x y).flip).map f).app l ψ
      exact Subtype.ext ((familyOf_naturality v f b).trans (map_edgeFamilies_val f ψ).symm)

private theorem liftExtension_comp {A B : PairIndex n ⥤ SSet.{u}} (i : A ⟶ B)
    (u : A ⟶ Functor.uncurry.obj (edgeFamilies x y).flip)
    (v : spread (Δ[1] : SSet.{u}) B ⟶ Functor.uncurry.obj X.slice)
    (hvl : spreadMap (∂Δ[1] : SSet.Subcomplex.{u} _).ι (𝟙 B) ≫ v = endsValue x y B)
    (hvr : spreadMap (𝟙 (Δ[1] : SSet.{u})) i ≫ v = spreadValue u) : i ≫ liftExtension v hvl = u :=
  NatTrans.ext (funext fun q ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _
    fun c ↦ Subtype.ext (familyOf_comp i u v hvr q c))

/-- Families of edges between two objects of an injectively fibrant multi-simplicial space form
an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_edgeFamilies (hX : IsInjectivelyFibrant X) :
    IsInjectivelyFibrant (Functor.uncurry.obj (edgeFamilies x y).flip) := by
  intro A B i hi hw u
  let D := (∂Δ[1] : SSet.Subcomplex.{u} _)
  let a₁ := spreadMap (𝟙 (D : SSet.{u})) i
  let a₂ := spreadMap D.ι (𝟙 A)
  let d : pushout a₁ a₂ ⟶ spread (Δ[1] : SSet.{u}) B :=
    pushout.desc (spreadMap D.ι (𝟙 B)) (spreadMap (𝟙 _) i)
      (NatTrans.ext (funext fun q ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
        fun _ ↦ rfl))
  let w : pushout a₁ a₂ ⟶ Functor.uncurry.obj X.slice :=
    pushout.desc (endsValue x y B) (spreadValue u) (endsValue_comp i u)
  have : Mono d := by
    have := fun q ↦ mono_desc_app i (IsPushout.of_hasPushout a₁ a₂) d (pushout.inl_desc _ _ _)
      (pushout.inr_desc _ _ _) q
    exact NatTrans.mono_of_mono_app _
  have hd : IsLevelwiseWeakEquivalence d :=
    isWeakEquivalence_of_corner hw (IsPushout.of_hasPushout a₁ a₂) d (pushout.inr_desc _ _ _)
  obtain ⟨v, hv⟩ := isInjectivelyFibrant_uncurry_slice hX d this hd w
  have hvl : spreadMap D.ι (𝟙 B) ≫ v = endsValue x y B := by
    rw [← pushout.inl_desc _ _ (endsValue_comp i u)]
    change _ = pushout.inl a₁ a₂ ≫ w
    rw [← hv, pushout.inl_desc_assoc]
  have hvr : spreadMap (𝟙 (Δ[1] : SSet.{u})) i ≫ v = spreadValue u := by
    rw [← pushout.inr_desc _ _ (endsValue_comp i u)]
    change _ = pushout.inr a₁ a₂ ≫ w
    rw [← hv, pushout.inr_desc_assoc]
  exact ⟨liftExtension v hvl, liftExtension_comp i u v hvl hvr⟩

end MultiSimplicialSpace

end Canon
