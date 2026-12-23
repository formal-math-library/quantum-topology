import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.ConeOverChain
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.LandingFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalFactorisation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration

/-!
# Slices along a map from the nerve of a category

The slice over a vertex of a coherent nerve, pulled back along the map from the nerve of a category,
is a right fibration over that nerve; cones over chains are its simplices. Let some arrows out of an
object `l` cancel in composition with the maps to the vertex. The cones of the maps which factor
through a family of them map to its base change along the coslice under `l`, by a weak equivalence
as soon as these maps model all maps from `l`.

## Main definitions

* `Canon.coherentNerve.sliceAlong`
* `Canon.coherentNerve.underCone`

## Main results

* `Canon.coherentNerve.isRightFibration_sliceAlong`
* `Canon.coherentNerve.isWeakEquivalence_comp_underCone`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

universe u

variable {A B A' B' : SSet.{u}}

/-- The base change of a right fibration is one. -/
theorem IsRightFibration_o.of_isPullback {q' : A' ⟶ B'} {q : A ⟶ B} {f : A' ⟶ A} {g : B' ⟶ B}
    (h : IsPullback f q' q g) (hq : IsRightFibration_o q) : IsRightFibration_o q' := fun n i hi ↦
  ⟨fun {a b} sq ↦ by
    have := hq n i hi
    have sq' : CommSq (a ≫ f) Λ[n + 1, i].ι q (b ≫ g) :=
      ⟨by rw [Category.assoc, h.w, reassoc_of% sq.w]⟩
    exact ⟨⟨⟨h.lift sq'.lift b sq'.fac_right, h.hom_ext (by simp) (by simp [sq.w]), by simp⟩⟩⟩⟩

end SSet

namespace Canon.coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C] {D : Type} [SmallCategory D]
  (G : CoherentInclusion C D) (v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌))

/-- The slice over a vertex pulled back to the nerve of a category. -/
noncomputable def sliceAlong : (SSet.overVertex v ⊗ nerve D).Subcomplex :=
  SSet.baseChange.complex G.ofNerve (SSet.overVertex.forget v)

/-- The projection of the slice to the nerve. -/
noncomputable def sliceAlongBase : (sliceAlong G v : SSet.{0}) ⟶ nerve D :=
  (sliceAlong G v).ι ≫ snd _ _

/-- The slice along a map to a coherent nerve which is a quasicategory is a right fibration. -/
theorem isRightFibration_sliceAlong
    [SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} C))] :
    SSet.IsRightFibration_o (sliceAlongBase G v) :=
  (SSet.isRightFibration_overVertex_forget v).of_isPullback
    (SSet.baseChange.isPullback G.ofNerve (SSet.overVertex.forget v)).flip

variable {G v}

/-- The simplex of the slice of a cone. -/
noncomputable def ConeData.toSliceAlong {m : SimplexCategoryᵒᵖ} (d : ConeData G v m) :
    (sliceAlong G v : SSet.{0}).obj m :=
  ⟨(d.cone, d.chain), d.forget_cone⟩

theorem ConeData.map_toSliceAlong {m m' : SimplexCategoryᵒᵖ} (d : ConeData G v m) (g : m ⟶ m') :
    (sliceAlong G v : SSet.{0}).map g d.toSliceAlong = (d.restrict g).toSliceAlong :=
  Subtype.ext (Prod.ext (d.map_cone g) rfl)

/-- Cone data with the same chain and simplices of maps are equal. -/
theorem ConeData.ext_of_heq {m : SimplexCategoryᵒᵖ} {d d' : ConeData G v m}
    (hc : d.chain = d'.chain) (ha : ∀ i, d.arrow i ≍ d'.arrow i) : d = d' := by
  obtain ⟨c, a, _⟩ := d
  obtain ⟨c', a', _⟩ := d'
  subst hc
  obtain rfl : a = a' := funext fun i ↦ eq_of_heq (ha i)
  rfl

/-- A simplicial set as its copy in its own universe. -/
def uliftUp (M : SSet.{0}) : M ⟶ SSet.uliftFunctor.{0, 0}.obj M where
  app _ := ↾fun x ↦ ULift.up x
  naturality _ _ _ := rfl

instance isIso_uliftUp (M : SSet.{0}) : IsIso (uliftUp M) :=
  ⟨{ app := fun _ ↦ ↾fun x ↦ ULift.down x
     naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩

variable (G v) in
/-- An arrow out of an object which cancels in composition with the maps to the vertex. -/
def Cancels {l : D} (f : Under l) : Prop :=
  ∀ L : SimplexCategoryᵒᵖ, Function.Injective
    fun y : (G.obj f.right ⟶[SSet.{0}] point v).obj L ↦ compAt (G.map f.hom L) y

variable (G v) in
/-- The maps to the vertex which factor through an arrow out of an object. -/
def factorUnder {l : D} (f : Under l) : (G.obj l ⟶[SSet.{0}] point v).Subcomplex where
  obj L := {x | ∃ y, compAt (G.map f.hom L) y = x}
  map {L L'} g := by
    rintro _ ⟨y, rfl⟩
    refine ⟨(_ ⟶[SSet.{0}] point v).map g y, ?_⟩
    rw [map_compAt, G.map_restrict]

theorem mem_factorUnder_id (l : D) {L : SimplexCategoryᵒᵖ}
    (x : (G.obj l ⟶[SSet.{0}] point v).obj L) :
    x ∈ (factorUnder G v (Under.mk (𝟙 l))).obj L :=
  ⟨x, by
    show compAt (G.map (𝟙 l) L) x = x
    rw [G.map_id]
    exact coherentTriangle.eId_comp_apply x⟩

section UnderCone

variable {l : D} {R : Type} [SmallCategory R] {J : R ⥤ Under l} (hJ : ∀ r, Cancels G v (J.obj r))

variable (G v J) in
/-- The family of the maps factoring through the arrows of a diagram under an object. -/
def factorFamily (t : (nerve R) _⦋0⦌) : (G.obj l ⟶[SSet.{0}] point v).Subcomplex :=
  factorUnder G v (J.obj (t.obj 0))

variable {m m' : SimplexCategoryᵒᵖ}
  (z : (SSet.mappingSimplex (factorFamily G v J) : SSet.{0}).obj m)

/-- The factor of a simplex of maps through the arrow at a vertex of its chain. -/
noncomputable def factorAt (i : Fin (m.unop.len + 1)) :
    (G.obj (J.obj (z.1.1.obj i)).right ⟶[SSet.{0}] point v).obj m :=
  (z.2 i).choose

theorem compAt_factorAt (i : Fin (m.unop.len + 1)) :
    compAt (G.map (J.obj (z.1.1.obj i)).hom m) (factorAt z i) = z.1.2 :=
  (z.2 i).choose_spec

include hJ in
/-- The cone of the factors of a simplex of maps through the arrows of its chain. -/
noncomputable def factorCone : ConeData G v m where
  chain := z.1.1 ⋙ J ⋙ Under.forget l
  arrow i := factorAt z i
  comp i j h := by
    refine hJ _ m ?_
    show compAt (G.map (J.obj (z.1.1.obj i)).hom m)
        (compAt (G.map (J.map (z.1.1.map (homOfLE h))).right m) _) =
      compAt (G.map (J.obj (z.1.1.obj i)).hom m) _
    rw [← compAt_assoc, compAt_factorAt]
    refine Eq.trans (congrArg (compAt · _) ?_) (compAt_factorAt z j)
    rw [compAt, ← G.map_comp, Under.w]

theorem factorCone_restrict (g : m ⟶ m') :
    (factorCone hJ z).restrict g =
      factorCone hJ ((SSet.mappingSimplex (factorFamily G v J) : SSet.{0}).map g z) := by
  refine ConeData.ext_of_heq rfl fun i ↦ heq_of_eq (hJ _ m' ?_)
  let z' := (SSet.mappingSimplex (factorFamily G v J) : SSet.{0}).map g z
  show compAt (G.map (J.obj (z.1.1.obj (g.unop.toOrderHom i))).hom m')
      ((_ ⟶[SSet.{0}] point v).map g (factorAt z (g.unop.toOrderHom i))) =
    compAt (G.map (J.obj (z'.1.1.obj i)).hom m') (factorAt z' i)
  rw [compAt_factorAt z' i]
  refine Eq.trans ?_ (congrArg ((_ ⟶[SSet.{0}] point v).map g)
    (compAt_factorAt z (g.unop.toOrderHom i)))
  exact (congrArg (compAt · _) (G.map_restrict _ g)).symm.trans (map_compAt g _ _).symm

include hJ in
/-- The cones of the maps factoring through arrows out of `l`, in the slice over the coslice. -/
noncomputable def underCone : (SSet.mappingSimplex (factorFamily G v J) : SSet.{0}) ⟶
    (SSet.baseChange.complex (nerveMap (Under.forget l)) (sliceAlongBase G v) : SSet.{0}) where
  app m := ↾fun z ↦ ⟨((factorCone hJ z).toSliceAlong, (nerveMap J).app m z.1.1), rfl⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg ConeData.toSliceAlong (factorCone_restrict hJ z g).symm).trans
        ((factorCone hJ z).map_toSliceAlong g).symm
    · rfl

end UnderCone

section Comparison

variable {l : D} {R : Type} [SmallCategory R] {J : R ⥤ Under l} (hJ : ∀ r, Cancels G v (J.obj r))

theorem cancels_id (l : D) : Cancels G v (Under.mk (𝟙 l)) := fun _ y y' h ↦ by
  dsimp only at h
  rw [show (Under.mk (𝟙 l)).hom = 𝟙 l from rfl, G.map_id] at h
  exact (coherentTriangle.eId_comp_apply y).symm.trans
    (h.trans (coherentTriangle.eId_comp_apply y'))

variable (G v l) in
/-- The arrows out of an object which cancel. -/
abbrev cancelling : ObjectProperty (Under l) :=
  Cancels G v

variable (G v l) in
/-- The maps from `l`, as those factoring through its identity. -/
noncomputable def idPoint : (G.obj l ⟶[SSet.{0}] point v) ⟶
    (SSet.mappingSimplex (factorFamily G v (cancelling G v l).ι) : SSet.{0}) where
  app _ := ↾fun x ↦ ⟨((Functor.const _).obj ⟨Under.mk (𝟙 l), cancels_id l⟩, x),
    fun _ ↦ mem_factorUnder_id l x⟩
  naturality _ _ _ := rfl

variable (G v l) in
/-- The vertex of an object. -/
noncomputable abbrev objVertex : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌) :=
  G.ofNerve.app _ (nerveEquiv.symm l)

/-- The constant chain at `l` lies over the vertex of `l`. -/
theorem ofNerve_const (m : SimplexCategoryᵒᵖ) : G.ofNerve.app m ((Functor.const _).obj l) =
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op (objVertex G l) := by
  have e : (nerve D).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (nerveEquiv.symm l) =
      (Functor.const _).obj l := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b u ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  exact (congrArg (G.ofNerve.app m) e.symm).trans
    (NatTrans.naturality_apply G.ofNerve (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (nerveEquiv.symm l))

variable (G v l) in
/-- The fibre of the slice over the vertex of `l`, in the slice along the map. -/
noncomputable def fibreToSlice : (fibre v (objVertex G l) : SSet.{0}) ⟶
    (SSet.vertexFibre (sliceAlongBase G v) (SSet.yonedaEquiv.symm (nerveEquiv.symm l)) :
      SSet.{0}) where
  app m := ↾fun s ↦ ⟨⟨(s.1, (Functor.const _).obj l), s.2.trans (ofNerve_const m).symm⟩,
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0), rfl⟩
  naturality _ _ _ := rfl

/-- The fibre of the slice along the map is that of the slice over the vertex. -/
theorem isIso_fibreToSlice : IsIso (fibreToSlice G v l) := by
  have hz : ∀ m (z : (SSet.vertexFibre (sliceAlongBase G v)
      (SSet.yonedaEquiv.symm (nerveEquiv.symm l)) : SSet.{0}).obj m),
      z.1.1.2 = (Functor.const _).obj l := fun m z ↦ by
    obtain ⟨y, hy⟩ := z.2
    refine hy.symm.trans (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b u ↦ ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  exact ⟨
    { app := fun m ↦ ↾fun z ↦
        ⟨z.1.1.1, z.1.2.trans ((congrArg (G.ofNerve.app m) (hz m z)).trans (ofNerve_const m))⟩
      naturality := fun _ _ _ ↦ rfl },
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl,
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · rfl
      · exact (hz m z).symm⟩

variable (G v l) in
/-- The maps from `l` to the vertex in the fibre of the slice over `l`. -/
noncomputable def fibrePoint : (G.obj l ⟶[SSet.{0}] point v) ⟶
    (SSet.vertexFibre (sliceAlongBase G v) (SSet.yonedaEquiv.symm (nerveEquiv.symm l)) :
      SSet.{0}) :=
  uliftUp (point (objVertex G l) ⟶[SSet.{0}] point v) ≫ fibreUnit v (objVertex G l) ≫
    fibreToSlice G v l

/-- The maps from `l` model the fibre of the slice over `l`. -/
theorem isWeakEquivalence_fibrePoint [∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{0}] Y)] :
    IsWeakEquivalence (fibrePoint G v l) := by
  have := isIso_fibreToSlice (G := G) (v := v) (l := l)
  exact (IsWeakEquivalence.of_isIso (uliftUp _)).comp
    (isWeakEquivalence_fibreUnit.comp (IsWeakEquivalence.of_isIso (fibreToSlice G v l)))

/-- The identity of `l` gives the fibre of the slice over it. -/
theorem isWeakEquivalence_idPoint_underCone [∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{0}] Y)]
    [SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} C))] :
    IsWeakEquivalence (idPoint G v l ≫ underCone (fun r ↦ r.property)) := by
  have hl : nerveEquiv (SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm (nerveEquiv.symm l) : (Δ[0] : SSet.{0}) ⟶ nerve D)) = l :=
    (congrArg nerveEquiv (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _)
  have key : idPoint G v l ≫ underCone (fun r ↦ r.property) =
      fibrePoint G v l ≫ SSet.baseChange.fibreInclusion (nerveMap (Under.forget l))
        (SSet.underNerve.idVertex_forget l _ hl) (sliceAlongBase G v) := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    let z := (idPoint G v l).app m x
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
    · show (factorCone (fun r ↦ r.property) z).cone = _
      refine (factorCone (fun r ↦ r.property) z).cone_eq_fibreUnit (w := objVertex G l) x
        (fun _ ↦ rfl) (fun i j h L ↦ heq_of_eq (G.map_id l L)) fun i ↦ heq_of_eq ?_
      have h₁ : compAt (G.map (𝟙 l) m) (factorAt z i) = x := compAt_factorAt z i
      rw [G.map_id] at h₁
      exact (coherentTriangle.eId_comp_apply _).symm.trans h₁
    · rfl
    · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Under.mkIdInitial.hom_ext _ _
  rw [key]
  exact isWeakEquivalence_fibrePoint.comp (SSet.underNerve.isWeakEquivalence_fibreInclusion l
    (isRightFibration_sliceAlong G v) _ hl)

variable (G v J) in
/-- The mapping simplex of a cancelling family among that of all cancelling arrows. -/
noncomputable def toCancelling : (SSet.mappingSimplex (factorFamily G v J) : SSet.{0}) ⟶
    (SSet.mappingSimplex (factorFamily G v (cancelling G v l).ι) : SSet.{0}) :=
  SSet.Subcomplex.lift ((SSet.mappingSimplex (factorFamily G v J)).ι ≫
    nerveMap ((cancelling G v l).lift J hJ) ▷ _) (by
      rintro m - ⟨z, rfl⟩ i
      exact z.2 i)

theorem toCancelling_underCone :
    toCancelling G v J hJ ≫ underCone (fun r ↦ r.property) = underCone hJ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (Prod.ext (congrArg ConeData.toSliceAlong (ConeData.ext_of_heq rfl fun i ↦ ?_)) rfl)
  exact heq_of_eq (hJ _ m ((compAt_factorAt _ i).trans (compAt_factorAt z i).symm))

include hJ in
/-- **Cones compare with the slice.** If some of the maps factoring through a family of cancelling
arrows out of `l` model the maps from `l` to the vertex, their cones model the base change of the
slice along the coslice under `l`. -/
theorem isWeakEquivalence_comp_underCone [∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{0}] Y)]
    [SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} C))] {X : SSet.{0}}
    (i : X ⟶ (SSet.mappingSimplex (factorFamily G v J) : SSet.{0}))
    (h : IsWeakEquivalence (i ≫ (SSet.mappingSimplex (factorFamily G v J)).ι ≫ snd _ _)) :
    IsWeakEquivalence (i ≫ underCone hJ) := by
  let S := (cancelling G v l).lift J hJ
  let τ : (Functor.const R).obj (⟨Under.mk (𝟙 l), cancels_id l⟩ :
      (cancelling G v l).FullSubcategory) ⟶ S :=
    { app := fun r ↦ ObjectProperty.homMk (Under.homMk (J.obj r).hom (Category.id_comp _))
      naturality := fun r r' u ↦ ObjectProperty.hom_ext _ (Under.mkIdInitial.hom_ext _ _) }
  let H : (SSet.mappingSimplex (factorFamily G v J) : SSet.{0}) ⊗ Δ[1] ⟶
      (SSet.mappingSimplex (factorFamily G v (cancelling G v l).ι) : SSet.{0}) :=
    SSet.Subcomplex.lift (CartesianMonoidalCategory.lift
        (((SSet.mappingSimplex (factorFamily G v J)).ι ≫ fst _ _) ▷ _ ≫
        SSet.NerveFunctor.cylinderMap τ)
      (fst _ _ ≫ (SSet.mappingSimplex (factorFamily G v J)).ι ≫ snd _ _)) (by
      rintro m - ⟨⟨z, t⟩, rfl⟩ i
      show z.1.2 ∈ (factorUnder G v ((ComposableArrows.mk₁ τ).obj
        (SSet.stdSimplex.asOrderHom t i) |>.obj (z.1.1.obj i)).obj).obj m
      generalize SSet.stdSimplex.asOrderHom t i = e
      fin_cases e
      · exact mem_factorUnder_id l z.1.2
      · exact z.2 i)
  have h₀ : SSet.ι₀ ≫ H = (SSet.mappingSimplex (factorFamily G v J)).ι ≫ snd _ _ ≫
      idPoint G v l := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine (SSet.underNerve.cylinderMap_ι₀ τ z.1.1).trans
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_)
      exact ObjectProperty.hom_ext _ (Under.mkIdInitial.hom_ext _ _)
    · rfl
  have h₁ : SSet.ι₁ ≫ H = toCancelling G v J hJ :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact SSet.underNerve.cylinderMap_ι₁ τ z.1.1
      · rfl
  let U := underCone (G := G) (v := v) (J := (cancelling G v l).ι) fun r ↦ r.property
  rw [← toCancelling_underCone hJ]
  have hw := h.comp isWeakEquivalence_idPoint_underCone
  have hh := (IsHomotopic.of_homotopy (H ≫ U)
    (u := ((SSet.mappingSimplex (factorFamily G v J)).ι ≫ snd _ _ ≫ idPoint G v l) ≫ U)
    (by rw [← Category.assoc, h₀]) (by rw [← Category.assoc, h₁])).precomp i
  simp only [Category.assoc, U] at hw hh
  exact hw.congr_isHomotopic hh

end Comparison

end Canon.coherentNerve
