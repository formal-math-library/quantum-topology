import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction
import Canon.CobordismLurie.HomotopyBicategory.Proofs.CompComparison
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.TriangleData
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Composition with a left adjoint in a marked space with one mark

Let `r` be an edge of a marked space with one mark which has a left adjoint `l`.  If the triangles
with second side `l` are given by a functor of their first side, then the cells from an edge to `r`
are those from its composite with `l` to an identity.

## Main result

* `Supplements.exists_counit_bijective`
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory
open CobordismLow.DimensionTwo.DualPart CobordismLurie.HomotopyBicategory
open HigherCat.AdmitsAdjoints

noncomputable section

namespace Supplements

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u} [Subsingleton S]
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {T : Type u} [Category.{v} T]

/-- If there is one mark, points of the space of edges are edges between all marks. -/
def arrFunctor (F : T ⥤ HoPoint (h.isPinned.segal 1)) (a b : MarkedBicat h) :
    T ⥤ MarkedArr h a b where
  obj y := ⟨(F.obj y).point, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  map f := F.map f
  map_id y := F.map_id y
  map_comp f g := F.map_comp f g

/-- The long side of triangles with constant second side is the composite of the sides. -/
def longSide (t : T ⥤ HoPoint (h.isPinned.segal 2)) {a b : MarkedBicat h} (l : MarkedArr h a b)
    (s : t ⋙ edgeFunctor h 1 2 ≅ (Functor.const T).obj l.point) (y : T) :
    (t ⋙ edgeFunctor h 0 2).obj y ⟶
      (compArr ((arrFunctor (t ⋙ edgeFunctor h 0 1) b a).obj y) l).point :=
  bracket (f := (arrFunctor (t ⋙ edgeFunctor h 0 1) b a).obj y) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (𝟙 _) (s.hom.app y)

/-- The comparison of the long side with the composite is invertible. -/
instance isIso_longSide (t : T ⥤ HoPoint (h.isPinned.segal 2)) {a b : MarkedBicat h}
    (l : MarkedArr h a b) (s : t ⋙ edgeFunctor h 1 2 ≅ (Functor.const T).obj l.point) (y : T) :
    IsIso (longSide t l s y) :=
  have : IsIso (s.hom.app y) := inferInstance
  @isIso_bracket _ _ _ _ _ _ _ _ _ 0 1 2 ((arrFunctor (t ⋙ edgeFunctor h 0 1) b a).obj y) l
    (by decide) (by decide) (𝟙 _) (s.hom.app y) (IsIso.id _) this

/-- The comparison of the long side with the composite is natural. -/
theorem longSide_naturality (t : T ⥤ HoPoint (h.isPinned.segal 2)) {a b : MarkedBicat h}
    (l : MarkedArr h a b) (s : t ⋙ edgeFunctor h 1 2 ≅ (Functor.const T).obj l.point) {y z : T}
    (f : y ⟶ z) : (t ⋙ edgeFunctor h 0 2).map f ≫ longSide t l s z =
      longSide t l s y ≫ horCell (f := (arrFunctor (t ⋙ edgeFunctor h 0 1) b a).obj y)
        (f' := (arrFunctor (t ⋙ edgeFunctor h 0 1) b a).obj z)
        ((t ⋙ edgeFunctor h 0 1).map f) (𝟙 l.point) :=
  CobordismLurie.face_comp_bracket_horCell (t.map f) (by decide) (by decide) _ _ _ _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) (s.hom.naturality f)

open Bicategory in
/-- Over an adjunction, the cells to the right adjoint are the cells from the composite with the
left adjoint to the identity. -/
theorem bijective_whiskerRight_comp_counit {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b}
    {r : b ⟶ a} (adj : l ⊣ r) (y : b ⟶ a) :
    Function.Bijective fun g : y ⟶ r => g ▷ l ≫ adj.counit := by
  have e : (fun g : y ⟶ r => g ▷ l ≫ adj.counit) =
      fun g => adj.homEquiv₂.symm ((λ_ r).symm.homToEquiv g) := by
    funext g
    rw [adj.homEquiv₂_symm_apply]
    simp
  rw [e]
  exact ((λ_ r).symm.homToEquiv.trans adj.homEquiv₂.symm).bijective

open Bicategory in
/-- If a functor is composition with a left adjoint, up to fully faithful functors, the right
adjoint has a universal arrow from it to the identity. -/
theorem exists_bijective_of_adjunction {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b}
    {r : b ⟶ a} (adj : l ⊣ r) {T C : Type*} [Category* T] [Category* C] (P : T ⥤ (b ⟶ a))
    [P.Full] [P.Faithful] {G : T ⥤ C} (K : (b ⟶ b) ⥤ C) [K.Full] [K.Faithful]
    (L : G ≅ P ⋙ postcomp b l ⋙ K) {c : T} (i : P.obj c ≅ r) :
    ∃ ε : G.obj c ⟶ K.obj (𝟙 b), ∀ y, Function.Bijective fun f : y ⟶ c => G.map f ≫ ε := by
  refine ⟨L.hom.app c ≫ K.map (i.hom ▷ l ≫ adj.counit), fun y => ?_⟩
  have e : (fun f : y ⟶ c => G.map f ≫ L.hom.app c ≫ K.map (i.hom ▷ l ≫ adj.counit)) =
      fun f => L.hom.app y ≫ K.map (i.homToEquiv (P.map f) ▷ l ≫ adj.counit) := by
    funext f
    rw [L.hom.naturality_assoc]
    exact congrArg (L.hom.app y ≫ ·) ((K.map_comp _ _).symm.trans
      (congrArg K.map (comp_whiskerRight_assoc (P.map f) i.hom l adj.counit).symm))
  rw [e]
  exact (L.app y).symm.homFromEquiv.bijective.comp (((Functor.FullyFaithful.ofFullyFaithful
    K).map_bijective _ _).comp ((bijective_whiskerRight_comp_counit adj _).comp
      (i.homToEquiv.bijective.comp ((Functor.FullyFaithful.ofFullyFaithful P).map_bijective _ _))))

/-- The long sides of triangles with constant second side are the composites of the sides. -/
def longSideIso (t : T ⥤ HoPoint (h.isPinned.segal 2)) {a b : MarkedBicat h} (l : a ⟶ b)
    (s : t ⋙ edgeFunctor h 1 2 ≅ (Functor.const T).obj (MarkedArr.point l)) :
    t ⋙ edgeFunctor h 0 2 ≅ (show T ⥤ (b ⟶ a) from arrFunctor (t ⋙ edgeFunctor h 0 1) b a) ⋙
      Bicategory.postcomp b l ⋙ pointFunctor b b :=
  NatIso.ofComponents (fun y => @asIso _ _ _ _ (longSide t l s y) (isIso_longSide t l s y))
    fun f => longSide_naturality t l s f

/-- Let the triangles of a functor have as second side the left adjoint `l` of `r`, and let their
first sides be given fully faithfully.  Then the cells from a first side to `r` are those from the
long side to an identity. -/
theorem exists_counit_bijective (t : T ⥤ HoPoint (h.isPinned.segal 2)) {ω : levelPoint W 4}
    (hω : IsAdjunctionCell W ω)
    (s : t ⋙ edgeFunctor h 1 2 ≅ (Functor.const T).obj ⟨edgeOf W ω 1 2⟩)
    [(t ⋙ edgeFunctor h 0 1).Full] [(t ⋙ edgeFunctor h 0 1).Faithful] {r : T}
    (i : (t ⋙ edgeFunctor h 0 1).obj r ≅ ⟨edgeOf W ω 2 3⟩) (x : levelPoint W 0) :
    ∃ ε : (t ⋙ edgeFunctor h 0 2).obj r ⟶ ⟨edgeOf W x 0 0⟩,
      ∀ y : T, Function.Bijective fun f : y ⟶ r => (t ⋙ edgeFunctor h 0 2).map f ≫ ε := by
  obtain ⟨_, _, _, _, _, _, hd⟩ :=
    CobordismProgram.Noncompact.exists_isTriangleData_of_isAdjunctionCell h.isPinned hω
  obtain ⟨a, b, l, r', hl, hr, ⟨adj⟩⟩ := exists_adjunction (h := h) hd
  rw [← hl] at s
  rw [← hr] at i
  have hP : (show T ⥤ (b ⟶ a) from arrFunctor (t ⋙ edgeFunctor h 0 1) b a).Full :=
    ⟨fun f => (t ⋙ edgeFunctor h 0 1).map_surjective f⟩
  have hP' : (show T ⥤ (b ⟶ a) from arrFunctor (t ⋙ edgeFunctor h 0 1) b a).Faithful :=
    ⟨fun e => (t ⋙ edgeFunctor h 0 1).map_injective e⟩
  have hK : (pointFunctor b b).Full := ⟨fun f => ⟨f, rfl⟩⟩
  have hK' : (pointFunctor b b).Faithful := ⟨fun e => e⟩
  obtain ⟨ε, hε⟩ := exists_bijective_of_adjunction adj
    (show T ⥤ (b ⟶ a) from arrFunctor (t ⋙ edgeFunctor h 0 1) b a) (pointFunctor b b)
    (longSideIso t l s) (c := r) (isoOfCell i)
  let u : (⟨edgeOf W x 0 0⟩ : HoPoint (h.isPinned.segal 1)) ≅ (idArr b).point :=
    asIso (unitCell x 0 (Subsingleton.elim _ _))
  refine ⟨ε ≫ u.inv, fun y => ?_⟩
  have e : (fun f : y ⟶ r => (t ⋙ edgeFunctor h 0 2).map f ≫ ε ≫ u.inv) =
      fun f => u.symm.homToEquiv ((t ⋙ edgeFunctor h 0 2).map f ≫ ε) :=
    funext fun f => (Category.assoc _ _ _).symm
  rw [e]
  exact u.symm.homToEquiv.bijective.comp (hε y)

end Supplements
