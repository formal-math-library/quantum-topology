import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The relative nerve and functors preserving coCartesian edges

A diagram `F` of quasicategories over a category `C` has a relative nerve, a coCartesian fibration
over the nerve of `C` with fibres the values of `F`. For Segal's category of finite pointed sets
the maps over the base preserving coCartesian edges are the symmetric monoidal functors.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C]

namespace RelativeNerve

/-- The inclusion of an initial segment into a longer one. -/
def initialIncl {m : ℕ} {i j : Fin (m + 1)} (h : i ≤ j) : ⦋(i : ℕ)⦌ ⟶ ⦋(j : ℕ)⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 (Nat.succ_le_succ h)⟩, fun _ _ hab ↦ hab⟩

/-- A monotone map restricted to an initial segment and the corresponding one of its target. -/
def initialRestrict {a b : SimplexCategory} (u : a ⟶ b) (j : Fin (a.len + 1)) :
    ⦋(j : ℕ)⦌ ⟶ ⦋(u.toOrderHom j : ℕ)⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨(u.toOrderHom ⟨i.1, lt_of_lt_of_le i.2 j.2⟩ : ℕ),
        Nat.lt_succ_of_le (u.toOrderHom.monotone (Nat.le_of_lt_succ i.2))⟩,
      fun _ _ hab ↦ u.toOrderHom.monotone hab⟩

/-- The inclusion of an initial segment into the whole simplex. -/
def initialSegment {m : ℕ} (j : Fin (m + 1)) : ⦋(j : ℕ)⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk ⟨fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 j.2⟩, fun _ _ hab ↦ hab⟩

/-- An `m`-simplex of the relative nerve: a chain of `m` maps in the base and in the value at its
`j`-th object a `j`-simplex, the initial segments of which are the pushed forward earlier ones.


-/
@[ext]
structure Simplex (F : C ⥤ SSet.{w}) (m : ℕ) where
  /-- The chain in the base. -/
  base : ComposableArrows C m
  /-- The simplices in the values. -/
  fibre : ∀ j : Fin (m + 1), (F.obj (base.obj j)).obj (op ⦋(j : ℕ)⦌)
  compat : ∀ (i j : Fin (m + 1)) (h : i ≤ j),
    (F.map (base.map (homOfLE h))).app _ (fibre i) =
      (F.obj (base.obj j)).map (initialIncl h).op (fibre j)

/-- The simplex pulled back along a monotone map. -/
def Simplex.pull {F : C ⥤ SSet.{w}} {a b : SimplexCategory} (u : a ⟶ b) (s : Simplex F b.len) :
    Simplex F a.len where
  base := s.base.whiskerLeft u.toOrderHom.monotone.functor
  fibre j := (F.obj (s.base.obj (u.toOrderHom j))).map (initialRestrict u j).op
    (s.fibre (u.toOrderHom j))
  compat i j h := by
    have h' : u.toOrderHom i ≤ u.toOrderHom j := u.toOrderHom.monotone h
    refine (NatTrans.naturality_apply (F.map (s.base.map (homOfLE h'))) (initialRestrict u i).op
      (s.fibre (u.toOrderHom i))).trans ((congrArg _ (s.compat _ _ h')).trans ?_)
    exact ((F.obj (s.base.obj (u.toOrderHom j))).map_comp_apply (initialIncl h').op
      (initialRestrict u i).op _).symm.trans
        ((F.obj (s.base.obj (u.toOrderHom j))).map_comp_apply (initialRestrict u j).op
          (initialIncl h).op _)

end RelativeNerve

open RelativeNerve

/-- The nerve of `C` relative to a diagram `F` of simplicial sets.

-/
def relativeNerve (F : C ⥤ SSet.{w}) : SSet.{max w u v} where
  obj m := RelativeNerve.Simplex F m.unop.len
  map u := ↾fun s ↦ s.pull u.unop
  map_id m := ConcreteCategory.hom_ext _ _ fun s ↦ by
    refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    exact (F.obj (s.base.obj j)).map_id_apply _ (s.fibre j)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦ by
    refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    exact (F.obj (s.base.obj _)).map_comp_apply
      (initialRestrict f.unop (g.unop.toOrderHom j)).op (initialRestrict g.unop j).op _

namespace RelativeNerve

variable {F G : C ⥤ SSet.{w}}

/-- Components of a map of diagrams keep the compatibility of a simplex. -/
theorem compat_app (α : F ⟶ G) {m : ℕ} (s : Simplex F m) (i j : Fin (m + 1)) (h : i ≤ j) :
    (G.map (s.base.map (homOfLE h))).app _ ((α.app (s.base.obj i)).app _ (s.fibre i)) =
      (G.obj (s.base.obj j)).map (initialIncl h).op ((α.app (s.base.obj j)).app _ (s.fibre j)) :=
  ((congrArg (fun k ↦ k.app _ (s.fibre i)) (α.naturality (s.base.map (homOfLE h)))).symm.trans
    (congrArg ((α.app _).app _) (s.compat i j h))).trans
      (NatTrans.naturality_apply (α.app _) (initialIncl h).op _)

/-- The initial segments of a simplex in one value are compatible over an identity. -/
theorem compat_segment (F : C ⥤ SSet.{w}) (c : C) {m : ℕ} (x : (F.obj c).obj (op ⦋m⦌))
    (i j : Fin (m + 1)) (h : i ≤ j) :
    (F.map (𝟙 c)).app _ ((F.obj c).map (initialSegment i).op x) =
      (F.obj c).map (initialIncl h).op ((F.obj c).map (initialSegment j).op x) := by
  rw [CategoryTheory.Functor.map_id]
  exact (F.obj c).map_comp_apply (initialSegment j).op (initialIncl h).op x

/-- The map of relative nerves given by a map of diagrams. -/
def mapNat (α : F ⟶ G) : relativeNerve F ⟶ relativeNerve G where
  app m := ↾fun s ↦
    { base := s.base
      fibre := fun j ↦ (α.app (s.base.obj j)).app _ (s.fibre j)
      compat := compat_app α s }
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun s ↦ by
    refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    exact NatTrans.naturality_apply (α.app _) (initialRestrict u.unop j).op _

/-- An edge of a relative nerve is coCartesian if its component in the target's value, from the
pushed forward source to the target, is an equivalence.


-/
def IsCocartesianEdge (e : (relativeNerve F) _⦋1⦌) : Prop :=
  SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (show (F.obj (e.base.obj 1)) _⦋1⦌ from e.fibre 1))

/-- The inclusion of the value at an object as the fibre over it. -/
def fibreIncl (F : C ⥤ SSet.{max w u v}) (c : C) : F.obj c ⟶ relativeNerve F where
  app m := ↾fun x ↦
    { base := (Functor.const _).obj c
      fibre := fun j ↦ (F.obj c).map (initialSegment j).op x
      compat := compat_segment F c x }
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    exact ((F.obj c).map_comp_apply u (initialSegment j).op x).symm.trans
      ((F.obj c).map_comp_apply (initialSegment (u.unop.toOrderHom j)).op
        (initialRestrict u.unop j).op x)

/-- An `m`-simplex of the simplicial set of functors over the base preserving coCartesian edges: a
family `F^⊗ × Δ[m] ⟶ G^⊗` over the base, each vertex of which preserves coCartesian edges, that
is an `m`-simplex of the full simplicial subset spanned by such functors.


-/
@[ext]
structure FunctorSimplex (F G : C ⥤ SSet.{w}) (m : SimplexCategoryᵒᵖ) where
  /-- The family of maps of relative nerves. -/
  hom : relativeNerve F ⊗ SSet.stdSimplex.obj m.unop ⟶ relativeNerve G
  base_eq : ∀ l x, (hom.app l x).base = x.1.base
  cocartesian : ∀ (v : (SSet.stdSimplex.obj m.unop : SSet.{max w u v}) _⦋0⦌)
    (e : (relativeNerve F) _⦋1⦌), IsCocartesianEdge e →
      IsCocartesianEdge (hom.app _ (e, (SSet.stdSimplex.obj m.unop).map (SimplexCategory.σ 0).op v))

variable (F G) in
/-- The simplicial set of functors between relative nerves over the base which preserve
coCartesian edges; between symmetric monoidal quasicategories, that is diagrams of quasicategories
over finite pointed sets with the Segal property, of symmetric monoidal functors.


-/
noncomputable def functorSpace : SSet.{max w u v} where
  obj m := FunctorSimplex F G m
  map {m m'} a := ↾fun Φ ↦
    { hom := (relativeNerve F ◁ SSet.stdSimplex.map a.unop) ≫ Φ.hom
      base_eq := fun l x ↦ Φ.base_eq l _
      cocartesian := fun v e he ↦ by
        have h := NatTrans.naturality_apply (SSet.stdSimplex.map a.unop) (SimplexCategory.σ 0).op v
        exact Eq.mpr (congrArg (fun t ↦ IsCocartesianEdge (Φ.hom.app _ (e, t))) h) (Φ.cocartesian _ e he) }
  map_id m := ConcreteCategory.hom_ext _ _ fun Φ ↦ FunctorSimplex.ext <|
    (congrArg (fun t ↦ relativeNerve F ◁ t ≫ Φ.hom) (SSet.stdSimplex.map_id m.unop)).trans
      (by simp)
  map_comp a b := ConcreteCategory.hom_ext _ _ fun Φ ↦ FunctorSimplex.ext <|
    (congrArg (fun t ↦ relativeNerve F ◁ t ≫ Φ.hom) (SSet.stdSimplex.map_comp b.unop a.unop)).trans
      (by simp)

/-- A map of diagrams carries coCartesian edges to coCartesian edges. -/
theorem isCocartesianEdge_mapNat (α : F ⟶ G) {e : (relativeNerve F) _⦋1⦌}
    (he : IsCocartesianEdge e) : IsCocartesianEdge ((mapNat α).app _ e) := by
  obtain ⟨s⟩ := he
  exact ⟨(s.map (α.app (e.base.obj 1))).ofEq rfl⟩

/-- Restriction of functors along a map of diagrams. -/
noncomputable def precomp {F' : C ⥤ SSet.{w}} (α : F' ⟶ F) :
    functorSpace F G ⟶ functorSpace F' G where
  app m := ↾fun Φ ↦
    { hom := (mapNat α ▷ _) ≫ Φ.hom
      base_eq := fun l x ↦ Φ.base_eq l ((mapNat α).app l x.1, x.2)
      cocartesian := fun v e he ↦ Φ.cocartesian v _ (isCocartesianEdge_mapNat α he) }
  naturality m m' a := ConcreteCategory.hom_ext _ _ fun Φ ↦ FunctorSimplex.ext (by
    show mapNat α ▷ _ ≫ (relativeNerve F ◁ _) ≫ Φ.hom = (relativeNerve F' ◁ _) ≫ _ ≫ Φ.hom
    rw [← whisker_exchange_assoc])

/-- The value of a simplex lying over one object, in the value of the diagram there. -/
def toFibre {c : C} {m : ℕ} (s : Simplex G m) (h : s.base = (Functor.const _).obj c) :
    (G.obj c).obj (op ⦋m⦌) :=
  (G.map (eqToHom (Functor.congr_obj h (Fin.last m)))).app _ (s.fibre (Fin.last m))

theorem toFibre_congr {c : C} {m : ℕ} {s t : Simplex G m} (e : s = t)
    (h : s.base = (Functor.const _).obj c) (h' : t.base = (Functor.const _).obj c) :
    toFibre s h = toFibre t h' := by
  subst e; rfl

theorem toFibre_pull {c : C} {a b : SimplexCategory} (u : a ⟶ b) (s : Simplex G b.len)
    (h : s.base = (Functor.const _).obj c) (h' : (s.pull u).base = (Functor.const _).obj c) :
    toFibre (s.pull u) h' = (G.obj c).map u.op (toFibre s h) := by
  obtain ⟨base, fibre, compat⟩ := s
  dsimp at h
  subst h
  simp only [toFibre, Simplex.pull]
  have hc : (G.map (𝟙 c)).app _ (fibre (u.toOrderHom (Fin.last a.len))) =
      (G.obj c).map (initialIncl (Fin.le_last (u.toOrderHom (Fin.last a.len)))).op
        (fibre (Fin.last b.len)) :=
    compat (u.toOrderHom (Fin.last a.len)) (Fin.last b.len) (Fin.le_last _)
  rw [CategoryTheory.Functor.map_id] at hc
  change (G.map (𝟙 c)).app _ ((G.obj c).map _ (fibre _)) =
    (G.obj c).map u.op ((G.map (𝟙 c)).app _ (fibre (Fin.last b.len)))
  rw [CategoryTheory.Functor.map_id]
  change (G.obj c).map _ (fibre _) = (G.obj c).map u.op (fibre (Fin.last b.len))
  refine (congrArg ((G.obj c).map _) hc).trans ?_
  refine ((G.obj c).map_comp_apply (initialIncl (Fin.le_last _)).op
    (initialRestrict u (Fin.last a.len)).op (fibre (Fin.last b.len))).symm.trans ?_
  congr 3
  exact Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

/-- The map of values at an object which a functor over the base gives. -/
noncomputable def fibreMap {F G : C ⥤ SSet.{max w u v}} (Φ : (functorSpace F G) _⦋0⦌) (c : C) :
    F.obj c ⟶ G.obj c where
  app m := ↾fun x ↦
    toFibre (Φ.hom.app m ((fibreIncl F c).app m x, SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const _ _ 0))) (Φ.base_eq _ _)
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have e : Φ.hom.app m' ((fibreIncl F c).app m' ((F.obj c).map u x),
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
        (Φ.hom.app m ((fibreIncl F c).app m x,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))).pull u.unop :=
      (congrArg (Φ.hom.app m') (Prod.ext (NatTrans.naturality_apply (fibreIncl F c) u x)
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))).trans
        (NatTrans.naturality_apply Φ.hom u _)
    exact (toFibre_congr e (Φ.base_eq m' _) ((congrArg Simplex.base e).symm.trans (Φ.base_eq m' _))).trans
      (toFibre_pull u.unop _ (Φ.base_eq m _) _)

end RelativeNerve

end Canon
