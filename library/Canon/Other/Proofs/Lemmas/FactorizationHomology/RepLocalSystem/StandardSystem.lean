import Canon.Other.Proofs.Lemmas.FactorizationHomology.Discs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.DiscSystem
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.Monodromy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The standard system of discs of a monodromy datum

Given a path class from a base point to every point of a space and, in each disc of a union, a
coherent path class between any two points, an inclusion of unions of discs has a loop for each
disc of the smaller one. A monodromy datum for the fundamental group then makes the diagonal
restrictions followed by a functor into a system of functors on the unions of discs.
-/

open CategoryTheory

noncomputable section

namespace Canon

universe v w u

open AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {n : ℕ} {M : Type u}
  [TopologicalSpace M]

/-- Paths for comparing the unions of discs with a base point: a class of paths to every point,
and a coherent one between any two points of one disc of a union, respected by inclusions. -/
structure DiscPaths (n : ℕ) (M : Type u) [TopologicalSpace M] (x₀ : M) where
  /-- A class of paths from the base point. -/
  spoke (y : M) : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y
  /-- The class of paths inside one disc. -/
  inner (U : DiscOpens n M) (a b : (U.toOpens : Set M))
    (hab : ConnectedComponents.mk a = ConnectedComponents.mk b) :
    FundamentalGroupoid.mk a.1 ⟶ FundamentalGroupoid.mk b.1
  /-- From a point to itself the class is that of the constant path. -/
  inner_self (U : DiscOpens n M) (a : (U.toOpens : Set M)) : inner U a a rfl = 𝟙 _
  /-- The classes compose. -/
  inner_comp (U : DiscOpens n M) (a b c : (U.toOpens : Set M))
    (hab : ConnectedComponents.mk a = ConnectedComponents.mk b)
    (hbc : ConnectedComponents.mk b = ConnectedComponents.mk c) :
    inner U a b hab ≫ inner U b c hbc = inner U a c (hab.trans hbc)
  /-- The classes of a union are those of a larger one. -/
  inner_mono {U V : DiscOpens n M} (h : U ≤ V) (a b : (U.toOpens : Set M))
    (hab : ConnectedComponents.mk a = ConnectedComponents.mk b) :
    inner U a b hab =
      inner V ⟨a.1, h a.2⟩ ⟨b.1, h b.2⟩ (congrArg (DiscOpens.componentsMap h) hab)

namespace DiscPaths

variable {x₀ : M} (P : DiscPaths n M x₀)

/-- A point of a disc of a union. -/
def point {U : DiscOpens n M} (c : U.components) : (U.toOpens : Set M) :=
  Function.surjInv ConnectedComponents.surjective_coe c

theorem mk_point {U : DiscOpens n M} (c : U.components) :
    ConnectedComponents.mk (point c) = c :=
  Function.surjInv_eq ConnectedComponents.surjective_coe c

theorem mk_point_componentsMap {U V : DiscOpens n M} (h : U ≤ V) (c : U.components) :
    ConnectedComponents.mk (point (DiscOpens.componentsMap h c)) =
      ConnectedComponents.mk (⟨(point c).1, h (point c).2⟩ : (V.toOpens : Set M)) := by
  rw [mk_point, ← DiscOpens.componentsMap_mk h (point c), mk_point]

/-- The loop of a disc of a union at an inclusion: out to the chosen point of the larger disc,
inside it to that of the smaller one, and back. -/
def loop {U V : DiscOpens n M} (h : U ≤ V) (c : U.components) : FundamentalGroup M x₀ :=
  P.spoke _ ≫ P.inner V _ _ (mk_point_componentsMap h c) ≫ Groupoid.inv (P.spoke (point c).1)

theorem loop_refl (U : DiscOpens n M) (c : U.components) : P.loop (le_refl U) c = 1 := by
  have e : DiscOpens.componentsMap (le_refl U) c = c :=
    congrFun (DiscOpens.componentsMap_id U) c
  have key : ∀ (d : U.components) (_ : d = c)
      (hd : ConnectedComponents.mk (point d) = ConnectedComponents.mk (point c)),
      P.spoke (point d).1 ≫ P.inner U (point d) (point c) hd ≫
        Groupoid.inv (P.spoke (point c).1) = 𝟙 (FundamentalGroupoid.mk x₀) := by
    rintro d rfl hd
    rw [P.inner_self, Category.id_comp, Groupoid.comp_inv]
  exact key _ e _

theorem loop_trans {U V V' : DiscOpens n M} (h : U ≤ V) (h' : V ≤ V') (c : U.components) :
    P.loop (h.trans h') c = P.loop h c * P.loop h' (DiscOpens.componentsMap h c) := by
  have key : ∀ (d : V'.components) (_ : d = DiscOpens.componentsMap (h.trans h') c)
      (hd : ConnectedComponents.mk (point d) =
        ConnectedComponents.mk (⟨(point c).1, h' (h (point c).2)⟩ : (V'.toOpens : Set M))),
      P.loop (h.trans h') c = P.spoke (point d).1 ≫ P.inner V' (point d) _ hd ≫
        Groupoid.inv (P.spoke (point c).1) := by
    rintro d rfl hd
    rfl
  rw [key (DiscOpens.componentsMap h' (DiscOpens.componentsMap h c))
    (congrFun (DiscOpens.componentsMap_comp h h') c).symm
    ((mk_point_componentsMap h' _).trans
      (congrArg (DiscOpens.componentsMap h') (mk_point_componentsMap h c)))]
  rw [End.mul_def, loop, loop]
  simp only [Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]
  refine congrArg (P.spoke _ ≫ ·) ?_
  refine (congrArg (· ≫ _) (P.inner_comp V' _
    ⟨(point (DiscOpens.componentsMap h c)).1, h' (point (DiscOpens.componentsMap h c)).2⟩ _
    (mk_point_componentsMap h' _)
    (congrArg (DiscOpens.componentsMap h') (mk_point_componentsMap h c))).symm).trans ?_
  rw [Category.assoc, P.inner_mono h']

end DiscPaths

namespace RepMonodromy

variable {x₀ : M} (P : DiscPaths n M x₀) {E : Type w} [Category.{v} E] {F : AlgebraicRep G ⥤ E}
  (θ : RepMonodromy (FundamentalGroup M x₀) F)

/-- The system of a monodromy datum: the diagonal restrictions followed by the functor, with the
loops of the inclusions acting. -/
def system : DiscSystem G n M E where
  app U := restrict (powerDiag G U.components) ⋙ F
  iso {U V} h := θ.hom U.components (P.loop h)
  iso_refl U W := by
    rw [show P.loop (le_refl U) = 1 from funext (P.loop_refl U), map_one]
    exact (eqToHom_refl _ rfl).symm
  iso_trans {U V V'} h h' W := by
    rw [show P.loop (h.trans h') = P.loop h * (P.loop h' ∘ DiscOpens.componentsMap h) from
      funext (P.loop_trans h h'), map_mul]
    show (θ.hom U.components (P.loop h' ∘ DiscOpens.componentsMap h)).hom.app W ≫
      (θ.hom U.components (P.loop h)).hom.app W = _
    rw [θ.hom_comp]
    exact (Category.id_comp _).symm

end RepMonodromy

end Canon

end
