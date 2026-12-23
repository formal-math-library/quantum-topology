import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.DerivedFunctors
import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.InjectiveSystems
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FiniteMembers
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ModuleResolutions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology

/-!
# The cohomology of a projective system of Weil sheaves

The global sections of a projective system of Weil sheaves are the limit of the global sections of
its members. If the cohomology groups of the members of a complex of such systems are finite, then
they have the cohomology of the complex as their limit.

## Main definitions

* `WebsterWilliamson.WeilModule.member S F R m`: the `m`-th member of a system.
* `WebsterWilliamson.WeilModule.sections S F R`: the global sections of a Weil sheaf.
* `WebsterWilliamson.WeilModule.derivedSections S F R j`: their derived functors.

## Main result

* `WebsterWilliamson.WeilModule.existsUnique_derivedPushforward`
-/

open CategoryTheory Limits Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson.WeilModule

open Weil

section

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

instance : (ofSystem S F R).IsEquivalence :=
  (systemEquivalence S F R).isEquivalence_functor

/-- The `m`-th member of a Weil system. -/
def member (m : ℕ) : WeilSystem S F R ⥤ WeilModule S F R :=
  ofSystem S F R ⋙ (evaluation _ _).obj (op m)

instance (m : ℕ) : (member S F R m).Additive where

instance (m : ℕ) : PreservesFiniteLimits (member S F R m) :=
  comp_preservesFiniteLimits _ _

instance (m : ℕ) : PreservesFiniteColimits (member S F R m) :=
  comp_preservesFiniteColimits _ _

/-- The maps from the next members. -/
def memberMap (m : ℕ) : member S F R (m + 1) ⟶ member S F R m :=
  Functor.whiskerLeft _ ((evaluation _ _).map (homOfLE m.le_succ).op)

/-- The global sections of a Weil sheaf over the algebraic closure, with the action of the Weil
group. -/
def sections : WeilModule S F R ⥤ Rep.{1} R (Multiplicative ℤ) :=
  const S F R ⋙ pushforward S F R

instance : (sections S F R).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance : PreservesFiniteLimits (sections S F R) :=
  have := preservesFiniteLimits_pushforward_systems S F R
  have := (firstAdjunction S F R).rightAdjoint_preservesLimits
  comp_preservesFiniteLimits _ _

variable {S F R} in
/-- The components of a global section of a system. -/
def component (V : WeilSystem S F R) (m : ℕ) : globalSections V.obj.a →ₗ[R]
    globalSections ((const S F R).obj ((member S F R m).obj V)).obj.a where
  toFun s := ⟨fun _ ↦ s.1 (op m), fun _ ↦ s.2.1 (op m), fun _ _ _ _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The maps from the global sections of a system to those of its members. -/
def toSections (m : ℕ) : pushforward S F R ⟶ member S F R m ⋙ sections S F R where
  app V := Rep.ofHom ⟨component V m, fun g ↦ LinearMap.ext
    (Representation.map_apply_of_generator (fun s ↦ (congrArg (component V m)
      (globalSections.representation_generator s)).trans
        (globalSections.representation_generator (component V m s)).symm) g)⟩
  naturality _ _ _ := rfl

theorem toSections_comp (m : ℕ) : toSections S F R (m + 1) ≫
    Functor.whiskerRight (memberMap S F R m) (sections S F R) = toSections S F R m := by
  ext V s
  exact Subtype.ext (funext₂ fun _ p ↦ s.2.2 (homOfLE m.le_succ).op p)

variable {S F R}

/-- The global sections of a system are the limit of those of its members. -/
theorem existsUnique_component (V : WeilSystem S F R)
    (x : ∀ m, globalSections ((const S F R).obj ((member S F R m).obj V)).obj.a)
    (hx : ∀ m, globalSections.map ((const S F R).map ((memberMap S F R m).app V)).hom.f
      (x (m + 1)) = x m) : ∃! y : globalSections V.obj.a, ∀ m, component V m y = x m := by
  have h₀ (m : ℕ) (n : ℕᵒᵖ) (p) : (x m).1 (op 0) p = (x m).1 n p :=
    ((x m).2.2 (homOfLE n.unop.zero_le).op p).symm
  have h₁ ⦃m n : ℕ⦄ (h : n ≤ m) (p) : (V.obj.a.map (homOfLE h).op).hom.app p ((x m).1 (op 0) p) =
      (x n).1 (op 0) p := by
    induction m, h using Nat.le_induction with
    | base => exact congr(($(V.obj.a.map_id (op n))).hom.app p _)
    | succ m h ih =>
      rw [← ih, ← hx m]
      exact congr(($(V.obj.a.map_comp (homOfLE m.le_succ).op (homOfLE h).op)).hom.app p _)
  refine ⟨⟨fun m p ↦ (x m.unop).1 (op 0) p, fun m ↦ (x m.unop).2.1 _, fun m n f p ↦ h₁ f.unop.le p⟩,
    fun m ↦ Subtype.ext (funext₂ (h₀ m)), fun y hy ↦ Subtype.ext (funext₂ fun m p ↦ ?_)⟩
  exact congr($(hy m.unop).1 (op 0) p)

/-- The members of an injective system are injective, and the global sections of a member are those
of the next one, up to a kernel. -/
theorem injective_member (V : WeilSystem S F R) [Injective V] (m : ℕ) :
    Injective ((member S F R m).obj V) ∧
      Epi ((sections S F R).map ((memberMap S F R m).app V)) := by
  have : Injective ((ofSystem S F R).obj V) :=
    Injective.injective_of_adjoint (systemEquivalence S F R).symm.toAdjunction V
  obtain ⟨h, _⟩ := Supplements.Towers.injective_obj_and_isSplitEpi_map ((ofSystem S F R).obj V) m
  exact ⟨h, inferInstanceAs (Epi ((sections S F R).map
    (((ofSystem S F R).obj V).map (homOfLE m.le_succ).op)))⟩

end

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] (R : Type) [CommRing R] (j : ℤ)

/-- The cohomology of Weil sheaves over the algebraic closure. -/
def derivedSections : Plus (WeilModule S F R) ⥤ Rep.{1} R (Multiplicative ℤ) :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  (sections S F R).rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ j

/-- The maps from the cohomology of a system to that of its members. -/
def toDerivedSections (m : ℕ) : derivedPushforward S F R j ⟶
    (member S F R m).mapDerivedPlus ⋙ derivedSections S F R j :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  Functor.whiskerRight (Supplements.Towers.derivedComp (toSections S F R m))
    (Plus.homologyFunctor _ j)

variable {S F R j}

/-- The cohomology of a complex of systems is the limit of the cohomology of its members, if that of
the members is finite. -/
theorem existsUnique_derivedPushforward {K : Plus (WeilSystem S F R)}
    (hK : ∀ m, Finite ((derivedSections S F R (j - 1)).obj ((member S F R m).mapDerivedPlus.obj K)))
    {h : ∀ m, (derivedSections S F R j).obj ((member S F R m).mapDerivedPlus.obj K)}
    (hh : ∀ m, (derivedSections S F R j).map
      ((NatTrans.mapDerivedPlus (memberMap S F R m)).app K) (h (m + 1)) = h m) :
    ∃! g : (derivedPushforward S F R j).obj K,
      ∀ m, (toDerivedSections S F R j m).app K g = h m := by
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  exact Supplements.Towers.existsUnique_derived (toSections_comp S F R)
    (V := forget₂ (Rep.{1} R (Multiplicative ℤ)) (ModuleCat.{1} R))
    (fun V x hx ↦ existsUnique_component V x hx)
    (StatementNotions.WebsterWilliamson.isAcyclicClass_injective _)
    (fun V _ m ↦ injective_member V m) hK hh

end WebsterWilliamson.WeilModule
