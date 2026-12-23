import Canon.Other.Proofs.Category.Fusion.Component.Braided
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.Ribbon.Equivalence

/-!
# Modular categories with a non-simple unit, their factors and anomalies

In the classification of three-dimensional extended field theories a modular category may have
several simple summands in its unit object, the factors; it is then cut by them into finitely many
modular categories with simple unit, each with its own Gauss sums and anomaly. The zero category,
with no factor at all, is allowed.
-/

universe w v u

namespace Canon

open CategoryTheory

section

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The component category of a factor of a multifusion category is a fusion category. -/
instance [IsMultifusionCategory k C] (U : UnitComponent C) :
    IsFusionCategory k U.prop.FullSubcategory :=
  U.isFusionCategory k

variable [BraidedCategory C] [RibbonCategory C]

variable (C) in
/-- A modular category whose unit object need not be simple: a multifusion category with a
ribbon structure in which each factor, the component category of a simple summand of the unit, is
a modular category: a fusion category with invertible S-matrix.


-/
class IsMultimodularCategory [IsAlgClosed k] : Prop extends IsMultifusionCategory k C where
  /-- Each factor is a modular category with simple unit. -/
  isModular_component : ∀ U : UnitComponent C, IsModularCategory k U.prop.FullSubcategory

instance [IsMultimodularCategory k C] (U : UnitComponent C) :
    IsModularCategory k U.prop.FullSubcategory :=
  IsMultimodularCategory.isModular_component U

variable [IsMultifusionCategory k C] (U : UnitComponent C)

/-- The Gauss sum `p⁺` of a factor: the sum, over the simple objects that the factor preserves,
of the twist times the square of the dimension.

-/
noncomputable def factorGaussSum : k :=
  haveI := IsMultifusionCategory.finite_simpleClass (k := k) (C := U.prop.FullSubcategory)
  gaussSum k U.prop.FullSubcategory

/-- The Gauss sum `p⁻` of a factor: the sum, over the simple objects that the factor preserves,
of the inverse twist times the square of the dimension.

-/
noncomputable def factorGaussSumInv : k :=
  haveI := IsMultifusionCategory.finite_simpleClass (k := k) (C := U.prop.FullSubcategory)
  gaussSumInv k U.prop.FullSubcategory

/-- The anomaly of a factor: the ratio `p⁺ / p⁻` of its two Gauss sums.


-/
noncomputable def factorAnomaly : k :=
  factorGaussSum k U / factorGaussSumInv k U

variable (C)

/-- A multimodular category is anomaly-free if the anomaly of each of its factors is the
identity, that is if `p⁺ = p⁻` in each factor.

-/
def IsAnomalyFree : Prop :=
  ∀ U : UnitComponent C, factorGaussSum k U = factorGaussSumInv k U

/-- A choice, for each factor, of a square root of its anomaly.


-/
structure AnomalyRoot where
  /-- The root attached to a factor. -/
  root : UnitComponent C → k
  /-- It depends only on the isomorphism class of the factor. -/
  root_congr : ∀ U V : UnitComponent C, Nonempty (U.obj ≅ V.obj) → root U = root V
  /-- Its square is the anomaly of the factor. -/
  root_sq : ∀ U : UnitComponent C, root U ^ 2 = factorAnomaly k U

end

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- A modular category over `k` whose unit need not be simple, bundled with all of its structure.

-/
structure MultimodularCat extends MultifusionCat.{w, v, u} k where
  /-- The braiding. -/
  [braided : BraidedCategory toMultifusionCat.carrier]
  /-- The ribbon structure. -/
  [ribbon : RibbonCategory toMultifusionCat.carrier]
  /-- Each factor is modular. -/
  [isMultimodular : IsMultimodularCategory k toMultifusionCat.carrier]

instance MultimodularCat.braidedCategory (C : MultimodularCat.{w, v, u} k) :
    BraidedCategory C.carrier :=
  C.braided

instance (C : MultimodularCat.{w, v, u} k) : RibbonCategory C.carrier :=
  C.ribbon

instance (C : MultimodularCat.{w, v, u} k) : IsMultimodularCategory k C.carrier :=
  C.isMultimodular

/-- A pair `(C, a)`: a modular category, unit not necessarily simple, together with a chosen square root
of its anomaly in each factor.

-/
structure RootedMultimodularCat extends MultimodularCat.{w, v, u} k where
  /-- The square roots of the anomalies. -/
  anomalyRoot : AnomalyRoot k toMultimodularCat.carrier

variable {k}

/-- Two modular categories with possibly non-simple unit are equivalent if a linear braided
monoidal equivalence between them preserves the twist.

-/
def MultimodularCat.Equivalent (C D : MultimodularCat.{w, v, u} k) : Prop :=
  RibbonTensorEquivalent k C.carrier D.carrier

/-- Two pairs `(C, a)` and `(D, b)` are equivalent if a linear braided monoidal equivalence that
preserves the twist carries `a` to `b`: the root of a factor is that of the factor matching its
image.

-/
def RootedMultimodularCat.Equivalent (C D : RootedMultimodularCat.{w, v, u} k) : Prop :=
  ∃ (F : C.carrier ⥤ D.carrier) (_ : F.Monoidal),
    IsRibbonFunctor F ∧ F.Additive ∧ Functor.Linear k F ∧ F.IsEquivalence ∧
      ∀ (U : UnitComponent C.carrier) (V : UnitComponent D.carrier),
        Nonempty (F.obj U.obj ≅ V.obj) → C.anomalyRoot.root U = D.anomalyRoot.root V

end Canon
