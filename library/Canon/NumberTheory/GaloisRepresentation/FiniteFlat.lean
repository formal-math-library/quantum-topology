import Canon.NumberTheory.LocalField.Inertia
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology


noncomputable section

open CategoryTheory IsLocalRing WithConv

universe u v w

namespace Representation

variable {O : Type u} {G : Type v} {M : Type w} [CommRing O] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module O M]

def IsFiniteDiscrete (ρ : Representation O G M) : Prop :=
  Finite M ∧ ∀ x y : M, IsOpen {g : G | ρ g x = y}

structure IsProfinite [TopologicalSpace M] (ρ : Representation O G M) : Prop where
  isTopologicalAddGroup : IsTopologicalAddGroup M
  compactSpace : CompactSpace M
  t2Space : T2Space M
  continuous_act : Continuous fun x : G × M => ρ x.1 x.2
  hasBasis : (nhds (0 : M)).HasBasis
    (fun U : Submodule O M => IsOpen (U : Set M) ∧ ∀ g, ∀ x ∈ U, ρ g x ∈ U) fun U => U

variable {ℓ : ℕ} [Fact ℓ.Prime]

def IsGood [TopologicalSpace M] (ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M) : Prop :=
  ∀ U : Submodule O M, IsOpen (U : Set M) → (∀ σ, ∀ x ∈ U, ρ σ x ∈ U) →
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℤ_[ℓ] A) (_ : Coalgebra.IsCocomm ℤ_[ℓ] A)
      (_ : Module.Finite ℤ_[ℓ] A) (_ : Module.Flat ℤ_[ℓ] A)
      (e : Multiplicative (M ⧸ U) ≃* WithConv (A →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)),
      ∀ σ x, e (.ofAdd (U.mkQ (ρ σ x))) = toConv
        (((σ : PadicAlgCl ℓ →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ).restrictScalars ℤ_[ℓ]).comp
          (e (.ofAdd (U.mkQ x))).ofConv)

def IsOrdinary [Algebra ℤ_[ℓ] O] [TopologicalSpace M]
    (ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M) : Prop :=
  ∃ N : Submodule O M, IsClosed (N : Set M) ∧ (∀ σ, ∀ x ∈ N, ρ σ x ∈ N) ∧
    (∀ σ ∈ PadicAlgCl.inertia ℓ, ∀ x ∈ N,
      ρ σ x = algebraMap ℤ_[ℓ] O (cyclotomicCharacter (PadicAlgCl ℓ) ℓ σ.toRingEquiv) • x) ∧
    ∀ σ ∈ PadicAlgCl.inertia ℓ, ∀ x, ρ σ x - x ∈ N

def IsSemistable [Algebra ℤ_[ℓ] O] [TopologicalSpace M]
    (ρ : Representation O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) M) : Prop :=
  ρ.IsGood ∨ ρ.IsOrdinary

end Representation

abbrev ProfiniteOGRep (O : Type u) (G : Type v) [CommRing O] [TopologicalSpace O] [Group G]
    [TopologicalSpace G] :=
  ObjectProperty.FullSubcategory fun X : TopRep.{w} O G => X.ρ.toRepresentation.IsProfinite

namespace Matrix.GeneralLinearGroup

variable (O : Type u) {R G n : Type*} [CommRing O] [CommRing R] [Algebra O R] [Monoid G]
  [Fintype n] [DecidableEq n]

def toRepresentation (ρ : G →* GL n R) : Representation O G (n → R) where
  toFun g := (Matrix.mulVecLin (ρ g : Matrix n n R)).restrictScalars O
  map_one' := LinearMap.ext fun v => by
    simp only [map_one, Units.val_one, Matrix.mulVecLin_one, LinearMap.restrictScalars_id,
      LinearMap.id_coe, id_eq, Module.End.one_apply]
  map_mul' g h := LinearMap.ext fun v => by
    simp only [map_mul, Units.val_mul, LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, Module.End.mul_apply]

variable {O} [IsLocalRing O] [IsLocalRing R] [IsLocalHom (algebraMap O R)]

def reduction (h : Function.Bijective (ResidueField.map (algebraMap O R))) (ρ : G →* GL n R) :
    G →* GL n (ResidueField O) :=
  (map ((RingEquiv.ofBijective _ h).symm.toRingHom.comp (residue R))).comp ρ

end Matrix.GeneralLinearGroup

namespace PadicAlgCl

open Matrix.GeneralLinearGroup

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type u} {R : Type v} [CommRing O] [CommRing R]
  [IsLocalRing R] [Algebra O R] (ψ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* Oˣ)
  (ρ : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) →* GL (Fin 2) R)

def IsGoodRep : Prop :=
  (∀ σ ∈ inertia ℓ, det (ρ σ) = Units.map (algebraMap O R) (ψ σ)) ∧
    letI : TopologicalSpace R := (maximalIdeal R).adicTopology; (toRepresentation O ρ).IsGood

variable [Algebra ℤ_[ℓ] O]

def IsOrdinaryRep : Prop :=
  (∀ σ ∈ inertia ℓ, det (ρ σ) = Units.map (algebraMap O R) (ψ σ)) ∧
    letI : TopologicalSpace R := (maximalIdeal R).adicTopology; (toRepresentation O ρ).IsOrdinary

def IsSemistableRep : Prop :=
  (∀ σ ∈ inertia ℓ, det (ρ σ) = Units.map (algebraMap O R) (ψ σ)) ∧
    letI : TopologicalSpace R := (maximalIdeal R).adicTopology; (toRepresentation O ρ).IsSemistable

end PadicAlgCl

abbrev PadicAlgCl.GoodFiniteRep (ℓ : ℕ) [Fact ℓ.Prime] (O : Type u) [CommRing O] :=
  ObjectProperty.FullSubcategory fun V : Rep.{w} O Gal(PadicAlgCl ℓ/ℚ_[ℓ]) =>
    V.ρ.IsFiniteDiscrete ∧ letI : TopologicalSpace V := ⊥; V.ρ.IsGood

structure FiniteFlatGroupSchemeWithAction (ℓ : ℕ) [Fact ℓ.Prime] (O : Type u) [CommRing O] where
  carrier : Type
  [commRing : CommRing carrier]
  [hopfAlgebra : HopfAlgebra ℤ_[ℓ] carrier]
  [isCocomm : Coalgebra.IsCocomm ℤ_[ℓ] carrier]
  [finite : Module.Finite ℤ_[ℓ] carrier]
  [flat : Module.Flat ℤ_[ℓ] carrier]
  act : O → carrier →ₐc[ℤ_[ℓ]] carrier
  act_one : act 1 = BialgHom.id ℤ_[ℓ] carrier
  act_mul (a b : O) : act (a * b) = (act b).comp (act a)
  act_add (a b : O) :
    toConv (act (a + b)).toAlgHom = toConv (act a).toAlgHom * toConv (act b).toAlgHom

namespace FiniteFlatGroupSchemeWithAction

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type u} [CommRing O]

attribute [instance] commRing hopfAlgebra isCocomm finite flat

@[ext]
structure Hom (F F' : FiniteFlatGroupSchemeWithAction ℓ O) where
  toBialgHom : F'.carrier →ₐc[ℤ_[ℓ]] F.carrier
  comp_act (a : O) : toBialgHom.comp (F'.act a) = (F.act a).comp toBialgHom

instance category : Category (FiniteFlatGroupSchemeWithAction ℓ O) where
  Hom F F' := Hom F F'
  id F := ⟨BialgHom.id _ _, fun a => by rw [BialgHom.id_comp, BialgHom.comp_id]⟩
  comp f g := ⟨f.toBialgHom.comp g.toBialgHom, fun a => by
    rw [BialgHom.comp_assoc, g.comp_act, ← BialgHom.comp_assoc, f.comp_act, BialgHom.comp_assoc]⟩
  id_comp f := Hom.ext (BialgHom.id_comp _)
  comp_id f := Hom.ext (BialgHom.comp_id _)
  assoc f g h := Hom.ext (BialgHom.comp_assoc _ _ _)

@[ext]
theorem hom_ext {F F' : FiniteFlatGroupSchemeWithAction ℓ O} {f g : F ⟶ F'}
    (h : f.toBialgHom = g.toBialgHom) : f = g :=
  Hom.ext h

end FiniteFlatGroupSchemeWithAction
