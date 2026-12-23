import Canon.MatrixFactorization.Equivariant.Square
import Canon.OblomkovRozansky.FreeHilbertLocal
import Mathlib.Data.ZMod.Basic

/-!
# Hypercohomology on the free flag Hilbert scheme

The hypercohomology of a periodic complex on the free flag Hilbert scheme is computed on the
cover of the stable locus by the charts: the total complex of the Čech differential, the
Chevalley–Eilenberg differential of the unipotent radical of `B` and the differential of the
complex, in the invariants of the torus.  The invariants of the unipotent group are derived by the
Chevalley–Eilenberg complex, and those of the torus are exact.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.hyperDifferential P`: the total differential.
* `OblomkovRozansky.PeriodicComplex.Hypercohomology P q t ε`: the piece of degree `q^q t^t` and
  parity `ε` of the hypercohomology.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-- The point with the trivial action of `B × T_sc`. -/
def trivialSpace (n : ℕ) : BorelSpace Unit unitFunctions n 1 where
  Point := Unit
  action :=
    { smul := fun _ z => z
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  ring := ⊤
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul := fun a _ => by
    convert Subalgebra.algebraMap_mem (prodRing (equivGroupRing unitFunctions n 1) ⊤) (a ()) using 1
    exact funext fun p => congrArg a (Subsingleton.elim _ ())

theorem mem_cochains_trivialSpace {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n 1) → (trivialSpace n).Point → W) : m ∈ (trivialSpace n).cochains W :=
  fun T => by
    convert const_mem_regularMaps (R := (trivialSpace n).ring) (m T ()) using 1
    exact funext fun z => rfl

/-- The Chevalley–Eilenberg differential of the unipotent radical of `B` on the forms with values
in a rational representation. -/
def ceMap {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ) :
    (Finset (Root n 1) → W) →ₗ[ℂ] (Finset (Root n 1) → W) where
  toFun x T := (trivialSpace n).ce ρ (fun U _ => x U) T ()
  map_add' x y := funext fun T => congrFun (congrFun (BorelSpace.ceOn_add hρ
    (mem_cochains_trivialSpace fun U _ => x U) (mem_cochains_trivialSpace fun U _ => y U)) T) ()
  map_smul' c x := funext fun T => congrFun (congrFun (BorelSpace.ceOn_smul hρ c
    (mem_cochains_trivialSpace fun U _ => x U)) T) ()

namespace PeriodicComplex

variable (P : PeriodicComplex n)

/-- The cochains: to a set of charts and a set of roots, a section over the intersection. -/
abbrev Cochain : Type :=
  ∀ J : Finset (ChartIndex n), Finset (Root n 1) → P.Local J

/-- The endomorphism induced on the sections over an intersection of charts. -/
abbrev localMap (J : Finset (ChartIndex n)) (f : Module.End (functions n) P.carrier) :
    Module.End (functions n) (P.Local J) :=
  LocalizedCech.localEnd (fun w : ChartIndex n => chartFunction w) P.toLocal J f

/-- The restriction to an intersection of more charts, as a complex linear map. -/
abbrev restriction (I J : Finset (ChartIndex n)) : P.Local I →ₗ[ℂ] P.Local J :=
  (LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal I J).restrictScalars ℂ

/-- The total differential: the Čech differential, the Chevalley–Eilenberg differential with the
sign of the Čech degree, and the differential of the complex with the sign of both degrees. -/
def hyperDifferential : Module.End ℂ P.Cochain :=
  LinearMap.pi fun J => LinearMap.pi fun T =>
    (-1 : ℂ) ^ (J.card + T.card) •
        ((P.localMap J P.differential).restrictScalars ℂ ∘ₗ LinearMap.proj T ∘ₗ LinearMap.proj J) +
      ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
        (P.restriction (J.erase i) J ∘ₗ LinearMap.proj T ∘ₗ LinearMap.proj (J.erase i)) +
      (-1 : ℂ) ^ J.card •
        (LinearMap.proj T ∘ₗ ceMap (P.isRationalRep_localRep J) ∘ₗ LinearMap.proj J)

/-- A component of the total differential. -/
theorem hyperDifferential_apply (x : P.Cochain) (J : Finset (ChartIndex n))
    (T : Finset (Root n 1)) :
    P.hyperDifferential x J T =
      (-1 : ℂ) ^ (J.card + T.card) • P.localMap J P.differential (x J T) +
        ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
          P.restriction (J.erase i) J (x (J.erase i) T) +
        (-1 : ℂ) ^ J.card • ceMap (P.isRationalRep_localRep J) (x J) T := by
  simp [hyperDifferential]

/-- The cochains of the cover, of degree `q^q t^t` and parity `ε`, invariant under the torus: each
step of the Čech degree and each generator of the forms has the degree `t` and odd parity. -/
def gradedCochains (q t : ℤ) (ε : ZMod 2) : Submodule ℂ P.Cochain where
  carrier := {x | ∀ J T, (J = ∅ → x J T = 0) ∧
    P.localMap J P.sign (x J T) = (-1 : ℂ) ^ (ε.val + J.card + 1 + T.card) • x J T ∧
    ∀ s : StrongGroup Unit n 1,
      (monomialWeight Unit T s : ℂ) • P.localRep J (strongIncl Unit n 1 s) (x J T) =
        ((s.2.2.1 : ℂ) ^ (-q) * (s.2.2.2 : ℂ) ^ ((J.card : ℤ) - 1 - t)) • x J T}
  add_mem' {x y} hx hy J T := by
    obtain ⟨hx₀, hx₁, hx₂⟩ := hx J T
    obtain ⟨hy₀, hy₁, hy₂⟩ := hy J T
    refine ⟨fun h => by simp [hx₀ h, hy₀ h], by simp [hx₁, hy₁], fun s => ?_⟩
    simp [hx₂ s, hy₂ s]
  zero_mem' J T := by simp
  smul_mem' c x hx J T := by
    obtain ⟨hx₀, hx₁, hx₂⟩ := hx J T
    refine ⟨fun h => by simp [hx₀ h], ?_, fun s => ?_⟩
    · show P.localMap J P.sign (c • x J T) = _
      rw [LinearMap.map_smul_of_tower, hx₁, smul_comm]
      rfl
    · show (monomialWeight Unit T s : ℂ) • P.localRep J (strongIncl Unit n 1 s) (c • x J T) = _
      rw [map_smul, smul_comm, hx₂ s, smul_comm]
      rfl

/-- The restriction of cochains to the nonempty sets of charts. -/
def coverProjection : Module.End ℂ P.Cochain :=
  LinearMap.pi fun J => if J = ∅ then 0 else LinearMap.proj J

/-- The cycles of degree `q^q t^t` and parity `ε`. -/
def hyperCycles (q t : ℤ) (ε : ZMod 2) : Submodule ℂ P.Cochain :=
  P.gradedCochains q t ε ⊓ LinearMap.ker (P.coverProjection * P.hyperDifferential)

/-- The boundaries of degree `q^q t^t` and parity `ε`. -/
def hyperBoundaries (q t : ℤ) (ε : ZMod 2) : Submodule ℂ P.Cochain :=
  (P.gradedCochains q (t - 1) (ε + 1)).map (P.coverProjection * P.hyperDifferential)

/-- The piece of degree `q^q t^t` and parity `ε` of the hypercohomology of a periodic complex on
the free flag Hilbert scheme: cycles modulo boundaries in the torus-invariant cochains of the Čech
cover of the stable locus by the charts (`mem_stableLocus_iff_exists_chart`), with the
Chevalley–Eilenberg cochains of the unipotent radical as values.  This computes the hypercohomology
in the sense of derived functors, naturally in the complex: it is the right derived functor of the
homology of the sections on the free flag Hilbert scheme, which are the families of sections over
the charts that agree on the overlaps and that `B` fixes (`bijective_toRightDerived`), and its
elements are the maps to the complex in the periodic derived category from the structure sheaf with
the function `1` in degree `q^q t^t` and of parity `ε` (`bijective_toDerived`).  As `B` acts freely,
the Čech complex of the sections over the charts that `B` fixes has the same cohomology
(`bijective_ofQuotientHypercohomology`).  The total differential squares to zero and is homogeneous,
so the boundaries are cycles (`hyperBoundaries_le_hyperCycles`); the action being rational, the
derivatives along the root subgroups exist (`hasDerivAt_curveDeriv`).  Quasi-isomorphisms on the
stable locus induce bijections (`bijective_hypercohomologyMap`).

See more: oblomkov-rozansky-knot-homology-sheaves p.18; the total differential p.20
See more: oblomkov-rozansky-knot-homology-sheaves p.15, the affine cover of the stable locus
Convention: a vector of degree `q^a t^b` is acted on by `λ^(-a) μ^(-b)`; one step of the Čech degree and one generator of the forms raise the `t`-degree by one and change the parity, as the differentials have degree `t`; the charts are those of the chart minors, with union the stable locus. -/
abbrev Hypercohomology (q t : ℤ) (ε : ZMod 2) : Type :=
  P.hyperCycles q t ε ⧸ (P.hyperBoundaries q t ε).submoduleOf (P.hyperCycles q t ε)

end PeriodicComplex

end OblomkovRozansky
