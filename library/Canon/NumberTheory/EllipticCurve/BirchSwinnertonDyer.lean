import Canon.NumberTheory.EllipticCurve.Conductor
import Canon.NumberTheory.ModularForms.ModularParametrization
import Canon.NumberTheory.ModularForms.HeckeAlgebra.WeightTwo
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Torsion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

open Complex MeasureTheory CongruenceSubgroup IsLocalRing CategoryTheory

noncomputable section

namespace WeierstrassCurve

/-- The integral `∫_{E(ℝ)} |ω|` of the invariant differential `ω = dx/(2y + a₁x + a₃)` of a model
`W` over `ℝ`. As `2y + a₁x + a₃ = ±√g(x)`, `g = 4x³ + b₂x² + 2b₄x + b₆`, `E(ℝ)` double covers
`{g ≥ 0}`, so this is `2 ∫_{g > 0} g^{-1/2} dx` (the integrand is `0` where `g ≤ 0`, as `√t = 0`
for `t ≤ 0`). Junk `0` on singular models (`Δ = 0`): cuspidal, crunodal and acnodal alike (the
integral itself converges on an acnodal curve, e.g. to `π` for `y² = x³ - x²`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-con-real-period-of-an-elliptic-curve. -/
def realPeriodOfModel (W : WeierstrassCurve ℝ) : ℝ :=
  if W.Δ = 0 then 0 else 2 * ∫ x : ℝ, (√(4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹

open Classical in
/-- The real period `Ω = ∫_{E(ℝ)} |ω|` of `E` over `ℚ`, `ω` the Néron differential: the invariant
differential of a global minimal model `M : W.GlobalMinimalModel` (minimal at every `ℚ_p`; two
differ by `u = ±1`, so `|ω|` is well defined). Junk `0` if there is no global minimal model (there
always is one over `ℚ`), and `0` for singular `W`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-con-real-period-of-an-elliptic-curve. -/
def realPeriod (W : WeierstrassCurve ℚ) : ℝ :=
  if h : Nonempty W.GlobalMinimalModel then
    (h.some.model.baseChange ℝ).realPeriodOfModel
  else 0

/-- The winding number `M`: `∫_0^{i∞} φ^*ω = M ∫_{E(ℝ)} ω`, `φ^*ω = 2πi f(z) dz = f dq/q` the
pullback of the Néron differential along the modular parametrisation, `∫_{E(ℝ)} ω = Ω`; so
`M = 2πi ∫_0^∞ f(iy) i dy / Ω = -L(f, 1)/Ω`. That `f` is attached to `E` is left to statements.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-con-winding-number. -/
def windingNumber (W : WeierstrassCurve ℚ) {N : ℕ} [NeZero N]
    (f : {f : CuspForm (Gamma0 N) 2 // f.IsNewform}) : ℂ :=
  2 * Real.pi * I * (∫ y in Set.Ioi (0 : ℝ), f.1 (UpperHalfPlane.ofComplex (y * I)) * I) /
    W.realPeriod

section Regulator

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K)

/-- The regulator `det(⟨Pᵢ, Pⱼ⟩)` of a finite family of points, for the Néron–Tate pairing.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-regulator-of-the-n-ron-tate-height-pairing. -/
def heightRegulator {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → W.toAffine.Point) : ℝ :=
  (Matrix.of fun i j ↦ W.heightPairing (P i) (P j)).det

open Classical in
/-- The regulator `R(E/K) = det(⟨Pᵢ, Pⱼ⟩)` for points `P₁, …, P_r` lifting a `ℤ`-basis of
`E(K)/E(K)_tors` (so `R = 1` in rank `0`); junk `0` if that quotient has no finite basis (it
always has one, by Mordell–Weil).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-regulator-of-the-n-ron-tate-height-pairing. -/
def regulator : ℝ :=
  if h : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) ℤ
      (W.toAffine.Point ⧸ AddCommGroup.torsion W.toAffine.Point)) then
    W.heightRegulator fun i ↦ Function.surjInv QuotientAddGroup.mk_surjective (h.choose_spec.some i)
  else 0

end Regulator

section Tamagawa

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open Classical in
/-- `E₀(K)`, the points of a minimal model `W` reducing to a nonsingular point of `W.reduction R`:
`O`, the points with a non-integral coordinate (they reduce to `O`), and the integral `(x, y)` with
`(x̄, ȳ)` nonsingular. The set is already a subgroup (Silverman VII.2.1); the closure records it.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tamagawa-number. -/
def nonsingularReduction (W : WeierstrassCurve K) [IsMinimal R W] :
    AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure {P | ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
    P = Affine.Point.some x y h → ∀ a b : R, algebraMap R K a = x → algebraMap R K b = y →
      (W.reduction R).toAffine.Nonsingular (residue R a) (residue R b)}

open Classical in
/-- The Tamagawa number `c = [E(K) : E₀(K)]` over the fraction field `K` of a complete DVR `R`,
computed on a minimal model; `1` at good reduction, junk `0` if the index is infinite (it is
finite). Completeness is needed: over a non-henselian DVR the points of the special fibre need not
lift, and `E(K)/E₀(K)` is then only a subgroup of the component group.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tamagawa-number. -/
def tamagawaNumber [IsAdicComplete (maximalIdeal R) R] (W : WeierstrassCurve K) : ℕ :=
  (nonsingularReduction R (W.minimal R)).index

/-- The Tamagawa number `c_p = [E(ℚ_p) : E₀(ℚ_p)]` of `E` over `ℚ` at the prime `p`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tamagawa-number. -/
def tamagawaNumberAt (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℕ :=
  tamagawaNumber ℤ_[p] (W.baseChange ℚ_[p])

end Tamagawa

section TateShafarevich

variable (W : WeierstrassCurve ℚ)

local notation "ℚ̄" => AlgebraicClosure ℚ

/-- The Galois module `E(F̄)`, `F̄ = AlgebraicClosure F`, `F ⊇ ℚ`, with the discrete topology.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
def galoisPoints (F : Type) [Field F] [CharZero F] : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

section galoisPoints

variable (F : Type) [Field F] [CharZero F]

open Classical in
/-- The group law of `E(F̄)` (Mathlib's, for the classical `DecidableEq F̄`), as an instance on
`galoisPoints`, so that statements about `galoisPoints`, `galoisH1` and `tateShafarevich` need no
`open scoped Classical`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
instance : AddCommGroup (W.galoisPoints F) :=
  inferInstanceAs (AddCommGroup (W.baseChange (AlgebraicClosure F)).toAffine.Point)

/-- `E(F̄)` carries the discrete topology.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
instance : TopologicalSpace (W.galoisPoints F) := ⊥

/-- The topology on `E(F̄)` is discrete.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
instance : DiscreteTopology (W.galoisPoints F) := ⟨rfl⟩

/-- `E(F̄)` is a topological group (every map out of a discrete space is continuous).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
instance : IsTopologicalAddGroup (W.galoisPoints F) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- The `ℤ`-action on the discrete group `E(F̄)` is continuous.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
instance : ContinuousSMul ℤ (W.galoisPoints F) := ⟨continuous_of_discreteTopology⟩

end galoisPoints

open Classical in
/-- The action `P ↦ σ(P)` of `σ ∈ Gal(F̄/F)` on `E(F̄)`, coordinatewise.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
def galoisAction {F : Type} [Field F] [CharZero F]
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : W.galoisPoints F →+ W.galoisPoints F :=
  Affine.Point.map (W' := W.toAffine) (σ.toAlgHom.restrictScalars ℚ)

/-- `E(F̄)` as a continuous `ℤ`-linear representation of `Gal(F̄/F)` (Krull topology).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
def galoisRep (F : Type) [Field F] [CharZero F] :
    ContRepresentation ℤ (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (W.galoisPoints F) :=
  .ofMonoidHom
    { toFun σ := ⟨(W.galoisAction σ).toIntLinearMap, continuous_of_discreteTopology⟩
      map_one' := by
        ext P
        change W.galoisAction 1 P = P
        unfold galoisAction
        cases P <;> rfl
      map_mul' σ τ := by
        ext P
        change W.galoisAction (σ * τ) P = W.galoisAction σ (W.galoisAction τ P)
        unfold galoisAction
        cases P <;> rfl }

/-- The discrete `Gal(F̄/F)`-module `E(F̄)` as an object of Mathlib's `TopRep ℤ`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
abbrev galoisModule (F : Type) [Field F] [CharZero F] :
    TopRep ℤ (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  TopRep.of (W.galoisRep F)

/-- `H¹(F, E) = H¹_cont(Gal(F̄/F), E(F̄))`, Mathlib's `continuousCohomology 1`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
abbrev galoisH1 (F : Type) [Field F] [CharZero F] : TopModuleCat ℤ :=
  continuousCohomology 1 (W.galoisModule F)

/-- The embedding `ι : ℚ̄ → F̄` over `ℚ` (`IsAlgClosed.lift`) along which `G_F` restricts to `G_ℚ`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
def localEmbedding (F : Type) [Field F] [CharZero F] : ℚ̄ →ₐ[ℚ] AlgebraicClosure F :=
  haveI : Algebra.IsAlgebraic ℚ ℚ̄ := by convert AlgebraicClosure.isAlgebraic ℚ <;> rfl
  IsAlgClosed.lift

/-- The restriction `Gal(F̄/F) → Gal(ℚ̄/ℚ)`, `τ ↦ σ` with `ι σ = τ ι` (`ι = localEmbedding F`):
the decomposition-group map, continuous for the Krull topologies.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
def restrictionHom (F : Type) [Field F] [CharZero F] :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →ₜ* (ℚ̄ ≃ₐ[ℚ] ℚ̄) :=
  letI : Algebra ℚ̄ (AlgebraicClosure F) := (localEmbedding F).toAlgebra
  haveI : IsScalarTower ℚ ℚ̄ (AlgebraicClosure F) :=
    .of_algebraMap_eq fun x ↦ ((localEmbedding F).commutes x).symm
  haveI : Algebra.IsAlgebraic ℚ ℚ̄ := by convert AlgebraicClosure.isAlgebraic ℚ <;> rfl
  haveI : Normal ℚ ℚ̄ :=
    haveI : IsAlgClosure ℚ ℚ̄ := ⟨inferInstance, inferInstance⟩
    IsAlgClosure.normal ℚ ℚ̄
  { toMonoidHom := (AlgEquiv.restrictNormalHom ℚ̄).comp (AlgEquiv.restrictScalarsHom ℚ)
    continuous_toFun := by
      refine continuous_of_continuousAt_one (M := ℚ̄ ≃ₐ[ℚ] ℚ̄)
        ((AlgEquiv.restrictNormalHom ℚ̄).comp (AlgEquiv.restrictScalarsHom ℚ))
        (continuousAt_def.mpr fun N hN ↦ ?_)
      rw [map_one, krullTopology_mem_nhds_one_iff] at hN
      obtain ⟨L, hL, hLN⟩ := hN
      obtain ⟨t, ht⟩ := Module.finite_def.mp hL
      let S : Set (AlgebraicClosure F) := (fun y : L ↦ localEmbedding F y) '' t
      have : Finite S := (t.finite_toSet.image _).to_subtype
      refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff F _ _).mpr
        ⟨IntermediateField.adjoin F S, IntermediateField.finiteDimensional_adjoin
          fun x _ ↦ Algebra.IsIntegral.isIntegral x, subset_rfl⟩) fun τ hτ ↦ hLN ?_
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
      intro x hx
      have hfix : ∀ y ∈ (t : Set L),
          ((τ.restrictScalars ℚ).restrictNormal ℚ̄) y = y :=
        fun y hy ↦ (localEmbedding F).injective <|
          (AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) ℚ̄ y).trans
            (hτ _ (IntermediateField.subset_adjoin F S ⟨y, hy, rfl⟩))
      have hx' : (⟨x, hx⟩ : L) ∈ Submodule.span ℚ (t : Set L) := ht ▸ Submodule.mem_top
      exact LinearMap.eqOn_span'
        (f := ((τ.restrictScalars ℚ).restrictNormal ℚ̄).toLinearMap.comp L.val.toLinearMap)
        (g := L.val.toLinearMap) (fun y hy ↦ hfix y hy) hx' }

open Classical in
/-- The `Gal(F̄/F)`-equivariant map `E(ℚ̄) → E(F̄)`, `P ↦ ι(P)`, from the restriction of `E(ℚ̄)`
along `restrictionHom F`: the coefficient map of `localization F`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
def localPointsHom (F : Type) [Field F] [CharZero F] :
    TopRep.res (restrictionHom F).toMonoidHom (W.galoisModule ℚ) ⟶ W.galoisModule F :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨(Affine.Point.map (W' := W.toAffine) (localEmbedding F) :
        W.galoisPoints ℚ →+ W.galoisPoints F).toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' τ := by
        have hcomm : (localEmbedding F).comp (restrictionHom F τ).toAlgHom =
            (τ.toAlgHom.restrictScalars ℚ).comp (localEmbedding F) := by
          let _ : Algebra ℚ̄ (AlgebraicClosure F) := (localEmbedding F).toAlgebra
          have : IsScalarTower ℚ ℚ̄ (AlgebraicClosure F) :=
            .of_algebraMap_eq fun x ↦ ((localEmbedding F).commutes x).symm
          have : Algebra.IsAlgebraic ℚ ℚ̄ := by convert AlgebraicClosure.isAlgebraic ℚ <;> rfl
          have : Normal ℚ ℚ̄ :=
            haveI : IsAlgClosure ℚ ℚ̄ := ⟨inferInstance, inferInstance⟩
            IsAlgClosure.normal ℚ ℚ̄
          ext x
          exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) ℚ̄ x
        ext P
        change Affine.Point.map (W' := W.toAffine) (localEmbedding F)
          (W.galoisAction (restrictionHom F τ) P) =
            W.galoisAction τ (Affine.Point.map (W' := W.toAffine) (localEmbedding F) P)
        simp only [galoisAction]
        erw [Affine.Point.map_map, Affine.Point.map_map]
        exact congrArg (fun g ↦ Affine.Point.map (W' := W.toAffine) g P) hcomm }

/-- The localization `H¹(ℚ, E) → H¹(F, E)`, Mathlib's `ContinuousCohomology.map` along
`restrictionHom F` and `localPointsHom F`.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
abbrev localization (F : Type) [Field F] [CharZero F] : W.galoisH1 ℚ ⟶ W.galoisH1 F :=
  ContinuousCohomology.map (restrictionHom F) (W.localPointsHom F) 1

/-- The Tate–Shafarevich group `Ш(E/ℚ) = ker(H¹(ℚ, E) → ∏_v H¹(ℚ_v, E))`, `v` over the primes
(`ℚ_p`) and the real place (`ℝ`).
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 119.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003),
Definition 13.2.7.
Catalogue: nt-def-tate-shafarevich-group-6. -/
def tateShafarevich : AddSubgroup (W.galoisH1 ℚ) :=
  (⨅ p : Nat.Primes, haveI : Fact (p : ℕ).Prime := ⟨p.2⟩;
    (W.localization ℚ_[p]).hom.toLinearMap.toAddMonoidHom.ker) ⊓
    (W.localization ℝ).hom.toLinearMap.toAddMonoidHom.ker

end TateShafarevich

end WeierstrassCurve
