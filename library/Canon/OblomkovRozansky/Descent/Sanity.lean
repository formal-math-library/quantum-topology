import Canon.Lemmas.FurtherTheory.OblomkovRozansky.BundleFactorization
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DescentQuotient
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictDescent
import Canon.Lemmas.MatrixFactorization.ScalarForms
import Canon.OblomkovRozansky.FreeHilbertBundle.Sanity
import Canon.OblomkovRozansky.FreeHilbertComplex.Sanity
import Mathlib.RepresentationTheory.Invariants

/-!
# Tests of the descent to the free flag Hilbert scheme

The part of a value that `B` fixes is the complex of the source: the cochains of the unipotent
radical that the torus fixes, with the differential of the factorization plus `d_ce`.  An
equivariant bundle descends to itself.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions)
open scoped TensorProduct

namespace FurtherTheory.DescentSanity

variable {n : ℕ}

/-! ### The invariants of the values -/

/-- The elements of a value given by the cochains that the torus fixes. -/
def toInvariants (P : MixedFactorization (freeTripleSpace n) fun _ => 0) :
    torusForms P →ₗ[ℂ]
      Representation.invariants (((descent n).obj P).rep.comp (borelIncl Unit n)) where
  toFun x := ⟨fixedCochain x, fun _ => Subtype.ext ((actCochain_fixedCochain _ x).trans
    (congrArg (fun y => (fixedCochain y).1) (Subtype.ext (formRep_one x.1))))⟩
  map_add' x y := Subtype.ext (Subtype.ext (funext fun T => funext fun z : ProductPoint _ =>
    (fixedCochain_apply (x + y) T z).trans
      (congrArg₂ (· + ·) (fixedCochain_apply x T z) (fixedCochain_apply y T z)).symm))
  map_smul' a x := Subtype.ext (Subtype.ext (funext fun T => funext fun z : ProductPoint _ =>
    (fixedCochain_apply (a • x) T z).trans (congrArg (a • ·) (fixedCochain_apply x T z)).symm))

theorem bijective_toInvariants (P : MixedFactorization (freeTripleSpace n) fun _ => 0) :
    Function.Bijective (toInvariants P) :=
  ⟨fun _ _ h => fixedCochain_injective (congrArg Subtype.val h), fun m => by
    obtain ⟨x, e⟩ := exists_eq_fixedCochain (m := m.1) fun c => congrArg Subtype.val (m.2 c)
    exact ⟨x, Subtype.ext e.symm⟩⟩

/-- The part of a value that the Borel subgroup fixes: the cochains of the unipotent radical that
the torus fixes, with the differential of the factorization plus `d_ce`. -/
theorem invariants_of_values : ∀ n : ℕ,
    let MF := MixedFactorization (freeTripleSpace n) fun _ => 0
    ∃ e : ∀ P : MF, torusForms P ≃ₗ[ℂ]
      Representation.invariants (((descent n).obj P).rep.comp (borelIncl Unit n)),
    (∀ (P : MF) x, (e P (torusForms.total x)).1 = ((descent n).obj P).differential (e P x).1) ∧
    (∀ (P : MF) x, (e P (torusForms.sign x)).1 = ((descent n).obj P).sign (e P x).1) ∧
    (∀ (P : MF) x τ, (e P (torusForms.scale τ x)).1 =
      ((descent n).obj P).rep ((), 1, τ) (e P x).1) ∧
    ∀ (P Q : MF) (f : P ⟶ Q) x, (e Q (torusForms.map f x)).1 =
      ((descent n).map f).linear (e P x).1 :=
  fun _ => ⟨fun P => LinearEquiv.ofBijective (toInvariants P) (bijective_toInvariants P),
    fun _ x => Subtype.ext (total_fixedCochain x).symm,
    fun _ x => Subtype.ext (totalSign_fixedCochain x).symm,
    fun _ x τ => Subtype.ext (actCochain_fixedCochain ((), 1, τ) x).symm,
    fun _ _ f x => Subtype.ext (act_fixedCochain f x).symm⟩

/-! ### Equivariant bundles -/

/-- The sections of a trivial bundle are the regular maps to its fibre. -/
def bundleSections (U : Type) [AddCommGroup U] [Module ℂ U] :
    functions n ⊗[ℂ] U ≃ₗ[functions n] (freeTripleSpace n).regularModule U :=
  { regularMapsEquiv (functions n) U with
    map_smul' := fun f x => Subtype.ext (funext fun z => by
      show tensorToMaps (functions n) U (f • x) z =
        (f : FreeTriple n → ℂ) z • tensorToMaps (functions n) U x z
      induction x with
      | zero => simp
      | tmul a u => simp [TensorProduct.smul_tmul', mul_smul]
      | add x y hx hy => simp [hx, hy]) }

theorem nonempty_bundle_iso {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ (EquivGroup Unit n 1) U) (hρ : IsRationalRep unitFunctions ρ) :
    Nonempty ((FreeHilbertComplexSanity.structureSheaf n).tensorRep ρ hρ ≅
      sectionsComplex (bundleObj ρ hρ) (isStrict_bundleObj ρ hρ)) := by
  refine ⟨isoOfEquiv (Q := (FreeHilbertComplexSanity.structureSheaf n).tensorRep ρ hρ)
    (Q' := sectionsComplex (bundleObj ρ hρ) (isStrict_bundleObj ρ hρ)) (bundleSections U)
    (fun h x => Subtype.ext (funext fun z => ?_)) (fun x => Subtype.ext (funext fun z => ?_))
    fun x => Subtype.ext (funext fun z => ?_)⟩
  · have e : tensorToMaps (functions n) U ∘ₗ ((functionRep n).tprod ρ) h =
        (freeTripleSpace n).mapRep ρ h ∘ₗ tensorToMaps (functions n) U :=
      TensorProduct.ext' fun a u => funext fun z => (map_smul (ρ h) _ _).symm
    exact congrFun (LinearMap.congr_fun e x) z
  · show tensorToMaps (functions n) U (TensorProduct.AlgebraTensorModule.map
      (LinearMap.id : functions n →ₗ[functions n] functions n) (LinearMap.id : U →ₗ[ℂ] U) x) z =
        tensorToMaps (functions n) U x z
    rw [TensorProduct.AlgebraTensorModule.map_id]
    rfl
  · have e : TensorProduct.AlgebraTensorModule.map
        (0 : functions n →ₗ[functions n] functions n) (LinearMap.id : U →ₗ[ℂ] U) = 0 :=
      LinearMap.ext fun x => LinearMap.congr_fun (TensorProduct.map_zero_left _) x
    refine (congrFun (congrArg (tensorToMaps (functions n) U) (LinearMap.congr_fun e x)) z).trans ?_
    refine (congrFun (map_zero (tensorToMaps (functions n) U)) z).trans ?_
    exact (LinearMap.congr_fun (congrFun (diff_bundleObj ρ hρ ∅) z) _).symm

/-- The equivariant bundle of a representation of `B × T_sc` descends to itself. -/
theorem bundle_to_itself {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ (EquivGroup Unit n 1) U) (hρ : IsRationalRep unitFunctions ρ) :
    ((descent n).obj (bundleObj ρ hρ)).IsDerivedIso
      ((FreeHilbertComplexSanity.structureSheaf n).tensorRep ρ hρ) := by
  obtain ⟨e⟩ := nonempty_bundle_iso ρ hρ
  obtain ⟨e'⟩ := nonempty_sectionsComplex_iso (P := bundleObj ρ hρ)
    (fun T _ => diff_bundleObj ρ hρ T) (isStrict_bundleObj ρ hρ)
  exact ⟨e'.symm ≪≫ (stableQuasiIsos n).Q.mapIso e.symm⟩

/-- The trivial line bundle, the zeroth exterior power, descends to the structure sheaf. -/
theorem trivial_to_structureSheaf :
    ((descent n).obj (bundleObj (exteriorDualRep n 0)
      (isRationalRep_exteriorDualRep 0))).IsDerivedIso
        (FreeHilbertComplexSanity.structureSheaf n) := by
  obtain ⟨e⟩ := bundle_to_itself (exteriorDualRep n 0) (isRationalRep_exteriorDualRep 0)
  obtain ⟨e'⟩ := FreeHilbertBundleSanity.tensor_zero_iso (FreeHilbertComplexSanity.structureSheaf n)
  exact ⟨e ≪≫ (stableQuasiIsos n).Q.mapIso e'⟩

theorem value_not_zero : ∃ P : MixedFactorization (freeTripleSpace 1) fun _ => 0,
    ¬((descent 1).obj P).IsDerivedIso (FreeHilbertComplexSanity.zero 1) :=
  ⟨_, fun ⟨e⟩ => FreeHilbertComplexSanity.structureSheaf_not_iso_zero
    (trivial_to_structureSheaf.map fun e' => e'.symm ≪≫ e)⟩

/-! ### Factorizations in general -/

section Strict

variable {P : MixedFactorization (freeTripleSpace n) fun _ => 0}
  (hP : ∀ T, T ≠ ∅ → P.diff T = 0) (hs : IsStrict P.rep P.rep 1 P.diff)

include hP in
/-- A strictly equivariant factorization descends to the complex of its sections. -/
theorem strict_to_sections : (sectionsComplex P hs).IsDerivedIso ((descent n).obj P) :=
  nonempty_sectionsComplex_iso hP hs

include hP in
/-- As `B` acts freely on `B × 𝒵`, its derived invariants are the sections on `𝒵`: the cohomology
in positive degrees vanishes. -/
theorem strict_homology : ∃ f : sectionsComplex P hs ⟶ (descent n).obj P,
    Function.Bijective (PeriodicComplex.homologyMap f) :=
  ⟨toDescent hP hs, bijective_homologyMap_toDescent hP hs⟩

end Strict

/-- The values of `P` are the regular maps from the matrices `Y'` to `R`. -/
def IsFibrewise (P : MixedFactorization (freeTripleSpace n) fun _ => 0)
    (R : MixedFactorization (restrictedSpace n) fun _ => 0) : Prop :=
  ∃ e : P.carrier ≃ₗ[ℂ] fibreMaps n R.carrier,
    (∀ T p u A, (e (P.diff T p u)).1 A = R.diff T (p, A) ((e u).1 A)) ∧
    (∀ u A, (e (P.sign u)).1 A = R.sign ((e u).1 A)) ∧
    ∀ h u A, (e (P.rep h u)).1 A = R.rep h ((e u).1 ((diagonalHom n h)⁻¹ • A))

/-- The values agree with the invariants of the Borel subgroup as computed on the triples
`((X, Y, v), Y')` with an element `b` of `B`: a factorization there gives one on the triples
`(X, Y, v)`, of the regular maps from the matrices `Y'`. -/
theorem agrees_with_invariantComplex {P : MixedFactorization (freeTripleSpace n) fun _ => 0}
    {R : MixedFactorization (restrictedSpace n) fun _ => 0} (h : IsFibrewise P R) :
    Nonempty ((descent n).obj P ≅ invariantComplex R) :=
  have ⟨e, hdiff, hsign, hrep⟩ := h
  nonempty_descent_iso e hdiff hsign hrep

end FurtherTheory.DescentSanity

end
