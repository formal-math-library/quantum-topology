import Canon.NumberTheory.ArithmeticDuality.Torsion
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology

open NumberField IsDedekindDomain
open scoped PowerSeries.WithPiTopology

noncomputable section

/-- A *finite `Γ`-module* (finite discrete Galois module), `Γ` a group with a topology: a finite
abelian group `M` with an action of `Γ` by automorphisms in which every stabiliser is open. For
`Γ` a topological group this is continuity of the action for the discrete topology on `M`
(`continuousSMul_iff_stabilizer_isOpen`); for `Γ` profinite, `Γ` acts through `Γ / U`, `U` open
normal.
See more: brinon-conrad-cmi, Example 1.2.4.
Catalogue: nt-def-finite-galois-module. -/
def IsFiniteGaloisModule (Γ M : Type*) [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    [DistribMulAction Γ M] : Prop :=
  Finite M ∧ ∀ m : M, IsOpen (MulAction.stabilizer Γ m : Set Γ)

/-- A homomorphism `ρ : G → M` (a Galois module `M = Aut(V)`, or `M = GL_n(k)`) is *unramified at*
a prime `P` of a ring `B` on which `G` acts if its kernel contains the inertia subgroup
`I_P = {σ | ∀ b, σ b - b ∈ P}`. For `G = G_F` acting on `𝓞 F̄` and `P` over `℘`, `ρ` then factors
through `G_P / I_P ≅ G_{k(℘)}`.
See more: brinon-conrad-cmi, §1.1, unnumbered (prose).
See more: milne-adt, §2, 'Unramified cohomology', unnumbered, prose.
Original citation: Milne (2008), Abelian Varieties, §3.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1.
See more: frenkel-lectures-langlands-cft, p. 17, prose.
Catalogue: nt-def-unramified-galois-module. -/
def MonoidHom.IsUnramifiedAtIdeal {G M B : Type*} [Group G] [MulOneClass M] [CommRing B]
    [MulSemiringAction G B] (ρ : G →* M) (P : Ideal B) : Prop :=
  P.inertia G ≤ ρ.ker

/-- The *splitting field* of a representation `ρ` of `Gal(L/K)`: the fixed field `L^{ker ρ}` of its
kernel (for `ρ` continuous, `ker ρ` is closed and `Gal(L^{ker ρ}/K) = Gal(L/K) / ker ρ`).
See more: brinon-conrad-cmi, Exercise 1.4.2(1).
Catalogue: nt-def-splitting-field-of-a-galois-representation. -/
def Representation.splittingField {R K L V : Type*} [CommSemiring R] [Field K] [Field L]
    [Algebra K L] [AddCommMonoid V] [Module R V] (ρ : Representation R Gal(L/K) V) :
    IntermediateField K L :=
  IntermediateField.fixedField (MonoidHom.ker ρ)

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K]

/-- A Weierstrass curve `W` over a number field `K` has *good reduction* at a prime `v` of `𝓞 K` if
a minimal Weierstrass model of `W` over the completion `K_v` has nonsingular reduction (Mathlib's
`HasGoodReduction`: the discriminant of the minimal model is a `v`-adic unit).
See more: brinon-conrad-cmi, §1.1, unnumbered (prose, used in Theorem 1.1.1).
Catalogue: nt-def-good-reduction. -/
def HasGoodReductionAt (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).HasGoodReduction
    (v.adicCompletionIntegers K)

open Classical in
/-- The *Hasse–Weil L-function over the good primes*
`L_good(s, W/K) = ∏_{v good} (1 - a_v q_v^{-s} + q_v^{1-2s})⁻¹` over the primes of good reduction,
`a_v = q_v + 1 - #W̄(k_v)`, as a formal Dirichlet series (the Euler factors are Mathlib's
`localEulerFactor`); the complex function is `LSeries (↑· ∘ ·) s` of it.
See more: brinon-conrad-cmi, §1.1, unnumbered (prose following Remark 1.1.2).
Catalogue: nt-def-hasse-weil-l-function. -/
def goodLFunction (W : WeierstrassCurve K) : ArithmeticFunction ℤ :=
  ArithmeticFunction.eulerProduct fun v : HeightOneSpectrum (𝓞 K) ↦
    if W.HasGoodReductionAt v then
      (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)
    else 1

end WeierstrassCurve

namespace AddCommGroup

variable {A : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime]

/-- The `ℤ_p`-module structure of the *`p`-adic Tate module* `T_p(A) = lim_n A[p^n]`
(`AddCommGroup.tateModule A p`, the sequences `(x_n)` with `p^n • x_n = 0` and
`p • x_{n+1} = x_n`): `(a • x)_n = a_n • x_n`, `a_n ∈ [0, p^n)` the residue of `a` modulo `p^n`
(well defined since `p^n` kills `x_n`).
See more: brinon-conrad-cmi, §1.1, unnumbered (prose at the start of §1.1).
Catalogue: nt-con-tate-module. -/
instance : Module ℤ_[p] (tateModule A (p : ℤ)) := by
  have tors (x : ℕ → A) (hx : x ∈ tateModule A (p : ℤ)) (n : ℕ) : p ^ n • x n = 0 := by
    rw [← natCast_zsmul, Nat.cast_pow]
    exact hx.1 n
  have cong (x : ℕ → A) (hx : x ∈ tateModule A (p : ℤ)) (n k l : ℕ)
      (h : (k : ZMod (p ^ n)) = l) : k • x n = l • x n :=
    nsmul_eq_nsmul_iff_modEq.2 <| ((ZMod.natCast_eq_natCast_iff _ _ _).1 h).of_dvd <|
      addOrderOf_dvd_of_nsmul_eq_zero (tors x hx n)
  have hv (n : ℕ) (a : ℤ_[p]) :
      (((PadicInt.toZModPow n a).val : ℕ) : ZMod (p ^ n)) = PadicInt.toZModPow n a :=
    ZMod.natCast_zmod_val _
  have hs (n : ℕ) (a : ℤ_[p]) :
      (((PadicInt.toZModPow (n + 1) a).val : ℕ) : ZMod (p ^ n)) = PadicInt.toZModPow n a := by
    rw [ZMod.natCast_val, PadicInt.cast_toZModPow _ _ n.le_succ]
  exact
  { smul := fun a x => ⟨fun n => (PadicInt.toZModPow n a).val • x.1 n,
      fun n => by rw [smul_comm, x.2.1 n, smul_zero],
      fun n => (smul_comm (p : ℤ) _ _).trans <|
        (congrArg ((PadicInt.toZModPow (n + 1) a).val • ·) (x.2.2 n)).trans <|
        cong _ x.2 n _ _ (by rw [hs, hv])⟩
    one_smul := fun x => Subtype.ext <| funext fun n =>
      (cong _ x.2 n _ 1 (by rw [hv, map_one, Nat.cast_one])).trans (one_smul ℕ _)
    mul_smul := fun a b x => Subtype.ext <| funext fun n =>
      (cong _ x.2 n _ (_ * _) (by rw [Nat.cast_mul, hv, hv, hv, map_mul])).trans (mul_smul _ _ _)
    smul_zero := fun _ => Subtype.ext <| funext fun _ => smul_zero _
    smul_add := fun _ _ _ => Subtype.ext <| funext fun _ => smul_add _ _ _
    add_smul := fun a b x => Subtype.ext <| funext fun n =>
      (cong _ x.2 n _ (_ + _) (by rw [Nat.cast_add, hv, hv, hv, map_add])).trans (add_smul _ _ _)
    zero_smul := fun x => Subtype.ext <| funext fun n =>
      (cong _ x.2 n _ 0 (by rw [hv, map_zero, Nat.cast_zero])).trans (zero_smul ℕ _) }

end AddCommGroup

namespace WeierstrassCurve

variable {F : Type*} [Field F]

open Classical in
/-- The Galois representation `ρ : G_F → Aut_{ℤ_p}(T_p(E))` of a Weierstrass curve `E/F` on its
Tate module `T_p(E) = lim_n E(F̄)[p^n]` (`AddCommGroup.tateModule`): `σ` acts on each
`E(F̄)[p^n]` through its action on coordinates (Mathlib's `Affine.Point.map`).
See more: brinon-conrad-cmi, §1.1, unnumbered (prose at the start of §1.1).
Catalogue: nt-con-tate-module. -/
def tateModuleRep (E : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] :
    Representation ℤ_[p] Gal(AlgebraicClosure F/F)
      (AddCommGroup.tateModule (E.toAffine.baseChange (AlgebraicClosure F)).Point (p : ℤ)) where
  toFun σ :=
    { toFun := fun x => ⟨fun n => Affine.Point.map σ.toAlgHom (x.1 n),
        fun n => by rw [← map_zsmul, x.2.1 n, map_zero],
        fun n => (map_zsmul _ _ _).symm.trans (congrArg _ (x.2.2 n))⟩
      map_add' := fun _ _ => Subtype.ext <| funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => Subtype.ext <| funext fun _ => map_nsmul _ _ _ }
  map_one' := by
    have h (P : (E.toAffine.baseChange (AlgebraicClosure F)).Point) :
        Affine.Point.map (1 : Gal(AlgebraicClosure F/F)).toAlgHom P = P := by cases P <;> rfl
    exact LinearMap.ext fun x => Subtype.ext <| funext fun n => h (x.1 n)
  map_mul' σ τ := by
    have h (P : (E.toAffine.baseChange (AlgebraicClosure F)).Point) :
        Affine.Point.map (σ * τ).toAlgHom P =
          Affine.Point.map σ.toAlgHom (Affine.Point.map τ.toAlgHom P) := by cases P <;> rfl
    exact LinearMap.ext fun x => Subtype.ext <| funext fun n => h (x.1 n)

end WeierstrassCurve

/-- A *deformation* of a continuous `ρ : G_F → GL_n(ℤ_p)`, `F` a number field (the simplest
instance): a continuous `ρ̃ : G_F → GL_n(ℤ_p⟦x⟧)` with `ρ̃ = ρ` at `x = 0`, unramified at all but
finitely many primes of `F`.
See more: brinon-conrad-cmi, §1.2, unnumbered (prose, end of §1.2).
Catalogue: nt-def-deformation-of-a-galois-representation. -/
structure GaloisDeformation (F : Type*) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (n : ℕ)
    (ρ : ContinuousMonoidHom Gal(AlgebraicClosure F/F) (GL (Fin n) ℤ_[p])) where
  /-- The lift `ρ̃ : G_F → GL_n(ℤ_p⟦x⟧)`. -/
  toHom : ContinuousMonoidHom Gal(AlgebraicClosure F/F) (GL (Fin n) (PowerSeries ℤ_[p]))
  /-- `ρ̃` recovers `ρ` at `x = 0`. -/
  constantCoeff_comp : (Matrix.GeneralLinearGroup.map
    (PowerSeries.constantCoeff (R := ℤ_[p]))).comp toHom.toMonoidHom = ρ.toMonoidHom
  /-- `ρ̃` is unramified at all but finitely many primes `℘` of `F`: the set of `℘` lying under some
prime of `𝓞 F̄` at which `ρ̃` is ramified is finite. -/
  finite_ramified : {℘ : Ideal (𝓞 F) | ∃ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime ∧
    P.under (𝓞 F) = ℘ ∧ ¬ toHom.toMonoidHom.IsUnramifiedAtIdeal P}.Finite

end
