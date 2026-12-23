/-
Spherical C*-planar algebras with loop parameter one.
-/
import Canon.Lemmas.PlanarAlgebra.JonesRelations
import Canon.Subfactor.RelativeCommutant
import Mathlib.Analysis.Complex.Basic

/-!
# Spherical C*-planar algebras of loop parameter one

In a spherical C*-planar algebra whose loop parameter is `1` the Jones projections are
projections of trace `1`, hence equal to the unit, since the normalised trace is positive and
faithful.  The relation `E x E = (x with its last string closed) E` then shows that every level
is the image of the level below, so that every level consists of the scalars; closing the last
string around the right is inverse to the inclusion, and closing the first string around the
left behind a new first string changes nothing.

## Main results

* `PlanarAlgebraB.Presentation.IsCStar.toFun_jonesE_eq_one`: the image of the last `E` is the
  unit.
* `PlanarAlgebraB.Presentation.IsCStar.toFun_eq_incl_toFun_closeRight`: an element is the
  inclusion of itself with the last string closed.
* `PlanarAlgebraB.Presentation.IsCStar.bijective_algebraMap_of_loopParameter_eq_one`: every level
  is the field of scalars.
* `PlanarAlgebraB.Presentation.IsCStar.toFun_mapDomain_capLeft_of_loopParameter_eq_one`: closing
  the first string around the left behind a new first string fixes every element.
* `PlanarAlgebraB.Presentation.IsCStar.exists_algEquiv_relativeCommutant_of_loopParameter_eq_one`:
  the centre of a star-algebra with trivial centre and a normalised functional is identified
  with every level, compatibly with the planar operations.
-/

universe u v w

namespace PlanarAlgebraB

namespace Presentation

variable {L : ℕ → Type u}

section Field

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}

/-- The normalised trace of a spherical planar algebra takes a scalar to itself. -/
theorem IsSpherical.trace_algebraMap (hs : Φ.IsSpherical) (hΦ : Φ.IsPlanar) (k : ℕ) (c : K) :
    Φ.trace k (algebraMap K (P k) c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, IsPlanar.trace_smul hΦ, IsSpherical.trace_one hs hΦ,
    mul_one]

/-- In a spherical planar algebra the scalars embed into every level. -/
theorem IsSpherical.algebraMap_injective (hs : Φ.IsSpherical) (hΦ : Φ.IsPlanar) (k : ℕ) :
    Function.Injective (algebraMap K (P k)) := fun c d h => by
  rw [← IsSpherical.trace_algebraMap hs hΦ k c, h, IsSpherical.trace_algebraMap hs hΦ k d]

end Field

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)} {Φ : Presentation 𝕜 L P incl}

/-- In a spherical C*-planar algebra of loop parameter one the image of the last `E` is the
unit: it is a self-adjoint idempotent of trace one, and the normalised trace is faithful. -/
theorem IsCStar.toFun_jonesE_eq_one (hc : Φ.IsCStar) (hs : Φ.IsSpherical)
    (hloop : Φ.loopParameter false = 1) (k : ℕ) :
    Φ.toFun (k + 2) (MonoidAlgebra.of 𝕜 _ (TangleB.jonesE (k + 2) (k + 1))) = 1 := by
  set E := Φ.toFun (k + 2) (MonoidAlgebra.of 𝕜 _ (TangleB.jonesE (k + 2) (k + 1))) with hE
  have h1 : star E = E := IsCStar.star_toFun_jonesE hc (k + 2) (k + 1)
  have h2 : E * E = E := by
    have h := IsSpherical.toFun_jonesE_mul_self hs hc.1 (k := k + 2) (j := k) (Nat.le_refl _)
    rwa [hloop, one_smul] at h
  have h3 : Φ.trace (k + 2) E = 1 := by
    rw [hE, IsSpherical.trace_toFun_jonesE hs hc.1, hloop, inv_one]
  have h4 : star (1 - E) * (1 - E) = 1 - E := by
    rw [star_sub, star_one, h1, mul_sub, mul_one, sub_mul, one_mul, h2, sub_self, sub_zero]
  have h5 : Φ.trace (k + 2) (star (1 - E) * (1 - E)) = 0 := by
    rw [h4, sub_eq_add_neg, IsPlanar.trace_add hc.1, ← neg_one_smul 𝕜 E,
      IsPlanar.trace_smul hc.1, IsSpherical.trace_one hs hc.1, h3]
    ring
  exact (sub_eq_zero.mp (IsCStar.eq_zero_of_trace_star_mul_self hc (k + 2) (1 - E) h5)).symm

/-- In a spherical C*-planar algebra of loop parameter one every element is the inclusion of the
element with its last string closed around the right. -/
theorem IsCStar.toFun_eq_incl_toFun_closeRight (hc : Φ.IsCStar) (hs : Φ.IsSpherical)
    (hloop : Φ.loopParameter false = 1) (k : ℕ)
    (y : MonoidAlgebra 𝕜 (TangleB L false (k + 1) (k + 1))) :
    Φ.toFun (k + 1) y = incl k (Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight y)) := by
  have h := Φ.toFun_jonesE_mul_incl_mul_toFun_jonesE k y
  rw [IsCStar.toFun_jonesE_eq_one hc hs hloop k, one_mul, mul_one, mul_one] at h
  exact Φ.incl_injective (k + 1) h

/-- In a spherical C*-planar algebra of loop parameter one every element of every level is a
scalar. -/
theorem IsCStar.exists_algebraMap_eq_of_loopParameter_eq_one (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) (hloop : Φ.loopParameter false = 1) (k : ℕ) (x : P k) :
    ∃ c : 𝕜, algebraMap 𝕜 (P k) c = x := by
  induction k with
  | zero =>
    obtain ⟨y, rfl⟩ := Φ.surjective 0 x
    exact IsPlanar.exists_algebraMap_eq_false hc.1 y
  | succ k ih =>
    obtain ⟨y, rfl⟩ := Φ.surjective (k + 1) x
    obtain ⟨c, hc'⟩ := ih (Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight y))
    refine ⟨c, ?_⟩
    rw [IsCStar.toFun_eq_incl_toFun_closeRight hc hs hloop k y, ← hc', AlgHom.commutes]

/-- In a spherical C*-planar algebra of loop parameter one every level is the field of
scalars. -/
theorem IsCStar.bijective_algebraMap_of_loopParameter_eq_one (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) (hloop : Φ.loopParameter false = 1) (k : ℕ) :
    Function.Bijective (algebraMap 𝕜 (P k)) :=
  ⟨IsSpherical.algebraMap_injective hs hc.1 k,
    IsCStar.exists_algebraMap_eq_of_loopParameter_eq_one hc hs hloop k⟩

/-- In a spherical C*-planar algebra of loop parameter one, closing the first string around the
left behind a new first string does not change the image of a combination of tangles. -/
theorem IsCStar.toFun_mapDomain_capLeft_of_loopParameter_eq_one (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) (hloop : Φ.loopParameter false = 1) (k : ℕ)
    (y : MonoidAlgebra 𝕜 (TangleB L false (k + 1) (k + 1))) :
    Φ.toFun (k + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y) = Φ.toFun (k + 1) y := by
  obtain ⟨c, hcy⟩ := IsCStar.exists_algebraMap_eq_of_loopParameter_eq_one hc hs hloop (k + 1)
    (Φ.toFun (k + 1) y)
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_capLeft (L := L) k
  have e : Φ.toFun (k + 1) y =
      Φ.toFun (k + 1) (c • (1 : MonoidAlgebra 𝕜 (TangleB L false (k + 1) (k + 1)))) := by
    rw [map_smul, map_one, ← hcy, Algebra.algebraMap_eq_smul_one]
  have h := Φ.toFun_mapDomain_act_congr A e
  rw [funext hA] at h
  have hu : Valid (L := L) false (k + 1) [] (k + 1) := rfl
  have hv : Valid (L := L) false (k + 1) ([] ++ [Slice.cap 1, Slice.cup 1] ++ []) (k + 1) :=
    ⟨Nat.le_add_left 1 k, Nat.le_add_left 3 k, rfl⟩
  have key : Φ.toFun (k + 1) (MonoidAlgebra.of 𝕜 _
      (TangleB.capLeft (1 : TangleB L false (k + 1) (k + 1)))) =
        Φ.loopParameter (shade false 1) • Φ.toFun (k + 1) 1 :=
    IsPlanar.toFun_ofWord_loop hc.1 hu hu (Nat.le_add_left 1 k) hv
  rw [h, MonoidAlgebra.mapDomain_smul, MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single,
    map_smul, ← MonoidAlgebra.of_apply, key, map_one, IsSpherical.loopParameter_eq_false hs,
    hloop, one_smul, ← hcy, Algebra.algebraMap_eq_smul_one]

end CStar

/-! ### The levels as the centre of an algebra with trivial centre -/

section Centre

open Subfactor

variable [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, StarRing (P k)]
  [∀ k, Algebra ℂ (P k)] [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}
  {Φ : Presentation ℂ L P incl}

/-- Let `Φ` be a spherical C*-planar algebra of loop parameter one, and `S` a star-subalgebra
with trivial centre of a star-algebra with a functional `tr` such that `tr 1 = 1`.  Then the
centre of `S` is identified with every level of `Φ` by algebra isomorphisms `Ω i` that commute
with the inclusions, take `tr` to the normalised trace, have values in the span of the tangles
with straight first string, take the unit to the image of the tangle `E (i + 1)`, and are
compatible with the closing of the first string around the left and of the last string around
the right. -/
theorem IsCStar.exists_algEquiv_relativeCommutant_of_loopParameter_eq_one (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) (hloop : Φ.loopParameter false = 1) {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {S : StarSubalgebra ℂ B} {tr : B →ₗ[ℂ] ℂ} (h1 : tr 1 = 1)
    (hcen : ∀ x ∈ relativeCommutant S S, ∃ c : ℂ, x = c • (1 : B)) :
    ∃ Ω : ∀ i : ℕ, relativeCommutant S S ≃ₐ[ℂ] P i,
      (∀ (i : ℕ) (x : relativeCommutant S S), Ω (i + 1) x = incl i (Ω i x)) ∧
      (∀ (i : ℕ) (x : relativeCommutant S S), Φ.trace i (Ω i x) = tr x) ∧
      (∀ (i : ℕ) (x : relativeCommutant S S), Ω i x ∈ Φ.straight 1 i) ∧
      (∀ i : ℕ, Ω (i + 2) 1 =
        Φ.toFun (i + 2) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 2) (i + 1)))) ∧
      (∀ (i : ℕ) (x : relativeCommutant S S)
        (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))), Φ.toFun (i + 1) y = Ω (i + 1) x →
          Ω (i + 1) x = Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y)) ∧
      ∀ (i : ℕ) (x : relativeCommutant S S)
        (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))), Φ.toFun (i + 1) y = Ω (i + 1) x →
          Ω i x = Φ.toFun i (MonoidAlgebra.mapDomain TangleB.closeRight y) := by
  have hC : Function.Bijective (algebraMap ℂ (relativeCommutant S S)) := by
    refine ⟨fun c d h => ?_, fun x => ?_⟩
    · have h2 : tr (algebraMap ℂ B c) = tr (algebraMap ℂ B d) :=
        congrArg (fun z : relativeCommutant S S => tr (z : B)) h
      rwa [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
    · obtain ⟨c, hx⟩ := hcen x x.2
      exact ⟨c, Subtype.ext ((Algebra.algebraMap_eq_smul_one (A := B) c).trans hx.symm)⟩
  have hP := hc.bijective_algebraMap_of_loopParameter_eq_one hs hloop
  refine ⟨fun i => (AlgEquiv.ofBijective (Algebra.ofId ℂ _) hC).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId ℂ (P i)) (hP i)), fun i x => ?_, fun i x => ?_,
    fun i x => ?_, fun i => ?_, fun i x y hy => ?_, fun i x y hy => ?_⟩
  · obtain ⟨c, rfl⟩ := hC.2 x
    rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgHom.commutes]
  · obtain ⟨c, rfl⟩ := hC.2 x
    rw [AlgEquiv.commutes, hs.trace_algebraMap hc.1]
    show c = tr (algebraMap ℂ B c)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
  · obtain ⟨c, rfl⟩ := hC.2 x
    rw [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ c
  · rw [map_one, hc.toFun_jonesE_eq_one hs hloop]
  · rw [hc.toFun_mapDomain_capLeft_of_loopParameter_eq_one hs hloop, hy]
  · obtain ⟨c, rfl⟩ := hC.2 x
    rw [AlgEquiv.commutes] at hy ⊢
    rw [hc.toFun_eq_incl_toFun_closeRight hs hloop i y, ← AlgHom.commutes (incl i) c] at hy
    exact (Φ.incl_injective i hy).symm

end Centre

end Presentation

end PlanarAlgebraB
