/-
Spherical C*-planar algebras with loop parameter one and the constant Jones tower.
-/
import Canon.Lemmas.SharedLemmas.Bridges.JonesProjectionPresentation
import Canon.Lemmas.SharedLemmas.Switch.JonesTower.Identify
import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.Level

/-!
# Planar algebras of loop parameter one

In a spherical C*-planar algebra of loop parameter `1` the image of every tangle `E` is the unit.
The relation `E x E = (x with its last string closed) E` then shows that every element of a level
comes from the level below, so that every level consists of the scalars: it is the centre of any
factor of type II₁, whose constant tower is the Jones tower of the planar algebra.
-/

open scoped ENNReal
open Subfactor PlanarAlgebraB PlanarAlgebraB.GJS

namespace SharedLemmas

universe u v

variable {L : ℕ → Type u}

/-- The last tangle `E` above and below a tangle with one more string closes the last string of
the tangle around the right. -/
theorem jonesE_mul_addStrand_mul_jonesE {s : Bool} {k : ℕ} (T : TangleB L s (k + 1) (k + 1)) :
    TangleB.jonesE (k + 2) (k + 1) * T.addStrand * TangleB.jonesE (k + 2) (k + 1) =
      T.closeRight.addStrand.addStrand * TangleB.jonesE (k + 2) (k + 1) := by
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  have h₁ : Valid (L := L) s (k + 2) [Slice.cup k, Slice.cap k] (k + 2) :=
    valid_cup_cap s (Nat.le_refl _)
  rw [TangleB.jonesE_succ (Nat.le_refl _) h₁]
  have hB : Valid s k (Slice.cap k :: (t ++ [Slice.cup k])) k :=
    ⟨Nat.le_refl k, (ht.add_right 1).append ⟨Nat.le_refl (k + 2), rfl⟩⟩
  have hR : Valid s (k + 2)
      (Slice.cap k :: (t ++ [Slice.cup k]) ++ [Slice.cup k, Slice.cap k]) (k + 2) :=
    (hB.add_right 2).append h₁
  have hL : Valid s (k + 2) ([Slice.cup k, Slice.cap k] ++ t ++ [Slice.cup k, Slice.cap k])
      (k + 2) :=
    (h₁.append (ht.add_right 1)).append h₁
  show TangleB.ofWord _ hL = TangleB.ofWord _ hR
  have e₁ : Slice.cap k :: (t ++ [Slice.cup k]) ++ [Slice.cup k, Slice.cap k] =
      [] ++ ((Slice.cap k :: (t ++ [Slice.cup k])).map (Slice.shift 0) ++
        [(Slice.cup 0 : Slice L)].map (Slice.shift k)) ++ [Slice.cap k] := by
    rw [map_shift_zero]
    simp [Slice.shift_cup]
  have e₂ : [] ++ ([(Slice.cup 0 : Slice L)].map (Slice.shift k) ++
      (Slice.cap k :: (t ++ [Slice.cup k])).map (Slice.shift 0)) ++ [Slice.cap k] =
      [Slice.cup k, Slice.cap k] ++ t ++ [Slice.cup k, Slice.cap k] := by
    rw [map_shift_zero]
    simp [Slice.shift_cup]
  have key := IsotopicB.interchange (s := s) (a := k + 2) (b := k + 2) _ hB [Slice.cup 0] 0 k k
    (Nat.zero_add k).symm (Nat.zero_add k).symm [] [Slice.cap k] (e₁ ▸ hR)
  rw [e₂] at key
  exact ((TangleB.ofWord_congr e₁ hR (e₁ ▸ hR)).trans (key.ofWord_eq (e₁ ▸ hR) hL)).symm

variable {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}

/-- Where the last tangle `E` of every level is the unit, every element is the inclusion of the
element with its last string closed around the right. -/
theorem toFun_eq_incl_toFun_closeRight
    (hE : ∀ k, Φ.toFun (k + 2) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (k + 2) (k + 1))) = 1)
    (k : ℕ) (y : MonoidAlgebra ℂ (TangleB L false (k + 1) (k + 1))) :
    Φ.toFun (k + 1) y = incl k (Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight y)) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, map_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    have e : ∀ (j : ℕ) (S : TangleB L false j j), Φ.toFun j (MonoidAlgebra.single S c) =
        c • Φ.toFun j (MonoidAlgebra.of ℂ _ S) := fun j S => by
      rw [← map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have h := congrArg (fun S => Φ.toFun (k + 2) (MonoidAlgebra.of ℂ _ S))
      (jonesE_mul_addStrand_mul_jonesE T)
    simp only [Φ.toFun_of_mul, hE, one_mul, mul_one, Φ.map_addStrand] at h
    rw [MonoidAlgebra.mapDomain_single, e, e, map_smul, Φ.incl_injective _ h]

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)]

open SharedLemmas.Subfactor in
/-- In a subfactor planar algebra of loop parameter one the Jones projections are units. -/
theorem jonesProjection_eq_unit {Q : ShadedPlanar.Colour → Type*} [∀ c, AddCommGroup (Q c)]
    [∀ c, Module ℂ (Q c)] {O : ShadedPlanar.Operations Q} (h : ShadedPlanar.IsSubfactor O 1)
    (k : ℕ) : O.jonesProjection k = O.unit false (k + 2) := by
  -- the complement is a projection of trace zero
  have h1 := Level.tr_jones_mul_incl (h := h) (1 : Level h (k + 1))
  have h2 := Level.tr_incl (h := h) (1 : Level h (k + 1))
  rw [map_one, mul_one] at h1
  rw [map_one] at h2
  have h3 : (1 : Level h (k + 2)) - Level.jones h k = 0 := by
    by_contra hc
    obtain ⟨r, hr, h3⟩ := Level.exists_tr_star_mul_self hc
    rw [star_sub, star_one, Level.star_jones, mul_sub, mul_one, sub_mul, one_mul,
      Level.jones_mul_jones, sub_self, sub_zero, map_sub, h1, h2] at h3
    exact hr.ne (Complex.ofReal_injective (by simpa using h3))
  exact (sub_eq_zero.1 h3).symm

/-- In a spherical C*-planar algebra of loop parameter one the last tangle `E` of every level is
the unit. -/
theorem toFun_jonesE_eq_one (h : Std Φ 1) (k : ℕ) :
    Φ.toFun (k + 2) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (k + 2) (k + 1))) = 1 := by
  obtain ⟨Q, _, _, O, e, hO, h1, -, -, -, hj⟩ := exists_operations h
  refine (e (k + 2)).injective (Eq.trans ?_ ((jonesProjection_eq_unit hO k).trans (h1 _).symm))
  rw [← hj, Complex.ofReal_one, inv_one, one_smul]

/-- In a spherical C*-planar algebra of loop parameter one every element of every level is a
scalar. -/
theorem exists_algebraMap_eq_of_loopParameter_eq_one (h : Std Φ 1) (k : ℕ) (x : P k) :
    ∃ c : ℂ, algebraMap ℂ (P k) c = x := by
  induction k with
  | zero =>
    obtain ⟨y, rfl⟩ := Φ.surjective 0 x
    exact Presentation.IsPlanar.exists_algebraMap_eq_false h.cstar.1 y
  | succ k ih =>
    obtain ⟨y, rfl⟩ := Φ.surjective (k + 1) x
    obtain ⟨c, hc⟩ := ih (Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight y))
    refine ⟨c, ?_⟩
    rw [toFun_eq_incl_toFun_closeRight (toFun_jonesE_eq_one h) k y, ← hc, AlgHom.commutes]

/-- In a spherical C*-planar algebra of loop parameter one, closing the first string around the
left behind a new first string does not change the image of a combination of tangles. -/
theorem toFun_mapDomain_capLeft_of_loopParameter_eq_one (h : Std Φ 1) (k : ℕ)
    (y : MonoidAlgebra ℂ (TangleB L false (k + 1) (k + 1))) :
    Φ.toFun (k + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y) = Φ.toFun (k + 1) y := by
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_loopParameter_eq_one h (k + 1) (Φ.toFun (k + 1) y)
  have hv : Valid (L := L) false (k + 1) ([] ++ [Slice.cap 1, Slice.cup 1] ++ []) (k + 1) :=
    ⟨Nat.le_add_left 1 k, Nat.le_add_left 3 k, rfl⟩
  have e1 : evL Φ (k + 1) (1 : V L) = 1 := (evL_wd Φ (k + 1) []).trans (ev_nil Φ (k + 1))
  rw [Algebra.algebraMap_eq_smul_one] at hc
  rw [toFun_mapDomain_capLeft Φ y (Submodule.smul_mem _ c (one_mem_hom (k + 1)))
    (by rw [map_smul, e1, hc]), capLeftL_smul, map_smul, ← hc]
  congr 1
  have e := ev_loop Φ h hv
  rw [Complex.ofReal_one, one_smul] at e
  exact (congrArg (evL Φ (k + 1)) (capLeftL_wd [])).trans ((evL_wd Φ (k + 1) _).trans
    (e.trans (ev_nil Φ (k + 1))))

/-- Every algebra that consists of the scalars is isomorphic to every level of a spherical
C*-planar algebra of loop parameter one. -/
theorem nonempty_algEquiv_of_loopParameter_eq_one (h : Std Φ 1) {A : Type*} [Ring A]
    [Algebra ℂ A] [Nontrivial A] (hA : Function.Surjective (algebraMap ℂ A)) (k : ℕ) :
    Nonempty (A ≃ₐ[ℂ] P k) := by
  have : Nontrivial (P k) := by
    refine nontrivial_of_ne 1 0 fun h0 => one_ne_zero (α := ℂ) ?_
    rw [← Presentation.IsSpherical.trace_one h.spherical h.cstar.1 k, h0,
      ← zero_smul ℂ (1 : P k), Presentation.IsPlanar.trace_smul h.cstar.1, zero_mul]
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ A) ⟨(algebraMap ℂ A).injective, hA⟩).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId ℂ (P k)) ⟨(algebraMap ℂ (P k)).injective,
      exists_algebraMap_eq_of_loopParameter_eq_one h k⟩)⟩

end SharedLemmas
