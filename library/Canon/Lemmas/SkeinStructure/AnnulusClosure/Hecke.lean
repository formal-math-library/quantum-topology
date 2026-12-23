/-
Closing up braids on the Hecke algebra, with values in the skein of the annulus.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.SkeinOfHecke
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Switch
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Closing up braids on the Hecke algebra

The closed braids satisfy the skein relation of a crossing, so closing up induces linear maps on
the skein algebras of braids.  These are traces, and take a braid followed by a cycle of the
remaining strands to the product of the closed braid and the closed cycle.

## Main results

* `SkeinStructure.AnnulusClosure.exists_linearMap_ofBraid`: a function of braids with the skein
  relation is a linear map on the skein algebra.
* `SkeinStructure.AnnulusClosure.exists_closureMap`: the maps induced by closing up.
-/

noncomputable section

namespace SkeinStructure.AnnulusClosure

open Homfly Homfly.FramedAnnulus Braid

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {n : ℕ}

/-- A function of braids which satisfies the skein relation at every letter induces a linear map
on the skein algebra of braids with crossing parameter `1`. -/
theorem exists_linearMap_ofBraid {z : R} (f : BraidGroup n → V)
    (h : ∀ g i k, f (g * BraidGroup.σ i * k) - f (g * (BraidGroup.σ i)⁻¹ * k) = z • f (g * k)) :
    ∃ τ : SkeinAlgebra R ((1⁻¹ : Rˣ) : R) z n →ₗ[R] V,
      ∀ g, τ (SkeinAlgebra.ofBraid _ _ g) = f g := by
  set A := RingQuot.mkAlgHom R (skeinRel R ((1⁻¹ : Rˣ) : R) z n) with hA
  set L := (MonoidAlgebra.basis (BraidGroup n) R).constr R f with hL
  have hsingle : ∀ g c, L (MonoidAlgebra.single g c) = c • f g := fun g c => by
    rw [← mul_one c, ← MonoidAlgebra.smul_single', map_smul, mul_one, hL,
      ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  have key : ∀ a b, Relation.EqvGen (RingQuot.Rel (skeinRel R ((1⁻¹ : Rˣ) : R) z n)) a b →
      ∀ p q, L (p * a * q) = L (p * b * q) := by
    intro a b hab
    induction hab with
    | refl a => exact fun _ _ => rfl
    | symm a b _ ih => exact fun p q => (ih p q).symm
    | trans a b c _ _ ih ih' => exact fun p q => (ih p q).trans (ih' p q)
    | rel a b hr =>
      induction hr with
      | @add_left a b c _ ih => intro p q; simp only [mul_add, add_mul, map_add, ih p q]
      | @mul_left a b c _ ih => intro p q; simpa only [mul_assoc] using ih p (c * q)
      | @mul_right a b c _ ih => intro p q; simpa only [mul_assoc] using ih (p * a) q
      | @of a b hrel =>
        obtain ⟨i, rfl, rfl⟩ := hrel
        intro p q
        induction p using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p p' hp hp' => simp only [add_mul, map_add, hp, hp']
        | single g c =>
          induction q using MonoidAlgebra.induction_linear with
          | zero => simp
          | add q q' hq hq' => simp only [mul_add, map_add, hq, hq']
          | single k d =>
            simp only [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', inv_one, Units.val_one,
              Ring.inverse_one, mul_one, mul_sub, sub_mul,
              MonoidAlgebra.single_mul_single, map_sub, hsingle]
            rw [mul_right_comm, ← smul_sub, h, smul_smul]
  have hker : LinearMap.ker A.toLinearMap ≤ LinearMap.ker L := fun a ha => by
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha
    have hg : Relation.EqvGen (RingQuot.Rel (skeinRel R ((1⁻¹ : Rˣ) : R) z n)) a 0 := by
      have ha' : A a = A 0 := by rw [ha, map_zero]
      simpa [hA, RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def, Quot.eq] using ha'
    simpa using key a 0 hg 1 1
  have hsurj : Function.Surjective A.toLinearMap := RingQuot.mkAlgHom_surjective R _
  set e : (MonoidAlgebra R (BraidGroup n) ⧸ LinearMap.ker A.toLinearMap) ≃ₗ[R]
      SkeinAlgebra R ((1⁻¹ : Rˣ) : R) z n := A.toLinearMap.quotKerEquivOfSurjective hsurj with he
  refine ⟨(Submodule.liftQ _ L hker).comp e.symm.toLinearMap, fun g => ?_⟩
  have hg : e (Submodule.Quotient.mk (MonoidAlgebra.single g 1)) =
      SkeinAlgebra.ofBraid _ _ g := rfl
  rw [LinearMap.comp_apply, ← hg, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply, hsingle, one_smul]

/-- Adding straight strands to the braid of a word. -/
theorem castBraid_mk {p N : ℕ} (h : p ≤ N) (u : List (Fin (p - 1) × Bool)) :
    SkeinAlgebra.castBraid h (BraidGroup.mk p (FreeGroup.mk u)) =
      BraidGroup.mk N (FreeGroup.mk (u.map (shiftLetter 0 (show 0 + p ≤ N by omega)))) := by
  have key : (SkeinAlgebra.castBraid h).comp (BraidGroup.mk p) =
      (BraidGroup.mk N).comp (FreeGroup.map fun i => Fin.castLE (Nat.sub_le_sub_right h 1) i) := by
    ext i
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, SkeinAlgebra.castBraid]
    exact BraidGroup.lift_σ _ _ _ i
  refine (DFunLike.congr_fun key (FreeGroup.mk u)).trans ?_
  rw [MonoidHom.comp_apply, FreeGroup.map.mk]
  congr 3
  funext a
  exact Prod.ext (Fin.ext (Nat.zero_add _).symm) rfl

variable {K : Type*} [Field K] {v s : Kˣ}

/-- **Closing up is a linear map on the skein algebras of braids**: a trace, multiplicative for a
cycle on further strands. -/
theorem exists_closureMap :
    ∃ τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s,
      (∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        τ n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w) ∧
      (∀ (n : ℕ) (α β : BraidGroup n),
        τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α))) ∧
      ∀ (p m : ℕ) (hp : p ≤ m) (β : BraidGroup p),
        τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
            SkeinAlgebra.cycleBraid m p)) =
          τ p (SkeinAlgebra.ofBraid _ _ β) * windingClosure v s ((m - p : ℕ) + 1 : ℕ) := by
  have hval : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)),
      (closure _ _ _ (LoopBands.exists_word (BraidGroup.mk n (FreeGroup.mk w))).choose :
        AnnulusAlgebra v s) = closure _ _ _ w := fun w =>
    closure_congr _ _ _ (LoopBands.exists_word _).choose_spec
  have hrel : ∀ (n : ℕ) (g : BraidGroup n) (i : Fin (n - 1)) (k : BraidGroup n),
      (closure _ _ _ (LoopBands.exists_word (g * BraidGroup.σ i * k)).choose :
          AnnulusAlgebra v s) -
          closure _ _ _ (LoopBands.exists_word (g * (BraidGroup.σ i)⁻¹ * k)).choose =
        ((s : K) - ↑s⁻¹) • closure _ _ _ (LoopBands.exists_word (g * k)).choose := fun n g i k => by
    obtain ⟨u, rfl⟩ := LoopBands.exists_word g
    obtain ⟨w, rfl⟩ := LoopBands.exists_word k
    have e : ∀ b, BraidGroup.mk n (FreeGroup.mk (u ++ (i, b) :: w)) =
        BraidGroup.mk n (FreeGroup.mk u) * BraidGroup.mk n (FreeGroup.mk [(i, b)]) *
          BraidGroup.mk n (FreeGroup.mk w) := fun b => by
      rw [mul_assoc, ← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk,
        List.singleton_append]
    rw [show BraidGroup.σ i = BraidGroup.mk n (FreeGroup.mk [(i, true)]) from rfl,
      ← e true, hval,
      show (BraidGroup.mk n (FreeGroup.mk [(i, true)]))⁻¹ =
        BraidGroup.mk n (FreeGroup.mk [(i, false)]) by rw [← map_inv, FreeGroup.inv_mk]; rfl,
      ← e false, hval, ← map_mul, FreeGroup.mul_mk, hval]
    exact closure_switch _ _ _ u w i
  choose τ hτ using fun n => exists_linearMap_ofBraid (z := (s : K) - ↑s⁻¹)
    (fun g : BraidGroup n => (closure _ _ _ (LoopBands.exists_word g).choose : AnnulusAlgebra v s))
    (hrel n)
  refine ⟨τ, fun n w => (hτ n _).trans (hval w), fun n α β => ?_, fun p m hp β => ?_⟩
  · obtain ⟨u, rfl⟩ := LoopBands.exists_word α
    obtain ⟨w, rfl⟩ := LoopBands.exists_word β
    rw [hτ, hτ, ← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk, hval, hval]
    exact closure_append_comm _ _ _ u w
  · obtain ⟨u, rfl⟩ := LoopBands.exists_word β
    set c : List (Fin ((m - p + 1) - 1) × Bool) := List.ofFn fun l => (l, true) with hc
    have hw : windingClosure v s (((m - p) + 1 : ℕ) : ℤ) = closure _ _ _ c := by
      rw [windingClosure, if_pos (by positivity)]
      rfl
    have hjux : ∀ (N : ℕ) (hN : p + (m - p + 1) = N),
        (closure _ _ _ (u.map (shiftLetter 0 (show 0 + p ≤ N by omega)) ++
          c.map (shiftLetter p hN.le)) : AnnulusAlgebra v s) =
            closure _ _ _ u * closure _ _ _ c := by
      intro N hN
      subst hN
      exact closure_juxtapose _ _ _ u c
    have hcyc : SkeinAlgebra.cycleBraid m p =
        BraidGroup.mk (m + 1) (FreeGroup.mk
          (c.map (shiftLetter p (show p + (m - p + 1) ≤ m + 1 by omega)))) := by
      rw [SkeinAlgebra.cycleBraid, ← mk_map_true_eq_prod]
      congr 2
      refine List.ext_getElem (by simp [hc]) fun j h₁ h₂ => ?_
      simp [hc, shiftLetter]
    rw [hτ, castBraid_mk, hcyc, ← map_mul, FreeGroup.mul_mk, hval,
      hjux (m + 1) (by omega), hτ, hval, hw]

end SkeinStructure.AnnulusClosure
