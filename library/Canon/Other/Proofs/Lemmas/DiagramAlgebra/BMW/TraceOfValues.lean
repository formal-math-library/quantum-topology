import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BMW.BraidGroupAlgebra

/-!
# Markov traces of the BMW algebras from values on braids

A Markov trace on the tower of BMW algebras is given by a family of linear functionals on the
group algebras of the braid groups that are unchanged by cyclic permutation, multiply by `δ` when a
strand is added and by `a^±1` under stabilisation, and satisfy the two kink relations.
-/

noncomputable section

namespace Canon.BMWAlgebra

universe u

variable {R : Type u} [CommRing R] {p : BMWParameters R}

theorem incl_braidHom {n : ℕ} (β : BraidGroup n) :
    incl p n (braidHom p n β) =
      (braidHom p (n + 1) (BraidGroup.inclusion (Nat.le_succ n) β) : BMWAlgebra p (n + 1)) := by
  have : (Units.map (incl p n : BMWAlgebra p n →* BMWAlgebra p (n + 1))).comp (braidHom p n) =
      (braidHom p (n + 1)).comp (BraidGroup.inclusion (Nat.le_succ n)) := by
    refine BraidGroup.hom_ext fun i => Units.ext ?_
    simp [incl, g, liftGenerator]
  simpa using congrArg Units.val (DFunLike.congr_fun this β)

/-- Values on braids that satisfy the Markov and kink rules give a Markov trace on the BMW
algebras, normalised by `δ^(-n)` on `n + 1` strands. -/
theorem exists_isBMWMarkovTrace (hd : IsUnit p.δ) (hz : IsUnit p.z)
    (haz : IsUnit ((p.a : R) * p.z - 1))
    (φ : ∀ n, MonoidAlgebra R (BraidGroup (n + 1)) →ₗ[R] R)
    (hone : φ 0 (MonoidAlgebra.of R _ 1) = 1)
    (hcomm : ∀ n (β γ : BraidGroup (n + 1)), φ n (MonoidAlgebra.of R _ (β * γ)) =
      φ n (MonoidAlgebra.of R _ (γ * β)))
    (hadd : ∀ n (β : BraidGroup (n + 1)),
      φ (n + 1) (MonoidAlgebra.of R _ (BraidGroup.inclusion (Nat.le_succ _) β)) = p.δ *
        φ n (MonoidAlgebra.of R _ β))
    (hstab : ∀ n (β : BraidGroup (n + 1)), φ (n + 1) (MonoidAlgebra.of R _
      (BraidGroup.inclusion (Nat.le_succ _) β * BraidGroup.σ ⟨n, by omega⟩)) =
        p.a * φ n (MonoidAlgebra.of R _ β))
    (hstab_inv : ∀ n (β : BraidGroup (n + 1)), φ (n + 1) (MonoidAlgebra.of R _
      (BraidGroup.inclusion (Nat.le_succ _) β * (BraidGroup.σ ⟨n, by omega⟩)⁻¹)) =
        (↑p.a⁻¹ : R) * φ n (MonoidAlgebra.of R _ β))
    (hkink : ∀ n (i : Fin (n + 1 - 1)) (β : BraidGroup (n + 1)),
      φ n (MonoidAlgebra.of R _ (BraidGroup.σ i) *
        hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)) *
          MonoidAlgebra.of R _ β) =
        (↑p.a⁻¹ : R) * φ n (hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)) *
          MonoidAlgebra.of R _ β))
    (hhook : ∀ n (i j : Fin (n + 1 - 1)), (i : ℕ) + 1 = j → ∀ β : BraidGroup (n + 1),
      φ n (hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)) *
        MonoidAlgebra.of R _ (BraidGroup.σ j) *
          hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)) *
            MonoidAlgebra.of R _ β) =
        (p.a : R) * φ n (hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)) *
          MonoidAlgebra.of R _ β)) :
    ∃ tr, IsBMWMarkovTrace p tr ∧ ∀ n (β : BraidGroup (n + 1)),
      (p.δ : R) ^ n * tr n (braidHom p (n + 1) β) = φ n (MonoidAlgebra.of R _ β) := by
  have hcyc : ∀ n (x y : MonoidAlgebra R (BraidGroup (n + 1))), φ n (x * y) = φ n (y * x) := by
    intro n x y
    induction x using MonoidAlgebra.induction_on with
    | of β =>
      induction y using MonoidAlgebra.induction_on with
      | of γ => rw [← map_mul, ← map_mul, hcomm]
      | add a b ha hb => rw [mul_add, add_mul, map_add, map_add, ha, hb]
      | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, ha]
    | add a b ha hb => rw [add_mul, mul_add, map_add, map_add, ha, hb]
    | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ha]
  have hext : ∀ n (r s : MonoidAlgebra R (BraidGroup (n + 1))) (c : R),
      (∀ β, φ n (r * MonoidAlgebra.of R _ β) = c * φ n (s * MonoidAlgebra.of R _ β)) →
      ∀ x y, φ n (x * r * y) = c * φ n (x * s * y) := by
    intro n r s c h x y
    have h' : ∀ w, φ n (r * w) = c * φ n (s * w) := fun w => by
      induction w using MonoidAlgebra.induction_on with
      | of β => exact h β
      | add a b ha hb => rw [mul_add, mul_add, map_add, map_add, ha, hb, mul_add]
      | smul t a ha =>
        rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul]
        ring
    rw [mul_assoc, hcyc, mul_assoc, h', mul_assoc x s y, hcyc n x, mul_assoc]
  choose t ht using fun n => exists_linearMap_braidHom (n := n + 1) hz haz (φ n)
    (fun i => hext n _ _ _ (hkink n i)) (fun i j h => hext n _ _ _ (hhook n i j h))
  obtain ⟨δ, hδp⟩ := hd
  let tr : ∀ n, BMWAlgebra p (n + 1) →ₗ[R] R := fun n => (↑(δ⁻¹ ^ n) : R) • t n
  have htr : ∀ n (β : BraidGroup (n + 1)),
      tr n (braidHom p (n + 1) β) = (↑(δ⁻¹ ^ n) : R) * φ n (MonoidAlgebra.of R _ β) :=
    fun n β => by
    rw [← ht]; rfl
  have hδ : ∀ n, (↑(δ⁻¹ ^ (n + 1)) : R) = ↑(δ⁻¹ ^ n) * ↑δ⁻¹ := fun n => by
    rw [pow_succ, Units.val_mul]
  have hg : ∀ n (x : BMWAlgebra p (n + 1)), tr (n + 1) (incl p (n + 1) x *
      g p (n := n + 1 + 1) ⟨n, by omega⟩) = (p.a : R) * ↑δ⁻¹ * tr n x := by
    intro n
    refine LinearMap.congr_fun (f := (tr (n + 1)).comp ((LinearMap.mulRight R _).comp
      (incl p (n + 1)).toLinearMap)) (g := ((p.a : R) * ↑δ⁻¹) • tr n)
      (linearMap_ext_braidHom hz fun β => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      LinearMap.smul_apply, incl_braidHom]
    rw [← braidHom_σ, ← Units.val_mul, ← map_mul, htr, hstab, htr, hδ, smul_eq_mul]
    ring
  have hgInv : ∀ n (x : BMWAlgebra p (n + 1)), tr (n + 1) (incl p (n + 1) x *
      (↑(g p (n := n + 1 + 1) ⟨n, by omega⟩)⁻¹ : BMWAlgebra p (n + 1 + 1))) =
      (↑p.a⁻¹ : R) * ↑δ⁻¹ * tr n x := by
    intro n
    rw [← braidHom_σ, ← map_inv]
    refine LinearMap.congr_fun (f := (tr (n + 1)).comp ((LinearMap.mulRight R _).comp
      (incl p (n + 1)).toLinearMap)) (g := ((↑p.a⁻¹ : R) * ↑δ⁻¹) • tr n)
      (linearMap_ext_braidHom hz fun β => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      LinearMap.smul_apply, incl_braidHom]
    rw [← Units.val_mul, ← map_mul, htr, hstab_inv, htr, hδ, smul_eq_mul]
    ring
  have hincl : ∀ n x, tr (n + 1) (incl p (n + 1) x) = tr n x := by
    intro n
    refine LinearMap.congr_fun (f := (tr (n + 1)).comp (incl p (n + 1)).toLinearMap) (g := tr n)
      (linearMap_ext_braidHom hz fun β => ?_)
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, incl_braidHom, htr, hadd, htr, hδ,
      ← hδp, mul_assoc, ← mul_assoc (↑δ⁻¹ : R), Units.inv_mul, one_mul]
  have hmul : ∀ c y : R, p.δ * (c * ↑δ⁻¹ * y) = c * y := fun c y => by
    rw [← hδp, mul_assoc c, mul_left_comm, Units.mul_inv_cancel_left]
  refine ⟨tr, ⟨?_, hincl, fun n x y => ?_, fun n x => by rw [hg, hmul],
    fun n x => by rw [hgInv, hmul], fun n x => ?_⟩, fun n β => ?_⟩
  · have h := htr 0 1
    rwa [map_one, Units.val_one, hone, pow_zero, Units.val_one, mul_one] at h
  · have h : ∀ (β : BraidGroup (n + 1)) z', tr n (z' * braidHom p (n + 1) β) =
        tr n (braidHom p (n + 1) β * z') := fun β => by
      refine LinearMap.congr_fun (f := (tr n).comp (LinearMap.mulRight R _))
        (g := (tr n).comp (LinearMap.mulLeft R _)) (linearMap_ext_braidHom hz fun γ => ?_)
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, htr, htr, hcomm]
    refine LinearMap.congr_fun (f := (tr n).comp (LinearMap.mulLeft R x))
      (g := (tr n).comp (LinearMap.mulRight R x)) (linearMap_ext_braidHom hz fun β => ?_) y
    simpa using h β x
  · rw [e_eq_hookOf hz, hookOf, mul_sub, mul_smul_comm, mul_add, mul_one, map_sub, map_smul,
      map_add, hg, hgInv, hincl, smul_eq_mul, ← add_mul, ← add_mul, p.a_add_inv, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ hz, one_mul, ← hδp, add_mul,
      Units.mul_inv, one_mul]
    linear_combination tr n x * δ.mul_inv
  · rw [← hδp, htr, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow]
    simp

end Canon.BMWAlgebra
