/-
The Poisson bracket on the quotient of an almost commutative algebra.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

/-!
# Commutators divided by a parameter

Let an associative unital product on a module have all commutators divisible by the scalar `t`.
Modulo `t` it is commutative.  When `t ^ 2` kills only multiples of `t`, the commutators divided by
`t` give a Poisson bracket on this quotient.  Unlike in
`DeformationQuantization.exists_inducesBracket` the module need not be topologically free and the
scalars are any commutative ring.

## Main results

* `LinearMap.exists_quotient_poisson`: the product and the bracket on the quotient.
-/

noncomputable section

namespace LinearMap

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Commutators divided by `t` are a Poisson bracket modulo `t`.** -/
theorem exists_quotient_poisson (mul : A →ₗ[R] A →ₗ[R] A)
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)) (one : A)
    (hone : ∀ x, mul one x = x) (t : R)
    (hdiv : ∀ x y, ∃ z, mul x y - mul y x = t • z)
    (htor : ∀ z, t • t • z = 0 → z ∈ range (t • id (R := R) (M := A))) :
    let I : Submodule R A := range (t • id (R := R) (M := A))
    let π := I.mkQ
    let C := A ⧸ I
    ∃ mulC br : C →ₗ[R] C →ₗ[R] C,
      (∀ x y, mulC (π x) (π y) = π (mul x y)) ∧
      (∀ x y z, mul x y - mul y x = t • z → br (π x) (π y) = π z) ∧
      (∀ a b, mulC a b = mulC b a) ∧ (∀ a b d, mulC (mulC a b) d = mulC a (mulC b d)) ∧
      (∀ a, mulC (π one) a = a) ∧
      (∀ a, br a a = 0) ∧
      (∀ a b d, br a (br b d) + br b (br d a) + br d (br a b) = 0) ∧
      (∀ a b d, br a (mulC b d) = mulC (br a b) d + mulC b (br a d)) := by
  intro I π C
  have hI : ∀ w, t • w ∈ I := fun w => ⟨w, rfl⟩
  have hπt : ∀ w, π (t • w) = 0 := fun w => (Submodule.Quotient.mk_eq_zero I).2 (hI w)
  have hπ : ∀ x y : A, π x = π y → ∃ w, x = y + t • w := fun x y h => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq I).1 h
    exact ⟨w, by rw [show t • w = x - y from hw]; abel⟩
  have htor₁ : ∀ z, t • z = 0 → z ∈ I := fun z hz => htor z (by rw [hz, smul_zero])
  have hsurj : ∀ a : C, ∃ x, π x = a := Submodule.Quotient.mk_surjective I
  choose σ hσ using hsurj
  choose D hD using hdiv
  -- the product
  have hmul : ∀ x y, π (mul (σ (π x)) (σ (π y))) = π (mul x y) := fun x y => by
    obtain ⟨u, hu⟩ := hπ _ x (hσ (π x))
    obtain ⟨v, hv⟩ := hπ _ y (hσ (π y))
    rw [hu, hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hπt, add_zero]
  -- the bracket of any lifts
  have hbr : ∀ x y z, mul x y - mul y x = t • z → π (D (σ (π x)) (σ (π y))) = π z := by
    intro x y z hz
    obtain ⟨u, hu⟩ := hπ _ x (hσ (π x))
    obtain ⟨v, hv⟩ := hπ _ y (hσ (π y))
    have key : t • (D (σ (π x)) (σ (π y)) - z - t • (D u y + D x v + t • D u v)) = 0 := by
      rw [smul_sub, smul_sub, smul_add, smul_add, ← hD, ← hz, hu, hv]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, ← hD,
        smul_sub]
      abel
    have h := htor₁ _ key
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sub, hπt,
      sub_zero, sub_eq_zero] at h
    exact h
  let M : C → C → C := fun a b => π (mul (σ a) (σ b))
  let B : C → C → C := fun a b => π (D (σ a) (σ b))
  have hM : ∀ x y, M (π x) (π y) = π (mul x y) := hmul
  have hB : ∀ x y z, mul x y - mul y x = t • z → B (π x) (π y) = π z := hbr
  let mulC : C →ₗ[R] C →ₗ[R] C := LinearMap.mk₂ R M
    (fun a a' b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
      obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective I a'
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
      change M (π x + π x') (π y) = M (π x) (π y) + M (π x') (π y)
      rw [← map_add, hM, hM, hM, ← map_add, map_add mul, LinearMap.add_apply])
    (fun r a b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
      change M (r • π x) (π y) = r • M (π x) (π y)
      rw [← map_smul, hM, hM, ← map_smul π, map_smul mul, LinearMap.smul_apply])
    (fun a b b' => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective I b'
      change M (π x) (π y + π y') = M (π x) (π y) + M (π x) (π y')
      rw [← map_add, hM, hM, hM, ← map_add π, map_add (mul x)])
    (fun r a b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
      change M (π x) (r • π y) = r • M (π x) (π y)
      rw [← map_smul, hM, hM, ← map_smul π, map_smul (mul x)])
  let br : C →ₗ[R] C →ₗ[R] C := LinearMap.mk₂ R B
    (fun a a' b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
      obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective I a'
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
      change B (π x + π x') (π y) = B (π x) (π y) + B (π x') (π y)
      rw [← map_add, hB _ _ _ (hD x y), hB _ _ _ (hD x' y), ← map_add]
      refine hB _ _ _ ?_
      rw [smul_add, ← hD, ← hD]
      simp only [map_add, LinearMap.add_apply]
      abel)
    (fun r a b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
      change B (r • π x) (π y) = r • B (π x) (π y)
      rw [← map_smul, hB _ _ _ (hD x y), ← map_smul π]
      refine hB _ _ _ ?_
      rw [smul_comm, ← hD, map_smul, LinearMap.smul_apply, map_smul, smul_sub])
    (fun a b b' => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective I b'
      change B (π x) (π y + π y') = B (π x) (π y) + B (π x) (π y')
      rw [← map_add, hB _ _ _ (hD x y), hB _ _ _ (hD x y'), ← map_add π]
      refine hB _ _ _ ?_
      rw [smul_add, ← hD, ← hD]
      simp only [map_add, LinearMap.add_apply]
      abel)
    (fun r a b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
      change B (π x) (r • π y) = r • B (π x) (π y)
      rw [← map_smul, hB _ _ _ (hD x y), ← map_smul π]
      refine hB _ _ _ ?_
      rw [smul_comm, ← hD, map_smul, LinearMap.map_smul₂, smul_sub])
  have hmulC : ∀ x y, mulC (π x) (π y) = π (mul x y) := hM
  have hbrC : ∀ x y z, mul x y - mul y x = t • z → br (π x) (π y) = π z := hB
  refine ⟨mulC, br, hmulC, hbrC, fun a b => ?_, fun a b d => ?_, fun a => ?_, fun a => ?_,
    fun a b d => ?_, fun a b d => ?_⟩
  all_goals
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I a
    try obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I b
    try obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective I d
    simp only [← Submodule.mkQ_apply]
  · rw [hmulC, hmulC, ← sub_eq_zero, ← map_sub, hD, hπt]
  · rw [hmulC, hmulC, hmulC, hmulC, hassoc]
  · rw [hmulC, hone]
  · rw [hbrC x x 0 (by rw [sub_self, smul_zero]), map_zero]
  · rw [hbrC _ _ _ (hD y z), hbrC _ _ _ (hD z x), hbrC _ _ _ (hD x y), hbrC _ _ _ (hD _ _),
      hbrC _ _ _ (hD _ _), hbrC _ _ _ (hD _ _), ← map_add, ← map_add]
    refine (Submodule.Quotient.mk_eq_zero I).2 (htor _ ?_)
    have e₁ : ∀ p q r : A, t • mul p (D q r) = mul p (mul q r) - mul p (mul r q) := fun p q r => by
      rw [← map_smul, ← hD, map_sub]
    have e₂ : ∀ p q r : A, t • mul (D q r) p = mul (mul q r) p - mul (mul r q) p := fun p q r => by
      rw [← LinearMap.map_smul₂, ← hD, map_sub, LinearMap.sub_apply]
    simp only [smul_add, ← hD, smul_sub, e₁, e₂, hassoc]
    abel
  · rw [hmulC, hbrC _ _ _ (hD x y), hbrC _ _ _ (hD x z), hmulC, hmulC, ← map_add]
    refine hbrC _ _ _ ?_
    rw [smul_add, ← LinearMap.map_smul₂, ← map_smul, ← hD, ← hD, map_sub, map_sub,
      LinearMap.sub_apply, hassoc, hassoc, hassoc]
    abel

end LinearMap

end
