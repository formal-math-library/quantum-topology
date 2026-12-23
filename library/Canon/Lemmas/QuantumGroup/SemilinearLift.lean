/-
Ring endomorphisms of the quantum group that are semilinear along an endomorphism of the field.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Semilinear ring endomorphisms of `U_q(𝔤)`

Let `σ` be a ring endomorphism of the ground field `k`.  A ring endomorphism `ψ` of `U_q(𝔤)` is
`σ`-semilinear when `ψ (c • x) = σ c • ψ x`.

* `Uq.liftSemilinear`: elements `fE i`, `fF i`, `fK μ` of `U_q(𝔤)` that satisfy the Drinfeld–Jimbo
  relations with the scalars replaced by their images under `σ` determine a `σ`-semilinear ring
  endomorphism sending `E i`, `F i`, `K μ` to them.
* `Uq.ringHom_ext_semilinear`: two `σ`-semilinear ring endomorphisms that agree on the generators
  are equal.
* `Uq.barHom`: when `σ q = q⁻¹`, the `σ`-semilinear ring endomorphism with `E i ↦ E i`,
  `F i ↦ F i`, `K μ ↦ K (-μ)`; it is an involution when `σ` is (`Uq.barHom_barHom`).
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} (R : LatticeDatum C Λ) (σ : k →+* k)

/-- The ring `U_q(𝔤)` with the scalars of `k` acting through the endomorphism `σ` of `k`. -/
def Twisted (_σ : k →+* k) (q : kˣ) (R : LatticeDatum C Λ) : Type _ :=
  Uq k q R

namespace Twisted

noncomputable instance instRing : Ring (Twisted σ q R) :=
  inferInstanceAs (Ring (Uq k q R))

noncomputable instance instAlgebra : Algebra k (Twisted σ q R) :=
  (RingHom.toAlgebra' ((algebraMap k (Uq k q R)).comp σ)
    fun c x => Algebra.commutes (σ c) x : Algebra k (Uq k q R))

/-- The identity map from the ring with twisted scalars to `U_q(𝔤)`. -/
noncomputable def equiv : Twisted σ q R ≃+* Uq k q R :=
  RingEquiv.refl _

/-- The twisted scalar action is the action of the image under `σ`. -/
theorem equiv_smul (c : k) (x : Twisted σ q R) : equiv R σ (c • x) = σ c • equiv R σ x :=
  (Algebra.smul_def (σ c) (equiv R σ x)).symm

/-- The quantum Serre element of the ring with twisted scalars. -/
theorem equiv_qSerre (v : kˣ) (n : ℕ) (x y : Twisted σ q R) :
    equiv R σ (qSerre k v n x y) = ∑ l ∈ Finset.range (n + 1),
      σ ((-1) ^ l * qBinomial v n l) • (equiv R σ x ^ (n - l) * equiv R σ y * equiv R σ x ^ l) := by
  rw [qSerre, map_sum]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [equiv_smul, map_mul, map_pow]

end Twisted

section lift

variable (fE fF : I → Uq k q R) (fK : Λ → Uq k q R) (hK0 : fK 0 = 1)
  (hKK : ∀ μ ν, fK μ * fK ν = fK (μ + ν))
  (hKE : ∀ μ i, fK μ * fE i = σ ((q ^ R.pairing i μ : kˣ) : k) • (fE i * fK μ))
  (hKF : ∀ μ i, fK μ * fF i = σ ((q ^ (-R.pairing i μ) : kˣ) : k) • (fF i * fK μ))
  (hEF : ∀ i, fE i * fF i - fF i * fE i =
    σ ((((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹) • (fK (R.root i) - fK (-R.root i)))
  (hEF' : ∀ i j, i ≠ j → fE i * fF j = fF j * fE i)
  (hSE : ∀ i j, i ≠ j → ∑ l ∈ Finset.range (C.serreExp i j + 1),
    σ ((-1) ^ l * qBinomial (q ^ C.d i) (C.serreExp i j) l) •
      (fE i ^ (C.serreExp i j - l) * fE j * fE i ^ l) = 0)
  (hSF : ∀ i j, i ≠ j → ∑ l ∈ Finset.range (C.serreExp i j + 1),
    σ ((-1) ^ l * qBinomial (q ^ C.d i) (C.serreExp i j) l) •
      (fF i ^ (C.serreExp i j - l) * fF j * fF i ^ l) = 0)

/-- Elements `fE i`, `fF i`, `fK μ` of `U_q(𝔤)` that satisfy the Drinfeld–Jimbo relations with
the scalars replaced by their images under `σ` determine a `σ`-semilinear ring endomorphism of
`U_q(𝔤)` sending `E i`, `F i`, `K μ` to them. -/
noncomputable def liftSemilinear : Uq k q R →+* Uq k q R :=
  (Twisted.equiv (q := q) R σ).toRingHom.comp
    (lift (B := Twisted σ q R) fE fF fK hK0 hKK
      (fun μ i => (hKE μ i).trans (Algebra.smul_def _ _))
      (fun μ i => (hKF μ i).trans (Algebra.smul_def _ _))
      (fun i => (hEF i).trans (Algebra.smul_def _ _)) hEF'
      (fun i j hij => (Twisted.equiv R σ).injective
        ((Twisted.equiv_qSerre R σ _ _ _ _).trans ((hSE i j hij).trans (map_zero _).symm)))
      (fun i j hij => (Twisted.equiv R σ).injective
        ((Twisted.equiv_qSerre R σ _ _ _ _).trans ((hSF i j hij).trans (map_zero _).symm)))
      : Uq k q R →+* Twisted σ q R)

/-- The semilinear lift sends `E i` to the prescribed element. -/
theorem liftSemilinear_E (i : I) :
    liftSemilinear R σ fE fF fK hK0 hKK hKE hKF hEF hEF' hSE hSF (E k q R i) = fE i := by
  exact lift_E (B := Twisted σ q R) fE fF fK hK0 hKK _ _ _ hEF' _ _ i

/-- The semilinear lift sends `F i` to the prescribed element. -/
theorem liftSemilinear_F (i : I) :
    liftSemilinear R σ fE fF fK hK0 hKK hKE hKF hEF hEF' hSE hSF (F k q R i) = fF i := by
  exact lift_F (B := Twisted σ q R) fE fF fK hK0 hKK _ _ _ hEF' _ _ i

/-- The semilinear lift sends `K μ` to the prescribed element. -/
theorem liftSemilinear_K (μ : Λ) :
    liftSemilinear R σ fE fF fK hK0 hKK hKE hKF hEF hEF' hSE hSF (K k q R μ) = fK μ := by
  exact lift_K (B := Twisted σ q R) fE fF fK hK0 hKK _ _ _ hEF' _ _ μ

/-- The semilinear lift is `σ`-semilinear. -/
theorem liftSemilinear_smul (c : k) (x : Uq k q R) :
    liftSemilinear R σ fE fF fK hK0 hKK hKE hKF hEF hEF' hSE hSF (c • x) =
      σ c • liftSemilinear R σ fE fF fK hK0 hKK hKE hKF hEF hEF' hSE hSF x := by
  exact (map_smul (lift (B := Twisted σ q R) fE fF fK hK0 hKK _ _ _ hEF' _ _) c x).trans
    (Twisted.equiv_smul R σ c _)

end lift

section ext

variable {R} {σ}

/-- A `σ`-semilinear ring homomorphism sends the scalar `c` to the scalar `σ c`. -/
theorem map_algebraMap_of_semilinear {f : Uq k q R →+* Uq k q R}
    (hf : ∀ (c : k) (x : Uq k q R), f (c • x) = σ c • f x) (c : k) :
    f (algebraMap k (Uq k q R) c) = algebraMap k (Uq k q R) (σ c) := by
  rw [Algebra.algebraMap_eq_smul_one, hf, map_one, Algebra.algebraMap_eq_smul_one]

/-- Two ring endomorphisms of `U_q(𝔤)` that are semilinear along the same endomorphism of `k`
and agree on the generators `E i`, `F i`, `K μ` are equal. -/
theorem ringHom_ext_semilinear {f g : Uq k q R →+* Uq k q R}
    (hf : ∀ (c : k) (x : Uq k q R), f (c • x) = σ c • f x)
    (hg : ∀ (c : k) (x : Uq k q R), g (c • x) = σ c • g x)
    (hE : ∀ i, f (E k q R i) = g (E k q R i)) (hF : ∀ i, f (F k q R i) = g (F k q R i))
    (hK : ∀ μ, f (K k q R μ) = g (K k q R μ)) : f = g := by
  refine RingHom.ext fun x => ?_
  refine induction_on (P := fun x => f x = g x) x (fun c => ?_) hE hF hK (fun x y hx hy => ?_)
    (fun x y hx hy => ?_)
  · rw [map_algebraMap_of_semilinear hf, map_algebraMap_of_semilinear hg]
  · rw [map_add, map_add, hx, hy]
  · rw [map_mul, map_mul, hx, hy]

end ext

section bar

variable (hσ : Units.map (σ : k →* k) q = q⁻¹)

include hσ in
/-- When `σ q = q⁻¹`, the endomorphism `σ` sends `q ^ n` to `q ^ (-n)`. -/
theorem map_val_zpow_of_map_eq_inv (n : ℤ) :
    σ ((q ^ n : kˣ) : k) = ((q ^ (-n) : kˣ) : k) := by
  rw [map_val_zpow, hσ, inv_zpow, zpow_neg]

include hσ in
/-- When `σ q = q⁻¹`, the endomorphism `σ` sends `q ^ d` to its inverse. -/
theorem units_map_pow_of_map_eq_inv (d : ℕ) :
    Units.map (σ : k →* k) (q ^ d) = (q ^ d)⁻¹ := by
  rw [map_pow, hσ, inv_pow]

/-- The bar involution of `U_q(𝔤)` along an endomorphism `σ` of `k` with `σ q = q⁻¹`: the
`σ`-semilinear ring endomorphism with `E i ↦ E i`, `F i ↦ F i` and `K μ ↦ K (-μ)`. -/
noncomputable def barHom : Uq k q R →+* Uq k q R :=
  liftSemilinear R σ (E k q R) (F k q R) (fun μ => K k q R (-μ))
    (by rw [neg_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, neg_add])
    (fun μ i => by
      rw [K_mul_E, map_val_zpow_of_map_eq_inv σ hσ, map_neg])
    (fun μ i => by
      rw [K_mul_F, map_val_zpow_of_map_eq_inv σ hσ, map_neg])
    (fun i => by
      have h1 : σ ((q ^ C.d i : kˣ) : k) = ((q ^ C.d i)⁻¹ : kˣ) := by
        rw [← units_map_pow_of_map_eq_inv σ hσ]
        rfl
      have h2 : σ (((q ^ C.d i)⁻¹ : kˣ) : k) = ((q ^ C.d i : kˣ) : k) := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, h1, Units.val_inv_eq_inv_val, inv_inv]
      rw [E_mul_F_sub, map_inv₀, map_sub, h1, h2, neg_neg, ← neg_sub (K k q R (R.root i)),
        smul_neg, ← neg_smul, ← inv_neg, neg_sub])
    (fun i j hij => E_mul_F_comm hij)
    (fun i j hij => by
      have h := qSerre_E (k := k) (q := q) (R := R) hij
      rw [qSerre] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_pow, map_neg, map_one, map_qBinomial, units_map_pow_of_map_eq_inv σ hσ,
        qBinomial_inv])
    (fun i j hij => by
      have h := qSerre_F (k := k) (q := q) (R := R) hij
      rw [qSerre] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_pow, map_neg, map_one, map_qBinomial, units_map_pow_of_map_eq_inv σ hσ,
        qBinomial_inv])

/-- The bar involution fixes `E i`. -/
theorem barHom_E (i : I) : barHom R σ hσ (E k q R i) = E k q R i :=
  liftSemilinear_E ..

/-- The bar involution fixes `F i`. -/
theorem barHom_F (i : I) : barHom R σ hσ (F k q R i) = F k q R i :=
  liftSemilinear_F ..

/-- The bar involution sends `K μ` to `K (-μ)`. -/
theorem barHom_K (μ : Λ) : barHom R σ hσ (K k q R μ) = K k q R (-μ) :=
  liftSemilinear_K ..

/-- The bar involution is `σ`-semilinear. -/
theorem barHom_smul (c : k) (x : Uq k q R) : barHom R σ hσ (c • x) = σ c • barHom R σ hσ x :=
  liftSemilinear_smul ..

/-- When `σ` is an involution of `k`, the bar involution is an involution of `U_q(𝔤)`. -/
theorem barHom_barHom (hσσ : ∀ c, σ (σ c) = c) (x : Uq k q R) :
    barHom R σ hσ (barHom R σ hσ x) = x := by
  have h : (barHom R σ hσ).comp (barHom R σ hσ) = RingHom.id _ := by
    refine ringHom_ext_semilinear (σ := RingHom.id k) (fun c x => ?_) (fun c x => rfl)
      (fun i => ?_) (fun i => ?_) (fun μ => ?_)
    · rw [RingHom.comp_apply, barHom_smul, barHom_smul, hσσ]
      rfl
    · rw [RingHom.comp_apply, barHom_E, barHom_E]
      rfl
    · rw [RingHom.comp_apply, barHom_F, barHom_F]
      rfl
    · rw [RingHom.comp_apply, barHom_K, barHom_K, neg_neg]
      rfl
  exact RingHom.congr_fun h x

end bar

end Uq

end QuantumGroup
