/-
The Cartan factor of the R-matrix as printed by Schrader and Shapiro.
-/
import Canon.Lemmas.FurtherTheory.ClusterRealisation.AdRMatrix
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistArgs
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistMonomial
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistRMatrix
import Canon.Lemmas.QuantumTorus.OreDomain

/-!
# The Cartan factor with `H j` in place of `H' j`

Take the Cartan factor of the R-matrix as `q ^ (∑ c i j H i ⊗ H j)`, where
`K i = q ^ H i`.  With it conjugation by the R-matrix, followed by the flip, is not the half Dehn
twist: the second factor has to be `H' j`, where `K' j = q ^ H' j`.

## Main results

* `QuantumGroup.ClusterRealisation.exists_adLiteralCartan_ne`: the two factors conjugate a variable
  of `Z_n` differently.
* `QuantumGroup.ClusterRealisation.exists_halfTwist_ne_adLiteralRMatrix`: the theorem on the
  R-matrix fails for this factor.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein FlipSeed

variable {n : ℕ} {k : Type*} [Field k] (v : kˣ)

/-- Conjugation by `q ^ (∑ c i j H i ⊗ H j)`, the printed Cartan factor, on `D_n ⊗ D_n`: the
monomial of exponent `(a, b)` is multiplied by `∏ K i ^ (∑_j c i j h j)` on each side, where
`K j X^b = q^(h j) X^b K j` on the left and `K j X^a = q^(h j) X^a K j` on the right. -/
noncomputable def adLiteralCartan : DoubleTorus k v n →ₗ[k] DoubleTorus k v n :=
  (QuantumTorus.basis v (quiverForm (doubleMatrix n))).constr k fun x => QuantumTorus.e v _
    (Sum.elim (x ∘ Sum.inl + ∑ i, pathWeight n (x ∘ Sum.inr) i • exponentK i)
      (x ∘ Sum.inr + ∑ i, pathWeight n (x ∘ Sum.inl) i • exponentK i))

/-- The printed Cartan factor and the one with `H'` conjugate a variable of `Z_n` differently. -/
theorem exists_adLiteralCartan_ne (hn : 1 ≤ n) : ∃ a : TwiceVertex n,
    adLiteralCartan v (inclusion v n (TwiceTorus.monomial v (Pi.single a 1))) ≠
      adCartan v (inclusion v n (TwiceTorus.monomial v (Pi.single a 1))) := by
  let p : TriangleVertex (n + 1) := .of 0 n 1 (by omega)
  refine ⟨initialTriangle n 0 p, fun h => ?_⟩
  have hi : ∀ c, inclusion v n (TwiceTorus.monomial v c) =
      QuantumTorus.e v _ (exponentPullback n c) := fun c => QuantumTorus.map_e _ _ _
  have hp : unitPoint n 0 0 n = Pi.single (initialTriangle n 0 p) 1 := unitPoint_eq 0 p rfl rfl
  rw [hi, ← hp, pullback_unitPoint_zero (by omega) le_rfl (by omega),
    adLiteralCartan, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis,
    Module.Basis.constr_basis, cartanShift_eq] at h
  have h₁ := congrArg (· ∘ Sum.inr) (QuantumTorus.e_injective h)
  let i : Fin n := ⟨n - n, by omega⟩
  have hw : pathWeight n (discUnit n false 0 n) = Pi.single i 1 := by
    rw [pathWeight_discUnit false (by omega) le_rfl (by omega), if_pos rfl]
    simp [pieceWeight, i]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hw, sum_single_smul, zero_add] at h₁
  have h₂ := form_exponentK_add_exponentK' i (pathExponent false i 1)
  have h₃ := form_exponentK_piece false i i (J := 1) (by omega)
  rw [← h₁, map_add, AddMonoidHom.add_apply, h₃] at h₂
  simp [pieceWeight, Pi.single_apply, CartanMatrix.A] at h₂

/-- The torus of the `Z_n`-quiver embeds in `D_n ⊗ D_n`. -/
theorem inclusion_injective : Function.Injective (inclusion (k := k) v n) := by
  let g := (QuantumTorus.basis v (quiverForm (doubleMatrix n))).constr k fun x =>
    QuantumTorus.e v (quiverForm (twiceMatrix n)) fun a => x a.val
  have h : g ∘ₗ (inclusion v n).toLinearMap = LinearMap.id :=
    (QuantumTorus.basis v _).ext fun a => by
      rw [QuantumTorus.basis_apply]
      refine (congrArg g (QuantumTorus.map_e _ _ a)).trans ?_
      rw [← QuantumTorus.basis_apply, Module.Basis.constr_basis]
      refine congrArg _ (funext fun ⟨u, hu⟩ => congrArg a ?_)
      cases u with
      | inl u => rfl
      | inr u => exact dif_neg hu
  exact Function.LeftInverse.injective (g := g) fun x => LinearMap.congr_fun h x

/-- The flip of the completion of `D_n ⊗ D_n` is injective. -/
theorem flipCompletion_injective : Function.Injective (flipCompletion (n := n) v) := by
  have h : (flip v).comp (flip v) = AlgHom.id k (DoubleTorus k v n) :=
    QuantumTorus.algHom_ext fun a => by
      simp only [AlgHom.comp_apply, flip, QuantumTorus.map_e, AlgHom.id_apply]
      congr 1
      ext (i | i) <;> rfl
  have h' : Function.Injective (flip (n := n) v) :=
    Function.LeftInverse.injective (g := flip v) fun x => DFunLike.congr_fun h x
  exact fun x y e => HahnSeries.ext (funext fun d => h' (congrFun (congrArg HahnSeries.coeff e) d))

/-- **The R-matrix with the Cartan factor `q ^ (∑ c i j H i ⊗ H j)` is not the half Dehn twist.**  For the
automorphism `Φ` of the half twist there is an `x` in `Z_n`, with `A (Φ x) = B`, such that
`A · P (Ad_R x)` is not `B` when `R` is formed with `q ^ (∑ c i j H i ⊗ H j)`. -/
theorem exists_halfTwist_ne_adLiteralRMatrix (hn : 1 ≤ n) (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1)
    {σ : Equiv.Perm (TwiceVertex n)} (hσ : IsHalfTwistPermutation n σ) :
    ∃ Φ : TwiceField k v n ≃ₐ[k] TwiceField k v n,
      (∀ a, Φ (twiceCoordinate v a) =
        coordinatesAlong (algebraMap k _ ((v ^ 2 : kˣ) : k)) (twiceExchange n)
          (twiceCoordinate v) (halfTwistMutations n) (σ a)) ∧
      ∃ x A B : TwiceTorus k v n, A ≠ 0 ∧
        TwiceTorus.toField v n A * Φ (TwiceTorus.toField v n x) = TwiceTorus.toField v n B ∧
        toCompletion v (inclusion v n A) * flipCompletion v (quasiRMatrix v *
          toCompletion v (adLiteralCartan v (inclusion v n x)) * Ring.inverse (quasiRMatrix v)) ≠
            toCompletion v (inclusion v n B) := by
  obtain ⟨Φ, hΦ, hden, -, hrel⟩ := exists_halfTwist_algEquiv hn hv hσ (args_map_exponentPullback hn)
  obtain ⟨a, ha⟩ := exists_adLiteralCartan_ne v hn
  obtain ⟨A, B, hA, hAB⟩ := hden (TwiceTorus.monomial v (Pi.single a 1))
  refine ⟨Φ, hΦ, _, A, B, hA, hAB, fun h => ha ?_⟩
  have : NeZero n := ⟨by omega⟩
  have hR := isUnit_quasiRMatrix_image (n := n) (isGeneric_sq hv)
  have h₁ := hrel _ A B hAB
  rw [← h, mul_assoc, ← FurtherTheory.ClusterRealisation.flipCompletion_mul,
    Ring.inverse_mul_cancel_right _ _ hR] at h₁
  have hC : Function.Injective (toCompletion (n := n) v) := by
    rw [toCompletion_eq_torusToHahn]
    exact QuasiRFactorisation.torusToHahn_injective
  exact (hC (hR.mul_left_cancel (flipCompletion_injective v (mul_left_cancel₀
    ((map_ne_zero_iff _ hC).2 ((map_ne_zero_iff _ (inclusion_injective v)).2 hA)) h₁)))).symm

end QuantumGroup.ClusterRealisation
