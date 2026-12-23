import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoordinateRun
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnMap
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Inclusion
import Canon.QuantumGroup.ClusterRealisation.RMatrix

/-!
# The birational map of the half twist as a conjugation in the completion

For a sequence of mutations of the `Z_n`-quiver that is green, a permutation `σ` under which it
returns the quiver, and an element `R` whose flip is the product of the quantum dilogarithms of the
arguments of the sequence, the birational map of the sequence and `σ` is the flip of the
conjugation by the Cartan factor followed by that by `R`, as soon as the flip of the Cartan
shift of exponents is the final tropical seed; in particular the flipped conjugate of an element
of `Z_n` lies in the completion of `Z_n`.

## Main result

* `exists_algEquiv_adCartan`: this statement.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein QuasiRFactorisation

variable {n : ℕ} {k : Type*} [Field k] {v : kˣ}

/-- The total degree on exponents of the `Z_n`-quiver. -/
def twiceDegree (n : ℕ) : (TwiceVertex n → ℤ) →+ ℤ :=
  (totalDegree n).comp (exponentPullback n)

/-- The flip carries the completion of an element to the completion of its flip. -/
theorem flipCompletion_toCompletion (x : DoubleTorus k v n) :
    flipCompletion v (toCompletion v x) = toCompletion v (flip v x) :=
  hahnMapRingHom_torusToHahn (φ := totalDegree n) (ψ := totalDegree n) (swapExponent n) _
    (fun a => Equiv.sum_comp (Equiv.sumComm (DiscVertex n) (DiscVertex n)) a) x

/-- The completion of the image of an element of `Z_n` is the image of its completion. -/
theorem toCompletion_inclusion (x : TwiceTorus k v n) :
    hahnMapRingHom (inclusion (k := k) v n).toRingHom
        (torusToHahn v (quiverForm (twiceMatrix n)) (twiceDegree n) x) =
      toCompletion v (inclusion v n x) :=
  hahnMapRingHom_torusToHahn (φ := twiceDegree n) (ψ := totalDegree n) (exponentPullback n) _
    (fun _ => rfl) x

/-- The flipped Cartan conjugation on `Z_n`, from its values on exponents. -/
theorem flip_adCartan_inclusion (L : (TwiceVertex n → ℤ) →+ (TwiceVertex n → ℤ))
    (hL : ∀ a b, quiverForm (twiceMatrix n) (L a) (L b) =
      quiverForm (twiceMatrix n) a b)
    (h : ∀ a, swapExponent n (cartanShift (exponentPullback n a)) = exponentPullback n (L a))
    (x : TwiceTorus k v n) :
    flip v (adCartan v (inclusion v n x)) = inclusion v n (QuantumTorus.map L hL x) := by
  have hx : x ∈ Submodule.span k
      (Set.range (QuantumTorus.e v (quiverForm (twiceMatrix n)))) := by
    rw [QuantumTorus.span_e]; trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    have key : ∀ b, inclusion v n (QuantumTorus.e v _ b) =
        QuantumTorus.e v _ (exponentPullback n b) := fun b => QuantumTorus.map_e _ _ b
    rw [key, QuantumTorus.map_e, key, adCartan, ← QuantumTorus.basis_apply,
      Module.Basis.constr_basis, flip, QuantumTorus.map_e, h]
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha => simp only [map_smul, ha]

/-- **The half twist as a conjugation.** The automorphism of the skew field of `Z_n` made of a
green sequence of mutations and `σ` is `P ∘ Ad_R` after clearing left denominators, given the
product expansion of `P R̄` and the monomial part. -/
theorem exists_algEquiv_adCartan
    (hω : ∀ a b, quiverForm (doubleMatrix n) b a = -quiverForm (doubleMatrix n) a b)
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) (ks : List (TwiceVertex n))
    (hint : ∀ w ∈ ks, ∀ i, ∃ e : ℤ, twiceExchange n w i = e)
    (hpos : ∀ c ∈ GreenRun.args (-quiverForm (twiceMatrix n)) (fun i => Pi.single i 1) ks,
      0 < twiceDegree n c)
    (σ : Equiv.Perm (TwiceVertex n))
    (hσ : ∀ a b, mutatedExchange (twiceExchange n) ks (σ a) (σ b) = twiceExchange n a b)
    (R : Completion k v n)
    (hR : flipCompletion v R =
      (((GreenRun.args (-quiverForm (twiceMatrix n)) (fun i => Pi.single i 1) ks).map
        (exponentPullback n)).map
          (hahnDilog v (quiverForm (doubleMatrix n)) (totalDegree n))).prod)
    (hlin : ∀ x, swapExponent n (cartanShift (exponentPullback n x)) =
      exponentPullback n (∑ a, x a •
        GreenRun.seedAfter (-quiverForm (twiceMatrix n)) (fun i => Pi.single i 1) ks (σ a))) :
    ∃ Φ : TwiceField k v n ≃ₐ[k] TwiceField k v n,
      (∀ a, Φ (twiceCoordinate v a) =
        coordinatesAlong (algebraMap k _ ((v ^ 2 : kˣ) : k)) (twiceExchange n)
          (twiceCoordinate v) ks (σ a)) ∧
      (∀ x : TwiceTorus k v n, ∃ y : Completion k v n, (∀ d, y.coeff d ∈ (inclusion v n).range) ∧
        flipCompletion v (R * toCompletion v (adCartan v (inclusion v n x))) =
          y * flipCompletion v R) ∧
      ∀ x A B : TwiceTorus k v n,
        TwiceTorus.toField v n A * Φ (TwiceTorus.toField v n x) = TwiceTorus.toField v n B →
        toCompletion v (inclusion v n A) *
            flipCompletion v (R * toCompletion v (adCartan v (inclusion v n x))) =
          toCompletion v (inclusion v n B) * flipCompletion v R := by
  have hM : ∀ a b, quiverForm (doubleMatrix n) (exponentPullback n a) (exponentPullback n b) =
      quiverForm (twiceMatrix n) a b :=
    fun a b => form_amalgamate (amalgMap n) (doubleMatrix n) a b
  have hη : ∀ a b, quiverForm (twiceMatrix n) b a = -quiverForm (twiceMatrix n) a b :=
    fun a b => by rw [← hM, ← hM, hω]
  have hC : ∀ i j, (quiverForm (twiceMatrix n) (Pi.single i 1) (Pi.single j 1) : ℚ) =
      2 * twiceExchange n j i := by
    intro i j
    rw [show quiverForm (twiceMatrix n) = TorusModel.form (twiceMatrix n) from rfl,
      TorusModel.form_single, twiceExchange]
    ring
  have hq : ∀ m : ℕ, 0 < m → ((v : k) ^ 2) ^ (2 * m) ≠ 1 := fun m hm => by
    rw [← pow_mul]
    exact hv _ (by omega)
  obtain ⟨L, hL, Φ, hLs, hΦ, hrel⟩ :=
    exists_algEquiv_coordinatesAlong (s := v) hη hq ks hint hC hpos σ hσ
  have hshift : ∀ a, swapExponent n (cartanShift (exponentPullback n a)) =
      exponentPullback n (L a) := fun a => by
    conv_rhs => rw [← Finset.univ_sum_single a, map_sum]
    rw [hlin a]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← hLs i, ← map_zsmul]
    congr 1
    ext l
    simp [Pi.single_apply]
  have hmul : ∀ y z : Completion k v n,
      flipCompletion v (y * z) = flipCompletion v y * flipCompletion v z :=
    fun y z => (hahnMapRingHom (flip v).toRingHom).map_mul y z
  refine ⟨Φ, hΦ, fun x => ?_, fun x A B h => ?_⟩ <;>
    rw [hmul, flipCompletion_toCompletion, flip_adCartan_inclusion L hL hshift,
      hR,
      ← hahnMapRingHom_prod_hahnDilog (t := v) (φ := twiceDegree n) (exponentPullback n) hM
        (fun _ => rfl) hpos]
  · obtain ⟨u, hu⟩ : IsUnit (((GreenRun.args (-quiverForm (twiceMatrix n))
        (fun i => Pi.single i 1) ks).map
          (hahnDilog v (quiverForm (twiceMatrix n)) (twiceDegree n))).prod) :=
      List.prod_induction IsUnit (fun _ _ hy hz => hy.mul hz) isUnit_one fun y hy => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
        exact isUnit_hahnDilog c
    refine ⟨hahnMapRingHom (inclusion (k := k) v n).toRingHom
      (u.val * torusToHahn v _ (twiceDegree n) (QuantumTorus.map L hL x) * u⁻¹.val),
      fun d => ⟨_, rfl⟩, ?_⟩
    rw [← toCompletion_inclusion, ← hu, inclusion, ← map_mul, ← map_mul, Units.inv_mul_cancel_right]
  · rw [← toCompletion_inclusion A, ← toCompletion_inclusion B, ← toCompletion_inclusion]
    have := congrArg (hahnMapRingHom (inclusion (k := k) v n).toRingHom) (hrel x A B h)
    simpa only [map_mul, inclusion] using this

end QuantumGroup.ClusterRealisation
