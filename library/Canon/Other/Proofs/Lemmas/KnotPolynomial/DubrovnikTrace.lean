import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BMW.TraceOfKauffman
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BMW.TraceUniqueness
import Canon.Other.Proofs.Lemmas.KnotPolynomial.DubrovnikSign
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Specialization
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SwitchedInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.YangBaxter
import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Mathlib.Algebra.Polynomial.Expand

/-!
# Dubrovnik polynomials as traces

Up to the sign `κ` of `DubrovnikSign` a Dubrovnik polynomial is a `Λ`, so on closed-up braids it is
fixed by the uniqueness of the Markov trace of the BMW algebras. Hence an enhanced Yang–Baxter
operator with the two kink relations gives the Dubrovnik polynomial of closed-up braids, and the
Kauffman polynomial of a link is determined by the substitutions `a = q ^ (N - 1)`, `z = q - q⁻¹`
in the writhe-corrected Dubrovnik polynomial.
-/

noncomputable section

open TensorProduct Complex

namespace Canon

open BraidGroup BMWAlgebra

theorem exponentSum_inclusion {m n : ℕ} (h : m ≤ n) (β : BraidGroup m) :
    exponentSum (inclusion h β) = exponentSum β :=
  DFunLike.congr_fun (BraidGroup.hom_ext fun i => by simp :
    exponentSum.comp (inclusion h) = exponentSum (n := m)) β

section Markov

variable {K : Type*} [CommRing K] [Algebra ℂ K]

/-- The sign `(-1)^n (-i)^w` of a braid on `n + 1` strands with exponent sum `w`. -/
def traceSign (n : ℕ) (β : BraidGroup (n + 1)) : K :=
  algebraMap ℂ K ((-1) ^ n * (-I) ^ (exponentSum β).toAdd)

theorem traceSign_one (n : ℕ) : traceSign (K := K) n 1 = (-1) ^ n := by
  simp [traceSign]

theorem traceSign_mul_comm (n : ℕ) (β γ : BraidGroup (n + 1)) :
    traceSign (K := K) n (β * γ) = traceSign n (γ * β) := by
  rw [traceSign, traceSign, map_mul exponentSum, map_mul exponentSum, mul_comm (exponentSum β)]

theorem traceSign_σ_mul {n : ℕ} (i : Fin (n + 1 - 1)) (β : BraidGroup (n + 1)) :
    traceSign n (σ i * β) = -algebraMap ℂ K I * traceSign n β := by
  rw [traceSign, traceSign, map_mul exponentSum, exponentSum_σ, toAdd_mul, toAdd_ofAdd,
    zpow_add₀ (neg_ne_zero.2 I_ne_zero), zpow_one, ← map_neg, ← map_mul]
  ring_nf

theorem traceSign_σ_inv_mul {n : ℕ} (i : Fin (n + 1 - 1)) (β : BraidGroup (n + 1)) :
    traceSign n ((σ i)⁻¹ * β) = algebraMap ℂ K I * traceSign n β := by
  rw [traceSign, traceSign, map_mul exponentSum, map_inv exponentSum, exponentSum_σ, toAdd_mul,
    toAdd_inv, toAdd_ofAdd, zpow_add₀ (neg_ne_zero.2 I_ne_zero), zpow_neg_one, inv_neg, inv_I,
    neg_neg, ← map_mul]
  ring_nf

theorem traceSign_inclusion {n : ℕ} (β : BraidGroup (n + 1)) :
    traceSign (n + 1) (inclusion (Nat.le_succ _) β) = -traceSign (K := K) n β := by
  rw [traceSign, traceSign, exponentSum_inclusion, ← map_neg, pow_succ]
  ring_nf

theorem isUnit_traceSign {n : ℕ} (β : BraidGroup (n + 1)) :
    IsUnit (traceSign (K := K) n β) := by
  refine (isUnit_iff_ne_zero.2 ?_).map (algebraMap ℂ K)
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (neg_ne_zero.2 I_ne_zero))

variable {a : Kˣ} {z δ : K} {Φ : UnorientedDiagram → K}

/-- Values on braids with the Markov rules and the two kink rules of the Dubrovnik relation give
the Dubrovnik polynomial of closed-up words, times the value of a circle. The elements
`z T γ - (T (σ γ) - T (σ⁻¹ γ))` are `z` times the values with a cup-cap on top. -/
theorem IsDubrovnikPolynomial.sign_mul_apply_closureDiagram (hΦ : IsDubrovnikPolynomial a z Φ)
    (hz : IsUnit z) (hδ : IsUnit δ) (haz : IsUnit ((a : K) * z - 1))
    (hrel : (a : K) - ↑a⁻¹ = z * (δ - 1)) (T : ∀ n, BraidGroup (n + 1) → K)
    (hone : T 0 1 = δ) (hcomm : ∀ n β γ, T n (β * γ) = T n (γ * β))
    (hadd : ∀ n β, T (n + 1) (inclusion (Nat.le_succ _) β) = δ * T n β)
    (hstab : ∀ n β, T (n + 1) (inclusion (Nat.le_succ _) β * σ ⟨n, by omega⟩) = a * T n β)
    (hstab' : ∀ n β, T (n + 1) (inclusion (Nat.le_succ _) β * (σ ⟨n, by omega⟩)⁻¹) =
      (↑a⁻¹ : K) * T n β)
    (hkink : ∀ n (i : Fin (n + 1 - 1)) β,
      z * T n (σ i * β) - (T n (σ i * (σ i * β)) - T n ((σ i)⁻¹ * (σ i * β))) =
        (↑a⁻¹ : K) * (z * T n β - (T n (σ i * β) - T n ((σ i)⁻¹ * β))))
    (hhook : ∀ n (i j : Fin (n + 1 - 1)), (i : ℕ) + 1 = j → ∀ β,
      let S := fun γ => z * T n γ - (T n (σ i * γ) - T n ((σ i)⁻¹ * γ))
      z * S (σ j * β) - (S (σ j * (σ i * β)) - S (σ j * ((σ i)⁻¹ * β))) =
        (a : K) * z * S β)
    {n : ℕ} (w : BraidWord (n + 1)) :
    δ * (algebraMap ℂ K w.closureDiagram.toUnorientedDiagram.dubrovnikSign *
        Φ w.closureDiagram.toUnorientedDiagram) = traceSign n (ofWord w) * T n (ofWord w) := by
  set J := algebraMap ℂ K I with hJ
  have hJJ : J * J = -1 := by rw [hJ, ← map_mul, I_mul_I, map_neg, map_one]
  set a' := Units.map (algebraMap ℂ K).toMonoidHom (Units.mk0 I I_ne_zero) * a with ha'
  have hval : (a' : K) = J * a := rfl
  have hinv : (↑a'⁻¹ : K) = -J * ↑a⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hval]; linear_combination (-((a : K) * ↑a⁻¹)) * hJJ + Units.mul_inv a)
  let p : BMWParameters K :=
    { a := a'
      z := -J * z
      δ := -δ
      a_add_inv := by rw [hval, hinv]; linear_combination J * hrel }
  have hz' : IsUnit p.z := IsUnit.mul (.neg ((isUnit_iff_ne_zero.2 I_ne_zero).map _)) hz
  have hδ' : IsUnit p.δ := hδ.neg
  have haz' : IsUnit ((p.a : K) * p.z - 1) := by
    have : (p.a : K) * p.z - 1 = a * z - 1 := by
      show (a' : K) * (-J * z) - 1 = _
      rw [hval]
      linear_combination -((a : K) * z) * hJJ
    rwa [this]
  set v : K := Ring.inverse p.z
  have hvz : v * z = J := by
    have h : v * (-J * z) = 1 := Ring.inverse_mul_cancel _ hz'
    linear_combination J * h + v * z * hJJ
  set u : K := Ring.inverse δ
  let f := fun n β => traceSign n β * (u * T n β)
  let φ := fun n => (MonoidAlgebra.basis (BraidGroup (n + 1)) K).constr K (f n)
  have hφ : ∀ n β, φ n (MonoidAlgebra.of K _ β) = traceSign n β * (u * T n β) := fun n β => by
    have := (MonoidAlgebra.basis (BraidGroup (n + 1)) K).constr_basis K (f n) β
    simpa [f] using this
  have hσinv : ∀ (n : ℕ) (i : Fin (n + 1 - 1)),
      (↑((MonoidAlgebra.of K _).toHomUnits (σ i))⁻¹ : MonoidAlgebra K (BraidGroup (n + 1))) =
        MonoidAlgebra.of K _ (σ i)⁻¹ := fun n i => by
    rw [← map_inv]; rfl
  let S := fun n (i : Fin (n + 1 - 1)) γ => z * T n γ - (T n (σ i * γ) - T n ((σ i)⁻¹ * γ))
  have hhookφ : ∀ n (i : Fin (n + 1 - 1)) β,
      φ n (hookOf p.z ((MonoidAlgebra.of K _).toHomUnits (σ i)) * MonoidAlgebra.of K _ β) =
        v * (traceSign n β * u * J * S n i β) := fun n i β => by
    rw [hookOf, hσinv, sub_mul, one_mul, smul_mul_assoc, add_mul, MonoidHom.coe_toHomUnits,
      ← map_mul, ← map_mul, map_sub, map_smul, map_add, hφ, hφ, hφ, smul_eq_mul,
      traceSign_σ_mul, traceSign_σ_inv_mul]
    simp only [S, ← hJ]
    linear_combination (traceSign n β * u * T n β) * (-J * hvz - hJJ)
  have hword : ∀ (n : ℕ) (i : Fin (n + 1 - 1)) β,
      MonoidAlgebra.of K _ (σ i) * hookOf p.z ((MonoidAlgebra.of K _).toHomUnits (σ i)) *
          MonoidAlgebra.of K _ β =
        hookOf p.z ((MonoidAlgebra.of K _).toHomUnits (σ i)) * MonoidAlgebra.of K _ (σ i * β) :=
    fun n i β => by
      rw [(show MonoidAlgebra.of K _ (σ i) *
        hookOf p.z ((MonoidAlgebra.of K _).toHomUnits (σ i)) =
          hookOf p.z ((MonoidAlgebra.of K _).toHomUnits (σ i)) * MonoidAlgebra.of K _ (σ i) from
        (commute_self_hookOf _).eq), mul_assoc, ← map_mul]
  obtain ⟨tr, htr, hv⟩ := BMWAlgebra.exists_isBMWMarkovTrace (p := p) hδ' hz' haz' φ
    (by rw [hφ, traceSign_one, hone]; simp [u, Ring.inverse_mul_cancel _ hδ])
    (fun n β γ => by rw [hφ, hφ, hcomm, traceSign_mul_comm])
    (fun n β => by
      rw [hφ, hφ, hadd, traceSign_inclusion]
      show _ = -δ * _
      ring)
    (fun n β => by
      rw [hφ, hφ, hstab, traceSign_mul_comm, traceSign_σ_mul, traceSign_inclusion]
      show _ = (a' : K) * _
      rw [hval]
      ring)
    (fun n β => by
      rw [hφ, hφ, hstab', traceSign_mul_comm, traceSign_σ_inv_mul, traceSign_inclusion]
      show _ = (↑a'⁻¹ : K) * _
      rw [hinv]
      ring)
    (fun n i β => by
      rw [hword, hhookφ, hhookφ, traceSign_σ_mul]
      show _ = (↑a'⁻¹ : K) * _
      rw [hinv, ← hJ]
      simp only [S]
      linear_combination (-(v * J * traceSign n β * u * J)) * hkink n i β)
    (fun n i j hij β => by
      have hlin : MonoidAlgebra.of K _ (σ j) *
          hookOf p.z ((MonoidAlgebra.of K _).toHomUnits (σ i)) * MonoidAlgebra.of K _ β =
          v • (MonoidAlgebra.of K _ (σ j * (σ i * β)) +
            MonoidAlgebra.of K _ (σ j * ((σ i)⁻¹ * β))) - MonoidAlgebra.of K _ (σ j * β) := by
        rw [hookOf, hσinv, MonoidHom.coe_toHomUnits]
        simp only [map_mul, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_add,
          add_mul, mul_assoc]
        rfl
      rw [mul_assoc (hookOf _ _) (MonoidAlgebra.of K _ (σ j)), mul_assoc, hlin, mul_sub,
        mul_smul_comm, mul_add, map_sub, map_smul, map_add, hhookφ, hhookφ, hhookφ, hhookφ,
        smul_eq_mul, traceSign_σ_mul, traceSign_σ_mul, traceSign_σ_mul, traceSign_σ_mul,
        traceSign_σ_inv_mul]
      show _ = (a' : K) * _
      rw [hval, ← hJ]
      simp only [S]
      linear_combination (v * v * traceSign n β * u * J) * hhook n i j hij β +
        (v * traceSign n β * u * J * ((a : K) * (z * T n β - (T n (σ i * β) -
          T n ((σ i)⁻¹ * β))) - (z * T n (σ j * β) - (T n (σ i * (σ j * β)) -
            T n ((σ i)⁻¹ * (σ j * β)))))) * hvz +
        (v * v * traceSign n β * u * J * ((z * T n (σ j * (σ i * β)) -
          (T n (σ i * (σ j * (σ i * β))) - T n ((σ i)⁻¹ * (σ j * (σ i * β))))) -
            (z * T n (σ j * ((σ i)⁻¹ * β)) - (T n (σ i * (σ j * ((σ i)⁻¹ * β))) -
              T n ((σ i)⁻¹ * (σ j * ((σ i)⁻¹ * β))))))) * hJJ)
  obtain ⟨tr', htr', hv'⟩ := IsKauffmanLambda.exists_isBMWMarkovTrace (p := p)
    hΦ.isKauffmanLambda hδ' hz' haz'
  have h := hv n (ofWord w)
  rw [htr.unique htr', hv', hφ] at h
  rw [h]
  linear_combination traceSign n (ofWord w) * T n (ofWord w) * Ring.mul_inverse_cancel _ hδ

end Markov

open UnorientedDiagram in
/-- The function that is `1` on nonempty classical diagrams is a Dubrovnik polynomial at `a = 1`. -/
theorem exists_isDubrovnikPolynomial_one {R : Type*} [CommRing R] (z : R) :
    ∃ Φ, IsDubrovnikPolynomial (1 : Rˣ) z Φ ∧
      ∀ D : UnorientedDiagram, D.IsPlanar → D.numComponents ≠ 0 → Φ D = 1 := by
  classical
  refine ⟨fun D => if D.IsPlanar ∧ D.numComponents ≠ 0 then 1 else 0, ?_,
    fun D h h' => if_pos ⟨h, h'⟩⟩
  have hc : (circles 1).IsPlanar := by unfold UnorientedDiagram.IsPlanar; decide
  exact
    { circle := if_pos ⟨hc, by decide⟩
      invariant := fun D D' hD hD' he => by
        simp [hD, hD', (RegularEquiv.of_move hD hD' he).numComponents_eq]
      curl := fun D D' c s e hD hD' _ he => by simp [hD, hD', he.numComponents_eq]
      eq_zero_of_not_isPlanar := fun D h => if_neg fun h' => h h'.1
      eq_zero_of_numComponents_eq_zero := fun D h => if_neg fun h' => h'.2 h
      skein := fun D hD c => by
        have hne : D.numComponents ≠ 0 := D.numComponents_ne_zero_iff.2 (.inl (Fin.pos c).ne')
        have hne' : ∀ b, (D.smooth c b).numComponents ≠ 0 := fun b h => by
          have h1 := one_le_stateCircles_of_ne_zero hne
            (if b then {c} else (∅ : Finset (Fin D.numCrossings)))
          have h2 : ¬((D.smooth c b).numCrossings ≠ 0 ∨ (D.smooth c b).numFreeCircles ≠ 0) :=
            fun h' => (D.smooth c b).numComponents_ne_zero_iff.2 h' h
          simp only [not_or, not_not] at h2
          have : IsEmpty (Fin (D.smooth c b).numCrossings) := by rw [h2.1]; exact Fin.isEmpty
          have h3 : (D.smooth c b).stateCircles ∅ = 0 := by
            simp [stateCircles, numClassesUnder, h2.2, Finset.univ_eq_empty]
          have hA : (D.smooth c b).stateCircles ∅ = D.stateCircles (if b then {c} else ∅) := by
            refine (D.stateCircles_smooth c b ∅).trans (congrArg D.stateCircles ?_)
            ext d
            by_cases hd : d = c
            · subst hd; cases b <;> simp [mem_extendState_self]
            · cases b <;> simp [mem_extendState D c _ _ hd, hd]
          omega
        have hs : (D.switchCrossing c).IsPlanar := (D.isPlanar_rotate_iff _).2 hD
        have hne'' : (D.switchCrossing c).numComponents ≠ 0 :=
          (D.switchCrossing c).numComponents_ne_zero_iff.2 (.inl (Fin.pos c).ne')
        simp [hD, hne, hs, hne'', hne', IsPlanar.smooth hD c]
      split_circle := fun D hD hD0 => by
        have hD1 : D.addCircle.numComponents ≠ 0 :=
          (numComponents_ne_zero_iff _).2 (.inr (Nat.succ_ne_zero _))
        simp [hD, hD0, hD1, hD.addCircle] }

/-- On a closed-up word on `n + 1` strands the sign `κ` is `(-1)^n (-i)^w`. -/
theorem dubrovnikSign_closureDiagram {n : ℕ} (w : BraidWord (n + 1)) :
    w.closureDiagram.toUnorientedDiagram.dubrovnikSign = traceSign n (ofWord w) := by
  obtain ⟨Φ, hΦ, h1⟩ := exists_isDubrovnikPolynomial_one (2 : ℂ)
  have hne : w.closureDiagram.numComponents ≠ 0 := by
    rw [UnorientedDiagram.numComponents_ne_zero_iff]
    rcases eq_or_ne w.length 0 with h | h
    · obtain rfl := List.length_eq_zero_iff.1 h
      refine .inr (show (Finset.univ.filter fun p : Fin (n + 1) =>
        ∀ c, ¬ BraidWord.Touches ([] : BraidWord (n + 1)) c p).card ≠ 0 from ?_)
      exact Finset.card_ne_zero.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c => c.elim0⟩⟩
    · exact .inl h
  have h := hΦ.sign_mul_apply_closureDiagram (δ := 1) (by norm_num) isUnit_one (by norm_num)
    (by norm_num) (fun _ _ => 1) rfl (fun _ _ _ => rfl) (fun _ _ => (one_mul 1).symm)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ _ => by norm_num)
    (fun _ _ _ _ _ => by norm_num) w
  rwa [h1 _ (BraidWord.isPlanar_closureDiagram _) hne, Algebra.algebraMap_self, RingHom.id_apply,
    one_mul, mul_one, mul_one] at h

namespace EnhancedYangBaxterOperator

section

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Module.Free k V]
  [Module.Finite k V] (e : EnhancedYangBaxterOperator k V) {n : ℕ}

attribute [local instance] free_tensorPower

theorem framedInvariant_mul_comm (β γ : BraidGroup n) :
    e.framedInvariant (β * γ) = e.framedInvariant (γ * β) := by
  have h := e.invariant_conj γ (γ * β)
  rw [inv_mul_cancel_left] at h
  rw [framedInvariant, framedInvariant, h, map_mul exponentSum, map_mul exponentSum,
    mul_comm (exponentSum β)]

theorem framedInvariant_inclusion_mul_σ (β : BraidGroup (n + 1)) :
    e.framedInvariant (inclusion (Nat.le_succ _) β * σ ⟨n, by omega⟩) =
      (e.a : k) * e.framedInvariant β := by
  have h : inclusion (Nat.le_succ _) β * σ ⟨n, by omega⟩ =
      BraidGroup.stabilization n.succ_pos β true := rfl
  rw [framedInvariant, h, e.invariant_stabilization, ← h, map_mul exponentSum,
    exponentSum_inclusion, exponentSum_σ, toAdd_mul, toAdd_ofAdd, zpow_add, zpow_one,
    framedInvariant, Units.val_mul]
  ring

theorem framedInvariant_inclusion_mul_σ_inv (β : BraidGroup (n + 1)) :
    e.framedInvariant (inclusion (Nat.le_succ _) β * (σ ⟨n, by omega⟩)⁻¹) =
      (↑e.a⁻¹ : k) * e.framedInvariant β := by
  have h : inclusion (Nat.le_succ _) β * (σ ⟨n, by omega⟩)⁻¹ =
      BraidGroup.stabilization n.succ_pos β false := rfl
  rw [framedInvariant, h, e.invariant_stabilization, ← h, map_mul exponentSum, map_inv exponentSum,
    exponentSum_inclusion, exponentSum_σ, toAdd_mul, toAdd_inv, toAdd_ofAdd, zpow_add,
    zpow_neg_one, framedInvariant, Units.val_mul]
  ring

variable (hb : e.b = 1)

include hb

theorem framedInvariant_eq_trace_of_b_eq_one (β : BraidGroup n) :
    e.framedInvariant β = LinearMap.trace k (⨂[k] _ : Fin n, V)
      ((e.braidRep n β).val * PiTensorProduct.map fun _ => e.μ.toLinearMap) := by
  rw [framedInvariant, invariant, hb, one_pow, inv_one, mul_one, ← mul_assoc, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]

theorem framedInvariant_inclusion (β : BraidGroup n) :
    e.framedInvariant (inclusion n.le_succ β) =
      LinearMap.trace k V e.μ.toLinearMap * e.framedInvariant β := by
  rw [e.framedInvariant_eq_trace_of_b_eq_one hb, e.framedInvariant_eq_trace_of_b_eq_one hb,
    ← LinearMap.trace_conj' _ (snocEquiv n), Module.End.mul_eq_comp, LinearEquiv.conj_comp,
    snocEquiv_conj_braidRep_inclusion, snocEquiv_conj_map_mu, LinearMap.rTensor_comp_map,
    LinearMap.trace_tensorProduct', ← Module.End.mul_eq_comp, mul_comm]

theorem framedInvariant_one_strand [Nontrivial k] :
    e.framedInvariant (1 : BraidGroup (0 + 1)) = LinearMap.trace k V e.μ.toLinearMap := by
  rw [← map_one (inclusion (Nat.le_succ 0)), e.framedInvariant_inclusion hb,
    e.framedInvariant_eq_trace_of_b_eq_one hb, map_one, Units.val_one, one_mul]
  have h : (PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ : Fin 0 => V) (Fin 0)).conj
      (PiTensorProduct.map fun _ => e.μ.toLinearMap) = 1 := by
    refine conj_eq_of_comp_eq _ _ _ ?_
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp [PiTensorProduct.map_tprod]
  rw [← LinearMap.trace_conj' _ (PiTensorProduct.isEmptyEquiv (R := k)
    (s := fun _ : Fin 0 => V) (Fin 0)), h, LinearMap.trace_one, Module.finrank_self, Nat.cast_one,
    mul_one]

variable {z : k} {E : Module.End k (V ⊗[k] V)}
  (hskein : e.R.toLinearMap - e.R.symm.toLinearMap = z • (1 - E))

include hskein

/-- The value with a cup-cap on top, times `z`. -/
theorem sub_sub_framedInvariant_eq (i : Fin (n - 1)) (γ : BraidGroup n) :
    z * e.framedInvariant γ -
        (e.framedInvariant (σ i * γ) - e.framedInvariant ((σ i)⁻¹ * γ)) =
      z * LinearMap.trace k (⨂[k] _ : Fin n, V) (pairMap E (left_ne_right i) *
        (e.braidRep n γ).val * PiTensorProduct.map fun _ => e.μ.toLinearMap) := by
  have hinv : (e.braidRep n (σ i)⁻¹).val = pairMap e.R.symm.toLinearMap (left_ne_right i) := by
    rw [map_inv]
    exact Units.inv_eq_of_mul_eq_one_right (by
      rw [e.braidRep_σ, ← pairMap_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self]
      exact pairMap_one _)
  simp only [e.framedInvariant_eq_trace_of_b_eq_one hb, map_mul (e.braidRep n), Units.val_mul,
    e.braidRep_σ, hinv]
  rw [← map_sub, ← sub_mul, ← sub_mul, ← pairMap_sub, hskein, pairMap_smul, pairMap_sub,
    pairMap_one, smul_mul_assoc, smul_mul_assoc, map_smul, sub_mul, sub_mul, one_mul, map_sub,
    smul_eq_mul]
  ring

end

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  (e : EnhancedYangBaxterOperator k V) {n : ℕ} (hb : e.b = 1) {z : k}
  {E : Module.End k (V ⊗[k] V)}
  (hskein : e.R.toLinearMap - e.R.symm.toLinearMap = z • (1 - E))

include hb hskein

theorem framedInvariant_kink (hz : z ≠ 0)
    (hRE : e.R.toLinearMap * E = ((e.a⁻¹ : kˣ) : k) • E) (i : Fin (n - 1)) (β : BraidGroup n) :
    z * e.framedInvariant (σ i * β) - (e.framedInvariant (σ i * (σ i * β)) -
        e.framedInvariant ((σ i)⁻¹ * (σ i * β))) =
      (↑e.a⁻¹ : k) * (z * e.framedInvariant β -
        (e.framedInvariant (σ i * β) - e.framedInvariant ((σ i)⁻¹ * β))) := by
  have hER : E * e.R.toLinearMap = ((e.a⁻¹ : kˣ) : k) • E := by
    rw [← hRE]
    have h : z • (e.R.toLinearMap * (1 - E)) = z • ((1 - E) * e.R.toLinearMap) := by
      rw [← mul_smul_comm, ← smul_mul_assoc, ← hskein, mul_sub, sub_mul]
      congr 1
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearEquiv.comp_coe,
        LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.self_trans_symm]
    have h' := smul_right_injective _ hz h
    rw [mul_sub, sub_mul, mul_one, one_mul, sub_right_inj] at h'
    exact h'.symm
  rw [e.sub_sub_framedInvariant_eq hb hskein, e.sub_sub_framedInvariant_eq hb hskein,
    map_mul (e.braidRep n), Units.val_mul, e.braidRep_σ, ← mul_assoc (pairMap E _), ← pairMap_mul,
    hER, pairMap_smul, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

theorem framedInvariant_hook (hERE : E.rTensor V *
      (TensorProduct.assoc k V V V).symm.conj (e.R.toLinearMap.lTensor V) * E.rTensor V =
        (e.a : k) • E.rTensor V) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) (β : BraidGroup n) :
    let S := fun γ => z * e.framedInvariant γ -
      (e.framedInvariant (σ i * γ) - e.framedInvariant ((σ i)⁻¹ * γ))
    z * S (σ j * β) - (S (σ j * (σ i * β)) - S (σ j * ((σ i)⁻¹ * β))) =
      (e.a : k) * z * S β := by
  intro S
  set P := pairMap E (left_ne_right i)
  set M := PiTensorProduct.map (R := k) fun _ : Fin n => e.μ.toLinearMap
  set A := (e.braidRep n (σ j)).val
  set X := (e.braidRep n β).val
  have hS : ∀ γ, S γ = z * LinearMap.trace k (⨂[k] _ : Fin n, V)
      (P * (e.braidRep n γ).val * M) :=
    e.sub_sub_framedInvariant_eq hb hskein i
  have hij' : left j = right i := by ext; simp [left, right, hij]
  have hne : left i ≠ right j := by simp [left, right, Fin.ext_iff]; omega
  have hhook : P * A * P = (e.a : k) • P := by
    show pairMap E _ * (e.braidRep n (σ j)).val * pairMap E _ = _
    rw [e.braidRep_σ, show pairMap e.R.toLinearMap (left_ne_right j) =
      pairMap e.R.toLinearMap (hij' ▸ left_ne_right j : right i ≠ right j) by congr 1]
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    have hjl : right i ≠ right j := hij' ▸ left_ne_right j
    have hl : ∀ x, pairMap E (left_ne_right i)
        (insertTriple (left_ne_right i) hne hjl v x) = _ :=
      LinearMap.congr_fun (pairMap_insertTriple_left E (left_ne_right i) hne hjl v)
    have hr : ∀ x, pairMap e.R.toLinearMap hjl
        (insertTriple (left_ne_right i) hne hjl v x) = _ :=
      LinearMap.congr_fun
        (pairMap_insertTriple_right e.R.toLinearMap (left_ne_right i) hne hjl v)
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearMap.smul_apply]
    rw [← insertTriple_self (left_ne_right i) hne hjl v]
    simp only [P, hl, hr, LinearMap.comp_apply]
    rw [← map_smul]
    exact congrArg _ (LinearMap.congr_fun hERE _)
  have hX : z • X - ((e.braidRep n (σ i)).val * X - (e.braidRep n (σ i)⁻¹).val * X) =
      z • (P * X) := by
    have hinv : (e.braidRep n (σ i)⁻¹).val = pairMap e.R.symm.toLinearMap (left_ne_right i) := by
      rw [map_inv]
      exact Units.inv_eq_of_mul_eq_one_right (by
        rw [e.braidRep_σ, ← pairMap_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self]
        exact pairMap_one _)
    rw [e.braidRep_σ, hinv, ← sub_mul, ← pairMap_sub, hskein, pairMap_smul, pairMap_sub,
      pairMap_one, smul_mul_assoc, sub_mul, one_mul, smul_sub, sub_sub_cancel]
  have h : P * A * (z • X - ((e.braidRep n (σ i)).val * X - (e.braidRep n (σ i)⁻¹).val * X)) * M =
      (z * e.a) • (P * X * M) := by
    rw [hX, mul_smul_comm, ← mul_assoc, hhook, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_smul]
  have h' := congrArg (LinearMap.trace k _) h
  rw [hS, hS, hS, hS, map_mul (e.braidRep n), map_mul (e.braidRep n), map_mul (e.braidRep n),
    map_mul (e.braidRep n), map_mul (e.braidRep n), Units.val_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, Units.val_mul]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, map_sub, map_smul, smul_eq_mul,
    ← mul_assoc] at h' ⊢
  linear_combination z * h'

end Field

/-- An enhanced Yang–Baxter operator with `R - R⁻¹ = z (1 - E)`, `R E = a⁻¹ E` and `E R E = a E`
on neighbouring places gives the Dubrovnik polynomial of closed-up words, times the value of a
circle. -/
theorem framedInvariant_eq_dubrovnik {V : Type*} [AddCommGroup V]
    [Module (RatFunc ℚ) V] [Module.Free (RatFunc ℚ) V] [Module.Finite (RatFunc ℚ) V]
    (e : EnhancedYangBaxterOperator (RatFunc ℚ) V) (hb : e.b = 1) (z : (RatFunc ℚ)ˣ)
    (hne : (e.a : RatFunc ℚ) * z ≠ 1) (E : Module.End (RatFunc ℚ) (V ⊗[RatFunc ℚ] V))
    (hskein : e.R.toLinearMap - e.R.symm.toLinearMap = (z : RatFunc ℚ) • (1 - E))
    (hRE : e.R.toLinearMap * E = ((e.a⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • E)
    (hERE : E.rTensor V *
        (TensorProduct.assoc (RatFunc ℚ) V V V).symm.conj (e.R.toLinearMap.lTensor V) *
          E.rTensor V = (e.a : RatFunc ℚ) • E.rTensor V)
    (hdim : LinearMap.trace (RatFunc ℚ) V e.μ.toLinearMap =
      ((e.a : RatFunc ℚ) - (e.a : RatFunc ℚ)⁻¹) / z + 1)
    (hdim0 : LinearMap.trace (RatFunc ℚ) V e.μ.toLinearMap ≠ 0)
    {Φ : UnorientedDiagram → RatFunc ℚ} (hΦ : IsDubrovnikPolynomial e.a (z : RatFunc ℚ) Φ)
    {n : ℕ} (w : BraidWord n) (hn : 0 < n) :
    e.framedInvariant (BraidGroup.ofWord w) =
      (((e.a : RatFunc ℚ) - (e.a : RatFunc ℚ)⁻¹) / z + 1) *
        Φ w.closureDiagram.toUnorientedDiagram := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let ι : RatFunc ℚ →+* RatFunc ℂ := RatFunc.liftRingHom
    ((algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp (Polynomial.mapRingHom (algebraMap ℚ ℂ)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((RatFunc.algebraMap_injective ℂ).comp
        (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)))
  set δ := LinearMap.trace (RatFunc ℚ) V e.μ.toLinearMap
  have hδ : (e.a : RatFunc ℚ) - ↑e.a⁻¹ = z * (δ - 1) := by
    rw [hdim, Units.val_inv_eq_inv_val, add_sub_cancel_right, mul_div_cancel₀ _ z.ne_zero]
  have h := (hΦ.map ι).sign_mul_apply_closureDiagram (δ := ι δ) (z.isUnit.map ι)
    ((isUnit_iff_ne_zero.2 hdim0).map ι)
    (by simpa using (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map ι)
    (by simpa using congrArg ι hδ)
    (fun n β => ι (e.framedInvariant β))
    (congrArg ι (e.framedInvariant_one_strand hb))
    (fun n β γ => congrArg ι (e.framedInvariant_mul_comm β γ))
    (fun n β => by rw [e.framedInvariant_inclusion hb, map_mul])
    (fun n β => by rw [e.framedInvariant_inclusion_mul_σ, map_mul]; rfl)
    (fun n β => by rw [e.framedInvariant_inclusion_mul_σ_inv, map_mul, ← map_inv]; rfl)
    (fun n i β => by
      simpa using congrArg ι (e.framedInvariant_kink hb hskein z.ne_zero hRE i β))
    (fun n i j hij β => by
      simpa using congrArg ι (e.framedInvariant_hook hb hskein hERE hij β))
    w
  rw [dubrovnikSign_closureDiagram, show algebraMap ℂ (RatFunc ℂ) (traceSign n (ofWord w)) =
    traceSign n (ofWord w) from rfl, mul_left_comm] at h
  rw [← hdim]
  refine ι.injective ?_
  rw [map_mul]
  exact ((isUnit_traceSign _).mul_left_cancel h).symm

end EnhancedYangBaxterOperator

section Separation

open LaurentPolynomial

/-- A Laurent polynomial in two variables is, up to monomials, a polynomial. -/
theorem exists_toLaurent_map_toLaurent (p : LaurentPolynomial (LaurentPolynomial ℤ)) :
    ∃ (P : Polynomial (Polynomial ℤ)) (j k : ℕ),
      Polynomial.toLaurent (P.map Polynomial.toLaurent) = p * C (T (j : ℤ)) * T (k : ℤ) := by
  obtain ⟨k, P₀, hP₀⟩ := p.exists_T_pow
  suffices ∃ (P : Polynomial (Polynomial ℤ)) (j : ℕ),
      P.map Polynomial.toLaurent = Polynomial.C (T (j : ℤ)) * P₀ by
    obtain ⟨P, j, hP⟩ := this
    refine ⟨P, j, k, ?_⟩
    rw [hP, map_mul, hP₀, Polynomial.toLaurent_C]
    ring
  induction P₀ using Polynomial.induction_on' generalizing p k with
  | add P Q hP hQ =>
    obtain ⟨P', i, hP'⟩ := hP (Polynomial.toLaurent P) 0 (by simp)
    obtain ⟨Q', j, hQ'⟩ := hQ (Polynomial.toLaurent Q) 0 (by simp)
    refine ⟨Polynomial.C (Polynomial.X ^ j) * P' + Polynomial.C (Polynomial.X ^ i) * Q', i + j,
      ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hP', hQ', Polynomial.map_C,
      Polynomial.map_C, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, Nat.cast_add,
      T_add, map_mul]
    ring
  | monomial m c =>
    obtain ⟨j, c', hc⟩ := c.exists_T_pow
    refine ⟨Polynomial.monomial m c', j, ?_⟩
    rw [Polynomial.map_monomial, hc, Polynomial.C_mul_monomial, mul_comm]

/-- A polynomial in `a` and `z` at `a = Q ^ m`, `z = Q - Q⁻¹`, cleared of denominators, is the
value at `Q` of a polynomial. -/
theorem exists_polynomial_eval₂_eq (P : Polynomial (Polynomial ℤ)) (m : ℕ) :
    ∃ r : Polynomial ℤ, ∀ {K : Type} [Field K] (Q : K), Q ≠ 0 →
      r.eval₂ (Int.castRingHom K) Q = Q ^ P.natDegree *
        P.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) (Q ^ m)) (Q - Q⁻¹) := by
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).comp (Polynomial.X ^ m) *
    (Polynomial.X ^ 2 - 1) ^ j * Polynomial.X ^ (P.natDegree - j), fun {K} _ Q hQ => ?_⟩
  rw [Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_comp, Polynomial.eval₂_pow,
    Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hd : Q ^ P.natDegree = Q ^ j * Q ^ (P.natDegree - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
  rw [hd, show Q ^ 2 - 1 = Q * (Q - Q⁻¹) by field_simp, mul_pow]
  show _ = _ * (Polynomial.eval₂ (Int.castRingHom K) (Q ^ m) (P.coeff j) * _)
  ring

/-- A polynomial in two variables that vanishes at all `(t ^ m, t - t⁻¹)` for integers `t, m ≥ 2`
is zero. -/
theorem eq_zero_of_forall_eval₂_pow (P : Polynomial (Polynomial ℤ))
    (h : ∀ t m : ℕ, 2 ≤ t → 2 ≤ m →
      P.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ((t : ℝ) ^ m))
        ((t : ℝ) - (t : ℝ)⁻¹) = 0) :
    P = 0 := by
  have hG : ∀ t : ℕ, 2 ≤ t → P.eval₂ (Polynomial.mapRingHom (Int.castRingHom ℝ))
      (Polynomial.C ((t : ℝ) - (t : ℝ)⁻¹)) = 0 := fun t ht => by
    have ht' : (1 : ℝ) < t := by exact_mod_cast ht
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun m : ℕ => (t : ℝ) ^ (m + 2))
        fun m m' hm => by simpa using pow_right_injective₀ (by linarith) ht'.ne' hm))
    rintro _ ⟨m, rfl⟩
    show Polynomial.eval _ _ = 0
    rw [← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂, Polynomial.coe_evalRingHom,
      Polynomial.eval_C]
    rw [show (Polynomial.evalRingHom ((t : ℝ) ^ (m + 2))).comp
        (Polynomial.mapRingHom (Int.castRingHom ℝ)) =
          Polynomial.eval₂RingHom (Int.castRingHom ℝ) ((t : ℝ) ^ (m + 2)) from
      Polynomial.ringHom_ext (fun n => by simp) (by simp)]
    exact h t (m + 2) ht (by omega)
  refine Polynomial.ext fun j => Polynomial.ext fun i => ?_
  let H : Polynomial ℝ := ∑ l ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (((P.coeff l).coeff i : ℤ) : ℝ) * Polynomial.X ^ l
  have hH : H = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun k : ℕ => ((k : ℝ) + 2) - ((k : ℝ) + 2)⁻¹)
        (StrictMono.injective fun k k' hk => ?_)))
    · rintro _ ⟨k, rfl⟩
      have hk := congrArg (Polynomial.coeff · i) (hG (k + 2) (by omega))
      simp only [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
        Polynomial.coeff_zero, ← Polynomial.C_pow, Polynomial.coeff_mul_C,
        Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast, Nat.cast_add,
        Nat.cast_ofNat] at hk
      show Polynomial.eval _ H = 0
      simpa [H, Polynomial.eval_finsetSum] using hk
    · have : (k : ℝ) < k' := by exact_mod_cast hk
      have := inv_anti₀ (show (0 : ℝ) < k + 2 by positivity)
        (show (k : ℝ) + 2 ≤ k' + 2 by linarith)
      show _ < _
      linarith
  have hj := congrArg (Polynomial.coeff · j) hH
  simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Polynomial.coeff_zero] at hj
  by_cases hmem : j ∈ Finset.range (P.natDegree + 1)
  · rw [if_pos hmem] at hj
    simpa using hj
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (n := j)
      (by rw [Finset.mem_range] at hmem; omega)]
    simp

/-- A Laurent polynomial in two variables is zero if it vanishes at all nonzero complex numbers. -/
theorem eq_zero_of_forall_eval₂_units (p : LaurentPolynomial (LaurentPolynomial ℤ))
    (h : ∀ u v : ℂˣ, eval₂ (eval₂ (Int.castRingHom ℂ) u) v p = 0) : p = 0 := by
  obtain ⟨P, j, k, hP⟩ := exists_toLaurent_map_toLaurent p
  suffices P = 0 by
    rw [this, Polynomial.map_zero, map_zero] at hP
    exact (((isUnit_T (j : ℤ)).map C).mul_left_eq_zero.1
      ((isUnit_T (k : ℤ)).mul_left_eq_zero.1 hP.symm))
  refine eq_zero_of_forall_eval₂_pow P fun t m ht hm => ?_
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hi : (t : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let u := Units.mk0 (((t : ℝ) ^ m : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (by positivity))
  let v := Units.mk0 (((t : ℝ) - (t : ℝ)⁻¹ : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (by linarith))
  have h' := congrArg (eval₂ (eval₂ (Int.castRingHom ℂ) u) v) hP
  rw [eval₂_toLaurent, Polynomial.eval₂_map, map_mul, map_mul, h u v, zero_mul, zero_mul,
    show ((eval₂ (Int.castRingHom ℂ) u).comp Polynomial.toLaurent) = Complex.ofRealHom.comp
      (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ((t : ℝ) ^ m)) from
    Polynomial.ringHom_ext (fun c => by simp) (by simp [u])] at h'
  refine Complex.ofRealHom.injective ?_
  rw [map_zero, Polynomial.hom_eval₂]
  exact h'

/-- A Laurent polynomial in two variables is zero if all substitutions `a = q ^ (N - 1)`,
`z = q - q⁻¹` of powers of the generic parameter annihilate it. -/
theorem eq_zero_of_forall_substitution (q : ℕ → (RatFunc ℚ)ˣ)
    (hq : ∀ N, ∃ n : ℕ, 0 < n ∧ q N = qVar ^ n) (z : ℕ → (RatFunc ℚ)ˣ)
    (hz : ∀ N, (z N : RatFunc ℚ) = (q N : RatFunc ℚ) - (q N : RatFunc ℚ)⁻¹)
    (p : LaurentPolynomial (LaurentPolynomial ℤ))
    (h : ∀ N, 3 ≤ N → eval₂ (eval₂ (Int.castRingHom _) (q N ^ (N - 1))) (z N) p = 0) :
    p = 0 := by
  obtain ⟨P, j, k, hP⟩ := exists_toLaurent_map_toLaurent p
  suffices P = 0 by
    rw [this, Polynomial.map_zero, map_zero] at hP
    exact (((isUnit_T (j : ℤ)).map C).mul_left_eq_zero.1
      ((isUnit_T (k : ℤ)).mul_left_eq_zero.1 hP.symm))
  refine eq_zero_of_forall_eval₂_pow P fun t m ht hm => ?_
  obtain ⟨r, hr⟩ := exists_polynomial_eval₂_eq P m
  obtain ⟨n, hn, hqn⟩ := hq (m + 1)
  have hr0 : r = 0 := by
    have h' := congrArg (eval₂ (eval₂ (Int.castRingHom (RatFunc ℚ)) (q (m + 1) ^ (m + 1 - 1)))
      (z (m + 1))) hP
    rw [eval₂_toLaurent, Polynomial.eval₂_map, map_mul, map_mul, h (m + 1) (by omega), zero_mul,
      zero_mul] at h'
    have h₂ : r.eval₂ (Int.castRingHom (RatFunc ℚ)) (q (m + 1) : RatFunc ℚ) = 0 := by
      refine (hr _ (q (m + 1)).ne_zero).trans (mul_eq_zero_of_right _ ?_)
      rw [← hz, ← h']
      exact congrArg (Polynomial.eval₂ · _ P)
        (Polynomial.ringHom_ext (fun c => by simp) (by simp))
    rw [hqn, Units.val_pow_eq_pow_val, coe_qVar] at h₂
    have e : Polynomial.eval₂RingHom (Int.castRingHom _) (RatFunc.X ^ n : RatFunc ℚ) =
        ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
          (Polynomial.expand ℚ n).toRingHom).comp
            (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
      Polynomial.ringHom_ext (fun c => by simp) (by simp)
    refine (Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int) ?_
    refine Polynomial.expand_injective hn (RatFunc.algebraMap_injective ℚ ?_)
    rw [Polynomial.map_zero, map_zero, map_zero]
    exact (RingHom.congr_fun e r).symm.trans h₂
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have h₁ := hr (t : ℝ) ht0
  rw [hr0, Polynomial.eval₂_zero] at h₁
  exact (mul_eq_zero.1 h₁.symm).resolve_left (pow_ne_zero _ ht0)

/-- Over `ℤ[a^±1, z^±1]` the Dubrovnik polynomial is unique on the diagrams of links. -/
theorem IsDubrovnikPolynomial.eq_of_represents
    {aU : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    {Φ Ψ : UnorientedDiagram → LaurentPolynomial (LaurentPolynomial ℤ)}
    (hΦ : IsDubrovnikPolynomial aU (T 1) Φ) (hΨ : IsDubrovnikPolynomial aU (T 1) Ψ)
    {D : UnorientedDiagram} {L : Link} (hD : D.Represents L) : Φ D = Ψ D := by
  let ι : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial (LaurentPolynomial ℂ) :=
    AddMonoidAlgebra.mapRingHom ℤ (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
  have hι : Function.Injective ι :=
    AddMonoidAlgebra.map_injective _ (AddMonoidAlgebra.map_injective _ Int.cast_injective)
  let A := algebraMap ℂ (LaurentPolynomial (LaurentPolynomial ℂ))
  have hu : IsUnit (-(A I) * ι (T 1)) :=
    ((Units.mk0 I I_ne_zero).isUnit.map A).neg.mul ((isUnit_T 1).map ι)
  have h := (hΦ.map ι).isKauffmanLambda.eq_of_represents hu.isRegular.left
    (hΨ.map ι).isKauffmanLambda hD
  have hκ : D.dubrovnikSign ≠ 0 := by simp [UnorientedDiagram.dubrovnikSign]
  exact hι (((Units.mk0 _ hκ).isUnit.map A).mul_left_cancel h)

/-- At `(i x, -i y)` the Kauffman polynomial of a link with `c` components is `(-1) ^ (c + 1)`
times the writhe-corrected Dubrovnik polynomial at `(x, y)` of a diagram. -/
theorem eval₂_kauffmanPolynomial_eq {R : Type*} [CommRing R] [Algebra ℂ R]
    {Φ : UnorientedDiagram → LaurentPolynomial (LaurentPolynomial ℤ)}
    {P : NonemptyLinkType → LaurentPolynomial (LaurentPolynomial ℤ)}
    {aU : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (haU : (aU : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    (hΦ : IsDubrovnikPolynomial aU (T 1) Φ) (hP : IsKauffmanPolynomial aU (T 1) P)
    {L : Link} (hL : L.numComponents ≠ 0) {D : LinkDiagram} (hD : D.Represents L) (x y : Rˣ) :
    let i := Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 I I_ne_zero)
    eval₂ (eval₂ (Int.castRingHom R) (i * x)) (-i * y) (P (.of L hL)) =
      (-1) ^ (D.numComponents + 1) *
        eval₂ (eval₂ (Int.castRingHom R) x) y
          (↑(aU ^ (-D.writhe)) * Φ D.toUnorientedDiagram) := by
  intro i
  set ψ := eval₂ (eval₂ (Int.castRingHom R) (i * x)) (-i * y)
  set ι := eval₂ (eval₂ (Int.castRingHom R) x) y
  obtain ⟨Λ, hΛ, hPΛ⟩ := hP
  have hψu : Units.map ψ.toMonoidHom aU = i * x := Units.ext (by simp [ψ, haU])
  have hιu : Units.map ι.toMonoidHom aU = x := Units.ext (by simp [ι, haU])
  have h₁ : IsKauffmanLambda (i * x) ((-i * y : Rˣ) : R) fun D => ψ (Λ D) := by
    convert hΛ.map ψ using 1
    · exact hψu.symm
    · simp [ψ]
  have h₂ : IsKauffmanLambda (i * x) ((-i * y : Rˣ) : R)
      fun D => algebraMap ℂ R D.dubrovnikSign * ι (Φ D) := by
    convert (hΦ.map ι).isKauffmanLambda using 1
    · exact congrArg (i * ·) hιu.symm
    · simp [ι, i]
  have hDL : D.toUnorientedDiagram.Represents L :=
    .of_linkDiagram hD (UnorientedDiagram.isIso_refl _)
  have hI : algebraMap ℂ R (I ^ D.writhe) = ↑(i ^ D.writhe) := by
    rw [show i ^ D.writhe = Units.map (algebraMap ℂ R).toMonoidHom
      (Units.mk0 I I_ne_zero ^ D.writhe) from (map_zpow _ _ _).symm, Units.coe_map,
      Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rfl
  have hψa : ψ ↑(aU ^ (-D.writhe)) = ↑((i ^ D.writhe)⁻¹ * x ^ (-D.writhe)) := by
    rw [← zpow_neg i, ← mul_zpow, ← hψu, ← map_zpow]
    rfl
  have hιa : ι ↑(aU ^ (-D.writhe)) = ↑(x ^ (-D.writhe)) := by
    rw [← hιu, ← map_zpow]
    rfl
  rw [hPΛ L hL D hD, map_mul, hψa, h₁.eq_of_represents (Units.isUnit _).isRegular.left h₂ hDL,
    LinkDiagram.dubrovnikSign_eq_I_zpow_mul hDL.isPlanar, map_mul (algebraMap ℂ R), hI, map_pow,
    map_neg, map_one, map_mul ι, hιa, Units.val_mul]
  linear_combination ((-1) ^ (D.numComponents + 1) * ↑(x ^ (-D.writhe)) *
    ι (Φ D.toUnorientedDiagram)) * (i ^ D.writhe).inv_mul

/-- At `(-1, 2)` the Kauffman polynomial of a link with `c` components is `(-2) ^ (c - 1)`. -/
theorem eval₂_kauffmanPolynomial_neg_one_two
    {P : NonemptyLinkType → LaurentPolynomial (LaurentPolynomial ℤ)}
    {aU : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (haU : (aU : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    (hP : IsKauffmanPolynomial aU (T 1) P) {L : Link} (hL : L.numComponents ≠ 0) {D : LinkDiagram}
    (hD : D.Represents L) :
    eval₂ (eval₂ (Int.castRingHom ℂ) (-1)) (Units.mk0 (2 : ℂ) two_ne_zero) (P (.of L hL)) =
      (-2) ^ (D.numComponents - 1) := by
  set g := eval₂ (eval₂ (Int.castRingHom ℂ) (-1)) (Units.mk0 (2 : ℂ) two_ne_zero)
  have hF : IsKauffmanPolynomial (-(1 : ℂˣ) ^ (-3 : ℤ)) (2 : ℂ) fun T => g (P T) := by
    convert hP.map g using 1
    · exact Units.ext (by simp [g, haU])
    · simp [g]
  refine (hF.eq_eval₂_jonesPolynomial (q := 1) (by norm_num)
    (isUnit_iff_ne_zero.2 two_ne_zero).isRegular.left hL hD).trans ?_
  rw [one_pow]
  exact D.eval₂_jonesPolynomial_one (Nat.one_le_iff_ne_zero.2 (hD.numComponents_eq ▸ hL))

/-- The Kauffman polynomials of two links agree if and only if the writhe-corrected Dubrovnik
polynomials of diagrams of them agree at all `a = q ^ (N - 1)`, `z = q - q⁻¹`. -/
theorem kauffmanPolynomial_eq_iff_substitutions (q : ℕ → (RatFunc ℚ)ˣ)
    (hq : ∀ N, ∃ n : ℕ, 0 < n ∧ q N = qVar ^ n) (z' : ℕ → (RatFunc ℚ)ˣ)
    (hz' : ∀ N, (z' N : RatFunc ℚ) = (q N : RatFunc ℚ) - (q N : RatFunc ℚ)⁻¹)
    {Φ : UnorientedDiagram → LaurentPolynomial (LaurentPolynomial ℤ)}
    {P : NonemptyLinkType → LaurentPolynomial (LaurentPolynomial ℤ)}
    (hΦ : IsDubrovnikPolynomial
      (Units.map (C : LaurentPolynomial ℤ →+* _).toMonoidHom (isUnit_T (R := ℤ) 1).unit) (T 1) Φ)
    (hP : IsKauffmanPolynomial
      (Units.map (C : LaurentPolynomial ℤ →+* _).toMonoidHom (isUnit_T (R := ℤ) 1).unit) (T 1) P)
    {L L' : Link} (h : L.numComponents ≠ 0) (h' : L'.numComponents ≠ 0)
    {d d' : LinkDiagram} (hd : d.Represents L) (hd' : d'.Represents L') :
    P (.of L h) = P (.of L' h') ↔ ∀ N, 3 ≤ N →
      eval₂ (eval₂ (Int.castRingHom _) (q N ^ (N - 1))) (z' N)
          (↑((Units.map (C : LaurentPolynomial ℤ →+* _).toMonoidHom
            (isUnit_T (R := ℤ) 1).unit) ^ (-d.writhe)) * Φ d.toUnorientedDiagram) =
        eval₂ (eval₂ (Int.castRingHom _) (q N ^ (N - 1))) (z' N)
          (↑((Units.map (C : LaurentPolynomial ℤ →+* _).toMonoidHom
            (isUnit_T (R := ℤ) 1).unit) ^ (-d'.writhe)) * Φ d'.toUnorientedDiagram) := by
  set aU := Units.map
    (C : LaurentPolynomial ℤ →+* LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom
    (isUnit_T (R := ℤ) 1).unit
  let Y := fun d : LinkDiagram => ↑(aU ^ (-d.writhe)) * Φ d.toUnorientedDiagram
  suffices P (.of L h) = P (.of L' h') ↔ Y d = Y d' by
    refine this.trans ⟨fun e N _ => congrArg _ e, fun e => sub_eq_zero.1
      (eq_zero_of_forall_substitution q hq z' hz' _ fun N hN => ?_)⟩
    rw [map_sub, sub_eq_zero]
    exact e N hN
  have haU : (aU : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1) := rfl
  set i := Units.map (algebraMap ℂ ℂ).toMonoidHom (Units.mk0 I I_ne_zero) with hi
  let ev := fun u v : ℂˣ => eval₂ (eval₂ (Int.castRingHom ℂ) u) v
  have key : ∀ {L : Link} (hL : L.numComponents ≠ 0) {D : LinkDiagram}, D.Represents L →
      ∀ x y, ev (i * x) (-i * y) (P (.of L hL)) = (-1) ^ (D.numComponents + 1) * ev x y (Y D) :=
    fun {L} hL {D} hD => eval₂_kauffmanPolynomial_eq haU hΦ hP hL hD
  have hII : i * i = -1 := Units.ext (by simp [hi])
  -- the number of components is read from either side
  have hg := fun {L : Link} (hL : L.numComponents ≠ 0) {D : LinkDiagram} (hD : D.Represents L) =>
    eval₂_kauffmanPolynomial_neg_one_two haU hP hL hD
  have hY : ∀ {L : Link} (hL : L.numComponents ≠ 0) {D : LinkDiagram}, D.Represents L →
      ev i (i * Units.mk0 2 two_ne_zero) (Y D) = 2 ^ (D.numComponents - 1) :=
    fun {L} hL {D} hD => by
      have h := key hL hD i (i * Units.mk0 2 two_ne_zero)
      rw [hII, neg_mul, ← mul_assoc, hII, neg_one_mul, neg_neg, hg hL hD] at h
      obtain ⟨c, hc⟩ : ∃ c, D.numComponents = c + 1 :=
        Nat.exists_eq_succ_of_ne_zero (hD.numComponents_eq ▸ hL)
      rw [hc, Nat.add_sub_cancel, neg_pow (2 : ℂ)] at h
      rw [hc, Nat.add_sub_cancel]
      refine mul_left_cancel₀ (pow_ne_zero c (neg_ne_zero.2 one_ne_zero)) ?_
      rw [h]
      ring
  have hc := Nat.one_le_iff_ne_zero.2 (hd.numComponents_eq ▸ h)
  have hc' := Nat.one_le_iff_ne_zero.2 (hd'.numComponents_eq ▸ h')
  have h2 : Function.Injective fun c : ℕ => (2 : ℂ) ^ c := fun a b hab =>
    Nat.pow_right_injective (le_refl 2) (Nat.cast_injective (R := ℂ) (by simpa using hab))
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have e' : ((-2 : ℂ)) ^ (d.numComponents - 1) = (-2) ^ (d'.numComponents - 1) := by
      rw [← hg h hd, ← hg h' hd', e]
    have hcc : d.numComponents = d'.numComponents := by
      have : d.numComponents - 1 = d'.numComponents - 1 := by
        simpa [norm_pow] using congrArg norm e'
      omega
    refine sub_eq_zero.1 (eq_zero_of_forall_eval₂_units _ fun u v => ?_)
    have := (key h hd u v).symm.trans ((congrArg (ev _ _) e).trans (key h' hd' u v))
    rw [hcc] at this
    rw [map_sub, sub_eq_zero]
    exact (isUnit_one.neg.pow _).mul_left_cancel this
  · have hcc : d.numComponents = d'.numComponents := by
      have := h2 ((hY h hd).symm.trans ((congrArg (ev _ _) e).trans (hY h' hd')))
      omega
    refine sub_eq_zero.1 (eq_zero_of_forall_eval₂_units _ fun u v => ?_)
    have h₁ := key h hd (i⁻¹ * u) (-i⁻¹ * v)
    have h₂ := key h' hd' (i⁻¹ * u) (-i⁻¹ * v)
    rw [mul_inv_cancel_left, ← mul_assoc, neg_mul_neg, mul_inv_cancel, one_mul] at h₁ h₂
    rw [map_sub, sub_eq_zero]
    show ev u v _ = ev u v _
    rw [h₁, h₂, hcc, e]

end Separation

end Canon

end
