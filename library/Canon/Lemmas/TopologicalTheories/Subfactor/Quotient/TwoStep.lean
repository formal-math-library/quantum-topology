import Canon.Lemmas.Subfactor.Intermediate.Projection
import Canon.Lemmas.Subfactor.TowerFourier
import Canon.Lemmas.Subfactor.TowerPositive
import Canon.Lemmas.Subfactor.TowerShiftBy

/-!
# Bimodular forms of the second level and the fourth relative commutant

The word `e₂ e₁ e₃ e₂` of an algebraic Jones tower implements the expectation of `T 2` onto `T 0`.
A form on `T 2` that is balanced for `T 0` on the inside and on the outside, and whose restrictions
to `T 0` are given by elements of `T 0`, is so realised by an element of `(T 0)' ∩ T 4`.

## Main results

* `FarTopology.Subfactor.exists_twoStepBasis`
* `FarTopology.Subfactor.exists_mem_relativeCommutant_of_form`
-/

open Subfactor Subfactor.Tower

namespace FarTopology.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The word `e₂ e₁ e₃ e₂`, a multiple of the Jones projection of `T 0 ⊆ T 2`. -/
def twoStepProj (e : ℕ → B) : B := e 2 * e 1 * e 3 * e 2

variable (h : IsAlgebraicJonesTower T e tr)
include h

/-- The two inner projections commute. -/
theorem e_one_comm_e_three : e 1 * e 3 = e 3 * e 1 := (h.e_commute 2 (h.e_mem 0)).symm

/-- The word is self-adjoint. -/
theorem star_twoStepProj : star (twoStepProj e) = twoStepProj e := by
  simp only [twoStepProj, star_mul, h.star_e 0, h.star_e 1, h.star_e 2, mul_assoc]
  rw [← mul_assoc (e 3) (e 1), ← e_one_comm_e_three h, mul_assoc]

/-- The word lies in `T 4`. -/
theorem twoStepProj_mem : twoStepProj e ∈ T 4 :=
  mul_mem (mul_mem (mul_mem (h.mono 3 (h.e_mem 1)) (h.mono 3 (h.mono 2 (h.e_mem 0)))) (h.e_mem 2))
    (h.mono 3 (h.e_mem 1))

/-- The word implements the expectation of `T 2` onto `T 0`. -/
theorem twoStepProj_mul_mul {w : B} (hw : w ∈ T 2) :
    twoStepProj e * w * twoStepProj e =
      tr (e 1) • (cexp T tr 0 (cexp T tr 1 w) * twoStepProj e) := by
  set x := cexp T tr 1 w
  have hx : x ∈ T 1 := cexp_mem T tr 1 w
  set y := cexp T tr 0 x
  have hy : y ∈ T 0 := cexp_mem T tr 0 x
  have hy2 : e 2 * y = y * e 2 := h.e_commute 1 (h.mono 0 hy)
  have hy3 : e 3 * y = y * e 3 := h.e_commute 2 (h.mono 1 (h.mono 0 hy))
  have hx2 : e 2 * x = x * e 2 := h.e_commute 1 hx
  have hx3 : e 3 * x = x * e 3 := h.e_commute 2 (h.mono 1 hx)
  have he : e 2 * w * e 2 = x * e 2 := e_mul_mul_e_eq_cexp h hw
  have h13 := e_one_comm_e_three h
  have h32 : e 3 * e 2 * e 3 = tr (e 1) • e 3 := h.e_succ_mul_e_mul_e_succ 1
  calc twoStepProj e * w * twoStepProj e
      = e 2 * e 1 * e 3 * (e 2 * w * e 2) * (e 1 * e 3 * e 2) := by
        simp only [twoStepProj, mul_assoc]
    _ = e 2 * e 1 * (e 3 * x) * (e 2 * e 3) * (e 1 * e 2) := by
        rw [he, h13]; simp only [mul_assoc]
    _ = e 2 * e 1 * x * (e 3 * e 2 * e 3) * (e 1 * e 2) := by
        rw [hx3]; simp only [mul_assoc]
    _ = tr (e 1) • (e 2 * e 1 * x * (e 3 * e 1) * e 2) := by
        rw [h32, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
    _ = tr (e 1) • (e 2 * (e 1 * x * e 1) * e 3 * e 2) := by
        rw [← h13]; simp only [mul_assoc]
    _ = tr (e 1) • (y * twoStepProj e) := by
        rw [e_mul_mul_e_eq_cexp h hx, ← mul_assoc (e 2), hy2]; simp only [twoStepProj, mul_assoc]

/-- Multiplication by the word is injective on `T 2`. -/
theorem eq_zero_of_mul_twoStepProj {a : B} (ha : a ∈ T 2) (h0 : a * twoStepProj e = 0) :
    a = 0 := by
  have h1 : twoStepProj e * (star a * a) * twoStepProj e = 0 := by
    rw [mul_assoc, mul_assoc, h0, mul_zero, mul_zero]
  rw [twoStepProj_mul_mul h (mul_mem (star_mem ha) ha)] at h1
  have hw : star a * a ∈ T 2 := mul_mem (star_mem ha) ha
  set y := cexp T tr 0 (cexp T tr 1 (star a * a)) with hy
  have h2 : y * twoStepProj e = 0 := (smul_eq_zero.1 h1).resolve_left h.tau_ne_zero
  have h3 : tr (y * twoStepProj e) = tr (e 1) ^ 3 * tr y := by
    have hy0 : y ∈ T 0 := cexp_mem T tr 0 _
    have hy2 : y * e 2 = e 2 * y := (h.e_commute 1 (h.mono 0 hy0)).symm
    calc tr (y * twoStepProj e) = tr (e 2 * (y * e 1 * e 3 * e 2)) := by
          simp only [twoStepProj, ← mul_assoc, hy2]
      _ = tr (y * e 1 * e 3 * e 2 * e 2) := by
          refine h.tr_mul_comm 4 _ (h.mono 3 (h.e_mem 1)) _ (mul_mem (mul_mem (mul_mem
            (h.mono 3 (h.mono 2 (h.mono 1 (h.mono 0 hy0))))
            (h.mono 3 (h.mono 2 (h.e_mem 0)))) (h.e_mem 2)) (h.mono 3 (h.e_mem 1)))
      _ = tr (e 3 * e 2 * (y * e 1)) := by
          rw [mul_assoc _ (e 2), h.e_mul_self 1, mul_assoc (y * e 1), h.tr_mul_comm 4 _
            (h.mono 3 (h.mono 2 (mul_mem (h.mono 1 (h.mono 0 hy0)) (h.e_mem 0)))) _
            (mul_mem (h.e_mem 2) (h.mono 3 (h.e_mem 1)))]
      _ = tr (e 1) * tr (e 2 * (y * e 1)) := by
          rw [mul_assoc, h.tr_mul_comm 4 (e 3) (h.e_mem 2) _ (h.mono 3 (mul_mem (h.e_mem 1)
            (h.mono 2 (mul_mem (h.mono 1 (h.mono 0 hy0)) (h.e_mem 0))))), h.markov 2 _
            (mul_mem (h.e_mem 1) (h.mono 2 (mul_mem (h.mono 1 (h.mono 0 hy0)) (h.e_mem 0))))]
      _ = tr (e 1) ^ 3 * tr y := by
          rw [h.tr_mul_comm 3 (e 2) (h.e_mem 1) _
            (h.mono 2 (mul_mem (h.mono 1 (h.mono 0 hy0)) (h.e_mem 0))), h.markov 1 _
            (mul_mem (h.mono 1 (h.mono 0 hy0)) (h.e_mem 0)), h.markov 0 _ (h.mono 0 hy0)]
          ring
  rw [h2, map_zero, eq_comm, mul_eq_zero] at h3
  refine h.eq_zero_of_tr_star_mul_self ha ?_
  rw [← tr_cexp h hw, ← tr_cexp h (cexp_mem T tr 1 _), ← hy]
  exact h3.resolve_left (pow_ne_zero 3 h.tau_ne_zero)

/-- A pair of bases of `T 2` over `T 0`. -/
theorem exists_twoStepBasis :
    ∃ (N : ℕ) (W W' : Fin N → B), (∀ k, W k ∈ T 2) ∧ (∀ k, W' k ∈ T 2) ∧
      (∀ w ∈ T 2, ∑ k, W k * cexp T tr 0 (cexp T tr 1 (W' k * w)) = w) ∧
      (∀ v ∈ T 2, ∑ k, cexp T tr 0 (cexp T tr 1 (v * W k)) * W' k = v) ∧
      ∑ k, W k * twoStepProj e * W' k = tr (e 1) • (1 : B) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPair h
  obtain ⟨m, c, d, hcd⟩ := exists_isBasisPair (Tower.isAlgebraicJonesTower_succ h)
  have hc : ∀ i, c i ∈ T 2 := hcd.1
  have hd : ∀ i, d i ∈ T 2 := hcd.2.1
  have ha : ∀ j, a j ∈ T 2 := fun j => h.mono 1 (hab.1 j)
  have hb : ∀ j, b j ∈ T 2 := fun j => h.mono 1 (hab.2.1 j)
  have hce : ∀ i v, cexp (fun k => T (k + 1)) tr i v = cexp T tr (i + 1) v := fun i v => rfl
  have hsum : ∀ F : Fin m × Fin n → B, ∑ k, F (finProdFinEquiv.symm k) = ∑ i, ∑ j, F (i, j) :=
    fun F => (Equiv.sum_comp finProdFinEquiv.symm F).trans (Fintype.sum_prod_type F)
  refine ⟨m * n, fun k => c (finProdFinEquiv.symm k).1 * a (finProdFinEquiv.symm k).2,
    fun k => b (finProdFinEquiv.symm k).2 * d (finProdFinEquiv.symm k).1,
    fun k => mul_mem (hc _) (ha _), fun k => mul_mem (hb _) (hd _),
    fun w hw => ?_, fun v hv => ?_, ?_⟩
  · rw [hsum fun p => c p.1 * a p.2 * cexp T tr 0 (cexp T tr 1 (b p.2 * d p.1 * w))]
    calc _ = ∑ i, c i * cexp T tr 1 (d i * w) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [← hab.sum_mul_cexp h (cexp_mem T tr 1 _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc (b j), cexp_mul_left h (hab.2.1 j) (mul_mem (hd i) hw), mul_assoc]
      _ = w := hcd.sum_mul_cexp (Tower.isAlgebraicJonesTower_succ h) hw
  · rw [hsum fun p => cexp T tr 0 (cexp T tr 1 (v * (c p.1 * a p.2))) * (b p.2 * d p.1)]
    calc _ = ∑ i, cexp T tr 1 (v * c i) * d i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [← hab.sum_cexp_mul h (cexp_mem T tr 1 _), Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc v, cexp_mul_right h (hab.1 j) (mul_mem hv (hc i)), mul_assoc]
      _ = v := hcd.sum_cexp_mul (Tower.isAlgebraicJonesTower_succ h) hv
  · rw [hsum fun p => c p.1 * a p.2 * twoStepProj e * (b p.2 * d p.1)]
    have hinner : ∑ j, a j * twoStepProj e * b j = tr (e 1) • e 2 := by
      calc ∑ j, a j * twoStepProj e * b j
          = ∑ j, e 2 * e 3 * (a j * e 1 * b j) * e 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h2 : ∀ {x : B}, x ∈ T 1 → e 2 * x = x * e 2 := fun hx => h.e_commute 1 hx
            have h3 : ∀ {x : B}, x ∈ T 1 → e 3 * x = x * e 3 :=
              fun hx => h.e_commute 2 (h.mono 1 hx)
            rw [twoStepProj, mul_assoc (e 2) (e 1), e_one_comm_e_three h]
            simp only [← mul_assoc]
            rw [← h2 (hab.1 j), mul_assoc (e 2) (a j), ← h3 (hab.1 j), ← mul_assoc,
              mul_assoc _ (e 2) (b j), h2 (hab.2.1 j), ← mul_assoc]
        _ = e 2 * e 3 * e 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum, hab.2.2, mul_one]
        _ = tr (e 1) • e 2 := h.e_mul_e_succ_mul_e 1
    have hone : ∑ i, c i * e 2 * d i = 1 := hcd.2.2
    calc _ = ∑ i, tr (e 1) • (c i * e 2 * d i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← smul_mul_assoc, ← mul_smul_comm, ← hinner, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
      _ = _ := by rw [← Finset.smul_sum, hone]

/-- The product of the expectations preserves the trace. -/
theorem tr_cexp_cexp_mul {w p : B} (hw : w ∈ T 2) (hp : p ∈ T 0) :
    tr (p * cexp T tr 0 (cexp T tr 1 w)) = tr (p * w) := by
  rw [tr_mul_cexp h (cexp_mem T tr 1 w) hp, tr_mul_cexp h hw (h.mono 0 hp)]

/-- **A bimodular form gives an element of the fourth relative commutant.** It represents the form
between vectors that it multiplies by a scalar. -/
theorem exists_mem_relativeCommutant_of_form (β : B → B → ℂ)
    (haddl : ∀ (N : ℕ) (v : Fin N → B), (∀ k, v k ∈ T 2) → ∀ w ∈ T 2,
      β (∑ k, v k) w = ∑ k, β (v k) w)
    (haddr : ∀ v ∈ T 2, ∀ (N : ℕ) (w : Fin N → B), (∀ k, w k ∈ T 2) →
      β v (∑ k, w k) = ∑ k, β v (w k))
    (hin : ∀ v ∈ T 2, ∀ w ∈ T 2, ∀ p ∈ T 0, β (v * p) w = β v (p * w))
    (hout : ∀ v ∈ T 2, ∀ w ∈ T 2, ∀ p ∈ T 0, β (p * v) w = β v (w * p))
    (hrep : ∀ v ∈ T 2, ∀ w ∈ T 2, ∃ c ∈ T 0, ∀ p ∈ T 0, tr (p * c) = β (p * v) w) :
    ∃ z ∈ relativeCommutant (T 0) (T 4), ∀ v ∈ T 2, ∀ c : ℂ,
      twoStepProj e * v * z = c • (twoStepProj e * v) → ∀ w ∈ T 2,
        tr (e 1) * β v w = c * tr (v * w) := by
  obtain ⟨N, W, W', hW, hW', hL, hR, hone⟩ := exists_twoStepBasis h
  choose c hc0 hc using fun l k => hrep (W' l) (hW' l) (W k) (hW k)
  let E0 : B → B := fun w => cexp T tr 0 (cexp T tr 1 w)
  have hE0 : ∀ w, E0 w ∈ T 0 := fun w => cexp_mem T tr 0 _
  have hup : ∀ {p : B}, p ∈ T 0 → p ∈ T 2 := fun hp => h.mono 1 (h.mono 0 hp)
  let F : B → B := fun w => ∑ l, ∑ k, W l * c l k * E0 (W' k * w)
  have hF : ∀ w, F w ∈ T 2 := fun w => sum_mem fun l _ => sum_mem fun k _ =>
    mul_mem (mul_mem (hW l) (hup (hc0 l k))) (hup (hE0 _))
  have hpair : ∀ v ∈ T 2, ∀ w ∈ T 2, tr (v * F w) = β v w := fun v hv w hw => by
    have hterm : ∀ l k, tr (v * (W l * c l k * E0 (W' k * w))) =
        β (E0 (W' k * w) * (E0 (v * W l) * W' l)) (W k) := fun l k => by
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (c l k), h.tr_mul_comm 2 _ (mul_mem hv (hW l)) _
        (mul_mem (hup (hc0 l k)) (hup (hE0 _))),
        ← tr_cexp_cexp_mul h (mul_mem hv (hW l)) (mul_mem (hc0 l k) (hE0 _))]
      show tr (c l k * E0 (W' k * w) * E0 (v * W l)) = _
      rw [mul_assoc, h.tr_mul_comm 0 _ (hc0 l k) _ (mul_mem (hE0 _) (hE0 _)),
        hc l k _ (mul_mem (hE0 _) (hE0 _)), mul_assoc]
    calc tr (v * F w) = ∑ k, ∑ l, β (E0 (W' k * w) * (E0 (v * W l) * W' l)) (W k) := by
          simp only [F, Finset.mul_sum, map_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hterm l k
      _ = ∑ k, β v (W k * E0 (W' k * w)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← haddl N _ (fun l => mul_mem (hup (hE0 _)) (mul_mem (hup (hE0 _)) (hW' l)))
            _ (hW k), ← Finset.mul_sum, hR v hv, hout v hv _ (hW k) _ (hE0 _)]
      _ = β v w := by
          rw [← haddr v hv N _ fun k => mul_mem (hW k) (hup (hE0 _)), hL w hw]
  set E := twoStepProj e with hE
  let z := ∑ l, ∑ k, W l * c l k * E * W' k
  have hz4 : z ∈ T 4 := sum_mem fun l _ => sum_mem fun k _ =>
    mul_mem (mul_mem (h.mono 3 (h.mono 2 (mul_mem (hW l) (hup (hc0 l k)))))
      (twoStepProj_mem h)) (h.mono 3 (h.mono 2 (hW' k)))
  have hzE : ∀ w ∈ T 2, z * w * E = tr (e 1) • (F w * E) := fun w hw => by
    simp only [z, F, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc _ (W' k) w, mul_assoc _ E, mul_assoc _ (E * (W' k * w)),
      twoStepProj_mul_mul h (mul_mem (hW' k) hw), mul_smul_comm]
    simp only [mul_assoc, E0, E]
  have hcancel : ∀ d : B, (∀ w ∈ T 2, d * w * E = 0) → d = 0 := fun d hd => by
    have h1 : d * (tr (e 1) • (1 : B)) = 0 := by
      rw [← hone, Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← mul_assoc, ← mul_assoc, hd _ (hW k), zero_mul]
    rw [mul_smul_comm, mul_one] at h1
    exact (smul_eq_zero.1 h1).resolve_left h.tau_ne_zero
  refine ⟨z, mem_relativeCommutant_iff.2
      ⟨hz4, fun p hp => sub_eq_zero.1 (hcancel _ fun w hw => ?_)⟩,
    fun v hv a hva w hw => ?_⟩
  · have hFp : F (p * w) = p * F w := h.eq_of_tr_mul_eq (hF _) (mul_mem (hup hp) (hF _))
      fun u hu => by
        rw [h.tr_mul_comm 2 _ (hF _) u hu, hpair u hu _ (mul_mem (hup hp) hw),
          h.tr_mul_comm 2 _ (mul_mem (hup hp) (hF _)) u hu, ← mul_assoc,
          hpair _ (mul_mem hu (hup hp)) _ hw, hin u hu w hw p hp]
    rw [sub_mul, sub_mul, mul_assoc p z, mul_assoc p, hzE w hw, mul_assoc z p,
      hzE _ (mul_mem (hup hp) hw), hFp, mul_smul_comm, mul_assoc, sub_self]
  · have e1 : tr (e 1) • (E * (v * F w) * E) = a • (E * (v * w) * E) := by
      calc tr (e 1) • (E * (v * F w) * E) = E * v * (z * w * E) := by
            rw [hzE w hw, mul_smul_comm]; simp only [mul_assoc]
        _ = a • (E * (v * w) * E) := by
            rw [← mul_assoc, ← mul_assoc, hva, smul_mul_assoc, smul_mul_assoc]
            simp only [mul_assoc]
    rw [twoStepProj_mul_mul h (mul_mem hv (hF w)), twoStepProj_mul_mul h (mul_mem hv hw),
      smul_smul, smul_smul, ← smul_mul_assoc, ← smul_mul_assoc] at e1
    have e2 := congrArg tr (sub_eq_zero.1 (eq_zero_of_mul_twoStepProj h
      (a := (tr (e 1) * tr (e 1)) • E0 (v * F w) - (a * tr (e 1)) • E0 (v * w))
      (sub_mem ((T 2).smul_mem (hup (hE0 _)) _) ((T 2).smul_mem (hup (hE0 _)) _))
      (by rw [sub_mul, e1, sub_self])))
    rw [map_smul, map_smul, tr_cexp h (cexp_mem T tr 1 _), tr_cexp h (cexp_mem T tr 1 _),
      tr_cexp h (mul_mem hv (hF w)), tr_cexp h (mul_mem hv hw), hpair v hv w hw, smul_eq_mul,
      smul_eq_mul] at e2
    exact mul_left_cancel₀ h.tau_ne_zero (by rw [← mul_assoc, e2]; ring_nf)

end FarTopology.Subfactor
