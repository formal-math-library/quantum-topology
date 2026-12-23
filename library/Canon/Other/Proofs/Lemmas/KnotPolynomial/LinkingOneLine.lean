import Canon.Other.Proofs.Lemmas.Braid.UnitColoursBurau
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialAdjugate
import Canon.Other.Proofs.Lemmas.LinearAlgebra.CyclicMonomialDet

/-!
# The Alexander–Conway function on the line of a component linking every other one once

Where all the variables but that of a component `U` are one, the coloured Burau matrix of a closed
braid is block triangular: each other component gives a monomial cycle, and `U` a block that is a
permutation at `t = 1`. If every other component links `U` once, the function on this line is
`(t - t⁻¹) ^ (m - 2)` times a continuous function with value one at `t = 1`, as Torres' relations
predict, the sign included.

## Main results

* `Canon.Link.IsAlexanderConwayFunction.exists_restrict_of_linking_one`

## See more

* G. Torres, *On the Alexander polynomial*, Ann. of Math. 57 (1953).
-/

noncomputable section

open Complex Matrix

namespace Canon

namespace Link.IsAlexanderConwayFunction

open BraidGroup BraidWord

/-- If every other component of a link of at least two components links the component `U` once,
on the line of `U` the Alexander–Conway function is `(t - t⁻¹) ^ (m - 2)` times a continuous
function that is `1` at `t = 1`. -/
theorem exists_restrict_of_linking_one {L : Link} {f : (Fin L.numComponents → ℂ) → ℂ}
    (hf : L.IsAlexanderConwayFunction f) (hm : L.numComponents ≠ 1)
    (U : Fin L.numComponents) (h : ∀ i, i ≠ U → AreDisjointLoops (L.curve i) (L.curve U))
    (hlk : ∀ i (hi : i ≠ U), Canon.linkingNumber (h i hi) = 1) :
    ∃ g : ℂ → ℂ, Continuous g ∧ g 0 = 1 ∧ ∀ u,
      f (Pi.single U u) = (exp u - exp (-u)) ^ (L.numComponents - 2) * g u := by
  classical
  obtain ⟨L₁, hiso, hg⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨⟨L', φ, hφ⟩, rfl, -⟩ :=
    (L₁.blackboard hg.immersed).exists_isIsotopic_toLink_eq hiso.symm
  obtain ⟨N, β, c, hc⟩ := BraidGroup.exists_isLabelledClosure ⟨L', φ, hφ⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨p, -⟩ := hc.surjective U
    exact ⟨N - 1, by have := p.isLt; omega⟩
  obtain ⟨w, rfl, hweight⟩ := hc.exists_prod_underWeight (A := ℂˣ)
  obtain ⟨q, rfl⟩ := hc.surjective U
  set π := toPerm (ofWord w) with hπ
  have hcyc : ∀ p p', c p = c p' ↔ π.SameCycle p p' := hc.apply_eq_iff
  have hperm : ∀ p, c (π p) = c p := fun p => (hcyc _ _).2 ⟨-1, by simp⟩
  have hfix : ∀ {X : Type} (v : Fin L'.numComponents → X), labelThrough w (v ∘ c) = v ∘ c :=
    fun v => by
    rw [labelThrough_eq_comp_toPerm]
    exact funext fun p => congrArg v (hperm p)
  let T : (Fin L'.numComponents → ℂ) → Fin (n + 1) → ℂˣ := fun v => squareUnits (v ∘ c)
  let adj : (Fin L'.numComponents → ℂ) → ℂ :=
    fun v => (1 - burauMatrix w (T v)).adjugate q q
  let K : (Fin L'.numComponents → ℂ) → ℂ := fun v => adjugateFactor w q (v ∘ c)
  have key : ∀ v, f v * (exp (v (c q)) - exp (-v (c q))) = K v * adj v :=
    fun v => hf.mul_eq_adjugate_of_ne_one hm hc q v
  have hcont : Continuous f := hf.continuous_of_ne_one hm
  have hKcont : Continuous K := continuous_adjugateFactor w q (by fun_prop)
  have hBcont : Continuous fun v => 1 - burauMatrix w (T v) :=
    continuous_const.sub (continuous_burauMatrix_squareUnits w (by fun_prop))
  -- on the line of `c q` the matrix is block triangular, the component of `q` first
  let line : ℂ → Fin L'.numComponents → ℂ := fun u => Pi.single (c q) u
  have hline : Continuous line := continuous_single (A := fun _ => ℂ) (c q)
  have hzero : (0 : ℕ) < L'.numComponents := (Nat.zero_le _).trans_lt (c q).isLt
  let b : Fin (n + 1) → Fin L'.numComponents := fun p => Equiv.swap (c q) ⟨0, hzero⟩ (c p)
  have hbq : ∀ p, b p = ⟨0, hzero⟩ ↔ c p = c q := fun p => by
    simp only [b, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hbcyc : ∀ p p', b p = b p' ↔ π.SameCycle p p' := fun p p' =>
    (Equiv.apply_eq_iff_eq _).trans (hcyc p p')
  let M : ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun u =>
    (1 - burauMatrix w (T (line u))).updateRow q (Pi.single q 1)
  let D : ℂ → ℂ := fun u => ((M u).toSquareBlock b ⟨0, hzero⟩).det
  have hTline : ∀ u, T (line u) = Pi.mulSingle (M := fun _ => ℂˣ) (c q)
      (Units.mk0 (exp (2 * u)) (exp_ne_zero _)) ∘ c := fun u => funext fun p => by
    apply Units.ext
    by_cases hp : c p = c q <;> simp [T, squareUnits, line, hp]
  have hrow : ∀ u p, T (line u) p = 1 → p ≠ q → ∀ p', M u p p' =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p p' -
        Pi.single (M := fun _ => ℂ) (π p) ((underWeight w (T (line u)) p : ℂˣ) : ℂ) p' := by
    intro u p hp hpq p'
    have hfix' : labelThrough w (T (line u)) = T (line u) :=
      hfix fun j => Units.mk0 (exp (2 * line u j)) (exp_ne_zero _)
    simp only [M, Matrix.updateRow_ne hpq, Matrix.sub_apply]
    rw [burauMatrix_apply_of_labelThrough_eq_one w _ (by rw [hfix', hp])]
  have hout : ∀ u p, c p ≠ c q → T (line u) p = 1 := fun u p hp => by
    rw [hTline, Function.comp_apply, Pi.mulSingle_eq_of_ne hp]
  have hblock : ∀ u (k : Fin L'.numComponents), k ≠ ⟨0, hzero⟩ →
      ((M u).toSquareBlock b k).det = 1 - exp (2 * u) := by
    intro u k hk
    obtain ⟨p₀, hp₀⟩ := hc.surjective (Equiv.swap (c q) ⟨0, hzero⟩ k)
    have hkb : ∀ p, b p = k ↔ c p = Equiv.swap (c q) ⟨0, hzero⟩ k := fun p => by
      simp only [b, Equiv.swap_apply_eq_iff]
    have hne : Equiv.swap (c q) ⟨0, hzero⟩ k ≠ c q := fun e => hk <| by
      rw [← (hkb q).2 e.symm]
      exact (hbq q).2 rfl
    rw [det_toSquareBlock_of_sameCycle (π := π)
      (a := fun p => ((underWeight w (T (line u)) p : ℂˣ) : ℂ))
      ⟨p₀, (hkb p₀).2 hp₀⟩ (fun p hp r => hp ▸ eq_comm.trans (hbcyc p r))
      fun p hp p' _ => hrow u p (hout u p fun e => hne
        (((hkb p).1 hp).symm.trans e)) (fun e => hne ((hkb q).1 (e ▸ hp)).symm) p']
    have hlink : (⟨L', φ, hφ⟩ : SpatialFramedLink).linkingMatrix (c q)
        (Equiv.swap (c q) ⟨0, hzero⟩ k) = 1 :=
      (dif_neg hne.symm).trans ((linkingNumber_comm (h _ hne)).trans (hlk _ hne))
    have hw := hweight (Equiv.swap (c q) ⟨0, hzero⟩ k)
      (Pi.mulSingle (c q) (Units.mk0 (exp (2 * u)) (exp_ne_zero _)))
    rw [Finset.prod_eq_single (c q) (fun U _ hU => by simp [Pi.mulSingle_eq_of_ne hU]) (by simp),
      Pi.mulSingle_eq_same, hlink, zpow_one, ← hTline] at hw
    have := congrArg (fun x : ℂˣ => (x : ℂ)) hw
    simp only [Units.coe_prod, Units.val_mk0, apply_ite (fun x : ℂˣ => (x : ℂ)), Units.val_one]
      at this
    rw [← this]
    exact congrArg _ (Finset.prod_congr rfl fun p _ => if_congr (hkb p) rfl rfl)
  have hfac : ∀ u, adj (line u) = D u * (1 - exp (2 * u)) ^ (L'.numComponents - 1) := by
    intro u
    have htri : (M u).BlockTriangular b := fun p p' hlt => by
      have hp : c p ≠ c q := fun e => by
        rw [(hbq p).2 e] at hlt
        exact Nat.not_lt_zero _ hlt
      rw [hrow u p (hout u p hp) (fun e => hp (e ▸ rfl)) p', Matrix.one_apply_ne (fun e => by
          rw [e] at hlt; exact lt_irrefl _ hlt), Pi.single_eq_of_ne, sub_zero]
      exact fun e => hlt.ne (e ▸ congrArg (Equiv.swap (c q) ⟨0, hzero⟩) (hperm p))
    simp only [adj, Matrix.adjugate_apply]
    rw [show ((1 - burauMatrix w (T (line u))).updateRow q (Pi.single q 1)) = M u from rfl,
      htri.det_fintype, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hzero⟩),
      Finset.prod_congr rfl fun k hk => hblock u k (Finset.ne_of_mem_erase hk), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hD0 : D 0 = 1 := by
    have hT0 : T (line 0) = 1 := by
      rw [hTline]
      funext p
      simp
    refine (det_toSquareBlock_of_sameCycle (π := π) (a := Function.update (fun _ => (1 : ℂ)) q 0)
      ⟨q, (hbq q).2 rfl⟩ (fun p hp r => hp ▸ eq_comm.trans (hbcyc p r)) fun p _ p' _ => ?_).trans ?_
    · by_cases hp : p = q
      · subst hp
        simp only [M, Matrix.updateRow_self, Function.update_self, Pi.single_zero, Pi.zero_apply,
          sub_zero]
        simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      · rw [hrow 0 p (by rw [hT0, Pi.one_apply]) hp p', hT0, underWeight_one,
          Function.update_of_ne hp]
        simp
    · rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [(hbq q).2 rfl]), sub_zero]
  have hDcont : Continuous D :=
    ((hBcont.comp hline).matrix_updateRow q continuous_const).matrix_submatrix _ _ |>.matrix_det
  refine ⟨fun u => K (line u) * (-exp u) ^ (L'.numComponents - 1) * D u, by fun_prop, ?_, ?_⟩
  · have hl : line 0 = 0 := Pi.single_zero _
    have hT0 : ∀ p, T (0 : Fin L'.numComponents → ℂ) p = 1 := fun p => by
      apply Units.ext
      simp [T, squareUnits]
    have hc0 : ((0 : Fin L'.numComponents → ℂ) ∘ c) = 0 := rfl
    have hT0' : ∀ p, squareUnits (0 : Fin (n + 1) → ℂ) p = 1 := hT0
    simp only [hD0, hl, K, adjugateFactor, hc0, crossingSum_zero, hT0', Units.val_one,
      Finset.prod_const_one, Pi.zero_apply, Finset.sum_const_zero, sub_self, exp_zero, inv_one,
      mul_one]
    obtain ⟨k, hk⟩ : ∃ k, L'.numComponents = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hzero).symm⟩
    have hpar := hc.neg_one_pow_strands
    rw [show (⟨L', φ, hφ⟩ : SpatialFramedLink).numComponents = k + 1 from hk,
      show n + 1 + w.length = n + w.length + 1 by ring, pow_succ, pow_succ] at hpar
    rw [show L'.numComponents - 1 = k by omega, mul_right_cancel₀ (by norm_num) hpar, ← mul_pow]
    simp
  · have hdense : Dense ((fun v : Fin 1 → ℂ => v 0) ''
        {v | ∀ j, exp (v j) ≠ exp (-v j)}) :=
      (Function.Surjective.denseRange fun z => ⟨fun _ => z, rfl⟩).dense_image (by fun_prop)
        (dense_exp_ne_exp_neg 1)
    refine congrFun (Continuous.ext_on hdense (hcont.comp hline) (by fun_prop) ?_)
    rintro _ ⟨v, hv, rfl⟩
    have hd := sub_ne_zero.2 (hv 0)
    have hk := key (line (v 0))
    rw [hfac, show line (v 0) (c q) = v 0 from Pi.single_eq_same _ _] at hk
    refine mul_right_cancel₀ hd (hk.trans ?_)
    have hm2 : L'.numComponents - 1 = L'.numComponents - 2 + 1 := by
      have hm' : L'.numComponents ≠ 1 := hm
      omega
    have hfactor : (1 : ℂ) - exp (2 * v 0) = -exp (v 0) * (exp (v 0) - exp (-v 0)) := by
      simp only [neg_mul, mul_sub, ← exp_add, add_neg_cancel, exp_zero, two_mul]
      ring
    simp only [hfactor, mul_pow, hm2, pow_succ]
    ring

end Link.IsAlexanderConwayFunction

end Canon
