import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.StraightCycle

/-!
# Cycles and finite orbits on the sphere at infinity

An orientation preserving isometry that fixes three ideal points is the identity. So an action
that keeps a finite set of ideal points either has at most two of them or has a finite image and
then a fixed form of the interior; in both cases every cycle has straight volume zero.

## Main results

* `Canon.UpperHalfSpace3.toIsometryEquiv_eq_one_of_fixed`
* `Canon.UpperHalfSpace3.cycleVolume_eq_zero_of_finite_orbit`
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

/-- An orientation preserving isometry acts on forms with determinant one. -/
theorem det_formAction_toIsometryEquiv (g : SL(2, ℂ)) :
    LinearMap.det (formAction (toIsometryEquiv g) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) = 1 := by
  rw [← LinearMap.det_toMatrix', ← det_congrMatrix g]
  congr 1
  refine Matrix.ext_of_mulVec_single fun k => ?_
  rw [LinearMap.toMatrix'_mulVec]
  exact formAction_toIsometryEquiv g _

/-- An orientation preserving isometry that fixes three ideal points is the identity. -/
theorem toIsometryEquiv_eq_one_of_fixed {g : SL(2, ℂ)} {θ : Fin 3 → IdealSphere}
    (hθ : Function.Injective θ) (h : ∀ i, toIsometryEquiv g • θ i = θ i) :
    toIsometryEquiv g = 1 := by
  set A := formAction (toIsometryEquiv g) with hAdef
  choose c hc hA using fun i => IdealSphere.exists_formAction_eq_smul (h i)
  set P : Fin 3 → Fin 3 → ℝ := fun i j => formInner (θ i).1 (θ j).1 with hP
  have hne : ∀ i j, i ≠ j → P i j ≠ 0 := fun i j hij =>
    (IdealSphere.formInner_pos_of_ne (hθ.ne hij)).ne'
  have hcc : ∀ i j, i ≠ j → c i * c j = 1 := fun i j hij => by
    have := formInner_formAction (toIsometryEquiv g) (θ i).1 (θ j).1
    rw [hA, hA, formInner_smul_smul] at this
    exact (mul_eq_right₀ (hne i j hij)).1 this
  have hc1 : ∀ i, c i = 1 := by
    have h01 := hcc 0 1 (by decide)
    have h02 := hcc 0 2 (by decide)
    have h12 := hcc 1 2 (by decide)
    have e : c 1 = c 2 := mul_left_cancel₀ (hc 0).ne' (h01.trans h02.symm)
    have h2 : c 2 = 1 := by
      rw [e] at h12
      nlinarith [hc 2]
    intro i
    rw [h2] at e
    rw [e, mul_one] at h01
    fin_cases i <;> assumption
  simp only [hc1, one_smul, ← hAdef] at hA
  -- a form orthogonal to the three
  let L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 3 → ℝ := LinearMap.pi fun i => formBilin (θ i).1
  obtain ⟨e, he, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (L.ker_ne_bot_of_finrank_lt (by simp))
  have heθ : ∀ i, formInner (θ i).1 e = 0 := fun i => congrFun (LinearMap.mem_ker.1 he) i
  set b : Fin 4 → Fin 4 → ℝ := ![(θ 0).1, (θ 1).1, (θ 2).1, e] with hb
  have hcoef : ∀ (j : Fin 3) (t : Fin 4 → ℝ),
      formInner (θ j).1 (∑ k, t k • b k) = t 0 * P j 0 + t 1 * P j 1 + t 2 * P j 2 := fun j t => by
    simp only [← formBilin_apply, map_sum, _root_.map_smul, smul_eq_mul]
    simp [hb, Fin.sum_univ_four, heθ, hP]
  have hdiag : ∀ i, P i i = 0 := fun i => (θ i).2.1
  have hsymm : ∀ i j, P i j = P j i := fun i j => formInner_comm _ _
  have hsolve : ∀ t : Fin 4 → ℝ, (∀ j : Fin 3, formInner (θ j).1 (∑ k, t k • b k) = 0) →
      t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 := fun t ht => by
    have r0 := ht 0
    have r1 := ht 1
    have r2 := ht 2
    rw [hcoef, hdiag] at r0 r1 r2
    rw [hsymm 1 0] at r1
    rw [hsymm 2 0, hsymm 2 1] at r2
    have a := hne 0 1 (by decide)
    have b := hne 0 2 (by decide)
    have c := hne 1 2 (by decide)
    have h0 : t 0 * (2 * P 0 1 * P 0 2) = 0 := by
      linear_combination P 0 2 * r1 + P 0 1 * r2 - P 1 2 * r0
    have h0' : t 0 = 0 := by simpa [a, b] using h0
    refine ⟨h0', ?_, ?_⟩
    · simpa [h0', c] using r2
    · simpa [h0', c] using r1
  have hli : LinearIndependent ℝ b := Fintype.linearIndependent_iff.2 fun t ht => by
    obtain ⟨h0, h1, h2⟩ := hsolve t fun j => by rw [ht]; simp [formInner]
    have h3 : t 3 = 0 := by
      simpa [hb, Fin.sum_univ_four, h0, h1, h2, hne0] using ht
    intro k
    fin_cases k <;> assumption
  set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hB
  have hBb : ⇑B = b := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  obtain ⟨t, ht⟩ : ∃ t : Fin 4 → ℝ, ∑ k, t k • b k = A e :=
    ⟨B.repr (A e), by rw [← hBb]; exact B.sum_repr _⟩
  obtain ⟨h0, h1, h2⟩ := hsolve t fun j => by
    rw [ht, ← hA j, formInner_formAction, heθ]
  have hAe : A e = t 3 • e := by rw [← ht]; simp [hb, Fin.sum_univ_four, h0, h1, h2]
  have hdet : LinearMap.det (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) = t 3 := by
    have e' : LinearMap.toMatrix B B (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) =
        Matrix.diagonal ![1, 1, 1, t 3] := by
      ext i j
      have hj : A (b j) = (![1, 1, 1, t 3] : Fin 4 → ℝ) j • b j := by
        fin_cases j <;> simp [hb, hA, hAe]
      rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        show B j = b j from congrFun hBb j, hj, ← congrFun hBb j, _root_.map_smul, B.repr_self]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    rw [← LinearMap.det_toMatrix B, e', Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  rw [det_formAction_toIsometryEquiv] at hdet
  rw [← hdet, one_smul] at hAe
  have hfix : ∀ x, A x = x := fun x => by
    rw [← B.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.map_smul, hBb]
    congr 1
    fin_cases k <;> simp [hb, hA, hAe]
  refine IdealSphere.eq_one_of_forall_smul_eq fun η => ?_
  exact (smul_eq_iff_exists_formAction_eq _ η).2 ⟨1, one_pos, by rw [one_smul]; exact hfix _⟩

variable {H : Type*} [Group H] {σ : H →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {z : (Fin 4 → H) →₀ ℤ}

/-- A cycle has no straight volume at an action with a fixed form or a small invariant set. -/
theorem cycleVolume_eq_zero_of_det {P : Fin 4 → ℝ}
    (h : ∀ s ∈ z.support, (Matrix.of fun i => formAction (σ (s i)) P).det = 0) :
    cycleVolume σ z P = 0 :=
  Finset.sum_eq_zero fun s hs => by
    simp [straightVolume, coneSign_eq_zero_of_det_eq_zero (h s hs)]

/-- An action with a finite invariant set of ideal points gives every cycle volume zero. -/
theorem cycleVolume_eq_zero_of_finite_orbit (hσ : ∀ h, ∃ g : SL(2, ℂ), toIsometryEquiv g = σ h)
    (hz : IsBarCycle z) {S : Set IdealSphere} (hfin : S.Finite) (hne : S.Nonempty)
    (hS : ∀ h, ∀ η ∈ S, σ h • η ∈ S) {P : Fin 4 → ℝ} (hP : IsConeForm P) :
    cycleVolume σ z P = 0 := by
  classical
  by_cases hsmall : hfin.toFinset.card < 3
  · obtain ⟨θ, hθ⟩ := hne
    rw [cycleVolume_eq hσ hz hP θ.isConeForm]
    refine cycleVolume_eq_zero_of_det fun s _ => ?_
    obtain ⟨a, -, b, -, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin 4))) (t := hfin.toFinset) (f := fun i => σ (s i) • θ)
      (by simpa using hsmall.trans (by norm_num))
      (fun i _ => hfin.mem_toFinset.2 (hS _ _ hθ))
    have he' := congrArg Subtype.val he
    simp only [IdealSphere.coe_smul] at he'
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨Pi.single a (2 / formTrace (formAction (σ (s a)) θ.1)) -
      Pi.single b (2 / formTrace (formAction (σ (s b)) θ.1)), fun h0 => ?_, ?_⟩
    · have := congrFun h0 a
      simp [hab, (IdealSphere.formTrace_formAction_pos (σ (s a)) θ).ne'] at this
    · rw [Matrix.sub_vecMul, Matrix.single_vecMul, Matrix.single_vecMul]
      exact sub_eq_zero.2 he'
  · obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (s := hfin.toFinset) (not_lt.1 hsmall)
    set θ : Fin 3 → IdealSphere := fun i => (t.equivFinOfCardEq htc).symm i with hθ
    have hθS : ∀ i, θ i ∈ S := fun i => hfin.mem_toFinset.1 (hts (Subtype.prop _))
    have : Finite S := hfin.to_subtype
    have himage : Finite σ.range := by
      refine Finite.of_injective (fun e : σ.range => fun i : Fin 3 => (⟨e.1 • θ i, by
        obtain ⟨h, hh⟩ := e.2
        rw [← hh]
        exact hS h _ (hθS i)⟩ : S)) fun e e' he => ?_
      obtain ⟨h, hh⟩ := e.2
      obtain ⟨h', hh'⟩ := e'.2
      obtain ⟨g, hg⟩ := hσ (h'⁻¹ * h)
      have hfix : toIsometryEquiv g = 1 := toIsometryEquiv_eq_one_of_fixed
        (θ := θ) (fun i j hij => (t.equivFinOfCardEq htc).symm.injective (Subtype.ext hij))
        fun i => by
          have := congrArg Subtype.val (congrFun he i)
          simp only at this
          rw [hg, map_mul, map_inv, hh, hh', mul_smul, this, inv_smul_smul]
      rw [hg, map_mul, map_inv, inv_mul_eq_one, hh, hh'] at hfix
      exact Subtype.ext hfix.symm
    have := Fintype.ofFinite σ.range
    set Q := ∑ e : σ.range, formAction e.1 (lorentzPoint default) with hQ
    have hQt : Q ∈ timelike := by
      have hmem : ∀ e : σ.range, formAction e.1 (lorentzPoint default) ∈ timelike := fun e => by
        rw [formAction_lorentzPoint]
        exact lorentzPoint_timelike _
      have hcard : (0 : ℝ) < Fintype.card σ.range := Nat.cast_pos.2 Fintype.card_pos
      have := convex_timelike.sum_mem (t := Finset.univ)
        (w := fun _ => (Fintype.card σ.range : ℝ)⁻¹)
        (fun _ _ => inv_nonneg.2 hcard.le) (by simp [hcard.ne']) fun e _ => hmem e
      rw [← Finset.smul_sum] at this
      have := smul_mem_timelike this hcard
      rwa [smul_smul, mul_inv_cancel₀ hcard.ne', one_smul, ← hQ] at this
    rw [cycleVolume_eq hσ hz hP (isConeForm_of_timelike hQt)]
    have hQfix : ∀ h, formAction (σ h) Q = Q := fun h => by
      rw [hQ, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft (⟨σ h, h, rfl⟩ : σ.range)) _ _ fun e => ?_
      simp [map_mul]
    refine cycleVolume_eq_zero_of_det fun s _ => ?_
    exact Matrix.det_zero_of_row_eq (show (0 : Fin 4) ≠ 1 by decide)
      ((hQfix _).trans (hQfix _).symm)

end Canon.UpperHalfSpace3

end
