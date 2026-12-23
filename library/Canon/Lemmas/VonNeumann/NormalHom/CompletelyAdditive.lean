import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.Lemmas.VonNeumann.NormalHom.SupProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Completely additive representations are normal

A representation of a von Neumann algebra that turns suprema of orthogonal families of projections
into strong sums is normal. In particular a star-algebra isomorphism between von Neumann algebras
is normal.

For a vector `η` of the representation, a maximal orthogonal family of projections `q` on which
the functional `x ↦ ⟪η, θ x η⟫` cut by `q` is weakly continuous sums to the identity; each nonzero
projection has such a subprojection by comparison with a vector functional.

## Main results

* `VonNeumannAlgebra.exists_family_norm_apply_le`: local domination by vectors of the defining
  space, valid for every representation.
* `VonNeumannAlgebra.exists_intertwiner_of_norm_apply_le`: domination gives an intertwiner.
* `VonNeumannAlgebra.isNormalMap_of_isCompletelyAdditive`: completely additive implies normal.
* `VonNeumannAlgebra.isNormalMap_of_bijective`: isomorphisms are normal.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

attribute [local instance 10000] Algebra.toModule

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- The squared norm of the image of a vector under a projection. -/
private theorem norm_sq_projection {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {p : E →L[ℂ] E} (hp : IsStarProjection p) (v : E) :
    (⟪v, p v⟫_ℂ).re = ‖p v‖ ^ 2 := by
  conv_lhs => rw [← hp.isIdempotentElem.eq, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hp.isSelfAdjoint.star_eq, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Complete additivity of a representation: it sends the supremum of an orthogonal family of
projections to the strong limit of the images of the partial sums. -/
def IsCompletelyAdditive (θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) : Prop :=
  ∀ (P : Set M.toStarSubalgebra) (e : M.toStarSubalgebra), (∀ p ∈ P, IsStarProjection p) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) →
    IsSupProjection (Subtype.val '' P) (e : H →L[ℂ] H) → ∀ η : K, ∀ ε > 0,
      ∃ F : Finset M.toStarSubalgebra, ↑F ⊆ P ∧ ‖θ e η - ∑ p ∈ F, θ p η‖ < ε

/-- A positive element with `a ≤ 1` under a projection is squeezed between averages of
projections under it: a functional dominating another one on those projections dominates it on
`a`. -/
private theorem le_of_forall_projection_le {q a : H →L[ℂ] H} (hq : IsStarProjection q)
    (ha : a ∈ M) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hqa : q * a = a)
    (θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (η : K) (ξ : H)
    (h : ∀ g : M.toStarSubalgebra, IsStarProjection g → q * (g : H →L[ℂ] H) = g →
      ‖θ g η‖ ^ 2 ≤ ‖(g : H →L[ℂ] H) ξ‖ ^ 2) :
    (⟪η, θ ⟨a, ha⟩ η⟫_ℂ).re ≤ (⟪ξ, a ξ⟫_ℂ).re := by
  classical
  have hMc := M.isClosed_toStarSubalgebra
  let _ : CStarAlgebra M.toStarSubalgebra := StarSubalgebra.cstarAlgebra M.toStarSubalgebra
  have has : IsSelfAdjoint a := .of_nonneg ha0
  set A : M.toStarSubalgebra := ⟨a, ha⟩
  have hA : IsSelfAdjoint A := Subtype.ext has.star_eq
  have haq : a * q = a := by
    have := congrArg star hqa
    rwa [star_mul, has.star_eq, hq.isSelfAdjoint.star_eq] at this
  have hspec : ∀ t ∈ spectrum ℝ a, 0 ≤ t ∧ t ≤ 1 := fun t ht =>
    ⟨spectrum_nonneg_of_nonneg ha0 ht, (CFC.le_one_iff (R := ℝ) a has).1 ha1 t ht⟩
  -- the layers of `a` and their support projections
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (‖ξ‖ ^ 2 / ε)
  set m : ℕ := n + 1
  let l : ℕ → ℝ → ℝ := fun k t => min 1 (max 0 ((m : ℝ) * t - k))
  have hlc : ∀ k, Continuous (l k) := fun k => by fun_prop
  let L : ℕ → M.toStarSubalgebra := fun k => cfc (l k) A
  have hL : ∀ k, (L k : H →L[ℂ] H) = cfc (l k) a := fun k =>
    M.toStarSubalgebra.subtype.map_cfc (R := ℝ) (S := ℂ) (l k) A (hlc k).continuousOn
      continuous_subtype_val hA has
  have hl0 : ∀ k t, 0 ≤ l k t := fun k t => le_min zero_le_one (le_max_left _ _)
  have hl1 : ∀ k t, l k t ≤ 1 := fun k t => min_le_left _ _
  have hsum : ∀ t, 0 ≤ t → t ≤ 1 → ∑ k ∈ Finset.range m, l k t = m * t := by
    intro t h0 h1
    have key : ∀ j : ℕ, ∑ k ∈ Finset.range j, l k t = min (m * t) j := by
      intro j
      induction j with
      | zero => simp [mul_nonneg (Nat.cast_nonneg' m) h0]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ j]
        simp only [l]
        rcases le_total ((m : ℝ) * t) j with h | h
        · rw [min_eq_left h, max_eq_left (sub_nonpos.2 h), min_eq_right zero_le_one,
            min_eq_left (h.trans (by linarith)), add_zero]
        · rw [min_eq_right h, max_eq_right (sub_nonneg.2 h)]
          rcases le_total ((m : ℝ) * t) ((j : ℝ) + 1) with h' | h'
          · rw [min_eq_right (by linarith : (m : ℝ) * t - j ≤ 1), min_eq_left h']
            ring
          · rw [min_eq_left (by linarith : (1 : ℝ) ≤ (m : ℝ) * t - j), min_eq_right h']
    rw [key, min_eq_left (mul_le_of_le_one_right (Nat.cast_nonneg' m) h1)]
  choose p hpM hp using fun k => exists_supProjection M (P := {(L k : H →L[ℂ] H)})
    (by rintro _ rfl; exact (L k).2)
  let P : ℕ → M.toStarSubalgebra := fun k => ⟨p k, hpM k⟩
  have hP : ∀ k, IsStarProjection (P k) := fun k =>
    ⟨Subtype.ext (hp k).isStarProjection.isIdempotentElem.eq,
      Subtype.ext (hp k).isStarProjection.isSelfAdjoint.star_eq⟩
  have hfixL : ∀ k, (p k) * (L k : H →L[ℂ] H) = (L k : H →L[ℂ] H) := fun k =>
    (hp k).mul_eq _ rfl
  have hLs : ∀ k, star (L k : H →L[ℂ] H) = (L k : H →L[ℂ] H) := fun k => by
    rw [hL]
    exact cfc_predicate (l k) a
  have hqL : ∀ k, q * (L k : H →L[ℂ] H) = (L k : H →L[ℂ] H) := by
    intro k
    rw [hL]
    -- the layer is below `m a`, so it lives under `q`
    set b := cfc (l k) a
    have hcomm : q * b = b * q :=
      ((show Commute a q from haq.trans hqa.symm).cfc_real (l k)).symm.eq
    have hle : b ≤ (m : ℝ) • a := by
      rw [← cfc_const_mul_id (m : ℝ) a]
      refine cfc_mono fun t ht => (min_le_right _ _).trans (max_le ?_ ?_)
      · exact mul_nonneg (Nat.cast_nonneg' m) (hspec t ht).1
      · linarith [(Nat.cast_nonneg' k : (0 : ℝ) ≤ k)]
    have h0 : (1 - q) * b * (1 - q) = 0 := by
      refine le_antisymm ?_ ?_
      · have := star_left_conjugate_le_conjugate hle (1 - q)
        rwa [hq.one_sub.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc,
          sub_mul 1 q a, one_mul, hqa, sub_self, zero_mul, smul_zero] at this
      · have := star_left_conjugate_nonneg
          (show (0 : H →L[ℂ] H) ≤ b from cfc_nonneg fun t _ => hl0 k t) (1 - q)
        rwa [hq.one_sub.isSelfAdjoint.star_eq] at this
    rw [mul_assoc, show b * (1 - q) = (1 - q) * b by rw [mul_sub, sub_mul, mul_one, one_mul, hcomm],
      ← mul_assoc, hq.one_sub.isIdempotentElem.eq, sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hqP : ∀ k, q * p k = p k := fun k =>
    (hp k).mul_eq_of_forall (by rintro _ rfl; exact hqL k)
  -- `L k` is below `p k`, and above `p (k + 1)`
  have hub : ∀ k, ∀ v : H, (⟪v, (L k : H →L[ℂ] H) v⟫_ℂ).re ≤ ‖p k v‖ ^ 2 := by
    intro k v
    have h1 : ⟪v, (L k : H →L[ℂ] H) v⟫_ℂ = ⟪p k v, (L k : H →L[ℂ] H) (p k v)⟫_ℂ := by
      have hps := (hp k).isStarProjection.isSelfAdjoint.star_eq
      have h2 : (L k : H →L[ℂ] H) = p k * (L k : H →L[ℂ] H) * p k := by
        rw [hfixL]
        have := congrArg star (hfixL k)
        rw [star_mul, hps, hLs] at this
        exact this.symm
      conv_lhs => rw [h2, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hps]
    rw [h1, sq]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (((L k : H →L[ℂ] H).le_opNorm _).trans ?_) (norm_nonneg _)))
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [hL]
    exact norm_cfc_le zero_le_one fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hl0 k t)]
      exact hl1 k t
  have hlb : ∀ k, ∀ v : H, ‖p (k + 1) v‖ ^ 2 ≤ (⟪v, (L k : H →L[ℂ] H) v⟫_ℂ).re := by
    intro k v
    set Q := p (k + 1)
    have hQs := (hp (k + 1)).isStarProjection.isSelfAdjoint.star_eq
    have hfix : (L k : H →L[ℂ] H) * Q = Q := (hp (k + 1)).mul_eq_of_forall <| by
      rintro _ rfl
      rw [hL, hL, ← cfc_mul (l k) (l (k + 1)) a (hlc k).continuousOn (hlc _).continuousOn]
      refine cfc_congr fun t _ => ?_
      simp only [l]
      rw [Nat.cast_succ k]
      rcases le_total ((m : ℝ) * t) ((k : ℝ) + 1) with h | h
      · rw [max_eq_left (a := (0 : ℝ)) (b := (m : ℝ) * t - (k + 1)) (by linarith),
          min_eq_right zero_le_one, mul_zero]
      · rw [min_eq_left (le_max_of_le_right (by linarith : (1 : ℝ) ≤ (m : ℝ) * t - k)), one_mul]
    have hfix' : Q * (L k : H →L[ℂ] H) = Q := by
      have := congrArg star hfix
      rwa [star_mul, hQs, hLs] at this
    have h1 : (L k : H →L[ℂ] H) - Q = star (1 - Q) * (L k : H →L[ℂ] H) * (1 - Q) := by
      rw [star_sub, star_one, hQs]
      have h0 : (1 - Q) * (L k : H →L[ℂ] H) = (L k : H →L[ℂ] H) - Q := by
        rw [sub_mul, one_mul, hfix']
      have hQQ : Q * Q = Q := (hp (k + 1)).isStarProjection.isIdempotentElem.eq
      rw [h0, mul_sub, mul_one, sub_mul, hfix, hQQ, sub_self, sub_zero]
    have h2 : 0 ≤ (L k : H →L[ℂ] H) - Q := h1 ▸ star_left_conjugate_nonneg
      (hL k ▸ cfc_nonneg fun t _ => hl0 k t) _
    have h3 := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 h2).re_inner_nonneg_left v
    rw [sub_apply, inner_sub_left, map_sub, sub_nonneg] at h3
    rw [← norm_sq_projection (hp (k + 1)).isStarProjection v, ← inner_conj_symm v (Q v),
      ← inner_conj_symm v ((L k : H →L[ℂ] H) v), Complex.conj_re, Complex.conj_re]
    exact h3
  have hθ : ∀ k, (⟪η, θ (L k) η⟫_ℂ).re ≤ ‖θ (P k) η‖ ^ 2 := by
    intro k
    have hPθ := (hP k).map θ
    have h1 : θ (L k) = θ (P k) * θ (L k) * θ (P k) := by
      rw [← map_mul, ← map_mul]
      refine congrArg θ (Subtype.ext ?_)
      show (L k : H →L[ℂ] H) = p k * (L k : H →L[ℂ] H) * p k
      rw [hfixL]
      have := congrArg star (hfixL k)
      rw [star_mul, (hp k).isStarProjection.isSelfAdjoint.star_eq, hLs] at this
      exact this.symm
    rw [h1, mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hPθ.isSelfAdjoint.star_eq, sq]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (((θ (L k)).le_opNorm _).trans ?_) (norm_nonneg _)))
    refine mul_le_of_le_one_left (norm_nonneg _) ((norm_starAlgHom_le θ _).trans ?_)
    rw [hL]
    exact norm_cfc_le zero_le_one fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hl0 k t)]
      exact hl1 k t
  have hAsum : (m : ℝ) • A = ∑ k ∈ Finset.range m, L k := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hL]
    rw [← cfc_sum (fun k t => l k t) a (Finset.range m) fun k _ => (hlc k).continuousOn]
    show (m : ℝ) • a = _
    rw [← cfc_const_mul_id (m : ℝ) a]
    exact cfc_congr fun t ht => by rw [Finset.sum_apply, hsum t (hspec t ht).1 (hspec t ht).2]
  have e1 : (m : ℝ) * (⟪η, θ A η⟫_ℂ).re = ∑ k ∈ Finset.range m, (⟪η, θ (L k) η⟫_ℂ).re := by
    rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← map_sum, ← hAsum, ← Complex.coe_smul,
      map_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  have e2 : (m : ℝ) * (⟪ξ, a ξ⟫_ℂ).re =
      ∑ k ∈ Finset.range m, (⟪ξ, (L k : H →L[ℂ] H) ξ⟫_ℂ).re := by
    rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← AddSubmonoidClass.coe_finsetSum, ← hAsum]
    show _ = (⟪ξ, ((m : ℝ) • a) ξ⟫_ℂ).re
    rw [← Complex.coe_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  have e3 : ∑ k ∈ Finset.range m, ‖p k ξ‖ ^ 2 ≤ (m : ℝ) * (⟪ξ, a ξ⟫_ℂ).re + ‖ξ‖ ^ 2 := by
    rw [show m = n + 1 from rfl, Finset.sum_range_succ', e2,
      Finset.sum_range_succ (fun k => (⟪ξ, (L k : H →L[ℂ] H) ξ⟫_ℂ).re)]
    have h0 : ‖p 0 ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (((p 0).le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg _)
        (IsStarProjection.norm_le _ (hp 0).isStarProjection))) 2
    have hn0 : 0 ≤ (⟪ξ, (L n : H →L[ℂ] H) ξ⟫_ℂ).re := (sq_nonneg _).trans (hlb n ξ)
    linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => hlb k ξ]
  have e4 : (m : ℝ) * (⟪η, θ A η⟫_ℂ).re ≤ (m : ℝ) * (⟪ξ, a ξ⟫_ℂ).re + ‖ξ‖ ^ 2 := by
    rw [e1]
    exact (Finset.sum_le_sum fun k _ => (hθ k).trans (h (P k) (hP k) (hqP k))).trans e3
  have hm : (n : ℝ) < m := by simp [m]
  rw [div_lt_iff₀ hε] at hn
  nlinarith

/-- Below every nonzero projection there is one on which the vector `η` of a representation is
dominated by a vector of the defining space. -/
theorem exists_projection_norm_apply_le (θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (η : K) {p : M.toStarSubalgebra} (hp : IsStarProjection p)
    (hp0 : p ≠ 0) : ∃ q : M.toStarSubalgebra, IsStarProjection q ∧ q ≠ 0 ∧ p * q = q ∧
      ∃ v : H, ∀ x, ‖θ (x * q) η‖ ≤ ‖(x : H →L[ℂ] H) v‖ := by
  classical
  have hpH : IsStarProjection (p : H →L[ℂ] H) :=
    ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint.star_eq⟩
  -- a vector functional that is larger at `p`
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ‖θ p η‖ < ‖(p : H →L[ℂ] H) ξ‖ := by
    obtain ⟨u, hu⟩ : ∃ u, (p : H →L[ℂ] H) u ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hp0 (Subtype.ext (ContinuousLinearMap.ext hc))
    refine ⟨(((‖θ p η‖ + 1) / ‖(p : H →L[ℂ] H) u‖ : ℝ) : ℂ) • u, ?_⟩
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
    linarith
  -- a maximal family where the inequality fails
  let R : (H →L[ℂ] H) → Prop := fun g => ∃ hg : g ∈ M, (p : H →L[ℂ] H) * g = g ∧
    ‖g ξ‖ ^ 2 ≤ ‖θ ⟨g, hg⟩ η‖ ^ 2
  obtain ⟨S, hS, horth, hmax⟩ := exists_isStarProjection_maximal R
  obtain ⟨e, heM, he⟩ := exists_supProjection M (P := S) fun g hg => (hS g hg).2.choose
  let E : M.toStarSubalgebra := ⟨e, heM⟩
  have hEp : IsStarProjection E :=
    ⟨Subtype.ext he.isStarProjection.isIdempotentElem.eq,
      Subtype.ext he.isStarProjection.isSelfAdjoint.star_eq⟩
  have hpe : p * E = E :=
    Subtype.ext (he.mul_eq_of_forall fun g hg => (hS g hg).2.choose_spec.1)
  have hle : ‖(E : H →L[ℂ] H) ξ‖ ^ 2 ≤ ‖θ E η‖ ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcont : Continuous fun v : H => ‖v‖ ^ 2 := by fun_prop
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuous_iff.1 hcont (e ξ) ε hε
    obtain ⟨F, hFS, hF⟩ := exists_finset_norm_apply_sub_sum_lt he (fun g hg => (hS g hg).1)
      horth ξ hδ
    have hd := hδε ((∑ g ∈ F, g) ξ) (by
      rw [dist_eq_norm, norm_sub_rev]; exact hF F hFS subset_rfl)
    rw [Real.dist_eq] at hd
    -- the sum, as an element of `M`
    have hsumM : ∀ g ∈ F, g ∈ M := fun g hg => (hS g (hFS hg)).2.choose
    set Q : M.toStarSubalgebra := ⟨∑ g ∈ F, g, sum_mem hsumM⟩
    have hQ := isStarProjection_sum (F := F) (fun g hg => (hS g (hFS hg)).1)
      fun g hg g' hg' => horth g (hFS hg) g' (hFS hg')
    have hQp : IsStarProjection Q :=
      ⟨Subtype.ext hQ.1.isIdempotentElem.eq, Subtype.ext hQ.1.isSelfAdjoint.star_eq⟩
    have hsum1 : ‖(∑ g ∈ F, g) ξ‖ ^ 2 = ∑ g ∈ F, ‖g ξ‖ ^ 2 := by
      rw [← norm_sq_projection hQ.1, sum_apply, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun g hg => norm_sq_projection (hS g (hFS hg)).1 ξ
    have hQeq : Q = ∑ g ∈ F.attach, (⟨g.1, hsumM g.1 g.2⟩ : M.toStarSubalgebra) := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (Finset.sum_attach F (fun g => g)).symm
    have hsum2 : ‖θ Q η‖ ^ 2 = ∑ g ∈ F.attach, ‖θ ⟨g.1, hsumM g.1 g.2⟩ η‖ ^ 2 := by
      rw [← norm_sq_projection (hQp.map θ), hQeq, map_sum, sum_apply, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun g _ => norm_sq_projection (IsStarProjection.map
        ⟨Subtype.ext (hS g.1 (hFS g.2)).1.isIdempotentElem.eq,
          Subtype.ext (hS g.1 (hFS g.2)).1.isSelfAdjoint.star_eq⟩ θ) η
    have hQE : θ Q = θ Q * θ E := by
      rw [← map_mul]
      refine congrArg θ (Subtype.ext ?_)
      have h1 := congrArg star (he.mul_sum_eq hFS)
      rw [star_mul, he.isStarProjection.isSelfAdjoint.star_eq, hQ.1.isSelfAdjoint.star_eq] at h1
      exact h1.symm
    have hQle : ‖θ Q η‖ ^ 2 ≤ ‖θ E η‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hQE, mul_apply_eq_comp]
      exact ((θ Q).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (IsStarProjection.norm_le _ (hQp.map θ)))
    have hcmp : ‖(∑ g ∈ F, g) ξ‖ ^ 2 ≤ ‖θ Q η‖ ^ 2 := by
      rw [hsum1, hsum2, ← Finset.sum_attach F fun g => ‖g ξ‖ ^ 2]
      exact Finset.sum_le_sum fun g _ => (hS g.1 (hFS g.2)).2.choose_spec.2
    have := (abs_lt.1 hd).1
    show ‖e ξ‖ ^ 2 ≤ _
    linarith
  have hne : E ≠ p := fun hEp' => by
    rw [hEp'] at hle
    nlinarith [norm_nonneg (θ p η)]
  have hqp : IsStarProjection (p - E) := hEp.sub_of_mul_eq_right hp hpe
  refine ⟨p - E, hqp, sub_ne_zero.2 hne.symm,
    by rw [mul_sub, hp.isIdempotentElem.eq, hpe], ?_⟩
  set q : M.toStarSubalgebra := p - E
  have hqH : IsStarProjection (q : H →L[ℂ] H) :=
    ⟨congrArg Subtype.val hqp.isIdempotentElem.eq, congrArg Subtype.val hqp.isSelfAdjoint.star_eq⟩
  have hdom : ∀ g : M.toStarSubalgebra, IsStarProjection g →
      (q : H →L[ℂ] H) * (g : H →L[ℂ] H) = g → ‖θ g η‖ ^ 2 ≤ ‖(g : H →L[ℂ] H) ξ‖ ^ 2 := by
    intro g hg hqg
    by_contra hlt
    rw [not_le] at hlt
    have hgq : q * g = g := Subtype.ext hqg
    have hpg : p * g = g := by
      rw [← hgq, ← mul_assoc, mul_sub, hp.isIdempotentElem.eq, hpe]
    have hEg : g * E = 0 := by
      have h1 : E * g = 0 := by
        have h2 : q * g = g := hgq
        rw [sub_mul, hpg, sub_eq_self] at h2
        exact h2
      have := congrArg star h1
      rwa [star_mul, star_zero, hg.isSelfAdjoint.star_eq, hEp.isSelfAdjoint.star_eq] at this
    have hg0 : (g : H →L[ℂ] H) = 0 := by
      refine hmax g ⟨congrArg Subtype.val hg.isIdempotentElem.eq,
        congrArg Subtype.val hg.isSelfAdjoint.star_eq⟩ ⟨g.2, congrArg Subtype.val hpg, hlt.le⟩
        fun s hs => ?_
      rw [← he.mul_eq s hs, ← mul_assoc,
        show (g : H →L[ℂ] H) * e = 0 from congrArg Subtype.val hEg, zero_mul]
    rw [show g = 0 from Subtype.ext hg0] at hlt
    simp at hlt
  -- the vector `η` cut by `q` is dominated by the vector `q ξ`
  set v := (q : H →L[ℂ] H) ξ
  refine ⟨v, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set y : M.toStarSubalgebra := x * q
  set c : ℝ := ‖(x : H →L[ℂ] H)‖
  have hc : 0 < c := norm_pos_iff.2 fun h => hx (Subtype.ext h)
  set a : M.toStarSubalgebra := ((c : ℂ)⁻¹ • y)
  have hqq : q * q = q := hqp.isIdempotentElem.eq
  have haq : q * (star a * a) = star a * a := by
    simp only [a, y, star_smul, star_mul, hqp.isSelfAdjoint.star_eq, smul_mul_assoc,
      mul_smul_comm]
    simp only [← mul_assoc, hqq]
  have han : ‖(a : H →L[ℂ] H)‖ ≤ 1 := by
    show ‖(c : ℂ)⁻¹ • ((x : H →L[ℂ] H) * (q : H →L[ℂ] H))‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      inv_mul_le_iff₀ hc, mul_one]
    exact (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (IsStarProjection.norm_le _ hqH))
  have ha1 : star (a : H →L[ℂ] H) * (a : H →L[ℂ] H) ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _),
      CStarRing.norm_star_mul_self]
    exact mul_le_one₀ han (norm_nonneg _) han
  have hle' := le_of_forall_projection_le hqH (star a * a).2 (star_mul_self_nonneg _) ha1
    (congrArg Subtype.val haq) θ η ξ hdom
  have e1 : (⟪η, θ (star a * a) η⟫_ℂ).re = ‖θ a η‖ ^ 2 := by
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have e2 : (⟪ξ, ((star a * a : M.toStarSubalgebra) : H →L[ℂ] H) ξ⟫_ℂ).re =
      ‖(a : H →L[ℂ] H) ξ‖ ^ 2 := by
    show (⟪ξ, (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) ξ⟫_ℂ).re = _
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [show (⟨_, (star a * a).2⟩ : M.toStarSubalgebra) = star a * a from rfl, e1, e2] at hle'
  have hle2 : ‖θ a η‖ ≤ ‖(a : H →L[ℂ] H) ξ‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle'
  rw [map_smul, smul_apply, norm_smul] at hle2
  change ‖(c : ℂ)⁻¹‖ * ‖θ y η‖ ≤ ‖(c : ℂ)⁻¹ • ((x : H →L[ℂ] H) v)‖ at hle2
  rw [norm_smul] at hle2
  exact le_of_mul_le_mul_left hle2
    (norm_pos_iff.2 (inv_ne_zero (Complex.ofReal_ne_zero.2 hc.ne')))

/-- A vector dominated by a vector of the defining space is its image under an intertwiner. -/
theorem exists_intertwiner_of_norm_apply_le (θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) {v : H}
    {w : K} (h : ∀ x : M.toStarSubalgebra, ‖θ x w‖ ≤ ‖(x : H →L[ℂ] H) v‖) :
    ∃ T : H →L[ℂ] K, T v = w ∧
      ∀ x : M.toStarSubalgebra, T ∘L (x : H →L[ℂ] H) = θ x ∘L T := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := M.toStarSubalgebra
  let W := Bicommutant.orbitClosure S v
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let L : M.toStarSubalgebra →ₗ[ℂ] W :=
    { toFun := fun x => ⟨(x : H →L[ℂ] H) v, Bicommutant.apply_mem_orbitClosure S v x.2⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hL : DenseRange L := by
    intro z
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨a, ha, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 z.2 ε hε
    exact ⟨L ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hd⟩
  let f : M.toStarSubalgebra →ₗ[ℂ] K :=
    { toFun := fun x => θ x w
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hb : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖L x‖ := ⟨1, fun x => (h x).trans_eq (one_mul _).symm⟩
  refine ⟨f.extendOfNorm L ∘L W.orthogonalProjectionOnto, ?_, fun x => ?_⟩
  · rw [ContinuousLinearMap.comp_apply]
    have hv : W.orthogonalProjectionOnto v = L 1 := by
      refine Subtype.ext ?_
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.2 (Bicommutant.self_mem_orbitClosure S v)]
      rfl
    rw [hv, LinearMap.extendOfNorm_eq hL hb]
    show θ 1 w = w
    rw [map_one]
    rfl
  · have hP : Commute (x : H →L[ℂ] H) W.starProjection :=
      Bicommutant.starProjection_orbitClosure_mem_centralizer S v _ x.2
    refine ContinuousLinearMap.ext fun u => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hmem : ∀ z : W, (x : H →L[ℂ] H) z ∈ W := fun z => by
      rw [← Submodule.starProjection_eq_self_iff, ← mul_apply_eq_comp, ← hP.eq, mul_apply_eq_comp,
        Submodule.starProjection_eq_self_iff.2 z.2]
    let xW : W →L[ℂ] W := ((x : H →L[ℂ] H) ∘L W.subtypeL).codRestrict W hmem
    have hu : W.orthogonalProjectionOnto ((x : H →L[ℂ] H) u) =
        xW (W.orthogonalProjectionOnto u) := by
      refine Subtype.ext ?_
      show (W.orthogonalProjectionOnto ((x : H →L[ℂ] H) u) : H) =
        (x : H →L[ℂ] H) (W.orthogonalProjectionOnto u : H)
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
      exact (congrArg (fun T : H →L[ℂ] H => T u) hP.eq).symm
    rw [hu]
    refine hL.induction_on (p := fun z => f.extendOfNorm L (xW z) = θ x (f.extendOfNorm L z))
      (W.orthogonalProjectionOnto u) (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
    have hy : xW (L y) = L (x * y) := Subtype.ext rfl
    rw [hy, LinearMap.extendOfNorm_eq hL hb, LinearMap.extendOfNorm_eq hL hb]
    show θ (x * y) w = θ x (θ y w)
    rw [map_mul, mul_apply_eq_comp]

/-- Every vector of a representation has an orthogonal family of projections with supremum one on
each of which it is dominated by a vector of the defining space. -/
theorem exists_family_norm_apply_le (θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (η : K) :
    ∃ P : Set M.toStarSubalgebra, (∀ p ∈ P, IsStarProjection p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) ∧
      IsSupProjection (Subtype.val '' P) (1 : H →L[ℂ] H) ∧
      ∀ p ∈ P, ∃ v : H, ∀ x, ‖θ (x * p) η‖ ≤ ‖(x : H →L[ℂ] H) v‖ := by
  let R : (H →L[ℂ] H) → Prop := fun g => ∃ hg : g ∈ M, ∃ v : H, ∀ y : M.toStarSubalgebra,
    ‖θ (y * ⟨g, hg⟩) η‖ ≤ ‖(y : H →L[ℂ] H) v‖
  obtain ⟨S, hS, horth, hmax⟩ := exists_isStarProjection_maximal R
  let P : Set M.toStarSubalgebra := {g | (g : H →L[ℂ] H) ∈ S}
  have himg : Subtype.val '' P = S := by
    ext g
    exact ⟨fun ⟨g', hg', h⟩ => h ▸ hg', fun hg => ⟨⟨g, (hS g hg).2.choose⟩, hg, rfl⟩⟩
  refine ⟨P, fun g hg => ⟨Subtype.ext (hS _ hg).1.isIdempotentElem.eq,
    Subtype.ext (hS _ hg).1.isSelfAdjoint.star_eq⟩, fun g hg g' hg' hne =>
    Subtype.ext (horth _ hg _ hg' fun h => hne (Subtype.ext h)), ?_, fun g hg => ?_⟩
  · rw [himg]
    obtain ⟨e, heM, he⟩ := exists_supProjection M (P := S) fun g hg => (hS g hg).2.choose
    suffices h1 : e = 1 by rw [← h1]; exact he
    by_contra hne
    set E : M.toStarSubalgebra := ⟨e, heM⟩
    have hE : IsStarProjection E :=
      ⟨Subtype.ext he.isStarProjection.isIdempotentElem.eq,
        Subtype.ext he.isStarProjection.isSelfAdjoint.star_eq⟩
    obtain ⟨q, hq, hq0, hpq, v, hvw⟩ := exists_projection_norm_apply_le θ η hE.one_sub
      (sub_ne_zero.2 fun h => hne (congrArg Subtype.val h).symm)
    refine hq0 (Subtype.ext (hmax q ⟨congrArg Subtype.val hq.isIdempotentElem.eq,
      congrArg Subtype.val hq.isSelfAdjoint.star_eq⟩ ⟨q.2, v, hvw⟩ fun s hs => ?_))
    have h1 : E * q = 0 := by
      rw [sub_mul, one_mul, sub_eq_self] at hpq
      exact hpq
    have h2 : q * E = 0 := by
      have := congrArg star h1
      rwa [star_mul, star_zero, hq.isSelfAdjoint.star_eq, hE.isSelfAdjoint.star_eq] at this
    rw [← he.mul_eq s hs, ← mul_assoc,
      show (q : H →L[ℂ] H) * e = 0 from congrArg Subtype.val h2, zero_mul]
  · obtain ⟨_, v, hvb⟩ := (hS _ hg).2
    exact ⟨v, hvb⟩

/-- **A completely additive representation is normal.** -/
theorem isNormalMap_of_isCompletelyAdditive (θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hθ : IsCompletelyAdditive θ) : IsNormalMap fun x => θ x := by
  classical
  refine ⟨norm_starAlgHom_le θ, fun x hx => ?_⟩
  set l := comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y : M.toStarSubalgebra | ‖(y : H →L[ℂ] H)‖ ≤ 1}
  -- it suffices to treat the diagonal coefficients
  suffices key : ∀ η : K, Tendsto (fun y => ⟪η, θ y η⟫_ℂ) l (𝓝 ⟪η, θ x η⟫_ℂ) by
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro v w
    have hswap : ∀ u, Tendsto (fun y => ⟪θ y u, u⟫_ℂ) l (𝓝 ⟪θ x u, u⟫_ℂ) := fun u => by
      have h1 := (Complex.continuous_conj.tendsto _).comp (key u)
      simpa only [Function.comp_def, inner_conj_symm] using h1
    have h4 : Tendsto (fun y => ⟪θ y v, w⟫_ℂ) l (𝓝 ⟪θ x v, w⟫_ℂ) := by
      have pol : ∀ T : K →L[ℂ] K, ⟪T v, w⟫_ℂ = (⟪T (w + v), w + v⟫_ℂ -
          ⟪T (w - v), w - v⟫_ℂ + Complex.I * ⟪T (w + Complex.I • v), w + Complex.I • v⟫_ℂ -
          Complex.I * ⟪T (w - Complex.I • v), w - Complex.I • v⟫_ℂ) / 4 :=
        fun T => inner_map_polarization T.toLinearMap w v
      simp only [pol]
      exact ((((hswap _).sub (hswap _)).add ((hswap _).const_mul _)).sub
        ((hswap _).const_mul _)).div_const _
    have h5 := (Complex.continuous_conj.tendsto _).comp h4
    show Tendsto (fun y => ⟪w, θ y v⟫_ℂ) l (𝓝 ⟪w, θ x v⟫_ℂ)
    simpa only [Function.comp_def, inner_conj_symm] using h5
  intro η
  obtain ⟨P, hP, horth, hsup, hdom⟩ := exists_family_norm_apply_le θ η
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (3 * (‖η‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨F, hFP, hF⟩ := hθ P 1 hP horth hsup η δ hδ
  set Q := ∑ g ∈ F, g
  have hQη : θ Q η = ∑ g ∈ F, θ g η := by rw [map_sum, sum_apply]
  have htail : ∀ y : M.toStarSubalgebra, ‖(y : H →L[ℂ] H)‖ ≤ 1 →
      ‖⟪η, θ y η⟫_ℂ - ⟪η, θ (y * Q) η⟫_ℂ‖ ≤ ε / 3 := by
    intro y hy
    rw [← inner_sub_right, map_mul, mul_apply_eq_comp, ← map_sub (θ y), hQη]
    rw [map_one, one_apply_eq_self] at hF
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖η‖ * ‖θ y (η - ∑ g ∈ F, θ g η)‖ ≤ ‖η‖ * (1 * δ) := by
          refine mul_le_mul_of_nonneg_left (((θ y).le_opNorm _).trans ?_) (norm_nonneg _)
          exact mul_le_mul ((norm_starAlgHom_le θ y).trans hy) hF.le (norm_nonneg _) zero_le_one
      _ ≤ ε / 3 := by
        rw [one_mul, show ε / 3 = (‖η‖ + 1) * δ by simp only [δ]; field_simp]
        exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  have hcont : Tendsto (fun y => ⟪η, θ (y * Q) η⟫_ℂ) l (𝓝 ⟪η, θ (x * Q) η⟫_ℂ) := by
    simp only [Q, Finset.mul_sum, map_sum, sum_apply, inner_sum]
    refine tendsto_finsetSum _ fun g hg => ?_
    obtain ⟨v, hv⟩ := hdom g (hFP hg)
    obtain ⟨T, hTv, hT⟩ := exists_intertwiner_of_norm_apply_le θ (v := v) (w := θ g η)
      fun y => by rw [← mul_apply_eq_comp, ← map_mul]; exact hv y
    have hvw : ∀ y : M.toStarSubalgebra,
        ⟪η, θ (y * g) η⟫_ℂ = ⟪T.adjoint η, (y : H →L[ℂ] H) v⟫_ℂ := fun y => by
      rw [map_mul, mul_apply_eq_comp, ← hTv, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun u => ⟪η, u⟫_ℂ) (congrArg (fun R : H →L[ℂ] K => R v) (hT y)).symm
    simp only [hvw]
    exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      ((isNormalMap_subtype M).2 x hx) v (T.adjoint η)
  filter_upwards [Metric.tendsto_nhds.1 hcont (ε / 3) (by positivity),
    mem_inf_of_right (mem_principal.2 fun y (hy : ‖(y : H →L[ℂ] H)‖ ≤ 1) => hy)] with y hy hy1
  rw [dist_eq_norm] at hy ⊢
  calc ‖⟪η, θ y η⟫_ℂ - ⟪η, θ x η⟫_ℂ‖
      = ‖(⟪η, θ y η⟫_ℂ - ⟪η, θ (y * Q) η⟫_ℂ) + (⟪η, θ (y * Q) η⟫_ℂ - ⟪η, θ (x * Q) η⟫_ℂ)
          - (⟪η, θ x η⟫_ℂ - ⟪η, θ (x * Q) η⟫_ℂ)‖ := by
        rw [sub_add_sub_cancel, sub_sub_sub_cancel_right]
    _ ≤ ‖⟪η, θ y η⟫_ℂ - ⟪η, θ (y * Q) η⟫_ℂ‖ + ‖⟪η, θ (y * Q) η⟫_ℂ - ⟪η, θ (x * Q) η⟫_ℂ‖
          + ‖⟪η, θ x η⟫_ℂ - ⟪η, θ (x * Q) η⟫_ℂ‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith [htail y hy1, htail x hx]

/-- An isomorphism onto a von Neumann algebra is completely additive. -/
theorem isCompletelyAdditive_of_bijective (f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (hf : Function.Bijective f) :
    IsCompletelyAdditive (N.toStarSubalgebra.subtype.comp f) := by
  classical
  intro P e hP horth he η ε hε
  set P' : Set (K →L[ℂ] K) := (fun g => (f g : K →L[ℂ] K)) '' P
  have hproj : ∀ g ∈ P', IsStarProjection g := by
    rintro _ ⟨g, hg, rfl⟩
    exact ((hP g hg).map f).map N.toStarSubalgebra.subtype
  have horth' : ∀ g ∈ P', ∀ g' ∈ P', g ≠ g' → g * g' = 0 := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ hne
    rw [← MulMemClass.coe_mul, ← map_mul, horth g hg g' hg' fun h => hne (by rw [h]), map_zero]
    rfl
  obtain ⟨e', he'N, he'⟩ := exists_supProjection N (P := P') (by rintro _ ⟨g, -, rfl⟩; exact (f g).2)
  obtain ⟨d, hd⟩ := hf.2 ⟨e', he'N⟩
  have hee : f e = ⟨e', he'N⟩ := by
    have h1 : (f e : K →L[ℂ] K) * e' = e' := he'.mul_eq_of_forall <| by
      rintro _ ⟨g, hg, rfl⟩
      rw [← MulMemClass.coe_mul, ← map_mul,
        show e * g = g from Subtype.ext (he.mul_eq _ ⟨g, hg, rfl⟩)]
    have h2 : d * e = e := Subtype.ext <| he.mul_eq_of_forall <| by
      rintro _ ⟨g, hg, rfl⟩
      refine congrArg Subtype.val (hf.1 (a₁ := d * g) (a₂ := g) ?_)
      rw [map_mul, hd]
      exact Subtype.ext (he'.mul_eq _ ⟨g, hg, rfl⟩)
    have h3 : e' * (f e : K →L[ℂ] K) = f e := by
      have h := congrArg f h2
      rw [map_mul, hd] at h
      exact congrArg Subtype.val h
    refine Subtype.ext ?_
    have hes : star (f e : K →L[ℂ] K) = f e := by
      have h0 : star e = e := Subtype.ext he.isStarProjection.isSelfAdjoint.star_eq
      rw [← StarMemClass.coe_star, ← map_star, h0]
    have h4 := congrArg star h3
    rw [star_mul, hes, he'.isStarProjection.isSelfAdjoint.star_eq, h1] at h4
    exact h4.symm
  obtain ⟨G, hGP, hG⟩ := exists_finset_norm_apply_sub_sum_lt he' hproj horth' η hε
  obtain ⟨F, hFP, hFG⟩ : ∃ F : Finset M.toStarSubalgebra, ↑F ⊆ P ∧
      F.image (fun g => (f g : K →L[ℂ] K)) = G := Finset.subset_set_image_iff.1 hGP
  refine ⟨F, hFP, ?_⟩
  have h := hG G hGP subset_rfl
  rw [← hFG, Finset.sum_image (fun a _ b _ hab => hf.1 (Subtype.ext hab)), sum_apply] at h
  show ‖(f e : K →L[ℂ] K) η - ∑ g ∈ F, (f g : K →L[ℂ] K) η‖ < ε
  rw [hee]
  exact h

/-- **A star-algebra isomorphism of von Neumann algebras is normal.** -/
theorem isNormalMap_of_bijective (f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (hf : Function.Bijective f) : IsNormalMap fun x => (f x : K →L[ℂ] K) :=
  isNormalMap_of_isCompletelyAdditive (N.toStarSubalgebra.subtype.comp f)
    (isCompletelyAdditive_of_bijective f hf)

/-- The normal homomorphism of a star-algebra isomorphism of von Neumann algebras. -/
def NormalStarAlgHom.ofEquiv (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) :
    NormalStarAlgHom M N :=
  ⟨e.toStarAlgHom, isNormalMap_of_bijective e.toStarAlgHom e.bijective⟩

end VonNeumannAlgebra
