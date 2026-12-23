import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FiniteCovolumeGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.OrbitMeasure
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The Margulis lemma

In a uniformizing group of Poincaré extensions, two elements that move some point by less than a
constant commute. Near the identity of `SL(2, ℂ)` a commutator with a fixed element halves the
distance to the identity, so by discreteness the iterated commutators become trivial, and an
element whose conjugate of another one commutes with that one commutes with it. Elements that
move a point a little have powers of bounded order near the identity, and commuting is transitive.

## Main results

* `Canon.IsUniformizingGroup.isOrientableManifold_of_lift`
* `Canon.IsUniformizingGroup.commute_of_commute_conj`
* `Canon.IsUniformizingGroup.exists_pos_commute_of_norm_sub_one_lt`
* `Canon.IsUniformizingGroup.exists_pos_commute_of_dist_lt`
-/

noncomputable section

open Set Topology Filter
open scoped MatrixGroups Matrix.Norms.Operator

namespace Canon

open UpperHalfSpace3

variable {G : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

namespace UpperHalfSpace3

/-- An upper triangular matrix conjugates a translation to a translation. -/
theorem conj_translationMatrix_of_triangular {B : SL(2, ℂ)} (h10 : B 1 0 = 0) (w : ℂ) :
    B * translationMatrix w * B⁻¹ = translationMatrix (B 0 0 ^ 2 * w) := by
  have hd := B.det_coe
  rw [Matrix.det_fin_two, h10] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, translationMatrix_coe, Matrix.mul_apply,
      Fin.sum_univ_two, h10] <;> grind

/-- The inverse of a matrix that is close to the identity is bounded. -/
theorem norm_inv_le_two {A : SL(2, ℂ)} (h : ‖A.1 - 1‖ ≤ 1 / 2) : ‖(A⁻¹).1‖ ≤ 2 := by
  have h1 : (A⁻¹).1 = 1 - (A.1 - 1) * (A⁻¹).1 := by
    rw [sub_mul, one_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, sub_sub_cancel]
  have h2 : ‖(A⁻¹).1‖ ≤ 1 + 1 / 2 * ‖(A⁻¹).1‖ := calc
    ‖(A⁻¹).1‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖(A.1 - 1) * (A⁻¹).1‖ :=
      (congrArg norm h1).trans_le (norm_sub_le _ _)
    _ ≤ 1 + ‖A.1 - 1‖ * ‖(A⁻¹).1‖ := by
      rw [norm_one]
      exact add_le_add_right (norm_mul_le _ _) 1
    _ ≤ 1 + 1 / 2 * ‖(A⁻¹).1‖ := by gcongr
  linarith

/-- Near the identity the commutator with a fixed matrix halves the distance to the identity. -/
theorem norm_commutator_sub_one_le {A B : SL(2, ℂ)} (hA : ‖A.1 - 1‖ ≤ 1 / 16)
    (hB : ‖B.1 - 1‖ ≤ 1 / 2) :
    ‖(A * B * A⁻¹ * B⁻¹).1 - 1‖ ≤ ‖B.1 - 1‖ / 2 := by
  have e : (A * B * A⁻¹ * B⁻¹).1 - 1 =
      ((A.1 - 1) * (B.1 - 1) - (B.1 - 1) * (A.1 - 1)) * ((A⁻¹).1 * (B⁻¹).1) := by
    have h1 : (A * B * A⁻¹ * B⁻¹).1 = A.1 * B.1 * ((A⁻¹).1 * (B⁻¹).1) := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
    have h2 : B.1 * A.1 * ((A⁻¹).1 * (B⁻¹).1) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, show B * A * (A⁻¹ * B⁻¹) = 1 by group,
        Matrix.SpecialLinearGroup.coe_one]
    rw [h1, show (A.1 - 1) * (B.1 - 1) - (B.1 - 1) * (A.1 - 1) = A.1 * B.1 - B.1 * A.1 by
      noncomm_ring, sub_mul, h2]
  rw [e]
  calc _ ≤ (‖A.1 - 1‖ * ‖B.1 - 1‖ + ‖B.1 - 1‖ * ‖A.1 - 1‖) * (2 * 2) := by
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_sub_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) ((norm_mul_le _ _).trans
            (mul_le_mul (norm_inv_le_two (hA.trans (by norm_num))) (norm_inv_le_two hB)
              (norm_nonneg _) zero_le_two)) (norm_nonneg _) (by positivity))
    _ ≤ ‖B.1 - 1‖ / 2 := by nlinarith [norm_nonneg (B.1 - 1)]

end UpperHalfSpace3

namespace IsUniformizingGroup

/-- A space uniformized by a group of Poincaré extensions is an orientable manifold. -/
theorem isOrientableManifold_of_lift (h : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) : IsOrientableManifold 3 X := by
  refine (?_ : IsUniformizingGroup ((G.comap toIsometryEquiv).map toIsometryEquiv) X)
    |>.isOrientableManifold
  rwa [Subgroup.map_comap_eq_self fun γ hγ => hlift ⟨γ, hγ⟩]

/-- An upper triangular element of a frame that holds the translation by one does not shrink
translations. -/
theorem one_le_norm_of_translation (h : IsUniformizingGroup G X) {g B : SL(2, ℂ)}
    (hT : translationMatrix 1 ∈ frameGroup G g) (hB : B ∈ frameGroup G g) (h10 : B 1 0 = 0) :
    1 ≤ ‖B 0 0‖ := by
  by_contra! hlt
  obtain ⟨r, hr, hsmall⟩ := h.exists_pos_of_translation g
  have hpow : ∀ n : ℕ, translationMatrix ((B 0 0 ^ 2) ^ n) ∈ frameGroup G g := by
    intro n
    induction n with
    | zero => simpa using hT
    | succ n ih =>
      rw [pow_succ', ← conj_translationMatrix_of_triangular h10]
      exact (frameGroup G g).mul_mem ((frameGroup G g).mul_mem hB ih)
        ((frameGroup G g).inv_mem hB)
  have hμ : ‖B 0 0 ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).norm.eventually
    (eventually_lt_nhds (by simpa using hr))).exists
  set w := (B 0 0 ^ 2) ^ n
  have hone := hsmall ⟨_, mem_frameGroup.1 (hpow n)⟩ w hn fun p => by
    show (g⁻¹ • (g * translationMatrix w * g⁻¹) • p).base = _ ∧
      (g⁻¹ • (g * translationMatrix w * g⁻¹) • p).height = _
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact ⟨translationMatrix_smul_base _ _, translationMatrix_smul_height _ _⟩
  have hfix := congrArg
    (fun δ : G => (g⁻¹ • δ.1 (g • (default : UpperHalfSpace3))).base) hone
  change (g⁻¹ • (g * translationMatrix w * g⁻¹) • g • (default : UpperHalfSpace3)).base =
    (g⁻¹ • g • (default : UpperHalfSpace3)).base at hfix
  rw [mul_smul, mul_smul, inv_smul_smul, inv_smul_smul, translationMatrix_smul_base,
    add_eq_left] at hfix
  refine pow_ne_zero n (pow_ne_zero 2 fun h0 => ?_) hfix
  have := B.det_coe
  rw [Matrix.det_fin_two, h10, h0] at this
  simp at this

/-- An element that conjugates another one to one commuting with it commutes with it. -/
theorem commute_of_commute_conj (h : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {a b : G}
    (hab : Commute a (b * a * b⁻¹)) : Commute a b := by
  rcases eq_or_ne a 1 with rfl | ha
  · exact Commute.one_left b
  obtain ⟨A, hA⟩ := hlift a
  obtain ⟨B₀, hB₀⟩ := hlift b
  obtain ⟨k, hk⟩ := h.exists_conj_eq_normalForm (hA ▸ a.2) fun h1 =>
    ha (Subtype.ext (hA.symm.trans h1))
  set B := k * B₀ * k⁻¹ with hBdef
  let c := MulAut.conj (toIsometryEquiv k)
  have hcB : c b.1 = toIsometryEquiv B := by
    simp only [c, MulAut.conj_apply, ← hB₀, hBdef, map_mul, map_inv]
  suffices hN : Commute (c a.1) (toIsometryEquiv B) by
    refine Subtype.ext (c.injective ?_)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, hcB]
    exact hN
  have hconj : Commute (toIsometryEquiv B * c a.1 * (toIsometryEquiv B)⁻¹) (c a.1) := by
    have := ((hab.map G.subtype).map c.toMonoidHom).symm
    simpa [hcB] using this
  have hcA : c a.1 = toIsometryEquiv k * toIsometryEquiv A * (toIsometryEquiv k)⁻¹ := by
    rw [hA]; rfl
  rcases hk with ⟨u, hu, hk⟩ | hk <;> rw [hcA, hk] at hconj ⊢ <;>
    rw [← map_inv, ← map_mul, ← map_mul] at hconj
  · obtain ⟨v, hv⟩ := exists_eq_dilationMatrix_of_commute hu hconj
    have e := mul_inv_eq_iff_eq_mul.1 hv
    have e00 := congrArg (fun M : SL(2, ℂ) => M 0 0) e
    have e01 := congrArg (fun M : SL(2, ℂ) => M 0 1) e
    have e11 := congrArg (fun M : SL(2, ℂ) => M 1 1) e
    simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe, Matrix.mul_apply,
      Fin.sum_univ_two] at e00 e01 e11
    by_cases htr : B 0 0 = 0 ∧ B 1 1 = 0
    · have hb : b = 1 := h.eq_one_of_pow_eq_one (h.isOrientableManifold_of_lift hlift) b 2
        two_pos (Subtype.ext (c.injective (by
          rw [Subgroup.coe_pow, map_pow, hcB, sq, ← map_mul,
            mul_self_eq_neg_one_of_trace (by rw [htr.1, htr.2, add_zero]), toIsometryEquiv_neg,
            map_one, Subgroup.coe_one, map_one])))
      rw [← hcB, hb, Subgroup.coe_one, map_one]
      exact Commute.one_right _
    obtain rfl : v = u := by
      refine Units.ext ?_
      rcases not_and_or.1 htr with h0 | h0
      · exact mul_right_cancel₀ h0 (e00.symm.trans (mul_comm _ _))
      · exact inv_injective (mul_right_cancel₀ h0 (e11.symm.trans (mul_comm _ _)))
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul, e]
  · have hc := mul_comm_of_trace_ne_zero (by simp [translationMatrix_coe])
      (mul_eq_or_eq_neg_of_commute hconj)
    have e00 := congrArg (fun M : SL(2, ℂ) => M 0 0) hc
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, translationMatrix_coe, Matrix.mul_apply,
      Fin.sum_univ_two] at e00
    have h10 : B 1 0 = 0 := by grind
    have hmem : ∀ {γ : G} {M : SL(2, ℂ)}, c γ.1 = toIsometryEquiv M →
        M ∈ frameGroup G k⁻¹ := fun {γ M} hγ => by
      rw [mem_frameGroup, inv_inv, map_mul, map_mul, map_inv, ← hγ]
      simp [c, mul_assoc]
    have hT : translationMatrix 1 ∈ frameGroup G k⁻¹ := hmem (hcA.trans hk)
    have hBm : B ∈ frameGroup G k⁻¹ := hmem hcB
    have hd := B.det_coe
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
    have hle := h.one_le_norm_of_translation hT hBm h10
    have hle' := h.one_le_norm_of_translation hT ((frameGroup G k⁻¹).inv_mem hBm)
      (by simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h10])
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at hle'
    simp at hle'
    have hn : ‖B 0 0‖ * ‖B 1 1‖ = 1 := by rw [← norm_mul, hd, norm_one]
    have h1 : Complex.normSq (B 1 1) = 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith
    refine IsometryEquiv.ext fun p => ?_
    simp only [IsometryEquiv.mul_apply, toIsometryEquiv_apply]
    obtain ⟨hb, hh⟩ := h.smul_eq_translation hBm h10 h1 p
    obtain ⟨hb', hh'⟩ := h.smul_eq_translation hBm h10 h1 (translationMatrix 1 • p)
    ext1
    · rw [translationMatrix_smul_base, hb, hb', translationMatrix_smul_base]; ring
    · rw [translationMatrix_smul_height, hh, hh', translationMatrix_smul_height]

/-- Elements near the identity in some frame commute. -/
theorem exists_pos_commute_of_norm_sub_one_lt (h : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) :
    ∃ δ > (0 : ℝ), ∀ (g A B : SL(2, ℂ)) (a b : G), toIsometryEquiv (g * A * g⁻¹) = a.1 →
      toIsometryEquiv (g * B * g⁻¹) = b.1 → ‖A.1 - 1‖ < δ → ‖B.1 - 1‖ < δ → Commute a b := by
  refine ⟨1 / 16, by norm_num, fun g A B a b hA hB hAn hBn => ?_⟩
  let S : ℕ → SL(2, ℂ) := fun n => (fun M => A * M * A⁻¹ * M⁻¹)^[n] B
  let s : ℕ → G := fun n => (fun x => a * x * a⁻¹ * x⁻¹)^[n] b
  have hS : ∀ n, toIsometryEquiv (g * S n * g⁻¹) = (s n).1 ∧
      ‖(S n).1 - 1‖ ≤ (1 / 2) ^ n * (1 / 16) := by
    intro n
    induction n with
    | zero => exact ⟨hB, by simpa [S] using hBn.le⟩
    | succ n ih =>
      rw [show S (n + 1) = A * S n * A⁻¹ * (S n)⁻¹ from Function.iterate_succ_apply' _ _ _,
        show s (n + 1) = a * s n * a⁻¹ * (s n)⁻¹ from Function.iterate_succ_apply' _ _ _]
      refine ⟨?_, (norm_commutator_sub_one_le hAn.le (ih.2.trans ?_)).trans ?_⟩
      · simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← hA, ← ih.1, ← map_inv, ← map_mul]
        congr 1
        group
      · exact (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))).trans
          (by norm_num)
      · rw [pow_succ']
        linarith [ih.2]
  have htend : Tendsto (fun n => g * S n * g⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto S atTop (𝓝 1) := by
      refine tendsto_subtype_rng.2 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hS n).2) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 16 : ℝ)
    simpa using (tendsto_const_nhds (x := g)).mul h1 |>.mul (tendsto_const_nhds (x := g⁻¹))
  obtain ⟨U, hU, hmem, hdisj⟩ := h.exists_nhds_disjoint_smul (default : UpperHalfSpace3)
  obtain ⟨N, hN⟩ := ((((continuous_orbitMap default).tendsto 1).comp htend).eventually
    (hU.mem_nhds (by rwa [one_smul]))).exists
  have hone : s N = 1 := hdisj _ _ hmem (by
    show (s N).1 default ∈ U
    rw [← (hS N).1]
    exact hN)
  suffices ∀ n, Commute a (s (N - n)) by simpa [s] using this N
  intro n
  induction n with
  | zero => rw [Nat.sub_zero, hone]; exact Commute.one_right a
  | succ n ih =>
    by_cases hn : n < N
    · set m := N - (n + 1)
      rw [show N - n = m + 1 by omega,
        show s (m + 1) = a * s m * a⁻¹ * (s m)⁻¹ from Function.iterate_succ_apply' _ _ _] at ih
      refine h.commute_of_commute_conj hlift ?_
      have h2 := ((Commute.refl a).inv_right.mul_right ih).inv_right
      rwa [show (a⁻¹ * (a * s m * a⁻¹ * (s m)⁻¹))⁻¹ = s m * a * (s m)⁻¹ by group] at h2
    · rwa [show N - (n + 1) = N - n by omega]

/-- The Margulis lemma: in a uniformizing group of Poincaré extensions, two elements that move
some point less than a constant commute. -/
theorem exists_pos_commute_of_dist_lt (h : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) :
    ∃ ε > (0 : ℝ), ∀ (p : UpperHalfSpace3) (a b : G),
      dist (a.1 p) p < ε → dist (b.1 p) p < ε → Commute a b := by
  have hX := h.isOrientableManifold_of_lift hlift
  obtain ⟨δ, hδ, hnear⟩ := h.exists_pos_commute_of_norm_sub_one_lt hlift
  set η := min (δ / 4) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨t, ht⟩ := (isCompact_orbit_preimage
      (isCompact_closedBall (default : UpperHalfSpace3) 1)).elim_finite_subcover
    (fun x : SL(2, ℂ) => {M : SL(2, ℂ) | ‖(x⁻¹ * M).1 - 1‖ < η})
    (fun x => isOpen_lt ((continuous_subtype_val.comp (continuous_const_mul x⁻¹)).sub
      continuous_const).norm continuous_const)
    (fun M _ => mem_iUnion.2 ⟨M, show ‖(M⁻¹ * M).1 - 1‖ < η by
      simpa using hη0⟩)
  refine ⟨1 / (t.card + 1), by positivity, fun p a b ha hb => ?_⟩
  obtain ⟨k, hk⟩ := exists_smul_eq_default p
  have key : ∀ c : G, dist (c.1 p) p < 1 / (t.card + 1) →
      ∃ (m : ℕ) (C : SL(2, ℂ)), 0 < m ∧ toIsometryEquiv (k⁻¹ * C * k⁻¹⁻¹) = (c ^ m).1 ∧
        ‖C.1 - 1‖ < δ := by
    intro c hc
    obtain ⟨C₀, hC₀⟩ := hlift c
    set C := k * C₀ * k⁻¹
    have hstep : dist (C • (default : UpperHalfSpace3)) default < 1 / (t.card + 1) := by
      rw [show C = k * C₀ * k⁻¹ from rfl, mul_smul, mul_smul, ← hk, inv_smul_smul, dist_smul,
        ← toIsometryEquiv_apply, hC₀]
      exact hc
    have hdist : ∀ i : ℕ, dist (C ^ i • (default : UpperHalfSpace3)) default ≤
        i * (1 / (t.card + 1)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, mul_smul]
        refine (dist_triangle _ (C ^ i • default) _).trans ?_
        rw [dist_smul, Nat.cast_succ, add_mul, one_mul]
        linarith
    have hsel : ∀ i : Fin (t.card + 1), ∃ x ∈ t, ‖(x⁻¹ * C ^ (i : ℕ)).1 - 1‖ < η := by
      intro i
      have h1 : dist (C ^ (i : ℕ) • (default : UpperHalfSpace3)) default ≤ 1 := by
        refine (hdist i).trans ?_
        rw [mul_one_div, div_le_one (by positivity)]
        exact_mod_cast i.2.le
      simpa using ht (show C ^ (i : ℕ) ∈ _ from Metric.mem_closedBall.2 h1)
    choose x hxt hx using hsel
    obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.univ) (t := t) (by simp) (fun i _ => hxt i)
    wlog hlt : (i : ℕ) < j generalizing i j
    · exact this j i hij.symm heq.symm ((not_lt.1 hlt).lt_of_ne
        fun e => hij (Fin.ext e.symm))
    set P := (x i)⁻¹ * C ^ (i : ℕ)
    set Q := (x i)⁻¹ * C ^ (j : ℕ)
    refine ⟨j - i, C ^ ((j : ℕ) - i), by omega, ?_, ?_⟩
    · rw [inv_inv, Subgroup.coe_pow, ← hC₀, ← map_pow]
      congr 1
      rw [show C = k * C₀ * k⁻¹ from rfl, conj_pow]
      group
    · have hQ : ‖Q.1 - 1‖ < η := by simpa [Q, heq] using hx j
      rw [show C ^ ((j : ℕ) - i) = P⁻¹ * Q by
        simp only [P, Q, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_cancel' hlt.le]]
      rw [show (P⁻¹ * Q).1 - 1 = (P⁻¹).1 * ((Q.1 - 1) - (P.1 - 1)) by
        rw [sub_sub_sub_cancel_right, mul_sub, ← Matrix.SpecialLinearGroup.coe_mul,
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]]
      have hη4 : η ≤ δ / 4 := min_le_left _ _
      have hη2 : η ≤ 1 / 2 := min_le_right _ _
      have hPn : ‖P.1 - 1‖ < η := hx i
      calc _ ≤ 2 * (‖Q.1 - 1‖ + ‖P.1 - 1‖) :=
            (norm_mul_le _ _).trans (mul_le_mul (norm_inv_le_two (hPn.le.trans hη2))
              (norm_sub_le _ _) (norm_nonneg _) zero_le_two)
        _ < δ := by linarith
  obtain ⟨m, A, hm, hA, hAn⟩ := key a ha
  obtain ⟨n, B, hn, hB, hBn⟩ := key b hb
  rcases eq_or_ne a 1 with rfl | ha1
  · exact Commute.one_left b
  rcases eq_or_ne b 1 with rfl | hb1
  · exact Commute.one_right a
  have hc := hnear k⁻¹ A B (a ^ m) (b ^ n) hA hB hAn hBn
  have h1 : Commute a (b ^ n) := h.commute_trans hX a (a ^ m) (b ^ n)
    (fun h0 => ha1 (h.eq_one_of_pow_eq_one hX a m hm h0)) (Commute.self_pow a m) hc.symm
  exact h.commute_trans hX a (b ^ n) b
    (fun h0 => hb1 (h.eq_one_of_pow_eq_one hX b n hn h0)) h1 (Commute.self_pow b n)

end IsUniformizingGroup

end Canon

end
