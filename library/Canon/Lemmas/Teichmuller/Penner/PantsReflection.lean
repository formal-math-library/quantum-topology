/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsCoset
import Canon.Lemmas.Teichmuller.Penner.PointModel
import Canon.Lemmas.Teichmuller.Penner.WPFrame

/-!
# The reflection of the surface

A reflection of the half-plane that normalises the holonomy and carries the vector of every cusp
to a vector of the same orbit descends to a homeomorphism of the surface; it reverses the cyclic
order of the cusps and keeps every lambda length.

## Main statements

* `Teichmuller.Penner.mulVec_eq_or_eq_neg_of_inverts`: a reflection inverting a parabolic fixes
  its vector up to sign.
* `Teichmuller.Penner.exists_reflection_of_normalises`: **the reflection of the surface**.
-/

open UpperHalfPlane Topology Filter Matrix FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.Penner

/-- A reflection of trace zero inverting a parabolic fixes its vector up to sign. -/
theorem mulVec_eq_or_eq_neg_of_inverts {P X : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det = 1)
    (hne : P ≠ 1 ∧ P ≠ -1) {v : Fin 2 → ℝ} (hv : v ≠ 0) {ε : ℝ} (hε : ε * ε = 1)
    (hPv : P *ᵥ v = ε • v) (hX : X.det = -1) (htr : X.trace = 0)
    (hXP : X * P = P.adjugate * X) : X *ᵥ v = v ∨ X *ᵥ v = -v := by
  have hXX : X * X = 1 := by
    rw [trace_fin_two] at htr
    rw [det_fin_two] at hX
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply]
    · linear_combination X 0 0 * htr - hX
    · linear_combination X 0 1 * htr
    · linear_combination X 1 0 * htr
    · linear_combination X 1 1 * htr - hX
  -- both vectors are fixed by `P` up to the same sign
  have hw : P *ᵥ (X *ᵥ v) = ε • (X *ᵥ v) := by
    have h := congrArg (fun w : Fin 2 → ℝ => ε • w) (mulVec_mulVec_of_inverts hP hXP hPv)
    simpa only [smul_smul, hε, one_smul] using h
  have hdep : det (of ![v, X *ᵥ v]) = 0 := by
    by_contra hd
    obtain ⟨h1, h2⟩ := hne
    have a := congrFun hPv
    have b := congrFun hw
    have a0 := a 0
    have a1 := a 1
    have b0 := b 0
    have b1 := b 1
    generalize X *ᵥ v = w at hd b0 b1
    simp only [mulVec_pair, Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
    simp only [det_pair] at hd
    have e00 : P 0 0 = ε := mul_left_cancel₀ hd (by linear_combination w 1 * a0 - v 1 * b0)
    have e01 : P 0 1 = 0 := mul_left_cancel₀ hd (by linear_combination -w 0 * a0 + v 0 * b0)
    have e10 : P 1 0 = 0 := mul_left_cancel₀ hd (by linear_combination w 1 * a1 - v 1 * b1)
    have e11 : P 1 1 = ε := mul_left_cancel₀ hd (by linear_combination -w 0 * a1 + v 0 * b1)
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · exact h1 (by ext i k; fin_cases i <;> fin_cases k <;> simp [e00, e01, e10, e11])
    · exact h2 (by ext i k; fin_cases i <;> fin_cases k <;> simp [e00, e01, e10, e11])
  obtain ⟨r, hr⟩ : ∃ r : ℝ, X *ᵥ v = r • v := by
    rw [det_pair] at hdep
    generalize X *ᵥ v = w at hdep ⊢
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨w 1 / v 1, funext fun i => ?_⟩
      fin_cases i
      · simpa [h0, h1] using hdep
      · simp [h1]
    · refine ⟨w 0 / v 0, funext fun i => ?_⟩
      fin_cases i <;> simp <;> field_simp
      linear_combination hdep
  have hrr : r * r = 1 := by
    have h : (r * r) • v = v := by
      rw [mul_smul, ← hr, ← mulVec_smul, ← hr, mulVec_mulVec, hXX, one_mulVec]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact mul_right_cancel₀ hi (by simpa using congrFun h i)
  rcases mul_self_eq_one_iff.1 hrr with rfl | rfl
  · exact Or.inl (by rw [hr, one_smul])
  · exact Or.inr (by rw [hr, neg_one_smul])

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}

/-- **The reflection of the surface.**  A reflection that normalises the holonomy and carries the
vector of every cusp to one of its orbit gives a homeomorphism of the surface with a lift
reversing the cyclic order of the cusps and keeping the lambda lengths. -/
theorem exists_reflection_of_normalises {z : ι → ℝ} {x : DecoratedSpace j} {Φ : E ≃ₜ ℍ}
    (hx : IsVectorModel T j (pennerVec T (fun i => Real.exp (z i)) B) Φ x)
    {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} (hdet : ∀ g y, (ρ g y).det = 1)
    (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))
    {J : Matrix (Fin 2) (Fin 2) ℝ} (hJd : J.det = -1) (hJJ : J * J = 1)
    (hnorm : ∀ g, ∃ g', J * ρ g z * J = ρ g' z ∨ J * ρ g z * J = -ρ g' z)
    (hcusp : ∀ c, ∃ g : G, J *ᵥ logVec T B z c = logVec T B z (g • c) ∨
      J *ᵥ logVec T B z c = -logVec T B z (g • c)) :
    ∃ (m : S ≃ₜ S) (Θ : E ≃ₜ E) (φ : C ≃ C), (∀ e, m (p e) = p (Θ e)) ∧
      (∀ d, map Θ (cusp d) = cusp (φ d)) ∧
      (∀ u v w, sbtw u v w → sbtw (φ w) (φ v) (φ u)) ∧
      ∀ u v i, T.label s(u, v) = some i →
        |det (of ![logVec T B z (φ u), logVec T B z (φ v)])| =
          |det (of ![logVec T B z u, logVec T B z v])| := by
  set v := logVec T B z with hv
  -- the permutation of the cusps
  choose γ hγ using hcusp
  set f : C → C := fun c => γ c • c
  have hff : ∀ c, f (f c) = c := by
    intro c
    by_contra hne
    refine det_logVec_ne_zero (T := T) (B := B) z hne ?_
    rw [← hv]
    have e : v c = v (f (f c)) ∨ v c = -v (f (f c)) := by
      have hback : J *ᵥ (J *ᵥ v c) = v c := by rw [mulVec_mulVec, hJJ, one_mulVec]
      rcases hγ c with h | h <;> rw [h] at hback <;>
        rcases hγ (f c) with h' | h' <;> (try rw [mulVec_neg] at hback) <;>
        rw [h'] at hback <;> simp [f, ← hback]
    rcases e with e | e <;> rw [e] <;> simp [det_pair] <;> ring
  let φ : C ≃ C := ⟨f, f, hff, hff⟩
  have hJdet : ∀ a b, det (of ![v (φ a), v (φ b)]) = det (of ![v a, v b]) ∨
      det (of ![v (φ a), v (φ b)]) = -det (of ![v a, v b]) := by
    intro a b
    have h := det_mulVec_pair J (v a) (v b)
    rw [hJd] at h
    rcases hγ a with ha | ha <;> rcases hγ b with hb | hb <;> rw [ha, hb] at h <;>
      simp only [det_pair, Pi.neg_apply] at h ⊢
    · exact Or.inr (by simp only [φ, f]; linear_combination h)
    · exact Or.inl (by simp only [φ, f]; linear_combination -h)
    · exact Or.inl (by simp only [φ, f]; linear_combination -h)
    · exact Or.inr (by simp only [φ, f]; linear_combination h)
  have hrev : ∀ a b c, sbtw a b c → sbtw (φ c) (φ b) (φ a) := by
    intro a b c habc
    have hac : φ a ≠ φ c := fun e => sbtw_irrefl_left_right (φ.injective e ▸ habc)
    have hab : φ a ≠ φ b := fun e => sbtw_irrefl_left (φ.injective e ▸ habc)
    have hbc : φ b ≠ φ c := fun e => sbtw_irrefl_right (φ.injective e ▸ habc)
    refine (sbtw_or_sbtw hac.symm hbc.symm hab).resolve_left fun h => ?_
    have h1 := det_logVec_pos (T := T) (B := B) z habc
    have h2 := det_logVec_pos (T := T) (B := B) z h
    -- each vector enters twice, so the three determinants change the sign once
    have e : det (of ![v (φ a), v (φ b)]) * det (of ![v (φ b), v (φ c)]) *
        det (of ![v (φ c), v (φ a)]) =
        -(det (of ![v a, v b]) * det (of ![v b, v c]) * det (of ![v c, v a])) := by
      have hab' := det_mulVec_pair J (v a) (v b)
      have hbc' := det_mulVec_pair J (v b) (v c)
      have hca' := det_mulVec_pair J (v c) (v a)
      rw [hJd] at hab' hbc' hca'
      have hcalc : det (of ![J *ᵥ v a, J *ᵥ v b]) * det (of ![J *ᵥ v b, J *ᵥ v c]) *
          det (of ![J *ᵥ v c, J *ᵥ v a]) =
          -(det (of ![v a, v b]) * det (of ![v b, v c]) * det (of ![v c, v a])) := by
        rw [hab', hbc', hca']
        ring
      rw [← hcalc]
      rcases hγ a with ha | ha <;> rcases hγ b with hb | hb <;> rcases hγ c with hc | hc <;>
        rw [ha, hb, hc] <;> simp only [φ, f, Equiv.coe_fn_mk, det_pair, Pi.neg_apply] <;> ring
    linarith
  -- the reflection of the half-plane
  let M : SL(2, ℝ) := ⟨J * !![-1, 0; 0, 1], by
    rw [det_mul, hJd, det_fin_two_of]
    norm_num⟩
  have hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = J * !![-1, 0; 0, 1] := rfl
  have hD : ∀ N : SL(2, ℝ), (mirrorConj N : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-1, 0; 0, 1] * (N : Matrix (Fin 2) (Fin 2) ℝ) * !![-1, 0; 0, 1] := fun N => by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [mirrorConj, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hDD : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![-1, 0; 0, 1] = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hMM : M * mirrorConj M = 1 := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, hD, hM, Matrix.SpecialLinearGroup.coe_one]
    simp only [Matrix.mul_assoc, hDD, Matrix.mul_one]
    rw [← Matrix.mul_assoc (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ), hDD, Matrix.one_mul,
      hJJ])
  let F : ℍ ≃ₜ ℍ := mirrorHomeomorph.trans (Homeomorph.smul M)
  have hF : ∀ w, F w = M • mirror w := fun w => rfl
  have hFF : ∀ w, F (F w) = w := fun w => by
    rw [hF, hF, mirror_smul, mirror_mirror, ← mul_smul, hMM, one_smul]
  let R : G → SL(2, ℝ) := fun g => ⟨ρ g z, hdet g z⟩
  have hR : ∀ g, (R g : Matrix (Fin 2) (Fin 2) ℝ) = ρ g z := fun g => rfl
  have hRsmul : ∀ g e, Φ (g • e) = R g • Φ e := holonomy_smul_eq hdet hsgn hx
  have hFdeck : ∀ g, ∃ g' : G, ∀ w, F (R g • w) = R g' • F w := by
    intro g
    obtain ⟨g', hg'⟩ := hnorm g
    refine ⟨g', fun w => ?_⟩
    have e : M * mirrorConj (R g) = R g' * M ∨ M * mirrorConj (R g) = -(R g' * M) := by
      have hJg : J * ρ g z = ρ g' z * J ∨ J * ρ g z = -(ρ g' z * J) := by
        rcases hg' with h | h <;> [left; right] <;>
          calc J * ρ g z = J * ρ g z * J * J := by simp [Matrix.mul_assoc, hJJ]
            _ = _ := by simp [h]
      have e' : (M * mirrorConj (R g) : SL(2, ℝ)).1 =
          J * ρ g z * !![-1, 0; 0, 1] := by
        rw [Matrix.SpecialLinearGroup.coe_mul, hD, hM]
        rw [hR]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc J, hDD, Matrix.mul_one]
      rcases hJg with h | h <;> [left; right] <;> apply Subtype.ext <;> rw [e', h]
      · exact Matrix.mul_assoc _ _ _
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_assoc]
        rfl
    rw [hF, hF, mirror_smul, ← mul_smul, ← mul_smul]
    rcases e with e | e <;> rw [e]
    rw [neg_smul_eq]
  -- the lift and the homeomorphism of the surface
  let Θ : E ≃ₜ E := Φ.trans (F.trans Φ.symm)
  have hΘ : ∀ e, Φ (Θ e) = F (Φ e) := fun e => Φ.apply_symm_apply _
  have hΘΘ : ∀ e, Θ (Θ e) = e := fun e => Φ.injective (by rw [hΘ, hΘ, hFF])
  have hp := T.isQuotientCoveringMap
  have hwd : ∀ e e', p e = p e' → p (Θ e) = p (Θ e') := fun e e' h => by
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 h
    obtain ⟨g', hg'⟩ := hFdeck g
    have : Θ (g • e') = g' • Θ e' := Φ.injective (by
      rw [hΘ, hRsmul, hg', hRsmul, hΘ])
    exact hp.apply_eq_iff_mem_orbit.2 ⟨g', this.symm⟩
  let m₀ : S → S := fun s => p (Θ (Function.surjInv hp.surjective s))
  have hm : ∀ e, m₀ (p e) = p (Θ e) := fun e =>
    hwd _ _ (Function.surjInv_eq hp.surjective _)
  have hmc : Continuous m₀ := hp.toIsQuotientMap.continuous_iff.2 (by
    rw [show m₀ ∘ p = p ∘ Θ from funext hm]
    exact hp.toIsQuotientMap.continuous.comp Θ.continuous)
  have hmm : ∀ s, m₀ (m₀ s) = s := fun s => by
    obtain ⟨e, rfl⟩ := hp.surjective s
    simp only [hm]
    rw [hΘΘ]
  refine ⟨⟨⟨m₀, m₀, hmm, hmm⟩, hmc, hmc⟩, Θ, φ, hm, fun d => ?_, hrev, fun a b _ _ => ?_⟩
  · have hmob : mobVec M (-(pennerVec T (fun i => Real.exp (z i)) B d).1,
        (pennerVec T (fun i => Real.exp (z i)) B d).2) =
          pennerVec T (fun i => Real.exp (z i)) B (φ d) ∨
        mobVec M (-(pennerVec T (fun i => Real.exp (z i)) B d).1,
          (pennerVec T (fun i => Real.exp (z i)) B d).2) =
          -pennerVec T (fun i => Real.exp (z i)) B (φ d) := by
      rcases hγ d with h | h <;> [left; right] <;> refine Prod.ext ?_ ?_ <;>
      [have e := congrFun h 0; have e := congrFun h 1; have e := congrFun h 0;
        have e := congrFun h 1] <;>
      simp only [v, logVec, mulVec_pair, Pi.neg_apply, cons_val_zero, cons_val_one,
        cons_val_fin_one] at e <;>
      simp [mobVec, hM, φ, f, Matrix.mul_apply, Fin.sum_univ_two, ← e]
    have hh : ∀ w, horoHeight (F w) (pennerVec T (fun i => Real.exp (z i)) B (φ d)) =
        horoHeight w (pennerVec T (fun i => Real.exp (z i)) B d) := fun w => by
      rw [hF, ← horoHeight_mirror w, ← horoHeight_smul M (mirror w)]
      rcases hmob with h | h <;> rw [h]
      rw [horoHeight_neg]
    apply (map_injective (m := Φ) Φ.injective)
    rw [Filter.map_map, show Φ ∘ Θ = F ∘ Φ from funext hΘ, ← Filter.map_map, hx.map_cusp, hx.map_cusp,
      map_eq_comap_of_inverse (funext hFF) (funext hFF), comap_comap]
    refine congrArg (comap · (𝓝 0)) (funext fun w => ?_)
    show horoHeight (F w) _ = _
    rw [← hh (F w), hFF]
  · rcases hJdet a b with h | h <;> rw [h]
    exact abs_neg _

end Teichmuller.Penner
