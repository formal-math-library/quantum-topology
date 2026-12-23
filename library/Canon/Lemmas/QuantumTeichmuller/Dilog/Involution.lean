import Canon.Lemmas.Analysis.WeylSystem.Schur
import Canon.Lemmas.QuantumTeichmuller.Dilog.Relations

/-!
# The square of a mutation, uniqueness and relabelling

On the X-torus the composite of the mutation operators at `k` of a seed and of the mutated seed
is a phase times an equivalence of the systems. Two isometric mutation operators between the same
systems differ by a phase, so that mutation operators commute with relabellings up to a phase.

## Main results

* `QuantumTeichmuller.xInvolution`: `μ_k μ_k = 1`.
* `QuantumTeichmuller.IsXMutationOperator.exists_eq_smul`: uniqueness up to a phase.
* `QuantumTeichmuller.IsXMutationOperator.relabel`: compatibility with relabellings.
-/

open scoped BoundedContinuousFunction InnerProductSpace
open Cluster WeylSystem
open Complex (fockGoncharovPhiLine)

noncomputable section

namespace WeylSystem

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H H' : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [CompleteSpace H'] {ω ω' : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H}
  {W' : E → H' →L[ℂ] H'}

/-- The adjoint of an intertwiner intertwines in the opposite direction. -/
theorem Intertwines.adjoint_apply (hW : WeylSystem ω W) (hW' : WeylSystem ω' W')
    {L : E →ₗ[ℝ] E} {K : H' →L[ℂ] H} (h : Intertwines W' W L K) (v : E) (y : H) :
    W' v (ContinuousLinearMap.adjoint K y) = ContinuousLinearMap.adjoint K (W (L v) y) := by
  refine ext_inner_right ℂ fun z => ?_
  rw [hW'.inner_map_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, h (-v) z, map_neg, hW.inner_map_left]

/-- Two intertwiners along one surjection into a system with trivial commutant are proportional,
provided the second is a nonzero multiple of an isometry. -/
theorem Intertwines.exists_eq_smul (hW : WeylSystem ω W) (hW' : WeylSystem ω' W')
    {L : E →ₗ[ℝ] E} (hL : Function.Surjective L) {K₁ K₂ : H' →L[ℂ] H}
    (h₁ : Intertwines W' W L K₁) (h₂ : Intertwines W' W L K₂) {r : ℝ} (hr : r ≠ 0)
    (hnorm : ∀ x, ‖K₂ x‖ = r * ‖x‖)
    (hschur : ∀ S : H →L[ℂ] H, (∀ v, Commute S (W v)) → ∃ a : ℂ, S = a • 1) :
    ∃ a : ℂ, K₁ = a • K₂ := by
  obtain ⟨a, ha⟩ := hschur (K₁ ∘L ContinuousLinearMap.adjoint K₂) fun v => by
    obtain ⟨u, rfl⟩ := hL v
    refine ContinuousLinearMap.ext fun y => ?_
    simp [← h₂.adjoint_apply hW hW', h₁ u]
  have hadj : ∀ x, ContinuousLinearMap.adjoint K₂ (K₂ x) = ((r ^ 2 : ℝ) : ℂ) • x := fun x => by
    have hU : ∀ z, ‖((r⁻¹ : ℝ) : ℂ) • K₂ z‖ = ‖z‖ := fun z => by
      rcases isEmpty_or_nonempty H' with h | h
      · exact h.elim z
      rw [norm_smul, Complex.norm_real, hnorm, Real.norm_eq_abs]
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      have hr0 : 0 ≤ r := (mul_nonneg_iff_of_pos_right (norm_pos_iff.2 hz)).1
        ((norm_nonneg _).trans_eq (hnorm z))
      rw [abs_of_nonneg (inv_nonneg.2 hr0), ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
    have e := DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self
      (((r⁻¹ : ℝ) : ℂ) • K₂)).1 hU) x
    simp [map_smulₛₗ, smul_smul] at e
    conv_rhs => rw [← e]
    rw [smul_smul]
    conv_lhs => rw [← one_smul ℂ (ContinuousLinearMap.adjoint K₂ (K₂ x))]
    congr 1
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    push_cast
    field_simp
  refine ⟨a * ((r ^ 2 : ℝ) : ℂ)⁻¹, ContinuousLinearMap.ext fun x => ?_⟩
  have h := DFunLike.congr_fun ha (K₂ x)
  simp only [ContinuousLinearMap.comp_apply, hadj, map_smul, smul_apply,
    one_apply_eq_self] at h
  rw [smul_apply, mul_comm, ← smul_smul, ← h, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (pow_ne_zero 2 hr)), one_smul]

/-- A product of functions of modulus one is an isometry. -/
theorem norm_generatorProd_apply (hW : WeylSystem ω W) {l : List ((ℝ →ᵇ ℂ) × E)}
    (hl : ∀ p ∈ l, ∀ x, ‖p.1 x‖ = 1) (y : H) : ‖hW.generatorProd l y‖ = ‖y‖ := by
  induction l generalizing y with
  | nil => simp [generatorProd]
  | cons p l ih =>
    have hp := (hW.group p.2).calculus_mem_unitary (hl p (List.mem_cons_self ..))
    simp only [generatorProd, List.map_cons, List.prod_cons, mul_apply_eq_comp] at ih ⊢
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hp,
      ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]

/-- Isometries of the same normal form differ by a phase. -/
theorem exists_eq_smul_of_generatorProd (hW : WeylSystem ω W) (hW' : WeylSystem ω' W')
    {L : E →ₗ[ℝ] E} (hL : Function.Surjective L) {l : List ((ℝ →ᵇ ℂ) × E)}
    (hl : ∀ p ∈ l, ∀ x, ‖p.1 x‖ = 1) {T₁ T₂ : H' →L[ℂ] H}
    (h₁ : ∃ (c : ℂ) (K : H' →L[ℂ] H),
      Intertwines W' W L K ∧ T₁ = c • (hW.generatorProd l ∘L K))
    (h₂ : ∃ (c : ℂ) (K : H' →L[ℂ] H),
      Intertwines W' W L K ∧ T₂ = c • (hW.generatorProd l ∘L K))
    (hn₁ : ∀ x, ‖T₁ x‖ = ‖x‖) (hn₂ : ∀ x, ‖T₂ x‖ = ‖x‖)
    (hschur : ∀ S : H →L[ℂ] H, (∀ v, Commute S (W v)) → ∃ a : ℂ, S = a • 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ T₁ = a • T₂ := by
  obtain ⟨c₁, K₁, hK₁, rfl⟩ := h₁
  obtain ⟨c₂, K₂, hK₂, rfl⟩ := h₂
  by_cases hne : ∀ x : H', x = 0
  · exact ⟨1, norm_one, ContinuousLinearMap.ext fun x => by simp [hne x]⟩
  obtain ⟨z, hz⟩ := not_forall.1 hne
  simp only [smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
    hW.norm_generatorProd_apply hl] at hn₁ hn₂
  have hc₂ : ‖c₂‖ ≠ 0 := fun h => hz (norm_eq_zero.1 (by rw [← hn₂ z, h, zero_mul]))
  obtain ⟨a, rfl⟩ := hK₁.exists_eq_smul hW hW' hL hK₂ (inv_ne_zero hc₂)
    (fun x => by rw [← hn₂ x, ← mul_assoc, inv_mul_cancel₀ hc₂, one_mul]) hschur
  refine ⟨c₁ * a * c₂⁻¹, ?_, ?_⟩
  · have e := hn₁ z
    rw [smul_apply, norm_smul, ← mul_assoc] at e
    have e₂ := hn₂ z
    have hk : ‖K₂ z‖ ≠ 0 := fun h => hz (norm_eq_zero.1 (by rw [← hn₂ z, h, mul_zero]))
    rw [norm_mul, norm_mul, norm_inv]
    field_simp
    exact mul_right_cancel₀ hk (e.trans e₂.symm)
  · rw [ContinuousLinearMap.comp_smul, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.1 hc₂), mul_one]

end WeylSystem

namespace QuantumTeichmuller

variable {I : Type*} [Fintype I] [DecidableEq I] {ħ : ℝ} {ε : Matrix I I ℤ} {d : I → ℝ} {k : I}

section X

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {ω' : LinearMap.BilinForm ℝ (I → ℝ)} {W : (I → ℝ) → H →L[ℂ] H} {W' : (I → ℝ) → H' →L[ℂ] H'}

/-- The monomial map is an involution. -/
theorem monomialMap_monomialMap (v : I → ℝ) :
    monomialMap ε k (monomialMap ε k v) = v := by
  suffices h : monomialMap ε k ∘ₗ monomialMap ε k = LinearMap.id from LinearMap.congr_fun h v
  refine (Pi.basisFun ℝ I).ext fun l => ?_
  rw [Pi.basisFun_apply, ← xFrame.eq_def, LinearMap.comp_apply, monomialMap_xFrame,
    map_frameMutation]
  rcases eq_or_ne l k with rfl | hl
  · simp
  · simp [frameMutation_of_ne _ hl]

/-- Isometric mutation operators between the same systems differ by a phase. -/
theorem IsXMutationOperator.exists_eq_smul (hħ : 0 < ħ) (hd : ∀ i, 0 < d i)
    (hW : WeylSystem (xForm ħ ε d) W) (hW' : WeylSystem ω' W')
    {T₁ T₂ : H' →L[ℂ] H} (h₁ : IsXMutationOperator ħ d ε k hW W' T₁)
    (h₂ : IsXMutationOperator ħ d ε k hW W' T₂) (hn₁ : ∀ x, ‖T₁ x‖ = ‖x‖)
    (hn₂ : ∀ x, ‖T₂ x‖ = ‖x‖)
    (hschur : ∀ S : H →L[ℂ] H, (∀ v, Commute S (W v)) → ∃ a : ℂ, S = a • 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ T₁ = a • T₂ :=
  exists_eq_smul_of_generatorProd hW hW' (L := monomialMap ε k)
    (l := [(fockGoncharovPhiLine (ħ / d k), xFrame k)])
    (fun w => ⟨_, monomialMap_monomialMap w⟩)
    (fun p hp x => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact norm_fockGoncharovPhiLine (div_pos hħ (hd k)) x)
    (by obtain ⟨c, K, hK, rfl⟩ := h₁; exact ⟨c, K, hK, by simp [generatorProd]⟩)
    (by obtain ⟨c, K, hK, rfl⟩ := h₂; exact ⟨c, K, hK, by simp [generatorProd]⟩) hn₁ hn₂ hschur

omit [CompleteSpace H'] in
/-- A mutation operator transported by relabellings is one for the relabelled seed. -/
theorem IsXMutationOperator.relabel {ε₁ : Matrix I I ℤ} {d₁ : I → ℝ} {σ : Equiv.Perm I}
    (hε : ∀ a b, ε₁ (σ a) (σ b) = ε a b) (hdσ : d₁ (σ k) = d k)
    (hW : WeylSystem (xForm ħ ε d) W) {T : H' →L[ℂ] H} (hT : IsXMutationOperator ħ d ε k hW W' T)
    {G G' : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup G'] [InnerProductSpace ℂ G']
    {V : (I → ℝ) → G →L[ℂ] G} (hV : WeylSystem (xForm ħ ε₁ d₁) V)
    {V' : (I → ℝ) → G' →L[ℂ] G'} (R : H ≃ₗᵢ[ℂ] G) (R' : H' ≃ₗᵢ[ℂ] G')
    (hR : ∀ v x, R (W v x) = V (v ∘ σ.symm) (R x))
    (hR' : ∀ v x, R' (W' v x) = V' (v ∘ σ.symm) (R' x)) :
    IsXMutationOperator ħ d₁ ε₁ (σ k) hV V'
      ((R.toContinuousLinearEquiv : H →L[ℂ] G) ∘L T ∘L
        (R'.symm.toContinuousLinearEquiv : G' →L[ℂ] H')) := by
  obtain ⟨c, K, hK, rfl⟩ := hT
  refine ⟨c, (R.toContinuousLinearEquiv : H →L[ℂ] G) ∘L K ∘L
    (R'.symm.toContinuousLinearEquiv : G' →L[ℂ] H'), fun v x => ?_, ?_⟩
  · have e : R'.symm (V' v x) = W' (v ∘ σ) (R'.symm x) :=
      R'.injective (by simp [hR', Function.comp_assoc])
    have hmap : monomialMap ε₁ (σ k) v = monomialMap ε k (v ∘ σ) ∘ σ.symm := by
      suffices h : monomialMap ε₁ (σ k) =
          LinearMap.funLeft ℝ ℝ σ.symm ∘ₗ monomialMap ε k ∘ₗ LinearMap.funLeft ℝ ℝ σ from
        LinearMap.congr_fun h v
      refine (Pi.basisFun ℝ I).ext fun l => ?_
      obtain ⟨l, rfl⟩ := σ.surjective l
      have hs : LinearMap.funLeft ℝ ℝ σ (xFrame (σ l)) = xFrame l := by
        ext r; simp [xFrame, Pi.single_apply]
      have hs' : ∀ a, LinearMap.funLeft ℝ ℝ σ.symm (xFrame a) = xFrame (σ a) := fun a => by
        ext r; simp [xFrame, Pi.single_apply, Equiv.symm_apply_eq]
      rw [Pi.basisFun_apply, ← xFrame.eq_def, LinearMap.comp_apply, LinearMap.comp_apply, hs,
        monomialMap_xFrame, monomialMap_xFrame, map_frameMutation]
      simp [frameMutation, hε, hs']
    simp [e, hK (v ∘ σ), hR, hmap]
  · have key : ∀ y, R ((hW.group (xFrame k)).calculus (fockGoncharovPhiLine (ħ / d k)) y) =
        (hV.group (xFrame (σ k))).calculus
          (fockGoncharovPhiLine (ħ / d₁ (σ k))) (R y) := fun y => by
      have e := hW.intertwine_calculus hV (R.toContinuousLinearEquiv : H →L[ℂ] G)
        (LinearMap.funLeft ℝ ℝ σ.symm) 0 (fun v x => by simp [hR, LinearMap.funLeft])
        (xFrame k) (fockGoncharovPhiLine (ħ / d k)) y
      rw [show LinearMap.funLeft ℝ ℝ σ.symm (xFrame k) = xFrame (σ k) by
        ext r; simp [xFrame, Pi.single_apply, Equiv.symm_apply_eq]] at e
      rw [show (fockGoncharovPhiLine (ħ / d k)).compContinuous
        ⟨fun y => y + (0 : (I → ℝ) →ₗ[ℝ] ℝ) (xFrame k), by fun_prop⟩ =
          fockGoncharovPhiLine (ħ / d k) by ext r; simp] at e
      rw [hdσ]
      exact e
    ext x
    simp [key]

/-- **`μ_k μ_k = 1` on the X-torus.** -/
theorem xInvolution (hħ : 0 < ħ) (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (k : I) {H : ℕ → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] [∀ m, CompleteSpace (H m)]
    {W : ∀ m, (I → ℝ) → H m →L[ℂ] H m}
    (hW : ∀ m, WeylSystem (xForm ħ (cycleMatrix ε k k m) d) (W m))
    {T : ∀ m, H (m + 1) →L[ℂ] H m}
    (hT : ∀ m < 2, IsXMutationOperator ħ d (cycleMatrix ε k k m) k (hW m) (W (m + 1)) (T m))
    (hnorm : ∀ m < 2, ∀ x, ‖T m x‖ = ‖x‖) (R : H 2 ≃ₗᵢ[ℂ] H 0)
    (hR : ∀ v x, R (W 2 v x) = W 0 v (R x))
    (hschur : ∀ S : H 0 →L[ℂ] H 0, (∀ v, Commute S (W 0 v)) → ∃ a : ℂ, S = a • 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ x, composite T 2 x = a • R x := by
  refine exists_composite_eq_smul hW
    (L := fun m => monomialMap ((if m = 0 then 1 else -1 : ℤ) • cycleMatrix ε k k m) k)
    (l := fun m => [(signedDilog (fockGoncharovPhiLine (ħ / d k)) (if m = 0 then 1 else -1),
      xFrame k)])
    (fun m hm => (hT m hm).exists_signed hħ hd (skew_cycleMatrix hd hskew k k m) (hW m)
      (by split_ifs <;> simp)) hnorm (z := 1) ?_ (M := LinearMap.id) ?_
    Function.surjective_id R hR hschur
  · rw [one_smul]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, compositeMap,
      LinearMap.id_coe, id_eq, LinearMap.id_comp, generatorProd, List.prod_cons, List.prod_nil,
      mul_one, if_true, one_ne_zero, if_false, signedDilog_one, cycleMatrix, one_smul,
      monomialMap_xFrame, frameMutation_self]
    have e := calculus_signedDilog_neg (hW 0) (fockGoncharovPhiLine (ħ / d k)) (Or.inl rfl)
      (xFrame k)
    simp only [Int.cast_one, one_smul, if_true] at e
    rw [e, Unitary.mul_star_self_of_mem (((hW 0).group _).calculus_mem_unitary
      (norm_fockGoncharovPhiLine (div_pos hħ (hd k))))]
  · refine (Pi.basisFun ℝ I).ext fun l => ?_
    rw [Pi.basisFun_apply, ← xFrame.eq_def, compositeMap, compositeMap, compositeMap,
      LinearMap.id_comp, LinearMap.comp_apply, monomialMap_xFrame, map_frameMutation]
    rcases eq_or_ne l k with rfl | hl
    · simp
    · simp [frameMutation_of_ne _ hl, cycleMatrix, cycleLabel, matrixMutation_col]

end X

end QuantumTeichmuller
