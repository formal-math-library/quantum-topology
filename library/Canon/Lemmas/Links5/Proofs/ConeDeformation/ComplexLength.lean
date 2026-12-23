import Canon.Lemmas.Hyperbolic.TubeReverse
import Canon.Lemmas.Links5.Proofs.ConeDeformation.CuspSection

/-!
# Complex lengths of an end

The complex length of an end is the lifted holonomy along an axis: the change of a continuous
logarithm of the developing map. It does not depend on the logarithm, and the two directions of the
axis give the two signs. A tube end has the complex lengths of its chart.

## Main results

* `linearIndependent_of_isTubeEnd`: the complex lengths of a tube end are linearly independent.
* `exists_isComplexLength_of_isTubeEnd`: the complex length of a tube end.
* `eq_zero_of_isCuspEnd`: the complex length of a cusp is zero.
* `eq_or_eq_neg_of_isComplexLength`: the complex length is unique up to sign.
-/

noncomputable section

open Hyperbolic Set Topology Filter Complex Matrix
open scoped MatrixGroups

namespace Links5.ConeDeformation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g₀ g g' : SL(2, ℂ)} {a b u v : ℂ}
  {L L' : ℝ × ℝ →ₗ[ℝ] ℂ}

/-- **The complex lengths of a tube end are linearly independent**: small combinations of them would
move points of the chart by small elements of the lattice of the cusp. -/
theorem linearIndependent_of_isTubeEnd (hc : IsCuspFrame S m l g₀ a b)
    (h : P.IsTubeEnd m l u v) : LinearIndependent ℝ ![u, v] := by
  obtain ⟨g, R, ψ, hψ, -⟩ := exists_isTubeChart_of_isTubeEnd hc h
  obtain ⟨e, he, hab⟩ := exists_pos_forall_norm_lt hc.linearIndependent
  have hx : ((R / 2, 0) : ℝ × ℂ) ∈ tubeDomain R :=
    ⟨⟨half_pos hψ.pos, half_lt_self hψ.pos⟩, trivial⟩
  have hz : Continuous fun p : UpperHalfSpace => (g₀⁻¹ • p).z :=
    (continuous_fst.comp UpperHalfSpace.continuous_coords).comp (moebius g₀⁻¹).continuous
  have hcont : Continuous fun w : ℂ => (g₀⁻¹ • ψ (R / 2, w)).z :=
    hz.comp (hψ.continuousOn.comp_continuous (by fun_prop) fun w => ⟨hx.1, trivial⟩)
  obtain ⟨δ, hδ, hδe⟩ := Metric.continuousAt_iff.1 hcont.continuousAt e he
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  by_contra hne
  obtain ⟨L, hL⟩ := exists_linearMap_apply_eq u v
  obtain ⟨w, hw, hwδ⟩ := exists_ne_zero_norm_lt_of_map_eq_zero L (v := (x, y))
    (fun h => hne (Prod.ext_iff.1 h)) (by simpa [hL, real_smul] using hxy) hδ
  have h1 := hδe (x := L ((w.1 : ℝ), (w.2 : ℝ))) (by rwa [dist_zero_right])
  have h2 := hψ.zpow_mul_zpow hx w.1 w.2
  rw [zero_add] at h2
  obtain ⟨q, hq⟩ : ∃ q, g₀ • q = ψ (R / 2, 0) := ⟨_, smul_inv_smul g₀ _⟩
  rw [hL, ofReal_intCast, ofReal_intCast, h2, ← hq, hc.zpow_mul_zpow_apply, inv_smul_smul,
    inv_smul_smul, dist_eq_norm] at h1
  exact hw (Prod.ext_iff.2 (hab w.1 w.2 (by simpa [UpperHalfSpace.shift] using h1)))

/-- At a tube end the holonomies of the generators are not both trivial. -/
theorem hol_ne_one_of_isTubeEnd (hc : IsCuspFrame S m l g₀ a b) (h : P.IsTubeEnd m l u v) :
    P.hol m ≠ 1 ∨ P.hol l ≠ 1 := by
  by_contra! hne
  have huv := linearIndependent_of_isTubeEnd hc h
  obtain ⟨_, _, g, _, _, _, _, _, _, _, _, _, hax, -⟩ := h
  have hp := hax (UpperHalfSpace.mk 1 1 one_pos)
  rw [hne.1, hne.2] at hp
  have h1 : exp u = 1 := by
    simpa [UpperHalfSpace.axial] using (congrArg UpperHalfSpace.z (smul_left_cancel g hp.1)).symm
  have h2 : exp v = 1 := by
    simpa [UpperHalfSpace.axial] using (congrArg UpperHalfSpace.z (smul_left_cancel g hp.2)).symm
  obtain ⟨i, hi⟩ := exp_eq_one_iff.1 h1
  obtain ⟨j, hj⟩ := exp_eq_one_iff.1 h2
  have h3 := LinearIndependent.pair_iff.1 huv j (-i) (by
    simp only [real_smul, hi, hj]
    push_cast
    ring)
  refine huv.ne_zero 1 (hj.trans ?_)
  have h4 : (j : ℂ) = 0 := by exact_mod_cast h3.1
  simp [h4]

/-- **A tube end has the complex lengths of its chart.** -/
theorem exists_isComplexLength_of_isTubeEnd (hc : IsCuspFrame S m l g₀ a b)
    (h : P.IsTubeEnd m l u v) : ∃ (g : SL(2, ℂ)) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      P.IsComplexLength m l g L ∧ L (1, 0) = u ∧ L (0, 1) = v := by
  obtain ⟨L, hL⟩ := exists_linearMap_apply_eq u v
  obtain ⟨g, R, ψ, hψ, c, hc0, T, -, hT, -⟩ := exists_isTubeChart_of_isTubeEnd hc h
  have hT0 : 0 < max T 1 := by positivity
  have hsub : horoball (g₀ * dilationMatrix _ hT0) ⊆ ψ '' tubeDomain R := by
    rw [horoball_eq_setOf_lt]
    exact (setOf_lt_height_subset g₀ (le_max_left _ _)).trans hT
  obtain ⟨ζ, hζ, hζx⟩ := hψ.exists_log
  have hγ := fun i j => hc.image_setOf_lt i j (max T 1)
  rw [← horoball_eq_setOf_lt g₀ hT0] at hγ
  refine ⟨g, L, ⟨hc.isCuspGenerators, Or.inr ⟨hol_ne_one_of_isTubeEnd hc h,
    g₀ * dilationMatrix _ hT0, ζ, by simpa using hγ 1 0, by simpa using hγ 0 1, hζ.mono hsub,
    fun p hp => ?_, fun i j => ?_⟩⟩, by simp [hL], by simp [hL]⟩
  · obtain ⟨x, hx, rfl⟩ := hsub hp
    rw [hψ.dev_apply x hx, inv_smul_smul, hζx x hx]
    exact (exp_tubeLog hx.1.1 x.2).symm
  · have h1 : L ((i : ℝ), (j : ℝ)) = i * u + j * v := by simp [hL]
    rw [h1]
    refine ⟨hol_apply_of_forall hψ.isOpenEmbedding hψ.dev_apply
      (fun x hx => hψ.zpow_mul_zpow hx i j) hψ.pos, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hsub hp
    rw [← hψ.zpow_mul_zpow hx, hζx x hx, hζx (x.1, x.2 + _) ⟨hx.1, trivial⟩]
    simp only [tubeLog]
    ring

/-- No isometry is a translation of the boundary plane and has an axis. -/
theorem false_of_shift_of_axial {f : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ≠ 0)
    (hs : ∀ p, f (g • p) = g • UpperHalfSpace.shift a p)
    (hf : ∀ p, f (g' • p) = g' • UpperHalfSpace.axial u p) : False := by
  have e : ∀ p : UpperHalfSpace, g • (g⁻¹ * g') • p = g' • p := fun p => by
    rw [← mul_smul, mul_inv_cancel_left]
  have h1 := exp_eq_of_affineMatrix_conj_aux (g⁻¹ * g') 0 a u 0 fun p => by
    apply smul_left_cancel g
    rw [mul_smul, mul_smul (g⁻¹ * g'), e, ← axial_eq_affineMatrix_smul, ← hf, ← e, hs]
    exact congrArg _ (UpperHalfSpace.ext (by rw [affineMatrix_smul_z, exp_zero, one_mul]; rfl)
      (by rw [affineMatrix_smul_t, zero_re, Real.exp_zero, one_mul]; rfl))
  have h2 : exp u = 1 := by
    by_cases h : (g⁻¹ * g') 1 0 = 0
    · simpa using h1.1 h
    · simpa using h1.2 h
  have h3 : Real.exp u.re = 1 := by rw [← norm_exp, h2, norm_one]
  obtain ⟨p, hp⟩ : ∃ p, g' • p = g • UpperHalfSpace.mk 0 1 one_pos := ⟨_, smul_inv_smul g' _⟩
  have h4 := hs (UpperHalfSpace.mk 0 1 one_pos)
  rw [← hp, hf, show UpperHalfSpace.axial u p = p from
    UpperHalfSpace.ext (by simp [UpperHalfSpace.axial, h2]) (by simp [UpperHalfSpace.axial, h3]),
    hp] at h4
  have h5 := congrArg UpperHalfSpace.z (smul_left_cancel g h4)
  exact ha (by simpa [UpperHalfSpace.shift] using h5.symm)

/-- **The complex length of a cusp is zero.** -/
theorem eq_zero_of_isCuspEnd (hc : IsCuspFrame S m l g₀ a b) (h : P.IsCuspEnd m l)
    (hL : P.IsComplexLength m l g L) : L = 0 := by
  rcases hL.2 with ⟨rfl, -⟩ | ⟨-, _, _, _, _, _, _, hs⟩
  · rfl
  · obtain ⟨g', u', v', d, ψ, hψ, huv, -⟩ := exists_isCuspChart_of_isCuspEnd hc h
    exact (false_of_shift_of_axial (huv.ne_zero 0) hψ.hol_left
      fun p => by simpa using (hs 1 0).1 p).elim

/-- The complete structure has a cusp. -/
theorem isCuspEnd_developingPair (hc : IsCuspFrame S m l g₀ a b) :
    S.developingPair.IsCuspEnd m l := by
  have h := fun i j => hc.image_setOf_lt i j 1
  rw [← horoball_eq_setOf_one_lt] at h
  exact ⟨g₀, g₀, g₀, horoball g₀, subset_rfl, subset_rfl, by simpa using h 1 0,
    by simpa using h 0 1, injOn_id _, image_id _⟩

/-- Two logarithms of the developing map in frames with the same directed geodesic change by the
same numbers. -/
theorem eq_of_forall_eq_exp {ζ ζ' : UpperHalfSpace → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hζ : ContinuousOn ζ {p | T < height g₀ p}) (hζ' : ContinuousOn ζ' {p | T < height g₀ p})
    (he : ∀ p, T < height g₀ p → (g⁻¹ • P.dev p).z = exp (ζ p))
    (he' : ∀ p, T < height g₀ p → (g'⁻¹ • P.dev p).z = exp (ζ' p))
    (h₁ : (g⁻¹ * g') 0 1 = 0) (h₂ : (g⁻¹ * g') 1 0 = 0) {p q : UpperHalfSpace}
    (hp : T < height g₀ p) (hq : T < height g₀ q) : ζ q - ζ p = ζ' q - ζ' p := by
  have h0 : (g⁻¹ * g') 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 fun h => by
    have := diag_mul_eq_one_of_lower_left_eq_zero _ h₂
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have h1 := sub_eq_sub_of_exp_eq_exp (isPreconnected_setOf_lt_height g₀ hT) hζ
    (ζ' := fun p => ζ' p + log ((g⁻¹ * g') 0 0 ^ 2)) (hζ'.add continuousOn_const) (fun p hp => by
      have e : g⁻¹ • P.dev p = (g⁻¹ * g') • g'⁻¹ • P.dev p := by rw [mul_smul, smul_inv_smul]
      rw [exp_add, exp_log h0, ← he p hp, ← he' p hp, e, smul_z_of_lower_left_eq_zero _ h₂, h₁,
        mul_zero, add_zero, mul_comm]) hp hq
  linear_combination -h1

/-- The lifted holonomy along an axis is unique up to sign: its two directions give the two
signs. -/
theorem eq_or_eq_neg_of_isAxialEndAlong (hc : IsCuspFrame S m l g₀ a b)
    (hne : P.hol m ≠ 1 ∨ P.hol l ≠ 1) (h : P.IsAxialEndAlong m l g L)
    (h' : P.IsAxialEndAlong m l g' L') :
    (L' (1, 0) = L (1, 0) ∧ L' (0, 1) = L (0, 1)) ∨
      (L' (1, 0) = -L (1, 0) ∧ L' (0, 1) = -L (0, 1)) := by
  obtain ⟨k, ζ, hm, -, hζ, he, hs⟩ := h
  obtain ⟨k', ζ', hm', -, hζ', he', hs'⟩ := h'
  obtain ⟨-, -, T₁, hT, hk, -⟩ := hc.exists_subset_subset subset_rfl subset_rfl hm
  obtain ⟨-, -, T₂, -, hk', -⟩ := hc.exists_subset_subset subset_rfl subset_rfl hm'
  have hT : 0 ≤ max T₁ T₂ := le_max_of_le_left hT
  replace hk := (setOf_lt_height_subset g₀ (le_max_left T₁ T₂)).trans hk
  replace hk' := (setOf_lt_height_subset g₀ (le_max_right T₁ T₂)).trans hk'
  -- an element with nontrivial holonomy
  obtain ⟨i, j, hij⟩ : ∃ i j : ℤ, exp (L' (i, j)) ≠ 1 := by
    by_contra! hcon
    have key : ∀ i j : ℤ, P.hol (m ^ i * l ^ j) = 1 := fun i j => IsometryEquiv.ext fun p => by
      obtain ⟨q, rfl⟩ : ∃ q, g' • q = p := ⟨_, smul_inv_smul g' p⟩
      have h3 : Real.exp (L' (i, j)).re = 1 := by rw [← norm_exp, hcon, norm_one]
      rw [(hs' i j).1]
      exact congrArg _ (UpperHalfSpace.ext (by simp [UpperHalfSpace.axial, hcon])
        (by simp [UpperHalfSpace.axial, h3]))
    exact hne.elim (fun h => h (by simpa using key 1 0)) fun h => h (by simpa using key 0 1)
  have hK : ∀ p : UpperHalfSpace, (affineMatrix (L (i, j)) 0 * (g⁻¹ * g')) • p =
      ((g⁻¹ * g') * affineMatrix (L' (i, j)) 0) • p := fun p => by
    apply smul_left_cancel g
    rw [mul_smul, mul_smul, mul_smul, mul_smul, smul_inv_smul, ← axial_eq_affineMatrix_smul,
      ← (hs i j).1, smul_inv_smul, (hs' i j).1, axial_eq_affineMatrix_smul]
  obtain ⟨q, hq⟩ := nonempty_setOf_lt_t (max T₁ T₂)
  have hp : max T₁ T₂ < height g₀ (g₀ • q) := by rwa [height_smul]
  have hpm : max T₁ T₂ < height g₀ ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₀ • q)) := by
    simpa using hp.trans_eq (hc.height_apply 1 0 _).symm
  have hpl : max T₁ T₂ < height g₀ ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₀ • q)) := by
    simpa using hp.trans_eq (hc.height_apply 0 1 _).symm
  have e₁ := (hs 1 0).2 _ (hk hp)
  have e₂ := (hs 0 1).2 _ (hk hp)
  have e₁' := (hs' 1 0).2 _ (hk' hp)
  have e₂' := (hs' 0 1).2 _ (hk' hp)
  simp only [zpow_one, zpow_zero, mul_one, one_mul, Int.cast_one, Int.cast_zero] at e₁ e₂ e₁' e₂'
  rcases diagonal_or_antidiagonal_of_forall_smul_eq _ hij hK with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have key := fun q hq => eq_of_forall_eq_exp hT (hζ.mono hk) (hζ'.mono hk')
      (fun p hp => he p (hk hp)) (fun p hp => he' p (hk' hp)) h₁ h₂ hp (q := q) hq
    have k₁ := key _ hpm
    have k₂ := key _ hpl
    rw [e₁, e₁'] at k₁
    rw [e₂, e₂'] at k₂
    exact Or.inl ⟨by linear_combination -k₁, by linear_combination -k₂⟩
  · -- reverse the direction of the second axis
    obtain ⟨ζ'', hζ'', he'', hs''⟩ :=
      DevelopingPair.exists_continuousOn_log_mul_inversionMatrix hζ' he'
    have key := fun q hq => eq_of_forall_eq_exp hT (hζ.mono hk) (hζ''.mono hk')
      (fun p hp => he p (hk hp)) (fun p hp => he'' p (hk' hp)) (by
        show (g⁻¹ * (g' * inversionMatrix)).1 0 1 = 0
        rw [← mul_assoc, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact (congrArg₂ (· + ·) (mul_eq_zero_of_left h₁ _) (mul_zero _)).trans (add_zero 0)) (by
        show (g⁻¹ * (g' * inversionMatrix)).1 1 0 = 0
        rw [← mul_assoc, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact (congrArg₂ (· + ·) (mul_zero _) (mul_eq_zero_of_left h₂ _)).trans (add_zero 0)) hp
      (q := q) hq
    have k₁ := key _ hpm
    have k₂ := key _ hpl
    rw [e₁, (hs'' m _ fun p => by simpa using (hs' 1 0).1 p).2 _ e₁'] at k₁
    rw [e₂, (hs'' l _ fun p => by simpa using (hs' 0 1).1 p).2 _ e₂'] at k₂
    exact Or.inr ⟨by linear_combination k₁, by linear_combination k₂⟩

/-- **The complex length of an end is unique up to sign.** -/
theorem eq_or_eq_neg_of_isComplexLength (hc : IsCuspFrame S m l g₀ a b)
    (h : P.IsComplexLength m l g L) (h' : P.IsComplexLength m l g' L') :
    (L' (1, 0) = L (1, 0) ∧ L' (0, 1) = L (0, 1)) ∨
      (L' (1, 0) = -L (1, 0) ∧ L' (0, 1) = -L (0, 1)) := by
  by_cases hcusp : P.IsCuspEnd m l
  · simp [eq_zero_of_isCuspEnd hc hcusp h, eq_zero_of_isCuspEnd hc hcusp h']
  · obtain ⟨hne, h⟩ := h.2.resolve_left fun h => hcusp h.2
    exact eq_or_eq_neg_of_isAxialEndAlong hc hne h (h'.2.resolve_left fun h => hcusp h.2).2

/-- The other direction of the axis gives the other sign. -/
theorem isComplexLength_neg (h : P.IsComplexLength m l g L) :
    P.IsComplexLength m l (g * inversionMatrix) (-L) := by
  refine ⟨h.1, h.2.imp (fun h => ⟨by rw [h.1, neg_zero], h.2⟩)
    fun ⟨hne, k, ζ, hm, hl, hζ, he, hs⟩ => ⟨hne, ?_⟩⟩
  obtain ⟨ζ', hζ', he', hs'⟩ :=
    DevelopingPair.exists_continuousOn_log_mul_inversionMatrix hζ he
  refine ⟨k, ζ', hm, hl, hζ', he', fun i j => ?_⟩
  have h := hs' (m ^ i * l ^ j) (L (i, j)) (hs i j).1
  exact ⟨h.1, fun p hp => h.2 p ((hs i j).2 p hp)⟩

end Links5.ConeDeformation

end
