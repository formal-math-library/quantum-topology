/-
Lifts of simple closed curves to the upper half-plane and their deck matrices.
-/
import Canon.Lemmas.Surface.CurveGraph.Axis
import Canon.Surface.Curve
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifts of closed curves

Let `p : ℍ → S` present a surface as `Γ \ ℍ`.  A closed curve of period `1` lifts to a map `G` of
the line with `G (t + 1) = k • G t` for a matrix `k` of `Γ`, the deck matrix of the lift.

* `Surface.IsModularSurfaceGroup.eq_one_or_neg_one_of_smul_eq`: the action is free up to sign.
* `Surface.IsModularUniformization.exists_deck`, `exists_homotopy_lift`: the deck matrix of a
  lifted loop and its invariance along a homotopy of loops.
* `Surface.IsCurveLift Γ p C G k`: a lift of the simple closed curve `C`; existence, translates,
  reversal, and `Surface.IsCurveLift.exists_conj_eq_zpow` relating two lifts of one curve.
-/

open scoped MatrixGroups UpperHalfPlane
open Topology

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)}

/-- A matrix of `SL(2, ℤ)` acts continuously on the upper half-plane. -/
theorem continuous_modular_smul (k : SL(2, ℤ)) : Continuous fun z : ℍ => k • z :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ k)

/-- A matrix and its negative act alike on the half-plane. -/
theorem neg_modular_smul (k : SL(2, ℤ)) (z : ℍ) : -k • z = k • z :=
  ModularGroup.SL_neg_smul k z

/-- The matrices of a surface group other than `1` and `-1` fix no point of the half-plane. -/
theorem IsModularSurfaceGroup.eq_one_or_neg_one_of_smul_eq (h : IsModularSurfaceGroup Γ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) {z : ℍ} (e : γ • z = z) : γ = 1 ∨ γ = -1 := by
  have ht := h.two_le_abs_trace γ hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact γ.det_coe
  have e' := congrArg (fun w : ℍ => (w : ℂ)) e
  simp only [UpperHalfPlane.coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast] at e'
  have hden : ((γ 1 0 : ℝ) : ℂ) * z + ((γ 1 1 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at e'
    exact UpperHalfPlane.ne_zero z e'.symm
  rw [div_eq_iff hden] at e'
  have hre := congrArg Complex.re e'
  have him := congrArg Complex.im e'
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero] at hre him
  have hy : (0 : ℝ) < (z : ℂ).im := z.im_pos
  have hx : ((γ 0 0 : ℝ) - γ 1 1) = 2 * γ 1 0 * (z : ℂ).re := by
    refine mul_right_cancel₀ hy.ne' ?_
    linear_combination him
  have hdet' : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast hdet
  have ht' : (4 : ℤ) ≤ (γ 0 0 + γ 1 1) ^ 2 := by
    nlinarith [abs_mul_abs_self (γ 0 0 + γ 1 1)]
  have ht'' : (4 : ℝ) ≤ ((γ 0 0 : ℝ) + γ 1 1) ^ 2 := by exact_mod_cast ht'
  have key : ((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4 = -4 * ((γ 1 0 : ℝ) * (z : ℂ).im) ^ 2 := by
    linear_combination 4 * (γ 1 0 : ℝ) * hre + 4 * hdet' +
      ((γ 0 0 : ℝ) - γ 1 1 - 2 * γ 1 0 * (z : ℂ).re) * hx
  have hc0 : ((γ 1 0 : ℝ) * (z : ℂ).im) ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have hc : (γ 1 0 : ℝ) = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hc0)).resolve_right
    hy.ne'
  rw [hc] at hx hre
  have had : γ 1 1 = γ 0 0 := by
    have : (γ 0 0 : ℝ) = γ 1 1 := by linarith
    exact_mod_cast this.symm
  have hb : γ 0 1 = 0 := by
    have : (γ 0 1 : ℝ) = 0 := by
      have hz : (γ 0 0 : ℝ) = γ 1 1 := by exact_mod_cast had.symm
      linear_combination hre - (z : ℂ).re * hz
    exact_mod_cast this
  have hc' : γ 1 0 = 0 := by exact_mod_cast hc
  rw [hb, had, zero_mul, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with a1 | a1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a1, had, hb, hc']
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a1, had, hb, hc']

/-- Two matrices of a surface group with one value at one point agree up to sign. -/
theorem IsModularSurfaceGroup.eq_or_eq_neg_of_smul_eq (h : IsModularSurfaceGroup Γ)
    {γ δ : SL(2, ℤ)} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) {z : ℍ} (e : γ • z = δ • z) : γ = δ ∨ γ = -δ := by
  have e' : (δ⁻¹ * γ) • z = z := by rw [mul_smul, e, inv_smul_smul]
  rcases h.eq_one_or_neg_one_of_smul_eq (mul_mem (inv_mem hδ) hγ) e' with h1 | h1
  · exact Or.inl (inv_mul_eq_one.1 h1).symm
  · right
    rw [inv_mul_eq_iff_eq_mul] at h1
    simpa using h1

/-- A matrix of a surface group other than `1` and `-1` has no power `1` or `-1`. -/
theorem IsModularSurfaceGroup.eq_zero_of_zpow_eq (h : IsModularSurfaceGroup Γ) {k : SL(2, ℤ)}
    (hk : k ∈ Γ) (hne : k ≠ 1 ∧ k ≠ -1) {n : ℤ} (e : k ^ n = 1 ∨ k ^ n = -1) : n = 0 := by
  by_contra hn
  have h2 : k ^ (2 * n) = 1 := by
    rw [mul_comm, zpow_mul, zpow_two]
    rcases e with e | e <;> simp [e]
  have h3 : k ^ (2 * n).natAbs = 1 := by
    rcases Int.natAbs_eq (2 * n) with he | he
    · rw [← zpow_natCast, ← he, h2]
    · rw [← zpow_natCast, ← inv_inj, ← zpow_neg, ← he, h2, inv_one]
  obtain ⟨h01, h10⟩ := FareySet.Modular.offDiag_eq_zero_of_pow_eq_one k
    (h.two_le_abs_trace k hk) (by omega) h3
  have hdet := k.det_coe
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨a, d⟩ | ⟨a, d⟩
  · refine hne.1 ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, d, h01, h10]
  · refine hne.2 ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, d, h01, h10]

/-- An equivariant map of the line commutes with every integer translation. -/
theorem map_add_intCast {G : ℝ → ℍ} {k : SL(2, ℤ)} (h : ∀ t, G (t + 1) = k • G t) (t : ℝ)
    (n : ℤ) : G (t + n) = k ^ n • G t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h, ih, smul_smul, add_comm, zpow_one_add]
  | pred m ih =>
    have e := h (t + ((-(m : ℤ) - 1 : ℤ) : ℝ))
    have harg : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(m : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [harg, ih] at e
    rw [eq_comm, ← eq_inv_smul_iff, smul_smul] at e
    rw [e, sub_eq_neg_add, zpow_add, zpow_neg_one]

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- The projection is invariant under the group. -/
theorem IsModularUniformization.map_smul (hp : IsModularUniformization Γ p) {k : SL(2, ℤ)}
    (hk : k ∈ Γ) (z : ℍ) : p (k • z) = p z :=
  ((hp.eq_iff _ _).2 ⟨k, hk, rfl⟩).symm

/-- Lifts of a periodic map differ by a deck matrix over one period. -/
theorem IsModularUniformization.exists_deck (hp : IsModularUniformization Γ p) {G : ℝ → ℍ}
    (hG : Continuous G) (h : ∀ t, p (G (t + 1)) = p (G t)) :
    ∃ k ∈ Γ, ∀ t, G (t + 1) = k • G t := by
  obtain ⟨k, hk, e⟩ := (hp.eq_iff _ _).1 (h 0).symm
  refine ⟨k, hk, congrFun (hp.isCoveringMap.eq_of_comp_eq (hG.comp (continuous_add_const 1))
    ((continuous_modular_smul k).comp hG) (funext fun t => ?_) 0 ?_)⟩
  · simp only [Function.comp_apply, hp.map_smul hk, h]
  · exact e.symm

/-- Along a homotopy of loops the lifts keep their deck matrix. -/
theorem IsModularUniformization.exists_homotopy_lift (hp : IsModularUniformization Γ p)
    {H : ℝ × ℝ → S} (hH : Continuous H) (hper : ∀ u t, H (u, t + 1) = H (u, t)) {G : ℝ → ℍ}
    (hG : Continuous G) {k : SL(2, ℤ)} (hk : k ∈ Γ) (hGk : ∀ t, G (t + 1) = k • G t)
    (h0 : ∀ t, p (G t) = H (0, t)) :
    ∃ L : ℝ × ℝ → ℍ, Continuous L ∧ (∀ x, p (L x) = H x) ∧ (∀ t, L (0, t) = G t) ∧
      ∀ u t, L (u, t + 1) = k • L (u, t) := by
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨H, hH⟩ : C(ℝ × ℝ, S)) (0, 0) (G 0) (h0 0)
  have hLp : ∀ x, p (L x) = H x := congrFun hL
  have hz : ∀ t, L (0, t) = G t := congrFun (hp.isCoveringMap.eq_of_comp_eq
    (L.continuous.comp (continuous_const.prodMk continuous_id)) hG
    (funext fun t => by simp [hLp, h0]) 0 hL0)
  refine ⟨L, L.continuous, hLp, hz, fun u t => congrFun (hp.isCoveringMap.eq_of_comp_eq
    (g₁ := fun x : ℝ × ℝ => L (x.1, x.2 + 1)) (g₂ := fun x : ℝ × ℝ => k • L x)
    (by fun_prop) ((continuous_modular_smul k).comp L.continuous) (funext fun x => ?_)
    (0, 0) ?_) (u, t)⟩
  · simp only [Function.comp_apply, hLp, hp.map_smul hk, hper]
  · simp only [hz, hGk]

/-- The map `G` is a lift of the simple closed curve `C`, with deck matrix `k`: it runs once
around the curve in each period. -/
structure IsCurveLift (Γ : Subgroup SL(2, ℤ)) (p : ℍ → S) (C : Set S) (G : ℝ → ℍ)
    (k : SL(2, ℤ)) : Prop where
  mem : k ∈ Γ
  continuous : Continuous G
  map_add_one : ∀ t, G (t + 1) = k • G t
  range_eq : Set.range (p ∘ G) = C
  eq_imp : ∀ t t', p (G t) = p (G t') → ∃ n : ℤ, t' = t + n

/-- A simple closed curve has a lift. -/
theorem IsModularUniformization.exists_isCurveLift (hp : IsModularUniformization Γ p) {C : Set S}
    (hC : IsSimpleClosedCurve C) : ∃ G k, IsCurveLift Γ p C G k := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  set c : C(ℝ, S) := ⟨fun t => γ (Circle.exp (2 * Real.pi * t)),
    hγ.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))⟩ with hc
  obtain ⟨e₀, he₀⟩ := hp.surjective (c 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts c 0 e₀ he₀
  have hGp : ∀ t, p (G t) = γ (Circle.exp (2 * Real.pi * t)) := congrFun hG
  obtain ⟨k, hk, hGk⟩ := hp.exists_deck G.continuous fun t => by
    rw [hGp, hGp, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  refine ⟨G, k, hk, G.continuous, hGk, ?_, fun t t' e => ?_⟩
  · refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ⟨_, (hGp t).symm⟩)
      (Set.range_subset_iff.2 fun w => ?_)
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    refine ⟨s / (2 * Real.pi), ?_⟩
    rw [Function.comp_apply, hGp, mul_div_cancel₀ _ (by positivity)]
  · rw [hGp, hGp] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ.injective e.symm)
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hm]; ring)⟩

namespace IsCurveLift

variable {C : Set S} {G G' : ℝ → ℍ} {k k' : SL(2, ℤ)}

/-- The projection of a lift of a curve is periodic. -/
theorem periodic (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p) (t : ℝ) :
    p (G (t + 1)) = p (G t) := by
  rw [h.map_add_one, hp.map_smul h.mem]

/-- A translate of a lift is a lift, with the conjugate deck matrix. -/
theorem translate (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p) {j : SL(2, ℤ)}
    (hj : j ∈ Γ) : IsCurveLift Γ p C (fun t => j • G t) (j * k * j⁻¹) where
  mem := mul_mem (mul_mem hj h.mem) (inv_mem hj)
  continuous := (continuous_modular_smul j).comp h.continuous
  map_add_one t := by
    rw [h.map_add_one, smul_smul, smul_smul, mul_assoc (j * k), inv_mul_cancel, mul_one]
  range_eq := by
    rw [← h.range_eq]
    exact congrArg Set.range (funext fun t => hp.map_smul hj _)
  eq_imp t t' e := h.eq_imp t t' (by rwa [hp.map_smul hj, hp.map_smul hj] at e)

omit [TopologicalSpace S] in
/-- The reversed lift has the inverse deck matrix. -/
theorem reverse (h : IsCurveLift Γ p C G k) : IsCurveLift Γ p C (fun t => G (-t)) k⁻¹ where
  mem := inv_mem h.mem
  continuous := h.continuous.comp continuous_neg
  map_add_one t := by
    rw [eq_inv_smul_iff, ← h.map_add_one]
    ring_nf
  range_eq := by
    rw [← h.range_eq]
    exact neg_surjective.range_comp (p ∘ G)
  eq_imp t t' e := by
    obtain ⟨n, hn⟩ := h.eq_imp _ _ e
    refine ⟨-n, ?_⟩
    push_cast
    linarith

/-- A translate of the lift that meets it is the lift moved by the deck matrix. -/
theorem eq_zpow_of_smul_eq (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p)
    {j : SL(2, ℤ)} (hj : j ∈ Γ) {t t' : ℝ} (e : j • G t = G t') :
    ∃ n : ℤ, t' = t + n ∧ (j = k ^ n ∨ j = -k ^ n) := by
  obtain ⟨n, rfl⟩ := h.eq_imp t t' (by rw [← e, hp.map_smul hj])
  exact ⟨n, rfl, hp.isSurfaceGroup.eq_or_eq_neg_of_smul_eq hj (zpow_mem h.mem n)
    (e.trans (map_add_intCast h.map_add_one t n))⟩

/-- Up to conjugation and sign the deck matrices of two lifts of one curve are powers of one
another. -/
theorem exists_conj_eq_zpow [T2Space S] (h : IsCurveLift Γ p C G k)
    (h' : IsCurveLift Γ p C G' k') (hp : IsModularUniformization Γ p) :
    ∃ j ∈ Γ, ∃ d : ℤ, k' = j * k ^ d * j⁻¹ ∨ k' = -(j * k ^ d * j⁻¹) := by
  have hper : Function.Periodic (fun t => p (G t)) 1 := h.periodic hp
  set c : AddCircle (1 : ℝ) → S := hper.lift with hc
  have hcc : Continuous c := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact hp.isCoveringMap.continuous.comp h.continuous
  have hci : Function.Injective c := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    intro e
    obtain ⟨n, hn⟩ := h.eq_imp a b e
    rw [hn]
    simp
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hemb : IsEmbedding c := (hcc.isClosedEmbedding hci).isEmbedding
  have hmem : ∀ t, p (G' t) ∈ Set.range c := fun t => by
    obtain ⟨s, hs⟩ := (h.range_eq.trans h'.range_eq.symm).symm.subset ⟨t, rfl⟩
    exact ⟨(s : AddCircle (1 : ℝ)), hs⟩
  set φ : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun t => hemb.toHomeomorph.symm ⟨p (G' t), hmem t⟩,
    hemb.toHomeomorph.symm.continuous.comp
      ((hp.isCoveringMap.continuous.comp h'.continuous).subtype_mk hmem)⟩
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (φ 0)
  obtain ⟨τ, ⟨-, hτ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts φ 0 s₀ hs₀
  have hpτ : ∀ t, p (G (τ t)) = p (G' t) := fun t => by
    have e : hemb.toHomeomorph (φ t) = ⟨p (G' t), hmem t⟩ := hemb.toHomeomorph.apply_symm_apply _
    exact (congrArg c (congrFun hτ t)).trans (congrArg Subtype.val e)
  obtain ⟨j, hj, hj0⟩ := (hp.eq_iff _ _).1 (hpτ 0)
  have hall : ∀ t, j • G (τ t) = G' t := congrFun (hp.isCoveringMap.eq_of_comp_eq
    (((continuous_modular_smul j).comp h.continuous).comp τ.continuous) h'.continuous
    (funext fun t => (hp.map_smul hj _).trans (hpτ t)) 0 hj0)
  obtain ⟨d, hd⟩ := h.eq_imp (τ 0) (τ 1) (by rw [hpτ, hpτ, ← h'.periodic hp 0, zero_add])
  refine ⟨j, hj, d, hp.isSurfaceGroup.eq_or_eq_neg_of_smul_eq (z := G' 0) h'.mem
    (mul_mem (mul_mem hj (zpow_mem h.mem d)) (inv_mem hj)) ?_⟩
  rw [← h'.map_add_one, zero_add, ← hall 1, hd, map_add_intCast h.map_add_one, ← hall 0,
    smul_smul, smul_smul, mul_assoc (j * k ^ d), inv_mul_cancel, mul_one]

end IsCurveLift

end Surface
