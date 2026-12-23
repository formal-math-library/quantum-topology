/-
The section of a hedgehog fibration through the critical points of the action.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.ActionMatrix
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.SectionChange

/-!
# The critical section

Let the residual action be nondegenerate on a Lagrangian subspace `L` of the fibre of a hedgehog
fibration of residual fields.  Every zero section moves along `L` to the critical points of the
action on the translates of `L`, in one way.  As the differential squares to zero, it keeps this
section, so there the action is the sum of one on the section and one on the fibre.

## Main results

* `QuantisationTheory.BVBFV.exists_criticalSection`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Embedding

variable {n : ℕ} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
  {M M₁ : Bool × ι × ρ' → Bool × ι × ρ → ℝ}

/-- Combinations of rows pair as the smaller coordinates if the rows do. -/
theorem coordinatePairing_sum_smul
    (h : ∀ x x', coordinatePairing n deg (M x) (M₁ x') = pairingMatrix n deg' x x')
    (v w : Bool × ι × ρ' → ℝ) :
    coordinatePairing n deg (∑ x, v x • M x) (∑ x, w x • M₁ x) = coordinatePairing n deg' v w := by
  have h' : ∀ x x', pairingForm deg n (M x) (M₁ x') = pairingMatrix n deg' x x' := h
  show pairingForm deg n (∑ x, v x • M x) (∑ x, w x • M₁ x) = _
  rw [← pairingMatrix_apply_pairing]
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, h']
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- A matrix that keeps degrees and whose rows pair as the smaller coordinates is a symplectic
embedding. -/
theorem isSymplecticEmbedding_of_rows
    (hdeg : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hM : ∀ x x', coordinatePairing n deg (M x) (M x') = pairingMatrix n deg' x x') :
    IsSymplecticEmbedding n deg deg' M :=
  ⟨hdeg, coordinatePairing_sum_smul hM⟩

end Embedding

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W : ResidualSpace P}

/-- The odd symplectic form in terms of its matrix. -/
theorem coordinatePairing_eq_dotProduct (v w : Bool × ι × W.Res → ℝ) :
    coordinatePairing n W.deg v w = v ⬝ᵥ pairingMatrix n W.deg *ᵥ w := by
  rw [← pairingMatrix_apply_pairing]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

/-- The residual action in terms of its matrix. -/
theorem actionValue_eq_dotProduct (v w : Bool × ι × W.Res → ℝ) :
    actionValue W v w = v ⬝ᵥ actionMatrix W ι *ᵥ w := by
  simp only [actionValue, dotProduct, Matrix.mulVec, Finset.mul_sum, actionMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

/-- The residual action of a vector is the pairing with a vector that the action kills: the
differential squares to zero. -/
theorem exists_actionValue_eq_coordinatePairing (u : Bool × ι × W.Res → ℝ) :
    ∃ v, (∀ w, coordinatePairing n W.deg v w = actionValue W u w) ∧
      ∀ w, actionValue W v w = 0 := by
  refine ⟨u ᵥ* (actionMatrix W ι * pairingMatrix n W.deg), fun w => ?_, fun w => ?_⟩
  · rw [coordinatePairing_eq_dotProduct, actionValue_eq_dotProduct, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, pairingMatrix_mul_self, Matrix.mul_one]
  · rw [actionValue_eq_dotProduct, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      actionMatrix_mul_pairing_mul_self, Matrix.zero_mulVec, dotProduct_zero]

section Rows

variable {ρ' : Type} {deg' : ρ' → ℕ} {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × W.Res → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ} {M M₁ : Bool × ι × ρ' → Bool × ι × W.Res → ℝ}

/-- **The rows move along the lines to the critical points of the action**, which is nondegenerate
on the lines. -/
theorem exists_criticalRows
    (hM : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree deg' x → M x y = 0)
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (hact : ∀ r s, actionValue W (e r) (e s) = q r s) (hdet : q.det ≠ 0) :
    ∃ M₁ : Bool × ι × ρ' → Bool × ι × W.Res → ℝ,
      (∀ x y, coordinateDegree W.deg y ≠ coordinateDegree deg' x → M₁ x y = 0) ∧
      (∀ x, M₁ x - M x ∈ Submodule.span ℝ (Set.range e)) ∧
      ∀ x r, actionValue W (M₁ x) (e r) = 0 := by
  let S := actionForm (ι := ι) W
  let c : Bool × ι × ρ' → Fin m → ℝ := fun x s => ∑ r, S (M x) (e r) * q⁻¹ r s
  refine ⟨fun x => M x - ∑ s, c x s • e s, fun x y hy => ?_, fun x => ?_, fun x t => ?_⟩
  · show (M x - ∑ s, c x s • e s) y = 0
    rw [Pi.sub_apply, hM x y hy, zero_sub, neg_eq_zero, Finset.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun r _ => by_contra fun h => ?_
    have h1 : de r + de s = 0 := degree_add_eq_zero_of_inv_ne_zero hdet
      (fun a b hab => by_contra fun hne => hab ((hact a b).symm.trans
        (actionValue_eq_zero W _ _ (he a) (he b) hne)))
      (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    have h2 : coordinateDegree deg' x + de r = 0 := by_contra fun hne =>
      left_ne_zero_of_mul (left_ne_zero_of_mul h) (actionValue_eq_zero W _ _ (hM x) (he r) hne)
    exact right_ne_zero_of_mul h (he s y (by omega))
  · rw [sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
  · show S (M x - ∑ s, c x s • e s) (e t) = 0
    have h : ∑ s, c x s * q s t = S (M x) (e t) := by
      have h1 := congrFun (congrFun (Matrix.mul_assoc
        (Matrix.of fun (_ : Unit) r => S (M x) (e r)) q⁻¹ q) ()) t
      rw [Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.mul_one] at h1
      exact h1
    have h2 : ∀ s, S (e s) (e t) = q s t := fun s => hact s t
    simp [h2, h]

/-- **The action couples the critical section only with itself**: the differential keeps the
section. -/
theorem actionValue_eq_zero_of_critical [Fintype ρ'] (hM : IsSymplecticEmbedding n W.deg deg' M)
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (M x) = 0 ∧
      coordinatePairing n W.deg (f r) (M x) = 0)
    (hdual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
      coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0)
    (htop : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤)
    (hact : ∀ r s, actionValue W (e r) (e s) = q r s) (hdet : q.det ≠ 0)
    (hcrit : ∀ x r, actionValue W (M x) (e r) = 0) (x : Bool × ι × ρ') {v : Bool × ι × W.Res → ℝ}
    (hv : ∀ y, coordinatePairing n W.deg (M y) v = 0) : actionValue W (M x) v = 0 := by
  let B := pairingForm (ι := ι) W.deg n
  let S := actionForm (ι := ι) W
  let Q := pairingMatrix (ι := ι) n deg'
  obtain ⟨u, hu, hu₀⟩ := exists_actionValue_eq_coordinatePairing (W := W) (M x)
  let c : Bool × ι × ρ' → ℝ := fun y => ∑ z, B u (M z) * Q z y
  let w := u - ∑ y, c y • M y
  have hMM : ∀ y z, B (M y) (M z) = Q y z := coordinatePairing_rows hM
  have hcQ : ∀ z, ∑ y, c y * Q y z = B u (M z) := fun z => by
    have h := congrFun (congrFun
      (Matrix.mul_assoc (Matrix.of fun (_ : Unit) z => B u (M z)) Q Q) ()) z
    rw [pairingMatrix_mul_self n deg', Matrix.mul_one] at h
    exact h
  have hwM : ∀ z, B w (M z) = 0 := fun z => by simp [w, hMM, hcQ]
  have hMe : ∀ y r, B (M y) (e r) = 0 := fun y r =>
    (coordinatePairing_symm W.deg _ _).trans (horth r y).1
  have hwe : ∀ r, B w (e r) = 0 := fun r => by
    have h : B u (e r) = 0 := (hu (e r)).trans (hcrit x r)
    simp [w, hMe, h]
  have hw := eq_sum_of_mem_span_lines (fun r s => (hdual r s).2)
    ((mem_lagrangian_iff horth htop hdual w).2 ⟨hwM, hwe⟩)
  have hSw : ∀ r, S w (e r) = 0 := fun r => by
    have h₁ : S u (e r) = 0 := hu₀ (e r)
    have h₂ : ∀ y, S (M y) (e r) = 0 := fun y => hcrit y r
    simp [w, h₁, h₂]
  have hw₀ : (fun t => coordinatePairing n W.deg w (f t)) = 0 :=
    Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun r => by
      have h := hSw r
      have hq : ∀ t, S (e t) (e r) = q t r := fun t => hact t r
      rw [hw] at h
      simpa [hq, Matrix.vecMul, dotProduct] using h)
  have hu' : u = ∑ y, c y • M y := by
    rw [← sub_eq_zero]
    exact hw.trans (Finset.sum_eq_zero fun t _ => by rw [congrFun hw₀ t, Pi.zero_apply, zero_smul])
  rw [← hu v]
  show B u v = 0
  have h : ∀ y, B (M y) v = 0 := hv
  simp [hu', h]

/-- Along critical rows the restricted action is the quadratic exponent on the lines, and couples
them to nothing else. -/
theorem difference_eq_zero_of_critical
    (hM : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree deg' x → M x y = 0)
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (hact : ∀ r s, actionValue W (e r) (e s) = q r s)
    (hcrit : ∀ x r, actionValue W (M x) (e r) = 0)
    (l : List ((compositeSpace n P.N ι ρ' P.aPart deg').prod (lineSpace de)).Point)
    (hl : ∃ x ∈ l, Sum.isRight x.1 = true) :
    (-seriesQuadratic de q (compositeSpace n P.N ι ρ' P.aPart deg') +
      comap (fibreMap n P.aPart W.deg deg' de e M) W.residualAction) l = 0 := by
  by_cases h2 : l.length = 2
  swap
  · rw [Pi.add_apply, Pi.neg_apply, seriesQuadratic_eq_zero de _ q _ h2,
      comap_eq_zero_of_length _ (residualAction_eq_zero W) _ h2, neg_zero, add_zero]
  obtain ⟨⟨i, v⟩, ⟨j, v'⟩, rfl⟩ := List.length_eq_two.1 h2
  have hcrit' : ∀ x r, actionValue W (e r) (M x) = 0 := fun x r => by
    rw [actionValue_symm W _ _ (he r) (hM x), hcrit, mul_zero]
  have hz : ∀ (t : ℝ) {a : ℝ}, a = 0 → actionCoeff (t * a) = 0 := fun t a ha => by
    rw [ha, mul_zero, map_zero]
  rw [Pi.add_apply, Pi.neg_apply, neg_add_eq_zero, comap_pair]
  rcases i with (a | c) | r <;> rcases j with (a' | c') | s <;>
    simp only [GradedMap.apply, FieldTheoryResults.BVBFV.fibreMap, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finset.sum_map_toList, seriesQuadratic, (residualAction_inr W _ _ _).1,
      (residualAction_inr W _ _ _).2, Finset.sum_const_zero]
  · obtain ⟨x, hx, hx'⟩ := hl
    rcases List.mem_pair.1 hx with rfl | rfl <;> exact absurd hx' Bool.false_ne_true
  · exact ((sum_residualAction _ _ (hM a) (he s) v v').trans (hz _ (hcrit a s))).symm
  · exact ((sum_residualAction _ _ (he r) (hM a') v v').trans (hz _ (hcrit' a' r))).symm
  · exact ((sum_residualAction _ _ (he r) (he s) v v').trans ((congrArg (fun t : ℝ =>
      actionCoeff ((show ℝ from v) * (show ℝ from v') * t)) (hact r s)).trans
        (actionCoeff_apply _))).symm

/-- **The free state on a critical section** is the exponential of the action there. -/
theorem apply_pair_of_critical [Fintype ρ'] {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {Ψ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (hM : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hcrit : ∀ x, ∀ l ∈ L, actionValue W (M x) l = 0)
    (h : IsFibreIntegral n P.aPart W.deg deg' M L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing)) Ψ κ)
    (x y : Bool × ι × ρ') :
    Ψ [⟨Sum.inl x, (1 : ℝ)⟩, ⟨Sum.inl y, (1 : ℝ)⟩] = actionCoeff (actionValue W (M x) (M y)) := by
  obtain ⟨m, de, e, f, σ, q, g, rfl, hdeg, -, -, -, -, -, hqq, -, -, hg₂, hFg, hΨ, -⟩ := h
  have he := fun r y => (hdeg r y).1
  have hq := fun r s => (hqq r s).2
  have hact := actionValue_eq_exponent_of_matrix he hg₂ hFg
  let R := FieldTheoryResults.BVBFV.fibreMap n P.aPart W.deg deg' de e M
  let D := -seriesQuadratic de q (compositeSpace n P.N ι ρ' P.aPart deg') +
    comap R W.residualAction
  have hD := difference_eq_zero_of_critical hM he hact fun x r =>
    hcrit x (e r) (Submodule.subset_span ⟨r, rfl⟩)
  have hA := twist_residualAction (ι := ι) W
  have hg : g = exp D := by
    rw [← mul_exp_neg_mul_exp hq g, ← hFg, comap_exp _ hA, ← exp_add (twist_neg_seriesQuadratic hq)
      fun b => by rw [← comap_twist, hA]]
  have hline : ∀ k, (∃ x ∈ k, Sum.isRight x.1 = true) → g k = 0 := fun k hk => by
    rw [hg]
    exact exp_eq_zero_of_marked (p := fun x : ((compositeSpace n P.N ι ρ' P.aPart deg').prod
      (lineSpace de)).Point => Sum.isRight x.1 = true) hD k hk
  have hval : ∀ l, Ψ l = g (l.map (parameter de _)) := fun l => PowerSeries.ext fun K => by
    obtain ⟨N, h₁, h₂⟩ := ((eventually_coeff_truncatedExpectation hΨ l K).and
      (Filter.eventually_ge_atTop 1)).exists
    rw [h₁, truncatedExpectation, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h₂)
      fun j _ hj => ?_]
    · rw [show wickCoefficient 0 = 1 by simp [wickCoefficient, constantCoefficient_one_zero],
        one_mul]
      rfl
    · refine mul_eq_zero_of_right _ (PowerSeries.ext fun K' =>
        (coeff_iterate_seriesContraction_eq_zero de q _ _ K' j fun rs hrs => ?_).trans
          (map_zero _).symm)
      obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < rs.length)
      exact (congrArg _ (hline _ ⟨_, List.mem_cons_self, rfl⟩)).trans (map_zero _)
  have hD₁ : ∀ a, D [a] = 0 := fun a => by
    simp only [D, Pi.add_apply, Pi.neg_apply, seriesQuadratic_eq_zero de _ q [a] (by simp),
      comap_eq_zero_of_length R (residualAction_eq_zero W) [a] (by simp), neg_zero, add_zero]
  have hpair := mul_exp_pair hD₁ one
    (parameter de _ ⟨Sum.inl x, (1 : ℝ)⟩) (parameter de _ ⟨Sum.inl y, (1 : ℝ)⟩)
  rw [mul_one', ← hg] at hpair
  refine (hval _).trans (hpair.trans ?_)
  have hR : comap R W.residualAction
      [parameter de _ ⟨Sum.inl x, (1 : ℝ)⟩, parameter de _ ⟨Sum.inl y, (1 : ℝ)⟩] =
        actionCoeff ((1 : ℝ) * 1 * actionValue W (M x) (M y)) := by
    rw [comap_pair]
    simp only [R, GradedMap.apply, FieldTheoryResults.BVBFV.fibreMap, List.map_map, Function.comp_def,
      Finset.sum_map_toList]
    exact sum_residualAction (M x) (M y) (hM x) (hM y) 1 1
  rw [one_mul, one_mul] at hR
  simp only [D, Pi.add_apply, Pi.neg_apply, hR]
  simp [one, seriesQuadratic]

/-- **The critical section.**  Let the free state have a fibre integral over `L` along `M`.  On each
translate of `L` through the section the action has one critical point; these points form a section
`M₁`, the action couples it with no vector orthogonal to it, and its values on `M₁` are the exponent
of the integral. -/
theorem exists_criticalSection [Fintype ρ'] {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {Ψ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (hM : IsSymplecticEmbedding n W.deg deg' M)
    (h : IsFibreIntegral n P.aPart W.deg deg' M L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing)) Ψ κ) :
    ∃ M₁, IsSymplecticEmbedding n W.deg deg' M₁ ∧
      (∀ x v, v = M₁ x ↔ v - M x ∈ L ∧ ∀ l ∈ L, actionValue W v l = 0) ∧
      (∀ x v, (∀ y, coordinatePairing n W.deg (M₁ y) v = 0) → actionValue W (M₁ x) v = 0) ∧
      ∀ x y, Ψ [⟨Sum.inl x, (1 : ℝ)⟩, ⟨Sum.inl y, (1 : ℝ)⟩] =
        actionCoeff (actionValue W (M₁ x) (M₁ y)) := by
  obtain ⟨m, de, e, f, σ, q, g, rfl, hdeg, horth, hdual, htop, -, -, hqq, hdet, -, hg₂, hFg, -⟩ :=
    id h
  have he := fun r y => (hdeg r y).1
  have hact := actionValue_eq_exponent_of_matrix he hg₂ hFg
  obtain ⟨M₁, hM₁, hsub, hcrit⟩ := exists_criticalRows hM.1 he hact hdet
  have hcrit' : ∀ x, ∀ l ∈ Submodule.span ℝ (Set.range e), actionValue W (M₁ x) l = 0 :=
    fun x l hl => (Submodule.span_le (p := LinearMap.ker (actionForm W (M₁ x)))).2
      (by rintro _ ⟨r, rfl⟩; exact hcrit x r) hl
  obtain ⟨f₁, -, horth₁, hdual₁, htop₁, -⟩ :=
    exists_frame_of_sub_mem σ hM hM₁ hsub hdeg horth hdual htop
  have hemb : IsSymplecticEmbedding n W.deg deg' M₁ := by
    refine isSymplecticEmbedding_of_rows hM₁ fun x x' => ?_
    have hz : ∀ {N : Bool × ι × ρ' → Bool × ι × W.Res → ℝ} (y y' : Bool × ι × ρ'),
        (∀ r, coordinatePairing n W.deg (e r) (N y) = 0) →
          pairingForm W.deg n (M₁ y' - M y') (N y) = 0 := fun {N} y y' hN =>
      (Submodule.span_le (p := LinearMap.ker ((pairingForm W.deg n).flip (N y)))).2
        (by rintro _ ⟨r, rfl⟩; exact hN r) (hsub y')
    have h₁ := hz (N := M₁) x' x fun r => (horth₁ r x').1
    have h₂ := hz (N := M) x x' fun r => (horth r x).1
    rw [LinearMap.map_sub₂, sub_eq_zero] at h₁ h₂
    have h₃ := coordinatePairing_rows hM x x'
    exact h₁.trans ((coordinatePairing_symm W.deg _ _).trans (h₂.trans
      ((coordinatePairing_symm W.deg _ _).trans h₃)))
  refine ⟨M₁, hemb, fun x v => ⟨?_, fun ⟨hv, hv'⟩ => ?_⟩,
    fun x v hv => actionValue_eq_zero_of_critical hemb horth₁
      (fun r s => ⟨(hdual r s).1, hdual₁ r s⟩) htop₁ hact hdet hcrit x hv,
    apply_pair_of_critical (κ := κ) hM₁ hcrit' ?_⟩
  · rintro rfl
    exact ⟨hsub x, hcrit' x⟩
  · have hd : v - M₁ x ∈ Submodule.span ℝ (Set.range e) := by
      have := sub_mem hv (hsub x)
      rwa [sub_sub_sub_cancel_right] at this
    have hsum := eq_sum_of_mem_span_lines (fun r s => (hdual r s).2) hd
    have h₀ : (fun t => coordinatePairing n W.deg (v - M₁ x) (f t)) = 0 :=
      Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun r => by
        have h₁ : actionForm W (v - M₁ x) (e r) = 0 := by
          rw [LinearMap.map_sub₂, sub_eq_zero]
          exact (hv' _ (Submodule.subset_span ⟨r, rfl⟩)).trans (hcrit x r).symm
        have hq : ∀ t, actionForm W (e t) (e r) = q t r := fun t => hact t r
        rw [hsum] at h₁
        simpa [hq, Matrix.vecMul, dotProduct] using h₁)
    rw [← sub_eq_zero]
    exact hsum.trans (Finset.sum_eq_zero fun t _ => by rw [congrFun h₀ t, Pi.zero_apply, zero_smul])
  · exact isFibreIntegral_exp_of_sub_mem hM hM₁ hsub h

end Rows

end QuantisationTheory.BVBFV
