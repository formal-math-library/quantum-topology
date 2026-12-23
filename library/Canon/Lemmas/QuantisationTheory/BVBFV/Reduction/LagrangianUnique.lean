/-
Fibre integrals over one Lagrangian subspace.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FrameChange
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LineSubstitution
import Canon.FieldTheoryResults.BVBFV.ResidualFrame

/-!
# Fibre integrals over one Lagrangian subspace

The lines of a fibre integral span a Lagrangian subspace of the orthogonal of the image.  Two
families that span the same subspace differ by a matrix that preserves degrees.  The exponents are
then congruent, when the constant of the series does not vanish at order zero, the averages agree,
and the Gaussian integral and the Berezinian of the frame change by inverse factors.

## Main results

* `QuantisationTheory.BVBFV.gaussianFactor_eq_of_lines`: the constant factor.
* `Supplements.eq_of_isLagrangianFrame`: averages and constants for any number of even
  lines.
* `QuantisationTheory.BVBFV.isFibreIntegral_unique`: the fibre integral over a Lagrangian subspace is
  unique.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {ι ρ X : Type} [Fintype ι] [Fintype ρ] {deg : ρ → ℕ}

/-- Homogeneous vectors pair only in degrees with sum `-1`. -/
theorem coordinatePairing_eq_zero_of_degrees {v w : Bool × ι × ρ → ℝ} {a b : ℤ}
    (hv : ∀ y, coordinateDegree deg y ≠ a → v y = 0)
    (hw : ∀ y, coordinateDegree deg y ≠ b → w y = 0) (h : a + b ≠ -1) :
    coordinatePairing n deg v w = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
  have key : ∀ k : Bool, v (k, i, r) * w (!k, i, r) = 0 := fun k => by
    by_cases hk : coordinateDegree deg (k, i, r) = a
    · rw [hw _ fun hk' => h ?_, mul_zero]
      rw [← hk, ← hk']
      cases k <;> simp [coordinateDegree]
    · rw [hv _ hk, zero_mul]
  rw [show v (false, i, r) * w (true, i, r) = 0 from key false,
    show v (true, i, r) * w (false, i, r) = 0 from key true, add_zero, mul_zero]

section Lines

variable {m m' : ℕ} {e f : Fin m → Bool × ι × ρ → ℝ} {e' f' : Fin m' → Bool × ι × ρ → ℝ}

/-- A vector in the span of lines with a dual family. -/
theorem eq_sum_of_mem_span_lines
    (hdual : ∀ r s, coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0)
    {v : Bool × ι × ρ → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range e)) :
    v = ∑ t, coordinatePairing n deg v (f t) • e t := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  refine Finset.sum_congr rfl fun t _ => congrArg (· • e t) ?_
  show c t = pairingForm deg n (∑ s, c s • e s) (f t)
  simp [pairingForm_apply, hdual]

/-- Lines with a dual family are independent. -/
theorem linearIndependent_lines
    (hdual : ∀ r s, coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) :
    LinearIndependent ℝ e := by
  refine Fintype.linearIndependent_iff.2 fun c hc t => ?_
  have h : pairingForm deg n (∑ s, c s • e s) (f t) = 0 := by rw [hc, map_zero]; rfl
  simpa [pairingForm_apply, hdual] using h

/-- The matrix from one family of lines to another one of the same subspace is invertible. -/
theorem lineMatrix_mul_eq_one
    (hdual : ∀ r s, coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0)
    (hdual' : ∀ r s, coordinatePairing n deg (e' r) (f' s) = if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range e')) :
    (Matrix.of fun t r => coordinatePairing n deg (e' r) (f t)) *
      (Matrix.of fun r t => coordinatePairing n deg (e t) (f' r)) = 1 := by
  ext s t
  have h := eq_sum_of_mem_span_lines hdual'
    (hspan ▸ Submodule.subset_span (Set.mem_range_self t) : e t ∈ _)
  have h2 : pairingForm deg n (e t) (f s) =
      pairingForm deg n (∑ r, coordinatePairing n deg (e t) (f' r) • e' r) (f s) := by rw [← h]
  rw [pairingForm_apply, hdual] at h2
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, pairingForm_apply] at h2
  rw [Matrix.mul_apply, Matrix.one_apply, if_congr eq_comm rfl rfl, h2]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end Lines

variable {ρ' : Type} [Fintype ρ'] {deg' : ρ' → ℕ} {m : ℕ} {de de' : Fin m → ℤ}
  {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {e f e' f' : Fin m → Bool × ι × ρ → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ}

/-- **The constant of a fibre integral does not depend on the frame of the Lagrangian subspace.** -/
theorem gaussianFactor_eq_of_lines
    (σ σ' : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (hdeg : ∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧
      coordinatePairing n deg (f r) (M x) = 0)
    (hdual : ∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
      coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0)
    (htop : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤)
    (hpar : ∀ z, Even (coordinateDegree deg (σ z)) ↔ Even (frameDegree deg' de z))
    (hdeg' : ∀ r y, (coordinateDegree deg y ≠ de' r → e' r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de' r → f' r y = 0))
    (horth' : ∀ r x, coordinatePairing n deg (e' r) (M x) = 0 ∧
      coordinatePairing n deg (f' r) (M x) = 0)
    (hdual' : ∀ r s, coordinatePairing n deg (e' r) (e' s) = 0 ∧
      coordinatePairing n deg (e' r) (f' s) = if r = s then 1 else 0)
    (hpar' : ∀ z, Even (coordinateDegree deg (σ' z)) ↔ Even (frameDegree deg' de' z))
    (hL : Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range e'))
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r) :
    gaussianFactor de' ((Matrix.of fun t r => coordinatePairing n deg (e' r) (f t))ᵀ * q *
        (Matrix.of fun t r => coordinatePairing n deg (e' r) (f t)))
        (frameBerezinian deg' de' σ' M e' f') =
      gaussianFactor de q (frameBerezinian deg' de σ M e f) := by
  set A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun t r => coordinatePairing n deg (e' r) (f t)
    with hAdef
  have hAdet : A.det ≠ 0 := by
    have h := congrArg Matrix.det (lineMatrix_mul_eq_one (fun r s => (hdual r s).2)
      (fun r s => (hdual' r s).2) hL)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have hApres : ∀ t r, A t r ≠ 0 → de t = de' r := fun t r h => by_contra fun hne => h
    (coordinatePairing_eq_zero_of_degrees (fun y => (hdeg' r y).1) (fun y => (hdeg t y).2)
      (by omega))
  obtain ⟨π, hπ⟩ : ∃ π : Fin m ≃ Fin m, ∀ r, de' r = de (π r) := by
    have h := hAdet
    rw [Matrix.det_apply] at h
    obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨π, fun r => by_contra fun hne => hπ ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ r), smul_zero]
    exact by_contra fun h0 => hne (hApres _ _ h0).symm
  -- the second frame in the first one, a triangular change
  let Z := (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m
  let R : Z → Bool × ι × ρ → ℝ := Sum.elim M (Sum.elim e f)
  let R' : Z → Bool × ι × ρ → ℝ := Sum.elim M (Sum.elim e' f')
  let d : Z → ℤ := frameDegree deg' de
  let d' : Z → ℤ := frameDegree deg' de'
  let τ : Z ≃ Z := (Equiv.refl (Bool × ι × ρ')).sumCongr (π.sumCongr π)
  have hτ : ∀ z, d (τ z) = d' z := by
    rintro (x | r | r)
    exacts [rfl, (hπ r).symm, congrArg (-1 - ·) (hπ r).symm]
  let v : Fin m → Bool × ι × ρ → ℝ := fun r =>
    f' r - ∑ t, coordinatePairing n deg (f' r) (e t) • f t
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => A (π s) r
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => coordinatePairing n deg (v r) (f (π s))
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => coordinatePairing n deg (f' r) (e (π s))
  let T : Matrix Z Z ℝ := Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks B 0 C D)
  have hfe : ∀ r s, coordinatePairing n deg (f r) (e s) = if r = s then 1 else 0 := fun r s =>
    (coordinatePairing_symm deg _ _).trans ((hdual s r).2.trans (if_congr eq_comm rfl rfl))
  have hv : ∀ r, v r = ∑ t, coordinatePairing n deg (v r) (f t) • e t := fun r => by
    refine eq_sum_of_mem_span_lines (fun r s => (hdual r s).2)
      ((mem_lagrangian_iff horth htop hdual _).2 ⟨fun x => ?_, fun s => ?_⟩)
    · show pairingForm deg n (v r) (M x) = 0
      simp [v, pairingForm_apply, (horth' r x).2, fun t => (horth t x).2]
    · show pairingForm deg n (v r) (e s) = 0
      simp [v, pairingForm_apply, hfe]
  have hcol : ∀ (z : Z) (y : Bool × ι × ρ), (∑ z', T z z' * R (τ z') y) =
      (∑ x, T z (Sum.inl x) * M x y) + ((∑ s, T z (Sum.inr (Sum.inl s)) * e (π s) y) +
        ∑ s, T z (Sum.inr (Sum.inr s)) * f (π s) y) := fun z y =>
    (Fintype.sum_sum_type _).trans (congrArg _ (Fintype.sum_sum_type _))
  have hR : ∀ z, R' z = fun y => ∑ z', T z z' * R (τ z') y := by
    intro z
    funext y
    rw [hcol]
    rcases z with x | r | r
    · simp [T, R', Matrix.one_apply]
    · have h := congrFun (eq_sum_of_mem_span_lines (fun r s => (hdual r s).2)
        (hL ▸ Submodule.subset_span (Set.mem_range_self r) : e' r ∈ _)) y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      simp only [T, R', Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero]
      exact h.trans (π.sum_comp fun s => coordinatePairing n deg (e' r) (f s) * e s y).symm
    · have h := congrFun (hv r) y
      simp only [v, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_eq_iff_eq_add]
        at h
      simp only [T, R', Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      exact h.trans (congrArg₂ (· + ·)
        (π.sum_comp fun s => coordinatePairing n deg (v r) (f s) * e s y).symm
        (π.sum_comp fun s => coordinatePairing n deg (f' r) (e s) * f s y).symm)
  have hvdeg : ∀ r y, coordinateDegree deg y ≠ -1 - de' r → v r y = 0 := fun r y hy => by
    simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, (hdeg' r y).2 hy,
      zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : de t = de' r
    · rw [(hdeg t y).2 (by rwa [ht]), mul_zero]
    · rw [coordinatePairing_eq_zero_of_degrees (fun y => (hdeg' r y).2) (fun y => (hdeg t y).1)
        (by omega), zero_mul]
  have hT : ∀ z z', T z z' ≠ 0 → d' z = d' z' := by
    intro z z' h
    by_contra hne
    apply h
    rcases z with x | r | r <;> rcases z' with x' | s | s
    · exact Matrix.one_apply_ne fun e => hne (by rw [e])
    · rfl
    · rfl
    · rfl
    · exact by_contra fun h0 => hne ((hApres (π s) r h0).symm.trans (hπ s).symm)
    · rfl
    · rfl
    · exact coordinatePairing_eq_zero_of_degrees (hvdeg r) (fun y => (hdeg (π s) y).2) (by
        rw [← hπ]; have : -1 - de' r ≠ de' s := hne; omega)
    · exact coordinatePairing_eq_zero_of_degrees (fun y => (hdeg' r y).2)
        (fun y => (hdeg (π s) y).1) (by
          rw [← hπ]; have : -1 - de' r ≠ -1 - de' s := hne; omega)
  have hTdet : ∀ (p : Z → Prop) [DecidablePred p],
      (T.submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).det =
        (B.submatrix (fun a : {a // p (Sum.inr (Sum.inl a))} => a.1) (fun a => a.1)).det *
          (D.submatrix (fun a : {a // p (Sum.inr (Sum.inr a))} => a.1) (fun a => a.1)).det := by
    intro p _
    refine (det_part_lowerTriangular p T fun a b => rfl).trans ?_
    refine (congrArg₂ (· * ·) (det_part_one (fun a => p (Sum.inl a)) rfl) ?_).trans (one_mul _)
    exact det_part_lowerTriangular (fun b => p (Sum.inr b)) (Matrix.fromBlocks B 0 C D)
      fun a b => rfl
  have hBD : B * Dᵀ = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply, ← (hdual' r s).2]
    have h := congrArg (fun w => pairingForm deg n w (f' s))
      (eq_sum_of_mem_span_lines (fun r s => (hdual r s).2)
        (hL ▸ Submodule.subset_span (Set.mem_range_self r) : e' r ∈ _))
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, pairingForm_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) ((π.sum_comp fun t =>
      coordinatePairing n deg (e' r) (f t) * coordinatePairing n deg (e t) (f' s)).trans h.symm)
    exact congrArg (coordinatePairing n deg (e' r) (f (π t)) * ·) (coordinatePairing_symm deg _ _)
  have hBpres : ∀ r s, B r s ≠ 0 → de' r = de' s := fun r s h =>
    (hApres (π s) r h).symm.trans (hπ s).symm
  have hDB : ∀ p : Fin m → Prop, [DecidablePred p] → (∀ r s, de' r = de' s → (p r ↔ p s)) →
      (B.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det *
        (D.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det = 1 := fun p _ hp => by
    rw [← Matrix.det_transpose (D.submatrix _ _), Matrix.transpose_submatrix, ← Matrix.det_mul,
      ← submatrix_mul_of_preserves_left B Dᵀ p
        fun i k hi hik => (hp i k (hBpres i k hik)).1 hi, hBD,
      Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]
  have hpart : ∀ Q : ℤ → Prop, [DecidablePred Q] →
      (∀ z, Q (d (σ.symm (σ' z))) ↔ Q (d' z)) →
      |((Matrix.of fun z z' => R' z (σ' z')).submatrix
          (fun x : {x // Q (d' x)} => x.1) (fun x => x.1)).det| =
        |(B.submatrix (fun a : {a // Q (de' a)} => a.1) (fun a => a.1)).det| *
            |(D.submatrix (fun a : {a // Q (-1 - de' a)} => a.1) (fun a => a.1)).det| *
          |((Matrix.of fun z z' => R z (σ z')).submatrix
            (fun x : {x // Q (d x)} => x.1) (fun x => x.1)).det| := by
    intro Q _ hQ
    rw [show (Matrix.of fun z z' => R' z (σ' z')) = T * Matrix.of fun z z' => R (τ z) (σ' z') from
        Matrix.ext fun z z' => congrFun (hR z) (σ' z'),
      submatrix_mul_of_preserves_left T _ (fun x => Q (d' x)) fun i k hi hik => hT i k hik ▸ hi,
      Matrix.det_mul, abs_mul, hTdet fun x => Q (d' x), abs_mul]
    refine congrArg _ ((congrArg (fun V : Matrix _ _ ℝ => |V.det|) (Matrix.ext fun x y => ?_)).trans
      (abs_det_submatrix_equiv ((Matrix.of fun z z' => R z (σ z')).submatrix
            (fun x : {x // Q (d x)} => x.1) (fun x => x.1))
          (τ.subtypeEquiv fun z => by rw [hτ])
          ((σ'.trans σ.symm).subtypeEquiv fun z => (hQ z).symm)))
    exact congrArg (R (τ x.1)) (σ.apply_symm_apply _).symm
  have heven : ∀ z, Even (d (σ.symm (σ' z))) ↔ Even (d' z) := fun z => by
    have h := hpar (σ.symm (σ' z))
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans (hpar' z)
  set Be := (B.submatrix (fun a : {a // Even (de' a)} => a.1) (fun a => a.1)).det with hBe
  set Bo := (B.submatrix (fun a : {a // Odd (de' a)} => a.1) (fun a => a.1)).det with hBo
  have hDe := hDB (fun r => Even (de' r)) fun r s h => by rw [h]
  have hDo := hDB (fun r => Odd (de' r)) fun r s h => by rw [h]
  have hBe0 : Be ≠ 0 := left_ne_zero_of_mul (hDe.trans_ne one_ne_zero)
  have hBo0 : Bo ≠ 0 := left_ne_zero_of_mul (hDo.trans_ne one_ne_zero)
  have hswap : ∀ (p q : Fin m → Prop) [DecidablePred p] [DecidablePred q], (∀ r, p r ↔ q r) →
      (D.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det =
        (D.submatrix (fun a : {a // q a} => a.1) (fun a => a.1)).det := fun p q _ _ hpq =>
    (Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight hpq)
      (D.submatrix (fun a : {a // q a} => a.1) (fun a => a.1)))
  have hBer : frameBerezinian deg' de' σ' M e' f' =
      (|Be| / |Bo|) ^ 2 * frameBerezinian deg' de σ M e f := by
    have h1 := hpart Even heven
    have h2 := hpart Odd fun z => by
      simpa only [← Int.not_even_iff_odd] using not_congr (heven z)
    rw [hswap (fun r => Even (-1 - de' r)) (fun r => Odd (de' r))
      fun r => by simp [Int.even_sub, Int.not_even_iff_odd], eq_inv_of_mul_eq_one_right hDo,
      abs_inv] at h1
    rw [hswap (fun r => Odd (-1 - de' r)) (fun r => Even (de' r))
      fun r => by simp [Int.odd_sub], eq_inv_of_mul_eq_one_right hDe, abs_inv] at h2
    refine (congrArg₂ (· / ·) h1 h2).trans ?_
    have key : ∀ x y : ℝ, |Be| * |Bo|⁻¹ * x / (|Bo| * |Be|⁻¹ * y) =
        (|Be| / |Bo|) ^ 2 * (x / y) := fun x y => by
      rw [← abs_ne_zero] at hBe0 hBo0
      by_cases hy : y = 0
      · simp [hy]
      · field_simp
    exact key _ _
  have hgauss := gaussianNormalisation_congr de' (q := q.submatrix π π) (P := Bᵀ)
    (fun r s => by rw [hπ, hπ]; exact hq _ _) (fun r s h => (hBpres s r h).symm)
    (by
      rw [Matrix.det_transpose]
      exact left_ne_zero_of_mul (((Matrix.det_mul _ _).symm.trans
        ((congrArg Matrix.det hBD).trans Matrix.det_one)).trans_ne one_ne_zero)) 1
  have hqq : Bᵀᵀ * q.submatrix π π * Bᵀ = Aᵀ * q * A := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, B, Matrix.of_apply]
    refine (π.sum_comp fun u => (∑ t, A (π t) r * q (π t) u) * A u s).trans ?_
    exact Finset.sum_congr rfl fun u _ => congrArg (· * _) (π.sum_comp fun t => A t r * q t u)
  have hre : gaussianNormalisation de' (q.submatrix π π) 1 = gaussianNormalisation de q 1 := by
    rw [show de' = de ∘ π from funext hπ]
    exact gaussianNormalisation_reindex π de q 1
  have htr : ∀ (p : Fin m → Prop) [DecidablePred p],
      (Bᵀ.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det =
        (B.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det := fun p _ =>
    (congrArg Matrix.det (Matrix.transpose_submatrix B _ _).symm).trans (Matrix.det_transpose _)
  rw [hqq, hre, htr, htr] at hgauss
  have hcE : Fintype.card {r // Even (de' r)} = Fintype.card {r // Even (de r)} :=
    Fintype.card_congr (π.subtypeEquiv fun r => by rw [hπ])
  have hcO : Fintype.card {r // Odd (de' r)} = Fintype.card {r // Odd (de r)} :=
    Fintype.card_congr (π.subtypeEquiv fun r => by rw [hπ])
  rw [gaussianFactor, gaussianFactor, hcE, hcO, hBer, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_nonneg (abs_nonneg _) (abs_nonneg _)), Complex.ofReal_mul, ← mul_assoc,
    hgauss]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ρ' : Type} {deg' : ρ' → ℕ} [Fintype ρ']

/-- **Gaussian averages over one Lagrangian subspace agree,** and so do their constants, for series
whose constant does not vanish at order zero. -/
theorem _root_.Supplements.eq_of_isLagrangianFrame {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Ψ Ψ' : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) StateRing)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0) {m m' : ℕ} {de : Fin m → ℤ} {de' : Fin m' → ℤ}
    {e f : Fin m → Bool × ι × ρ → ℝ} {e' f' : Fin m' → Bool × ι × ρ → ℝ}
    {σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ}
    {σ' : (Bool × ι × ρ') ⊕ Fin m' ⊕ Fin m' ≃ Bool × ι × ρ} {q : Matrix (Fin m) (Fin m) ℝ}
    {q' : Matrix (Fin m') (Fin m') ℝ}
    {g : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point → StateRing}
    {g' : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de')).Point → StateRing}
    (hL : IsLagrangianFrame n deg M L de e f) (hL' : IsLagrangianFrame n deg M L de' e' f')
    (hpar : ∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x))
    (hpar' : ∀ x, Even (coordinateDegree deg (σ' x)) ↔ Even (frameDegree deg' de' x))
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hq' : ∀ r s, de' r + de' s ≠ 0 → q' r s = 0) (hdet' : q'.det ≠ 0)
    (hg : g ∈ formalFunctionals ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de))
      StateRing)
    (hg0 : ∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
    (hg0' : ∀ r s, PowerSeries.coeff 0 (g' [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
    (heq : comap (fibreMap n aPart deg deg' de e M) F = mul (exp (seriesQuadratic de q _)) g)
    (heq' : comap (fibreMap n aPart deg deg' de' e' M) F =
      mul (exp (seriesQuadratic de' q' _)) g')
    (hexp : IsSeriesExpectation de q _ g Ψ) (hexp' : IsSeriesExpectation de' q' _ g' Ψ') :
    Ψ = Ψ' ∧ gaussianFactor de q (frameBerezinian deg' de σ M e f) =
      gaussianFactor de' q' (frameBerezinian deg' de' σ' M e' f') := by
  obtain ⟨hL, hdeg, horth, hdual, htop⟩ := hL
  obtain ⟨hL', hdeg', horth', hdual', -⟩ := hL'
  have hspan := hL.trans hL'.symm
  obtain rfl : m = m' := by
    have h1 := finrank_span_eq_card (linearIndependent_lines fun r s => (hdual r s).2)
    have h2 := finrank_span_eq_card (linearIndependent_lines fun r s => (hdual' r s).2)
    rw [Fintype.card_fin] at h1 h2
    rw [← h1, ← h2, hspan]
  set A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun t r => coordinatePairing n deg (e' r) (f t)
    with hAdef
  have hA : ∀ t r, A t r ≠ 0 → de t = de' r := fun t r h => by_contra fun hne => h
    (coordinatePairing_eq_zero_of_degrees (fun y => (hdeg' r y).1) (fun y => (hdeg t y).2)
      (by omega))
  have hee : ∀ r, e' r = ∑ t, A t r • e t := fun r =>
    eq_sum_of_mem_span_lines (fun r s => (hdual r s).2)
      (hspan ▸ Submodule.subset_span (Set.mem_range_self r))
  have hc := comap_lineChange_fibreMap (deg' := deg') (M := M) hF (fun r y => (hdeg r y).1)
    (fun r y => (hdeg' r y).1) hA hee
  rw [heq, heq', comap_mul, comap_exp _ (twist_seriesQuadratic de _ q fun r s => (hq r s).2),
    comap_lineChange_seriesQuadratic hA] at hc
  have hempty : ∀ {k : ℕ} {d : Fin k → ℤ} {c : Fin k → Bool × ι × ρ → ℝ}
      {p : Matrix (Fin k) (Fin k) ℝ}
      {u : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace d)).Point → StateRing},
      comap (fibreMap n aPart deg deg' d c M) F = mul (exp (seriesQuadratic d p _)) u →
        u [] = F [] := fun h => by
    have h1 := congrFun h []
    rw [comap_nil] at h1
    simpa [exp, pow, BVBFV.one, mul, splits] using h1.symm
  have hqq : Aᵀ * q * A = q' := by
    ext r s
    have h1 := congrFun hc [unitLine de' _ r, unitLine de' _ s]
    rw [mul_exp_pair fun a => seriesQuadratic_eq_zero de' _ _ [a] (by simp),
      mul_exp_pair fun a => seriesQuadratic_eq_zero de' _ _ [a] (by simp), comap_nil, hempty heq,
      hempty heq'] at h1
    have h2 : PowerSeries.coeff 0 (comap (lineChange _ de de' A) g
        [unitLine de' _ r, unitLine de' _ s]) = 0 := by
      have hsmul : ∀ (c : ℝ) (x : StateRing), PowerSeries.coeff 0 x = 0 →
          PowerSeries.coeff 0 (c • x) = 0 := fun c x hx => by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hx ⊢
        rw [Algebra.smul_def, map_mul, hx, mul_zero]
      rw [comap_lineChange_cons hA hg r 1, one_smul, map_sum]
      refine Finset.sum_eq_zero fun t _ => hsmul _ _ ?_
      rw [comap_lineChange_cons hA (insertion_mem hg _) s 1, one_smul, map_sum]
      refine Finset.sum_eq_zero fun u _ => hsmul _ _ ?_
      rw [comap_nil]
      exact hg0 t u
    have h4 : PowerSeries.coeff 0 (g' [unitLine de' _ r, unitLine de' _ s]) = 0 := hg0' r s
    have h3 := congrArg (PowerSeries.coeff 0) h1
    rw [map_add, map_add, h2, h4, add_zero, add_zero] at h3
    refine eq_of_coeff_mul_eq h0 ?_
    simpa [seriesQuadratic] using h3
  rw [hqq] at hc
  have hgg := eq_of_mul_exp_eq (twist_seriesQuadratic de' _ q' hq') hc
  have hAdet : A.det ≠ 0 := fun h => hdet' (by rw [← hqq, Matrix.det_mul, h, mul_zero])
  refine ⟨isSeriesExpectation_lineChange hA ?_ hg hexp (hgg ▸ hexp'), ?_⟩
  · have hu : IsUnit A.det := hAdet.isUnit
    rw [← hqq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.mul_one]
  · rw [← hqq]
    exact (gaussianFactor_eq_of_lines σ σ' hdeg horth hdual htop hpar hdeg' horth' hdual' hpar'
      hspan fun r s => (hq r s).1).symm

/-- **The fibre integral over a Lagrangian subspace is unique**, for series whose constant does not
vanish at order zero. -/
theorem isFibreIntegral_unique {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Ψ Ψ' : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {κ κ' : LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) StateRing)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (h : IsFibreIntegral n aPart deg deg' M L F Ψ κ)
    (h' : IsFibreIntegral n aPart deg deg' M L F Ψ' κ') : Ψ = Ψ' ∧ κ = κ' := by
  obtain ⟨m, de, e, f, σ, q, g, hL, hdeg, horth, hdual, htop, hpar, -, hq, -, hg, hg0, heq, hexp,
    rfl⟩ := h
  obtain ⟨m', de', e', f', σ', q', g', hL', hdeg', horth', hdual', htop', hpar', -, hq', hdet', -,
    hg0', heq', hexp', rfl⟩ := h'
  exact Supplements.eq_of_isLagrangianFrame hF h0 ⟨hL, hdeg, horth, hdual, htop⟩
    ⟨hL', hdeg', horth', hdual', htop'⟩ hpar hpar' hq (fun r s => (hq' r s).2) hdet' hg hg0 hg0' heq
    heq' hexp hexp'

end QuantisationTheory.BVBFV
