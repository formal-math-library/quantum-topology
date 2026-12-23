/-
Lagrangian frames when the smaller coordinates move along the Lagrangian subspace.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LaplacianFrame

/-!
# Frames of a moved zero section

A hedgehog fibration of residual fields with a Lagrangian subspace `L` of the fibre has many zero
sections.  If two of them differ by vectors of `L`, a frame of the one and `L` becomes a frame of
the other with the same lines and the same Berezinian.

## Main results

* `QuantisationTheory.BVBFV.exists_frame_of_sub_mem`: the frame of the moved section.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ} {deg' : ρ' → ℕ}
  {m : ℕ} {de : Fin m → ℤ} {M M₀ : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {e f e' f' : Fin m → Bool × ι × ρ → ℝ}

omit [Fintype ρ] in
/-- The Berezinian of a frame does not see a change of the rows by a matrix that keeps degrees and
has determinant one on each part. -/
theorem frameBerezinian_eq_of_rows (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (T : Matrix ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ℝ)
    (hT : ∀ z z', T z z' ≠ 0 → frameDegree deg' de z = frameDegree deg' de z')
    (hdet : ∀ (p : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m → Prop) [DecidablePred p],
      (T.submatrix (fun x : {x // p x} => x.1) fun x => x.1).det = 1)
    (hR : ∀ z y, Sum.elim M₀ (Sum.elim e' f') z y =
      ∑ z', T z z' * Sum.elim M (Sum.elim e f) z' y) :
    frameBerezinian deg' de σ M₀ e' f' = frameBerezinian deg' de σ M e f := by
  have key : ∀ (p : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m → Prop) [DecidablePred p],
      (∀ z z', frameDegree deg' de z = frameDegree deg' de z' → p z → p z') →
      (Matrix.of fun x y : {x // p x} => Sum.elim M₀ (Sum.elim e' f') x.1 (σ y.1)).det =
        (Matrix.of fun x y : {x // p x} => Sum.elim M (Sum.elim e f) x.1 (σ y.1)).det := by
    intro p _ hp
    have h := congrArg Matrix.det (submatrix_mul_of_preserves_left T
      (Matrix.of fun z z' => Sum.elim M (Sum.elim e f) z (σ z')) p
      fun i k hi hik => hp i k (hT i k hik) hi)
    rw [Matrix.det_mul, hdet, one_mul] at h
    refine Eq.trans (congrArg Matrix.det (Matrix.ext fun x y => ?_)) h
    exact hR x.1 (σ y.1)
  rw [frameBerezinian, frameBerezinian, key _ fun z z' h hz => h ▸ hz,
    key _ fun z z' h hz => h ▸ hz]

omit [Fintype ρ] in
/-- Multiples of the lines may be added to the rows of the smaller coordinates. -/
theorem frameBerezinian_add_lines (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    {c : Bool × ι × ρ' → Fin m → ℝ} (hc : ∀ x r, c x r ≠ 0 → coordinateDegree deg' x = de r)
    (h : ∀ x, M₀ x = M x + ∑ r, c x r • e r) :
    frameBerezinian deg' de σ M₀ e f = frameBerezinian deg' de σ M e f := by
  let T : Matrix ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun x => Sum.elim (c x) fun _ => 0) 0 1
  refine frameBerezinian_eq_of_rows σ T ?_ (fun p _ =>
    (det_part_upperTriangular p T fun _ _ => rfl).trans ((congrArg₂ (· * ·)
      (det_part_one (fun a => p (Sum.inl a)) rfl)
      (det_part_one (fun b => p (Sum.inr b)) rfl)).trans (one_mul 1))) ?_
  · rintro (x | z) (x' | z') hT
    · exact congrArg _ (congrArg Sum.inl (by_contra fun hne => hT (Matrix.one_apply_ne hne)))
    · rcases z' with r | r
      exacts [hc x r hT, absurd rfl hT]
    · exact absurd rfl hT
    · exact congrArg _ (congrArg Sum.inr (by_contra fun hne => hT (Matrix.one_apply_ne hne)))
  · rintro (x | z) y
    · simp [T, h, Matrix.one_apply]
    · simp [T, Matrix.one_apply]

omit [Fintype ρ] in
/-- Combinations of the rows of the smaller coordinates may be taken from the conjugates. -/
theorem frameBerezinian_sub_rows (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    {D : Fin m → Bool × ι × ρ' → ℝ} (hD : ∀ r x, D r x ≠ 0 → coordinateDegree deg' x = -1 - de r)
    (h : ∀ r, f' r = f r - ∑ x, D r x • M x) :
    frameBerezinian deg' de σ M e f' = frameBerezinian deg' de σ M e f := by
  let T : Matrix ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun z x => Sum.elim (fun _ => 0) (fun r => -D r x) z) 1
  refine frameBerezinian_eq_of_rows σ T ?_ (fun p _ =>
    (det_part_lowerTriangular p T fun _ _ => rfl).trans ((congrArg₂ (· * ·)
      (det_part_one (fun a => p (Sum.inl a)) rfl)
      (det_part_one (fun b => p (Sum.inr b)) rfl)).trans (one_mul 1))) ?_
  · rintro (x | z) (x' | z') hT
    · exact congrArg _ (congrArg Sum.inl (by_contra fun hne => hT (Matrix.one_apply_ne hne)))
    · exact absurd rfl hT
    · rcases z with r | r
      exacts [absurd rfl hT, (hD r x' fun h0 => hT (neg_eq_zero.2 h0)).symm]
    · exact congrArg _ (congrArg Sum.inr (by_contra fun hne => hT (Matrix.one_apply_ne hne)))
  · rintro (x | r | r) y
    · simp [T, Matrix.one_apply]
    · simp [T, Matrix.one_apply]
    · simp [T, h, Matrix.one_apply, sub_eq_neg_add]

/-- The rows of a symplectic embedding pair as the smaller coordinates. -/
theorem coordinatePairing_rows (hM : IsSymplecticEmbedding n deg deg' M) (x x' : Bool × ι × ρ') :
    coordinatePairing n deg (M x) (M x') = pairingMatrix n deg' x x' := by
  have h := hM.2 (Pi.single x 1) (Pi.single x' 1)
  rw [← pairingMatrix_apply_pairing n deg'] at h
  simpa [Pi.single_apply] using h

/-- **The frame of a moved section**: vectors of the Lagrangian subspace are added to the rows of
the smaller coordinates, and the conjugates are corrected by these rows. -/
theorem exists_frame_of_sub_mem (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
    (hM : IsSymplecticEmbedding n deg deg' M)
    (hM₀ : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M₀ x y = 0)
    (hsub : ∀ x, M₀ x - M x ∈ Submodule.span ℝ (Set.range e))
    (hdeg : ∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧
      coordinatePairing n deg (f r) (M x) = 0)
    (hdual : ∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
      coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0)
    (htop : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤) :
    ∃ f₀ : Fin m → Bool × ι × ρ → ℝ,
      (∀ r y, coordinateDegree deg y ≠ -1 - de r → f₀ r y = 0) ∧
      (∀ r x, coordinatePairing n deg (e r) (M₀ x) = 0 ∧
        coordinatePairing n deg (f₀ r) (M₀ x) = 0) ∧
      (∀ r s, coordinatePairing n deg (e r) (f₀ s) = if r = s then 1 else 0) ∧
      Submodule.span ℝ (Set.range M₀ ∪ Set.range e ∪ Set.range f₀) = ⊤ ∧
      frameBerezinian deg' de σ M₀ e f₀ = frameBerezinian deg' de σ M e f := by
  let B := pairingForm (ι := ι) deg n
  let Q := pairingMatrix (ι := ι) n deg'
  let c : Bool × ι × ρ' → Fin m → ℝ := fun x r => B (M₀ x - M x) (f r)
  have hc : ∀ x, M₀ x = M x + ∑ r, c x r • e r := fun x =>
    sub_eq_iff_eq_add'.1 (eq_sum_of_mem_span_lines (fun r s => (hdual r s).2) (hsub x))
  have hcdeg : ∀ x r, c x r ≠ 0 → coordinateDegree deg' x = de r := fun x r h =>
    by_contra fun hne => h (coordinatePairing_eq_zero_of_degrees (a := coordinateDegree deg' x)
      (fun y hy => by rw [Pi.sub_apply, hM₀ x y hy, hM.1 x y hy, sub_zero])
      (fun y => (hdeg r y).2) (by omega))
  let D : Fin m → Bool × ι × ρ' → ℝ := fun s x => ∑ x', c x' s * Q x' x
  let f₀ : Fin m → Bool × ι × ρ → ℝ := fun s => f s - ∑ x, D s x • M₀ x
  have hee : ∀ r s, B (e r) (e s) = 0 := fun r s => (hdual r s).1
  have hef : ∀ r s, B (e r) (f s) = if r = s then 1 else 0 := fun r s => (hdual r s).2
  have hfe : ∀ r s, B (f r) (e s) = if r = s then 1 else 0 := fun r s =>
    (coordinatePairing_symm deg _ _).trans ((hef s r).trans (if_congr eq_comm rfl rfl))
  have heM : ∀ r x, B (e r) (M x) = 0 := fun r x => (horth r x).1
  have hfM : ∀ r x, B (f r) (M x) = 0 := fun r x => (horth r x).2
  have hMe : ∀ r x, B (M x) (e r) = 0 := fun r x => (coordinatePairing_symm deg _ _).trans (heM r x)
  have hMM : ∀ x x', B (M x) (M x') = Q x x' := coordinatePairing_rows hM
  have heM₀ : ∀ r x, B (e r) (M₀ x) = 0 := fun r x => by simp [hc, heM, hee]
  have hM₀M₀ : ∀ x x', B (M₀ x) (M₀ x') = Q x x' := fun x x' => by
    simp [hc, hMM, hMe, heM, hee]
  have hfM₀ : ∀ r x, B (f r) (M₀ x) = c x r := fun r x => by simp [hc, hfM, hfe]
  have hDQ : ∀ r x, ∑ x', D r x' * Q x' x = c x r := fun r x => by
    have h := congrFun (congrFun (Matrix.mul_assoc (Matrix.of fun r x => c x r) Q Q) r) x
    rw [pairingMatrix_mul_self n deg', Matrix.mul_one] at h
    exact h
  have hDdeg : ∀ r x, D r x ≠ 0 → coordinateDegree deg' x = -1 - de r := fun r x h => by
    obtain ⟨x', -, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := hcdeg x' r (left_ne_zero_of_mul hx')
    have h2 : x = (!x'.1, x'.2) := by_contra fun hne => right_ne_zero_of_mul hx' (if_neg hne)
    rw [← h1, h2]
    obtain ⟨k, i, t⟩ := x'
    cases k <;> simp [coordinateDegree] <;> ring
  have hB : ∀ s v, B (f₀ s) v = B (f s) v - ∑ x, D s x * B (M₀ x) v := fun s v => by
    simp [f₀]
  refine ⟨f₀, fun r y hy => ?_, fun r x => ⟨heM₀ r x, ?_⟩, fun r s => ?_, ?_, ?_⟩
  · refine sub_eq_zero.2 (((hdeg r y).2 hy).trans ?_)
    rw [Finset.sum_apply]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    by_cases hD : D r x = 0
    · rw [hD, zero_smul, Pi.zero_apply]
    · rw [Pi.smul_apply, hM₀ x y fun h => hy (h.trans (hDdeg r x hD)), smul_zero]
  · show B (f₀ r) (M₀ x) = 0
    simp only [hB, hfM₀, hM₀M₀, hDQ, sub_self]
  · show B (e r) (f₀ s) = _
    simp [f₀, hef, heM₀]
  · refine top_unique (htop ▸ Submodule.span_le.2 ?_)
    set S := Submodule.span ℝ (Set.range M₀ ∪ Set.range e ∪ Set.range f₀)
    have hS : ∀ x, M₀ x ∈ S := fun x => Submodule.subset_span (Or.inl (Or.inl ⟨x, rfl⟩))
    have heS : ∀ r, e r ∈ S := fun r => Submodule.subset_span (Or.inl (Or.inr ⟨r, rfl⟩))
    have hfS : ∀ r, f₀ r ∈ S := fun r => Submodule.subset_span (Or.inr ⟨r, rfl⟩)
    rintro _ ((⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
    · rw [eq_sub_of_add_eq (hc x).symm]
      exact Submodule.sub_mem _ (hS x)
        (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (heS r))
    · exact heS r
    · rw [eq_add_of_sub_eq (rfl : f r - ∑ x, D r x • M₀ x = f₀ r)]
      exact Submodule.add_mem _ (hfS r)
        (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hS x))
  · exact (frameBerezinian_sub_rows σ hDdeg fun _ => rfl).trans
      (frameBerezinian_add_lines σ hcdeg hc)

end QuantisationTheory.BVBFV
