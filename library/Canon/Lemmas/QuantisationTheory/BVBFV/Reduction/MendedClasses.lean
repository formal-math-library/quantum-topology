/-
Embeddings of complexes of residual fields become reductions after an automorphism.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.DualClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogReduction

/-!
# Mending the classes of an embedding of residual fields

A matrix between two spaces of residual fields that keeps the form degree and the pairing and
commutes with the differentials need not keep the classes of closed fields.  But both complexes have
the same cohomology, that of the manifold, so that the matrix induces an automorphism of it; an
automorphism of the smaller complex undoes this, and gives a reduction with the same image.

## Main results

* `QuantisationTheory.BVBFV.exists_isResidualReduction_mul`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Extension

variable {R S : Type} [Fintype R] [Fintype S] (A : Matrix R S ℝ) (B : Matrix S R ℝ)

/-- The matrix that acts by `X` on the image of the idempotent `A * B` and by the identity on its
complement. -/
def idempotentExtension (X : Matrix S S ℝ) : Matrix R R ℝ := 1 + A * (X - 1) * B

omit [Fintype R] in
theorem idempotentExtension_one : idempotentExtension A B 1 = 1 := by simp [idempotentExtension]

variable {A B}

theorem idempotentExtension_mul (h : B * A = 1) (X Y : Matrix S S ℝ) :
    idempotentExtension A B X * idempotentExtension A B Y = idempotentExtension A B (X * Y) := by
  have h1 : A * (X - 1) * B * (A * (Y - 1) * B) = A * ((X - 1) * (Y - 1)) * B := by
    rw [Matrix.mul_assoc _ B, ← Matrix.mul_assoc B, ← Matrix.mul_assoc B, h, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc A]
  have h2 : X * Y - 1 = (X - 1) + (Y - 1) + (X - 1) * (Y - 1) := by noncomm_ring
  rw [idempotentExtension, idempotentExtension, idempotentExtension, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, h1, h2, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul]
  abel

end Extension

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}

/-- The differential on the coefficients of the forms of the `A`-fields, as a matrix. -/
def formDifferential (W : ResidualSpace P) : Matrix W.Res W.Res ℝ := Matrix.of W.differential

/-- The coefficients of one kind of field, as a matrix. -/
def embeddingPart (M : Bool → W'.Res → W.Res → ℝ) (k : Bool) : Matrix W'.Res W.Res ℝ :=
  Matrix.of (M k)

/-- The laws of the pairing and of the differentials, in terms of products of matrices. -/
theorem embeddingPart_mul {M : Bool → W'.Res → W.Res → ℝ}
    (hpair : ∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0)
    (hA : ∀ t s, ∑ r, M true t r * W.differential r s = ∑ u, W'.differential t u * M true u s)
    (hB : ∀ u s, ∑ r, M false u r * W.differential s r = ∑ t, W'.differential t u * M false t s) :
    embeddingPart M true * (embeddingPart M false)ᵀ = 1 ∧
      embeddingPart M true * formDifferential W = formDifferential W' * embeddingPart M true ∧
        formDifferential W * (embeddingPart M false)ᵀ =
          (embeddingPart M false)ᵀ * formDifferential W' := by
  refine ⟨Matrix.ext fun t t' => ?_, Matrix.ext fun t s => ?_, Matrix.ext fun s t => ?_⟩
  · simpa [Matrix.mul_apply, Matrix.one_apply, embeddingPart] using hpair t t'
  · simpa [Matrix.mul_apply, embeddingPart, formDifferential] using hA t s
  · simpa [Matrix.mul_apply, mul_comm, embeddingPart, formDifferential] using hB t s

/-- Cycles and their images in cohomological residual fields differ by boundaries. -/
theorem exists_mul_formDifferential {gf : GaugeFixing P} {c : ResidualBases gf}
    {M : Bool → (ResidualSpace.ofBases c).Res → W.Res → ℝ}
    (hM : IsResidualReduction W (ResidualSpace.ofBases c) M) {S : Type} {A : Matrix S W.Res ℝ}
    {d : S → ℕ} (hA : ∀ s, A s ∈ cycles W (d s)) :
    ∃ C : Matrix S W.Res ℝ, C * formDifferential W =
      A - A * (embeddingPart M false)ᵀ * embeddingPart M true := by
  have h : ∀ s, ∃ c, differentialA W c = A s - embedding M (projection M (A s)) := fun s => by
    have hp : projection M (A s) ∈ cycles (ResidualSpace.ofBases c) (d s) :=
      ⟨isHomogeneous_projection hM (hA s).1, funext fun t => (differentialA_apply _ _ t).trans
        (Finset.sum_eq_zero fun _ _ => mul_zero _)⟩
    obtain ⟨hmem, -⟩ := classA_embedding hM ⟨_, hp⟩
    obtain ⟨c, -, -, hc⟩ := exists_primitive_of_projection_eq_zero hM (sub_mem (hA s) hmem)
      (by rw [map_sub, projection_embedding hM, sub_self])
    exact ⟨c, hc⟩
  choose C hC using h
  refine ⟨Matrix.of C, Matrix.ext fun s r => ?_⟩
  have h := congrFun (hC s) r
  rw [differentialA_apply, Pi.sub_apply, embedding_apply] at h
  simpa [Matrix.mul_apply, projection_apply, embeddingPart, formDifferential] using h

/-- Products of matrices that keep a degree keep it. -/
theorem mul_apply_eq_zero_of_degrees {R S T : Type} [Fintype S] {dR : R → ℕ} {dS : S → ℕ}
    {dT : T → ℕ} {A : Matrix R S ℝ} {B : Matrix S T ℝ} (hA : ∀ i j, dS j ≠ dR i → A i j = 0)
    (hB : ∀ j k, dT k ≠ dS j → B j k = 0) (i : R) (k : T) (h : dT k ≠ dR i) :
    (A * B) i k = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : dS j = dR i
  · rw [hB j k (hj ▸ h), mul_zero]
  · rw [hA i j hj, zero_mul]

/-- **The classes can be mended**: matrices between two spaces of residual fields that keep the form
degree and the pairing and commute with the differentials exhibit the smaller space inside the
larger one after an automorphism `T` of the smaller one. -/
theorem exists_isResidualReduction_mul {M : Bool → W'.Res → W.Res → ℝ}
    (hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0)
    (hpair : ∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0)
    (hA : ∀ t s, ∑ r, M true t r * W.differential r s = ∑ u, W'.differential t u * M true u s)
    (hB : ∀ u s, ∑ r, M false u r * W.differential s r = ∑ t, W'.differential t u * M false t s) :
    ∃ T S : Matrix W'.Res W'.Res ℝ, T * S = 1 ∧ IsResidualReduction W W' fun k =>
      if k then T * embeddingPart M true else Sᵀ * embeddingPart M false := by
  obtain ⟨hEF, hED, hFD⟩ := embeddingPart_mul hpair hA hB
  have hE : ∀ t r, W.deg r ≠ W'.deg t → embeddingPart M true t r = 0 := hdeg true
  have hF : ∀ t r, W.deg r ≠ W'.deg t → embeddingPart M false t r = 0 := hdeg false
  clear hdeg hpair hA hB
  generalize embeddingPart M true = E at *
  generalize embeddingPart M false = F at *
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨M₀, hM₀⟩ := exists_isResidualReduction_ofBases W' c
  obtain ⟨M₁, hM₁⟩ := exists_isResidualReduction_ofBases W c
  have hzero : formDifferential (ResidualSpace.ofBases c) = 0 := rfl
  obtain ⟨h₀, hE₀, hF₀⟩ := embeddingPart_mul hM₀.2.1 hM₀.2.2.1 hM₀.2.2.2.1
  obtain ⟨h₁, hE₁, hF₁⟩ := embeddingPart_mul hM₁.2.1 hM₁.2.2.1 hM₁.2.2.2.1
  rw [hzero, Matrix.zero_mul] at hE₀ hE₁
  rw [hzero, Matrix.mul_zero] at hF₀ hF₁
  set E₀ := embeddingPart M₀ true
  set F₀ := embeddingPart M₀ false
  set E₁ := embeddingPart M₁ true
  set F₁ := embeddingPart M₁ false
  set D := formDifferential W
  set D' := formDifferential W'
  let d₀ := (ResidualSpace.ofBases c).deg
  have hFt : ∀ r t, W'.deg t ≠ W.deg r → Fᵀ r t = 0 := fun r t h => hF t r h.symm
  have hdE₀ : ∀ x t, W'.deg t ≠ d₀ x → E₀ x t = 0 := hM₀.1 true
  have hdF₀ : ∀ t x, d₀ x ≠ W'.deg t → F₀ᵀ t x = 0 := fun t x h => hM₀.1 false x t h.symm
  have hdE₁ : ∀ x r, W.deg r ≠ d₀ x → E₁ x r = 0 := hM₁.1 true
  have hdF₁ : ∀ r x, d₀ x ≠ W.deg r → F₁ᵀ r x = 0 := fun r x h => hM₁.1 false x r h.symm
  set B := E₀ * E * F₁ᵀ with hB
  set B' := E₁ * Fᵀ * F₀ᵀ with hB'
  have hBB' : B * B' = 1 := by
    obtain ⟨C, hC⟩ := exists_mul_formDifferential hM₁ (A := E₀ * E) (d := d₀) fun s =>
      ⟨mul_apply_eq_zero_of_degrees hdE₀ hE s, funext fun r => (differentialA_apply W _ r).trans (by
        have h : E₀ * E * D = 0 := by
          rw [Matrix.mul_assoc, hED, ← Matrix.mul_assoc, hE₀, Matrix.zero_mul]
        exact congrFun (congrFun h s) r)⟩
    calc B * B' = E₀ * E * F₁ᵀ * E₁ * (Fᵀ * F₀ᵀ) := by
          rw [hB, hB']
          simp only [Matrix.mul_assoc]
      _ = (E₀ * E - C * D) * (Fᵀ * F₀ᵀ) := by rw [hC, sub_sub_cancel]
      _ = 1 := by
          rw [Matrix.sub_mul, Matrix.mul_assoc C, ← Matrix.mul_assoc D, hFD, Matrix.mul_assoc Fᵀ,
            hF₀, Matrix.mul_zero, Matrix.mul_zero, sub_zero, Matrix.mul_assoc, ← Matrix.mul_assoc E,
            hEF, Matrix.one_mul, h₀]
  have hdB : ∀ x y, d₀ y ≠ d₀ x → B x y = 0 :=
    mul_apply_eq_zero_of_degrees (mul_apply_eq_zero_of_degrees hdE₀ hE) hdF₁
  have hdB' : ∀ x y, d₀ y ≠ d₀ x → B' x y = 0 :=
    mul_apply_eq_zero_of_degrees (mul_apply_eq_zero_of_degrees hdE₁ hFt) hdF₀
  have hone : ∀ {R : Type} (d : R → ℕ) (i j : R), d j ≠ d i → (1 : Matrix R R ℝ) i j = 0 :=
    fun d i j h => Matrix.one_apply_ne fun e => h (e ▸ rfl)
  have hext : ∀ X : Matrix _ _ ℝ, (∀ x y, d₀ y ≠ d₀ x → X x y = 0) →
      ∀ t t', W'.deg t' ≠ W'.deg t → idempotentExtension F₀ᵀ E₀ X t t' = 0 := fun X hX t t' h => by
    rw [idempotentExtension, Matrix.add_apply, hone _ t t' h, zero_add]
    exact mul_apply_eq_zero_of_degrees (mul_apply_eq_zero_of_degrees hdF₀ fun x y hxy => by
      rw [Matrix.sub_apply, hX x y hxy, hone _ x y hxy, sub_zero]) hdE₀ t t' h
  have hleft : ∀ X, idempotentExtension F₀ᵀ E₀ X * D' = D' := fun X => by
    rw [idempotentExtension, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hE₀, Matrix.mul_zero,
      add_zero]
  have hright : ∀ X, D' * idempotentExtension F₀ᵀ E₀ X = D' := fun X => by
    rw [idempotentExtension, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc,
      hF₀, Matrix.zero_mul, add_zero]
  have hTS : idempotentExtension F₀ᵀ E₀ B' * idempotentExtension F₀ᵀ E₀ B = 1 := by
    rw [idempotentExtension_mul h₀, mul_eq_one_comm.1 hBB', idempotentExtension_one]
  refine ⟨_, _, hTS, ?_⟩
  set T := idempotentExtension F₀ᵀ E₀ B' with hT
  set S := idempotentExtension F₀ᵀ E₀ B with hS
  have hdT : ∀ t t', W'.deg t' ≠ W'.deg t → T t t' = 0 := hext _ hdB'
  have hdS : ∀ t t', W'.deg t' ≠ W'.deg t → Sᵀ t t' = 0 := fun t t' h => hext _ hdB t' t h.symm
  have hdeg : ∀ t r, W.deg r ≠ W'.deg t → (T * E) t r = 0 := mul_apply_eq_zero_of_degrees hdT hE
  have hpair : ∀ t t', ∑ r, (T * E) t r * (Sᵀ * F) t' r = if t = t' then 1 else 0 := fun t t' => by
    have h : T * E * (Sᵀ * F)ᵀ = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc T,
        hEF, Matrix.mul_one, hTS]
    have h' := congrFun (congrFun h t) t'
    rwa [Matrix.mul_apply, Matrix.one_apply] at h'
  have hD : ∀ t s, ∑ r, (T * E) t r * W.differential r s =
      ∑ u, W'.differential t u * (T * E) u s := fun t s => by
    have h : T * E * D = D' * (T * E) := by
      rw [Matrix.mul_assoc, hED, ← Matrix.mul_assoc, hleft, ← Matrix.mul_assoc, hright]
    exact congrFun (congrFun h t) s
  have hclass : ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, (W'.chi t).1 x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, a t * (T * E) t r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
      P.classA q β = P.classA q β' := fun q a β' β ha h => by
    have hcyc : a ∈ cycles W' q :=
      ⟨ha, differentialA_eq_zero_of_closed ha β' fun x w => (h x w).1⟩
    let A : Matrix Unit W'.Res ℝ := fun _ => a
    obtain ⟨C, hC⟩ := exists_mul_formDifferential hM₀ (A := A) (d := fun _ => q) fun _ => hcyc
    have h1 : A * F₀ᵀ * B = A * E * F₁ᵀ := by
      calc A * F₀ᵀ * B = A * F₀ᵀ * E₀ * (E * F₁ᵀ) := by rw [hB]; simp only [Matrix.mul_assoc]
        _ = (A - C * D') * (E * F₁ᵀ) := by rw [hC, sub_sub_cancel]
        _ = A * E * F₁ᵀ := by
          rw [Matrix.sub_mul, Matrix.mul_assoc C, ← Matrix.mul_assoc D', ← hED, Matrix.mul_assoc E,
            hF₁, Matrix.mul_zero, Matrix.mul_zero, sub_zero, Matrix.mul_assoc]
    have hrow : A * (T * E) * F₁ᵀ = A * F₀ᵀ := by
      calc A * (T * E) * F₁ᵀ = A * E * F₁ᵀ + (A * F₀ᵀ * (B' * B) - A * F₀ᵀ * B) := by
            rw [hT, idempotentExtension, hB]
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
              Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = A * F₀ᵀ := by rw [h1, mul_eq_one_comm.1 hBB', Matrix.mul_one, add_sub_cancel]
    have hp : projection M₀ a ∈ cycles (ResidualSpace.ofBases c) q :=
      ⟨isHomogeneous_projection hM₀ ha, funext fun t => (differentialA_apply _ _ t).trans
        (Finset.sum_eq_zero fun _ _ => mul_zero _)⟩
    refine (classA_eq_of_projection hM₁ (a := fun r => ∑ t, a t * (T * E) t r)
      (α' := cycleForm _ q ⟨_, hp⟩) (fun r hr => ?_) (relativeForms_ext fun x w =>
        (h x w).2.trans (formA_apply W q _ x w).symm) ?_).trans
      (classA_eq_of_projection hM₀ (α' := cycleForm _ q ⟨_, hp⟩) ha (relativeForms_ext fun x w =>
        (h x w).1.trans (formA_apply W' q a x w).symm) rfl).symm
    · refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : W'.deg t = q
      · rw [hdeg t r (ht ▸ hr), mul_zero]
      · rw [ha t ht, zero_mul]
    · refine congrArg (formA (ResidualSpace.ofBases c) q) (funext fun x => ?_)
      have h := congrFun (congrFun hrow ()) x
      simp only [Matrix.mul_apply] at h
      exact ((projection_apply _ x).trans h.symm).trans (projection_apply _ x).symm
  refine ⟨fun k t r h => ?_, hpair, hD, fun u s => ?_, hclass, fun q b β' β _ h =>
    classB_eq_of_classA_eq (fun k => if k then T * E else Sᵀ * F) hdeg hpair hD hclass q b β' β h⟩
  · cases k
    · exact mul_apply_eq_zero_of_degrees hdS hF t r h
    · exact hdeg t r h
  · have h : D * (Sᵀ * F)ᵀ = (Sᵀ * F)ᵀ * D' := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, hFD,
        Matrix.mul_assoc, hright, Matrix.mul_assoc, hleft]
    have h' := congrFun (congrFun h s) u
    rw [Matrix.mul_apply, Matrix.mul_apply] at h'
    exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans
      (h'.trans (Finset.sum_congr rfl fun t _ => mul_comm _ _))

end QuantisationTheory.BVBFV
