import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.FunctionField
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.NormalForm
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.PlaneModel

/-!
# A plane model of the irreducible characters with an eigenvalue of the meridian

If the character variety consists of the abelian component and one more and has at a parabolic
irreducible representation an analytic arc with even traces, the irreducible characters together
with an eigenvalue `m` of the meridian are, off finitely many `m`, the points of an irreducible
plane curve over `m`, carrying representations in normal form with rational entries.

## Main results

* `Canon.CharacterVariety.exists_curveModel`: the plane model.
* `Canon.CharacterVariety.trace_sq_sub_four_not_square`: the discriminant of the meridian is not a
  square on the component.
-/

noncomputable section

open Matrix Polynomial Topology Filter
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- An eigenvalue is a root of the characteristic polynomial. -/
private theorem mul_self_sub_trace_mul_add_one {A : SL(2, ℂ)} {v : Fin 2 → ℂ} {m : ℂ} (hv : v ≠ 0)
    (h : A.1 *ᵥ v = m • v) : m * m - A.1.trace * m + 1 = 0 := by
  have hdet : (A.1 - m • 1).det = 0 := exists_mulVec_eq_zero_iff.1
    ⟨v, hv, by rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]⟩
  have hA := A.2
  rw [det_fin_two] at hA
  simp [det_fin_two] at hdet
  rw [trace_fin_two]
  linear_combination hdet - hA

section Field

variable {K : Type*} [Field K] [Algebra ℂ K] (ι : coordinateRing G →ₐ[ℂ] K) (M : K)

/-- The algebra of the curve. -/
private abbrev curveAlgebra : Subalgebra ℂ K := Algebra.adjoin ℂ (insert M (Set.range ι))

/-- The eigenvalue as an element of the algebra. -/
private abbrev eigenvalueElement : curveAlgebra ι M :=
  ⟨M, Algebra.subset_adjoin (Set.mem_insert _ _)⟩

/-- A regular function as an element of the algebra. -/
private abbrev regularElement : coordinateRing G →ₐ[ℂ] curveAlgebra ι M :=
  ι.codRestrict _ fun f => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨f, rfl⟩)

variable {ι M}

/-- The algebra of the curve is finitely generated. -/
private theorem exists_adjoin_eq [Group.FG G] :
    ∃ T : Finset K, M ∈ T ∧ (∀ t ∈ T, t = M ∨ t ∈ Set.range ι) ∧
      Algebra.adjoin ℂ (T : Set K) = curveAlgebra ι M := by
  classical
  have hft : Algebra.FiniteType ℂ (coordinateRing G) := finiteType_coordinateRing_of_fg
  obtain ⟨S₀, hS₀⟩ := hft.out
  refine ⟨insert M (S₀.image ι), Finset.mem_insert_self _ _, by simp; tauto, le_antisymm
    (Algebra.adjoin_mono (by simp [Set.subset_def]; tauto))
    (Algebra.adjoin_le (Set.insert_subset_iff.2
      ⟨Algebra.subset_adjoin (by simp), ?_⟩))⟩
  rintro _ ⟨f, rfl⟩
  have hf : ι f ∈ (Algebra.adjoin ℂ (S₀ : Set (coordinateRing G))).map ι :=
    ⟨f, hS₀ ▸ trivial, rfl⟩
  rw [AlgHom.map_adjoin] at hf
  exact Algebra.adjoin_mono (by simp [Set.subset_def]; tauto) hf

variable {P : ℂ[X][X]} {s : ℂ[X]} {θ : curveAlgebra ι M}

/-- A point over `x` evaluates a polynomial in the coordinates at `x`. -/
private theorem point_aevalAeval {ψ : curveAlgebra ι M →ₐ[ℂ] ℂ} {x : ℂ × ℂ} (hθ : ψ θ = x.1)
    (hM : ψ (eigenvalueElement ι M) = x.2) (q : ℂ[X][X]) :
    ψ (aevalAeval (eigenvalueElement ι M) θ q) = q.evalEval x.2 x.1 := by
  rw [← coe_aevalAeval_eq_evalEval]
  exact DFunLike.congr_fun (show ψ.comp (aevalAeval (eigenvalueElement ι M) θ) =
    aevalAeval x.2 x.1 from algHom_ext' (Polynomial.algHom_ext (by simpa using hM))
      (by simpa using hθ)) q

private theorem coe_aevalAeval (q : ℂ[X][X]) :
    ((aevalAeval (eigenvalueElement ι M) θ q : curveAlgebra ι M) : K) =
      aevalAeval M (θ : K) q :=
  DFunLike.congr_fun (show (curveAlgebra ι M).val.comp (aevalAeval (eigenvalueElement ι M) θ) =
    aevalAeval M (θ : K) from algHom_ext' (Polynomial.algHom_ext (by simp)) (by simp)) q

variable (hker : ∀ q : ℂ[X][X], aevalAeval M (θ : K) q = 0 ↔ P ∣ q)
  (hrep : ∀ y : curveAlgebra ι M,
    ∃ (q : ℂ[X][X]) (k : ℕ), (y : K) * aeval M s ^ k = aevalAeval M (θ : K) q)

include hrep in
/-- Elements are quotients of polynomials in the coordinates by powers of `s`. -/
private theorem exists_clear (y : curveAlgebra ι M) :
    ∃ (q : ℂ[X][X]) (k : ℕ), y * aeval (eigenvalueElement ι M) s ^ k =
      aevalAeval (eigenvalueElement ι M) θ q := by
  obtain ⟨q, k, h⟩ := hrep y
  refine ⟨q, k, Subtype.ext ?_⟩
  rw [coe_aevalAeval, ← h, Subalgebra.coe_mul, Subalgebra.coe_pow]
  congr
  exact (aeval_algHom_apply (curveAlgebra ι M).val (eigenvalueElement ι M) s).symm

include hrep in
/-- The value of an element at the points over the curve. -/
private theorem exists_value (y : curveAlgebra ι M) :
    ∃ (q : ℂ[X][X]) (k : ℕ), ∀ (x : ℂ × ℂ) (ψ : curveAlgebra ι M →ₐ[ℂ] ℂ), ψ θ = x.1 →
      ψ (eigenvalueElement ι M) = x.2 → ψ y * s.eval x.2 ^ k = q.evalEval x.2 x.1 := by
  obtain ⟨q, k, h⟩ := exists_clear hrep y
  refine ⟨q, k, fun x ψ hθ hM => ?_⟩
  rw [← point_aevalAeval hθ hM, ← h, map_mul, map_pow, ← aeval_algHom_apply, hM,
    ← coe_aeval_eq_eval]

include hker hrep in
/-- A non-zero element has no zero over the curve off finitely many `m`, and a rational inverse. -/
private theorem exists_inverse (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    (hs : aeval M s ≠ 0) (y : curveAlgebra ι M) (hy : y ≠ 0) :
    ∃ (q : ℂ[X][X]) (r : ℂ[X]), r ≠ 0 ∧ ∀ (x : ℂ × ℂ) (ψ : curveAlgebra ι M →ₐ[ℂ] ℂ),
      P.evalEval x.2 x.1 = 0 → ψ θ = x.1 → ψ (eigenvalueElement ι M) = x.2 → r.eval x.2 ≠ 0 →
        ψ y ≠ 0 ∧ (ψ y)⁻¹ = q.evalEval x.2 x.1 / r.eval x.2 := by
  obtain ⟨q, k, h⟩ := exists_clear hrep y
  have hq : ¬ P ∣ q := fun hd => by
    have h' : (y : K) * aeval M s ^ k = 0 := by
      rw [show (y : K) * aeval M s ^ k = aevalAeval M (θ : K) q from ?_, (hker q).2 hd]
      rw [← coe_aevalAeval, ← h, Subalgebra.coe_mul, Subalgebra.coe_pow]
      congr
      exact aeval_algHom_apply (curveAlgebra ι M).val (eigenvalueElement ι M) s
    exact (mul_eq_zero.1 h').elim (fun h => hy (Subtype.ext h)) (pow_ne_zero k hs)
  obtain ⟨a, b, r, hr, hab⟩ := exists_mul_add_mul_eq_C hP hdeg hq
  refine ⟨b * C (s ^ k), r, hr, fun x ψ hx hθ hM hrx => ?_⟩
  have e : ψ y * s.eval x.2 ^ k = q.evalEval x.2 x.1 := by
    rw [← point_aevalAeval hθ hM, ← h, map_mul, map_pow, ← aeval_algHom_apply, hM,
      ← coe_aeval_eq_eval]
  have hb : b.evalEval x.2 x.1 * q.evalEval x.2 x.1 = r.eval x.2 := by
    simpa [hx, evalEval_C] using congrArg (evalEval x.2 x.1) hab
  rw [← e] at hb
  have h0 : ψ y ≠ 0 := fun h => hrx (by rw [← hb, h, zero_mul, mul_zero])
  refine ⟨h0, ?_⟩
  rw [evalEval_mul, evalEval_C, eval_pow, eq_div_iff hrx, ← hb]
  field_simp

include hrep in
/-- The points over a point of the curve agree. -/
private theorem point_unique {x : ℂ × ℂ} (hsx : s.eval x.2 ≠ 0)
    {ψ ψ' : curveAlgebra ι M →ₐ[ℂ] ℂ} (h : ψ θ = x.1) (hM : ψ (eigenvalueElement ι M) = x.2)
    (h' : ψ' θ = x.1) (hM' : ψ' (eigenvalueElement ι M) = x.2) : ψ = ψ' :=
  AlgHom.ext fun y => by
    obtain ⟨q, k, hq⟩ := exists_value hrep y
    exact mul_right_cancel₀ (pow_ne_zero k hsx) ((hq x ψ h hM).trans (hq x ψ' h' hM').symm)

/-- The eigenvalue and the traces determine a point. -/
private theorem point_ext {ψ ψ' : curveAlgebra ι M →ₐ[ℂ] ℂ}
    (hM : ψ (eigenvalueElement ι M) = ψ' (eigenvalueElement ι M))
    (htr : ∀ g, ψ (regularElement ι M (regularTraceFunction _ g)) =
      ψ' (regularElement ι M (regularTraceFunction _ g))) :
    ψ = ψ' := by
  refine AlgHom.adjoin_ext fun z hz => ?_
  rcases hz with rfl | ⟨f, rfl⟩
  · exact hM
  · suffices h : ψ.comp (regularElement ι M) = ψ'.comp (regularElement ι M) from
      DFunLike.congr_fun h f
    refine AlgHom.ext_of_adjoin_eq_top adjoin_range_regularTraceFunction ?_
    rintro _ ⟨g, rfl⟩
    exact htr g

variable (ι M) (μ g₀ : G)

/-- The inverse eigenvalue. -/
private def invElement : curveAlgebra ι M :=
  regularElement ι M (regularTraceFunction _ μ) - eigenvalueElement ι M

/-- The difference of the two eigenvalues. -/
private def kElement : curveAlgebra ι M := eigenvalueElement ι M - invElement ι M μ

/-- The lower left entry of the value at `g`, before the change of gauge. -/
private def offElement (g : G) : curveAlgebra ι M :=
  regularElement ι M (regularTraceFunction _ (μ * g)) -
    regularElement ι M (regularTraceFunction _ g) * invElement ι M μ

/-- The non-zero entry in the first column of the value at `g₀`. -/
private def cElement : curveAlgebra ι M := offElement ι M μ g₀

/-- The trace at `g₀`. -/
private def dElement : curveAlgebra ι M := regularElement ι M (regularTraceFunction _ g₀)

/-- The discriminant of the pair. -/
private def δElement : curveAlgebra ι M :=
  cElement ι M μ g₀ ^ 2 - kElement ι M μ * cElement ι M μ g₀ * dElement ι M g₀ +
    kElement ι M μ ^ 2

/-- The first entry at `g` times the discriminant. -/
private def zElement (g : G) : curveAlgebra ι M :=
  cElement ι M μ g₀ * regularElement ι M (regularTraceFunction _ (μ * g₀ * g)) -
    cElement ι M μ g₀ * regularElement ι M (regularTraceFunction _ (g₀ * g)) * invElement ι M μ -
    offElement ι M μ g * (cElement ι M μ g₀ * dElement ι M g₀ - kElement ι M μ)

/-- The lower left entry at `g` times the discriminant. -/
private def yElement (g : G) : curveAlgebra ι M :=
  offElement ι M μ g * δElement ι M μ g₀ - kElement ι M μ * zElement ι M μ g₀ g

variable {ι M μ g₀}

/-- A point inverts the eigenvalue. -/
private theorem point_invElement (hMt : M * M - ι (regularTraceFunction _ μ) * M + 1 = 0)
    (ψ : curveAlgebra ι M →ₐ[ℂ] ℂ) :
    ψ (eigenvalueElement ι M) ≠ 0 ∧
      ψ (invElement ι M μ) = (ψ (eigenvalueElement ι M))⁻¹ := by
  have h : eigenvalueElement ι M * invElement ι M μ = 1 :=
    Subtype.ext (show M * (ι (regularTraceFunction _ μ) - M) = 1 by linear_combination -hMt)
  have h' : ψ (eigenvalueElement ι M) * ψ (invElement ι M μ) = 1 := by
    rw [← map_mul, h, map_one]
  exact ⟨left_ne_zero_of_mul_eq_one h', eq_inv_of_mul_eq_one_right h'⟩

/-- At a point where `c` and the discriminant do not vanish, a representation in normal form. -/
private theorem exists_representation [Group.FG G]
    (hMt : M * M - ι (regularTraceFunction _ μ) * M + 1 = 0)
    (ψ : curveAlgebra ι M →ₐ[ℂ] ℂ) {m : ℂ} (hm : ψ (eigenvalueElement ι M) = m)
    (hc : ψ (cElement ι M μ g₀) ≠ 0) (hδ : ψ (δElement ι M μ g₀) ≠ 0) :
    ∃ τ : G →* SL(2, ℂ), (τ μ).1 = !![m, 1; 0, m⁻¹] ∧
      (τ g₀).1 = !![0, -(ψ (cElement ι M μ g₀))⁻¹;
        ψ (cElement ι M μ g₀), ψ (dElement ι M g₀)] ∧
      ∀ g, (τ g).1.trace = ψ (regularElement ι M (regularTraceFunction _ g)) := by
  obtain ⟨hm0, hinv⟩ := point_invElement hMt ψ
  rw [hm] at hm0 hinv
  obtain ⟨⟨χ, σ, rfl⟩, hσ⟩ := exists_character_of_algHom (ψ.comp (regularElement ι M))
  have htr : ∀ g, (σ g).1.trace = ψ (regularElement ι M (regularTraceFunction _ g)) :=
    fun g => (hσ (regularTraceFunction _ g)).symm
  have hquad : m * m - (σ μ).1.trace * m + 1 = 0 := by
    simp only [invElement, map_sub, hm, ← htr] at hinv
    linear_combination -m * hinv - mul_inv_cancel₀ hm0
  obtain ⟨v, hv, hσv⟩ := exists_mulVec_eq_zero_iff.2 (show ((σ μ).1 - m • 1).det = 0 by
    have hd := (σ μ).2
    rw [det_fin_two] at hd
    rw [trace_fin_two] at hquad
    simp [det_fin_two]
    linear_combination hquad + hd)
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hσv
  obtain ⟨A, -, hAμ, hAg⟩ := exists_conj_normalForm (μ := μ) (g₀ := g₀)
    (c := ψ (cElement ι M μ g₀)) (d := ψ (dElement ι M g₀)) σ hv hm0 hσv
    (by simp only [cElement, offElement, map_sub, map_mul ψ, htr, ← hinv]) hc (htr g₀).symm
    (by simpa [δElement, kElement, hm, ← hinv] using hδ)
  refine ⟨(MulAut.conj A⁻¹).toMonoidHom.comp σ, by simpa using hAμ, by simpa using hAg,
    fun g => ?_⟩
  rw [← htr g]
  show (A⁻¹ * σ g * A⁻¹⁻¹).1.trace = _
  rw [inv_inv, SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
    mul_inv_cancel_left]

variable (hMt : M * M - ι (regularTraceFunction _ μ) * M + 1 = 0)
  {ψ : curveAlgebra ι M →ₐ[ℂ] ℂ} {m : ℂ}
  (hm : ψ (eigenvalueElement ι M) = m) (hc : ψ (cElement ι M μ g₀) ≠ 0)
  {τ : G →* SL(2, ℂ)} (hτμ : (τ μ).1 = !![m, 1; 0, m⁻¹])
  (hτg : (τ g₀).1 = !![0, -(ψ (cElement ι M μ g₀))⁻¹;
    ψ (cElement ι M μ g₀), ψ (dElement ι M g₀)])
  (hτ : ∀ g, (τ g).1.trace = ψ (regularElement ι M (regularTraceFunction _ g)))

include hMt hm hc hτμ hτg hτ

/-- The entries at a point. -/
private theorem point_entries (g : G) :
    ψ (δElement ι M μ g₀) * (τ g).1 0 0 = ψ (zElement ι M μ g₀ g) ∧
      (τ g).1 1 0 = ψ (offElement ι M μ g) - ψ (kElement ι M μ) * (τ g).1 0 0 ∧
      (τ g).1 1 1 = ψ (regularElement ι M (regularTraceFunction _ g)) - (τ g).1 0 0 ∧
      ψ (cElement ι M μ g₀) * (τ g).1 0 1 =
        ψ (regularElement ι M (regularTraceFunction _ (g₀ * g))) +
        (τ g).1 1 0 * (ψ (cElement ι M μ g₀))⁻¹ - (τ g).1 1 1 * ψ (dElement ι M g₀) := by
  obtain ⟨hm0, hinv⟩ := point_invElement hMt ψ
  rw [hm] at hm0 hinv
  obtain ⟨h1, h2, h3, h4⟩ := entries_of_normalForm hm0 hc hτμ hτg g
  simp only [δElement, zElement, kElement, cElement, dElement, offElement, map_add, map_sub,
    map_mul ψ, map_pow, hm, hinv, ← hτ] at h1 h2 h4 ⊢
  exact ⟨h1, h2, h3, h4⟩

/-- The lower left entry at a point. -/
private theorem point_yElement (g : G) :
    ψ (yElement ι M μ g₀ g) = ψ (δElement ι M μ g₀) * (τ g).1 1 0 := by
  obtain ⟨h1, h2, -, -⟩ := point_entries hMt hm hc hτμ hτg hτ g
  rw [h2, yElement, map_sub, map_mul, map_mul, ← h1]
  ring

omit hc hτμ hτg hτ in
/-- The discriminant at a point. -/
private theorem point_δElement :
    m ≠ 0 ∧ ψ (δElement ι M μ g₀) = ψ (cElement ι M μ g₀) ^ 2 -
      (m - m⁻¹) * ψ (cElement ι M μ g₀) * ψ (dElement ι M g₀) + (m - m⁻¹) ^ 2 := by
  obtain ⟨hm0, hinv⟩ := point_invElement hMt ψ
  refine ⟨hm ▸ hm0, ?_⟩
  simp only [δElement, kElement, map_add, map_sub, map_mul, map_pow, hinv, hm]

omit hτ in
/-- The representation at a point is irreducible and fixes the line of `![1, 0]` along `lam`. -/
private theorem normalForm_properties {lam : G} (hcomm : Commute μ lam) (hm1 : m ≠ 1)
    (hm1' : m ≠ -1) (hδ : ψ (δElement ι M μ g₀) ≠ 0) :
    IsIrreducible τ ∧ (τ lam).1 *ᵥ ![1, 0] = (τ lam).1 0 0 • ![1, 0] := by
  obtain ⟨hm0, hδeq⟩ := point_δElement (g₀ := g₀) hMt hm
  refine ⟨isIrreducible_of_normalForm hc (hδeq ▸ hδ) hτμ hτg, ?_⟩
  have hk : m - m⁻¹ ≠ 0 := fun h => by
    have : m * m = 1 := by linear_combination m * h + mul_inv_cancel₀ hm0
    exact (mul_self_eq_one_iff.1 this).elim hm1 hm1'
  have h10 : (τ lam).1 1 0 = 0 := by
    have h := congrArg (fun A : SL(2, ℂ) => A.1 0 0) (hcomm.map τ).eq
    simp [Matrix.mul_apply, Fin.sum_univ_two, hτμ] at h
    linear_combination h
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]

/-- A representation with an eigenvector of the eigenvalue and the character of the point is
conjugate to the representation at the point. -/
private theorem exists_conj_of_trace_eq (hδ : ψ (δElement ι M μ g₀) ≠ 0) {σ : G →* SL(2, ℂ)}
    {v : Fin 2 → ℂ} (hv : v ≠ 0) (hσv : (σ μ).1 *ᵥ v = m • v)
    (htr : ∀ g, (σ g).1.trace = ψ (regularElement ι M (regularTraceFunction _ g))) :
    ∃ A : SL(2, ℂ), (∃ c : ℂ, A.1 *ᵥ ![1, 0] = c • v) ∧ ∀ g, σ g = A * τ g * A⁻¹ := by
  obtain ⟨hm0, hδeq⟩ := point_δElement (g₀ := g₀) hMt hm
  obtain ⟨A, hA, hAμ, hAg⟩ := exists_conj_normalForm (μ := μ) (g₀ := g₀)
    (c := ψ (cElement ι M μ g₀)) (d := ψ (dElement ι M g₀)) σ hv hm0 hσv
    (by simp only [cElement, offElement, map_sub, map_mul ψ, htr,
      (point_invElement hMt ψ).2, hm])
    hc (htr g₀).symm (hδeq ▸ hδ)
  refine ⟨A, hA, fun g => ?_⟩
  have hAσ : (MulAut.conj A⁻¹).toMonoidHom.comp σ = τ :=
    eq_of_normalForm (μ := μ) (g₀ := g₀) hm0 hc (hδeq ▸ hδ)
      (by simpa using hAμ) (by simpa using hAg) hτμ hτg fun h => by
        rw [hτ, ← htr]
        show (A⁻¹ * σ h * A⁻¹⁻¹).1.trace = _
        rw [inv_inv, SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
          mul_inv_cancel_left]
  rw [← hAσ]
  simp [mul_assoc]

end Field

/-- The functions on a set of points of the plane that are a polynomial over a polynomial in the
second coordinate without zero there. -/
private def rationalFunctions (Z : Set (ℂ × ℂ)) : Subalgebra ℂ (Z → ℂ) where
  carrier := {f | ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : Z,
    r.eval x.1.2 ≠ 0 ∧ f x = q.evalEval x.1.2 x.1.1 / r.eval x.1.2}
  mul_mem' := fun ⟨q, r, h⟩ ⟨q', r', h'⟩ => ⟨q * q', r * r', fun x => by
    simp [h x, h' x, evalEval_mul, div_mul_div_comm]⟩
  add_mem' := fun ⟨q, r, h⟩ ⟨q', r', h'⟩ => ⟨q * C r' + q' * C r, r * r', fun x => by
    refine ⟨by simp [h x, h' x], ?_⟩
    simp only [Pi.add_apply, (h x).2, (h' x).2, evalEval_add, evalEval_mul, evalEval_C, eval_mul]
    rw [div_add_div _ _ (h x).1 (h' x).1]
    ring⟩
  algebraMap_mem' := fun c => ⟨C (C c), 1, fun x => by simp [evalEval_C]⟩

/-- Off finitely many `m` the algebra of the curve has one point over each point of a plane curve
over `m`, where given non-zero elements have no zero. -/
private theorem exists_chart [Group.FG G] {K : Type*} [Field K] [Algebra ℂ K]
    {ι : coordinateRing G →ₐ[ℂ] K} {M : K} (hMtr : Transcendental ℂ M)
    (halg : ∀ f, ∃ q : ℂ[X][X], q ≠ 0 ∧ aevalAeval M (ι f) q = 0)
    [Nonempty (curveAlgebra ι M →ₐ[ℂ] ℂ)] (E : Finset (curveAlgebra ι M)) (hE : ∀ e ∈ E, e ≠ 0) :
    ∃ (P : ℂ[X][X]) (S : Finset ℂ) (θ : curveAlgebra ι M)
      (ψ : ℂ × ℂ → curveAlgebra ι M →ₐ[ℂ] ℂ),
      Irreducible P ∧ 0 < P.natDegree ∧ 0 ∈ S ∧ 1 ∈ S ∧ -1 ∈ S ∧
      (∀ φ : curveAlgebra ι M →ₐ[ℂ] ℂ,
        P.evalEval (φ (eigenvalueElement ι M)) (φ θ) = 0) ∧
      (∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
        ψ x θ = x.1 ∧ ψ x (eigenvalueElement ι M) = x.2 ∧ (∀ e ∈ E, ψ x e ≠ 0) ∧
        ∀ φ : curveAlgebra ι M →ₐ[ℂ] ℂ,
          φ θ = x.1 → φ (eigenvalueElement ι M) = x.2 → φ = ψ x) ∧
      (∀ y, (fun x : {x : ℂ × ℂ | P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S} => ψ x.1 y) ∈
        rationalFunctions _) ∧
      ∀ e ∈ E, (fun x : {x : ℂ × ℂ | P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S} => (ψ x.1 e)⁻¹) ∈
        rationalFunctions _ := by
  classical
  obtain ⟨T, hMT, hTmem, hTB⟩ := exists_adjoin_eq (ι := ι) (M := M)
  have halgT : ∀ t ∈ T, ∃ q : ℂ[X][X], q ≠ 0 ∧ aevalAeval M t q = 0 := fun t ht => by
    rcases hTmem t ht with rfl | ⟨f, rfl⟩
    · refine ⟨X - C X, Polynomial.X_sub_C_ne_zero X, ?_⟩
      rw [map_sub, aevalAeval_Y, aevalAeval_C, aeval_X, sub_self]
    · exact halg f
  obtain ⟨θ₀, P, s, hθB, hP, hdeg, hs0, hker, hrepT, hpts⟩ :=
    exists_planeModel T (Algebra.subset_adjoin hMT) hMtr halgT
  rw [hTB] at hθB hrepT hpts
  obtain ⟨θ, rfl⟩ : ∃ θ : curveAlgebra ι M, (θ : K) = θ₀ := ⟨⟨θ₀, hθB⟩, rfl⟩
  have hrep : ∀ y : curveAlgebra ι M,
      ∃ (q : ℂ[X][X]) (k : ℕ), (y : K) * aeval M s ^ k = aevalAeval M (θ : K) q :=
    fun y => hrepT y y.2
  have hsM : aeval M s ≠ 0 := fun h => hMtr ⟨s, hs0, h⟩
  choose! q r hr hinv using fun e he => exists_inverse hker hrep hP hdeg hsM e (hE e he)
  obtain ⟨S, hS0, hS1, hS1', hgood⟩ : ∃ S : Finset ℂ, 0 ∈ S ∧ 1 ∈ S ∧ -1 ∈ S ∧
      ∀ m ∉ S, s.eval m ≠ 0 ∧ ∀ e ∈ E, (r e).eval m ≠ 0 := by
    refine ⟨{0, 1, -1} ∪ (s * ∏ e ∈ E, r e).roots.toFinset, by simp, by simp, by simp,
      fun m hm => ?_⟩
    have hne : s * ∏ e ∈ E, r e ≠ 0 := mul_ne_zero hs0 (Finset.prod_ne_zero_iff.2 hr)
    simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_mul,
      eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff, not_or, not_exists, not_and] at hm
    exact hm.2
  have hpoint : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
      ∃ ψ : curveAlgebra ι M →ₐ[ℂ] ℂ,
        ψ θ = x.1 ∧ ψ (eigenvalueElement ι M) = x.2 := fun x hx hxS => by
    obtain ⟨ψ, hψ⟩ := hpts x hx (hgood _ hxS).1
    exact ⟨ψ, (hψ θ).1 rfl, (hψ _).2 rfl⟩
  choose! ψ hψ' using hpoint
  have hψ : ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S →
      ψ x θ = x.1 ∧ ψ x (eigenvalueElement ι M) = x.2 := fun x h => hψ' x h.1 h.2
  refine ⟨P, S, θ, ψ, hP, hdeg, hS0, hS1, hS1', fun φ => ?_,
    fun x hx hxS => ⟨(hψ x ⟨hx, hxS⟩).1, (hψ x ⟨hx, hxS⟩).2, fun e he =>
      (hinv e he x _ hx (hψ x ⟨hx, hxS⟩).1 (hψ x ⟨hx, hxS⟩).2 ((hgood _ hxS).2 e he)).1,
      fun φ h h' => point_unique hrep (hgood _ hxS).1 h h' (hψ x ⟨hx, hxS⟩).1
        (hψ x ⟨hx, hxS⟩).2⟩,
    fun y => ?_, fun e he => ⟨q e, r e, fun x => ⟨(hgood _ x.2.2).2 e he, (hinv e he _ _ x.2.1
      (hψ _ x.2).1 (hψ _ x.2).2 ((hgood _ x.2.2).2 e he)).2⟩⟩⟩
  · rw [← point_aevalAeval (ψ := φ) (x := (φ θ, φ (eigenvalueElement ι M))) rfl rfl]
    exact (congrArg φ (Subtype.ext ((coe_aevalAeval (θ := θ) P).trans
      ((hker P).2 dvd_rfl)))).trans (map_zero φ)
  · obtain ⟨q, k, hq⟩ := exists_value hrep y
    refine ⟨q, s ^ k, fun x => ⟨by simp [(hgood _ x.2.2).1], ?_⟩⟩
    rw [eval_pow, eq_div_iff (pow_ne_zero k (hgood _ x.2.2).1)]
    exact hq x.1 (ψ x.1) (hψ _ x.2).1 (hψ _ x.2).2

/-- An algebra of functions that contains the data of a normal form contains the entries. -/
private theorem entries_mem {X : Type*} (W : Subalgebra ℂ (X → ℂ)) (τ : X → G →* SL(2, ℂ))
    {z y₀ k t t' : X → ℂ} {c d δ : X → ℂ} {g : G}
    (hz : z ∈ W) (hy₀ : y₀ ∈ W) (hk : k ∈ W) (ht : t ∈ W) (ht' : t' ∈ W) (hd : d ∈ W)
    (hc : (fun x => (c x)⁻¹) ∈ W) (hδ : (fun x => (δ x)⁻¹) ∈ W)
    (hc0 : ∀ x, c x ≠ 0) (hδ0 : ∀ x, δ x ≠ 0)
    (h : ∀ x, δ x * (τ x g).1 0 0 = z x ∧ (τ x g).1 1 0 = y₀ x - k x * (τ x g).1 0 0 ∧
      (τ x g).1 1 1 = t x - (τ x g).1 0 0 ∧
      c x * (τ x g).1 0 1 = t' x + (τ x g).1 1 0 * (c x)⁻¹ - (τ x g).1 1 1 * d x) (i j : Fin 2) :
    (fun x => (τ x g).1 i j) ∈ W := by
  have h00 : (fun x => (τ x g).1 0 0) ∈ W := by
    convert mul_mem hz hδ using 1
    funext x
    simp [← (h x).1, mul_comm _ ((τ x g).1 0 0), hδ0 x]
  have h10 : (fun x => (τ x g).1 1 0) ∈ W := by
    convert sub_mem hy₀ (mul_mem hk h00) using 1
    exact funext fun x => (h x).2.1
  have h11 : (fun x => (τ x g).1 1 1) ∈ W := by
    convert sub_mem ht h00 using 1
    exact funext fun x => (h x).2.2.1
  have h01 : (fun x => (τ x g).1 0 1) ∈ W := by
    convert mul_mem (sub_mem (add_mem ht' (mul_mem h10 hc)) (mul_mem h11 hd)) hc using 1
    funext x
    simp [← (h x).2.2.2, mul_comm _ ((τ x g).1 0 1), hc0 x]
  fin_cases i <;> fin_cases j <;> assumption

/-- An irreducible representation moves the line of a vector. -/
private theorem exists_apply_one_zero_ne {σ : G →* SL(2, ℂ)} (hσ : IsIrreducible σ) :
    ∃ g, (σ g).1 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  refine hσ ⟨![1, 0], fun he => by simpa using congrFun he 0, fun g => ⟨(σ g).1 0 0, ?_⟩⟩
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h g]

/-- The elements that must not vanish do not vanish at a parabolic irreducible representation. -/
private theorem elements_ne_zero {K : Type*} [Field K] [Algebra ℂ K]
    {ι : coordinateRing G →ₐ[ℂ] K} {M : K} {Q : Ideal (coordinateRing G)} {μ g₀ g : G}
    (hirrQ : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ f ∈ Q, evalCharacter σ f = 0)
    (hMt : M * M - ι (regularTraceFunction _ μ) * M + 1 = 0)
    (hind : ∀ a b, ι a + M * ι b = 0 → a ∈ Q ∧ b ∈ Q) {σ : G →* SL(2, ℂ)} (hσ : IsIrreducible σ)
    (hμ : (σ μ).1 = !![1, 1; 0, 1]) (hg₀ : (σ g₀).1 1 0 ≠ 0) :
    cElement ι M μ g₀ ≠ 0 ∧ δElement ι M μ g₀ ≠ 0 ∧
      ((σ g).1 1 0 ≠ 0 → yElement ι M μ g₀ g ≠ 0) := by
  obtain ⟨ψ, hψ⟩ := exists_point_of_isIrreducible hirrQ hMt hind hσ (m := 1) (by
    show (1 : ℂ) * 1 - (σ μ).1.trace * 1 + 1 = 0
    simp [hμ, trace_fin_two])
  have hM : ψ (eigenvalueElement ι M) = 1 := (hψ _).2 rfl
  obtain ⟨-, hinv⟩ := point_invElement hMt ψ
  rw [hM, inv_one] at hinv
  have hoff : ∀ g, ψ (offElement ι M μ g) = (σ g).1 1 0 := fun g => by
    rw [offElement, map_sub, map_mul, hinv, (hψ _).1 (regularTraceFunction _ (μ * g)) rfl,
      (hψ _).1 (regularTraceFunction _ g) rfl]
    show (σ (μ * g)).1.trace - (σ g).1.trace * 1 = _
    rw [map_mul, SpecialLinearGroup.coe_mul, hμ, trace_fin_two, trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hk : ψ (kElement ι M μ) = 0 := by rw [kElement, map_sub, hM, hinv, sub_self]
  have hδ : ψ (δElement ι M μ g₀) = (σ g₀).1 1 0 ^ 2 := by
    simp only [δElement, cElement, map_add, map_sub, map_mul, map_pow, hk, hoff]
    ring
  refine ⟨fun h => hg₀ ?_, fun h => pow_ne_zero 2 hg₀ ?_, fun hg h => hg ?_⟩
  · rw [← hoff, ← map_zero ψ, ← h, cElement]
  · rw [← hδ, h, map_zero]
  · have h' := congrArg ψ h
    simpa [yElement, hk, hδ, hoff, hg₀] using h'

variable [Group.FG G] {μ lam : G}

/-- The irreducible characters with an eigenvalue of the meridian form, off finitely many
eigenvalues, a plane curve that carries representations in normal form with rational entries. -/
theorem exists_curveModel (hcomm : Commute μ lam) (hG : HasAbelianAndNonabelianComponent G)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {ρ₀ : ℂ → G →* SL(2, ℂ)}
    (han : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ₀ u g).1 i j) U)
    (hμ : ∀ u ∈ U, (ρ₀ u μ).1 = !![Complex.exp (u / 2), 1; 0, Complex.exp (-(u / 2))])
    (hirr : IsIrreducible (ρ₀ 0))
    (heven : ∀ u ∈ U, -u ∈ U ∧ ∀ g, (ρ₀ (-u) g).1.trace = (ρ₀ u g).1.trace)
    (hnear : ∃ T : Finset G, ∀ N ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ), ∀ σ : G →* SL(2, ℂ),
      (∀ g ∈ T, ‖(σ g).1.trace - (ρ₀ 0 g).1.trace‖ < ε) →
        ∃ u ∈ N, u ∈ U ∧ ∃ A : SL(2, ℂ), ∀ g, σ g = A * ρ₀ u g * A⁻¹)
    (F : Finset G) (hF : ∀ g ∈ F, (ρ₀ 0 g).1 1 0 ≠ 0) :
    ∃ (P : ℂ[X][X]) (S : Finset ℂ) (ρ : ℂ × ℂ → G →* SL(2, ℂ)) (ell : ℂ × ℂ → ℂ),
      Irreducible P ∧ 0 < P.natDegree ∧ 0 ∈ S ∧ 1 ∈ S ∧ -1 ∈ S ∧
      (∀ g i j, ∃ (q : ℂ[X][X]) (r : ℂ[X]), ∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
        r.eval x.2 ≠ 0 ∧ (ρ x g).1 i j = q.evalEval x.2 x.1 / r.eval x.2) ∧
      (∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S →
        (ρ x μ).1 = !![x.2, 1; 0, x.2⁻¹] ∧ (ρ x lam).1 *ᵥ ![1, 0] = ell x • ![1, 0] ∧
        ell x = (ρ x lam).1 0 0 ∧ IsIrreducible (ρ x) ∧ (∀ g ∈ F, (ρ x g).1 1 0 ≠ 0) ∧
        ∀ y : ℂ × ℂ, P.evalEval y.2 y.1 = 0 → y.2 = x.2 →
          character (ρ y) = character (ρ x) → y = x) ∧
      ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ (v : Fin 2 → ℂ) (m : ℂ), v ≠ 0 → m ∉ S →
        (σ μ).1 *ᵥ v = m • v →
        ∃ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 ∧ x.2 = m ∧ ∃ A : SL(2, ℂ),
          (∃ c : ℂ, A.1 *ᵥ ![1, 0] = c • v) ∧ ∀ g, σ g = A * ρ x g * A⁻¹ := by
  classical
  obtain ⟨Q, K, _, _, ι, M, -, hirrQ, -, hMtr, hMt, hind, halg⟩ :=
    exists_functionField hG hU h0 han hμ hirr heven hnear
  obtain ⟨g₀, hg₀⟩ := exists_apply_one_zero_ne hirr
  have hμ0 : (ρ₀ 0 μ).1 = !![1, 1; 0, 1] := by simp [hμ 0 h0]
  have hstart := fun g => elements_ne_zero (g := g) hirrQ hMt hind hirr hμ0 hg₀
  have : Nonempty (curveAlgebra ι M →ₐ[ℂ] ℂ) := by
    obtain ⟨ψ₀, -⟩ := exists_point_of_isIrreducible hirrQ hMt hind hirr (m := 1) (by
      show (1 : ℂ) * 1 - (ρ₀ 0 μ).1.trace * 1 + 1 = 0
      simp [hμ0, trace_fin_two])
    exact ⟨ψ₀⟩
  set E := insert (cElement ι M μ g₀) (insert (δElement ι M μ g₀) (F.image (yElement ι M μ g₀)))
  obtain ⟨P, S, θ, ψ, hP, hdeg, hS0, hS1, hS1', hon, hψ, hval, hinv⟩ :=
    exists_chart hMtr halg E (by
      simp only [E, Finset.forall_mem_insert, Finset.forall_mem_image]
      exact ⟨(hstart 1).1, (hstart 1).2.1, fun g hg => (hstart g).2.2 (hF g hg)⟩)
  set Z : Set (ℂ × ℂ) := {x | P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S}
  have hc : ∀ x ∈ Z, ψ x (cElement ι M μ g₀) ≠ 0 := fun x hx =>
    (hψ x hx.1 hx.2).2.2.1 _ (Finset.mem_insert_self _ _)
  have hδ : ∀ x ∈ Z, ψ x (δElement ι M μ g₀) ≠ 0 := fun x hx =>
    (hψ x hx.1 hx.2).2.2.1 _ (by simp [E])
  choose! ρ hρμ hρg hρtr using fun x (hx : x ∈ Z) =>
    exists_representation hMt (ψ x) (hψ x hx.1 hx.2).2.1 (hc x hx) (hδ x hx)
  refine ⟨P, S, ρ, fun x => (ρ x lam).1 0 0, hP, hdeg, hS0, hS1, hS1',
    fun g i j => ?_, fun x hx hxS => ?_, fun σ hσ v m hv hm hσv => ?_⟩
  · obtain ⟨q, r, h⟩ := entries_mem (rationalFunctions Z) (fun x => ρ x.1) (g := g)
      (hval _) (hval _) (hval _) (hval _) (hval _) (hval _)
      (hinv _ (Finset.mem_insert_self _ _)) (hinv (δElement ι M μ g₀) (by simp [E]))
      (fun x => hc _ x.2) (fun x => hδ _ x.2)
      (fun x => point_entries hMt (hψ _ x.2.1 x.2.2).2.1 (hc _ x.2) (hρμ _ x.2) (hρg _ x.2)
        (hρtr _ x.2) g) i j
    exact ⟨q, r, fun x hx hxS => h ⟨x, hx, hxS⟩⟩
  · have hxZ : x ∈ Z := ⟨hx, hxS⟩
    obtain ⟨hxθ, hxM, hxE, -⟩ := hψ x hx hxS
    obtain ⟨hirrx, hlam⟩ := normalForm_properties hMt hxM (hc x hxZ) (hρμ x hxZ)
      (hρg x hxZ) hcomm (fun h => hxS (h ▸ hS1)) (fun h => hxS (h ▸ hS1')) (hδ x hxZ)
    refine ⟨hρμ x hxZ, hlam, rfl, hirrx, fun g hg h => ?_, fun y hy hyx hχ => ?_⟩
    · refine hxE (yElement ι M μ g₀ g) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hg))) ?_
      rw [point_yElement hMt hxM (hc x hxZ) (hρμ x hxZ) (hρg x hxZ) (hρtr x hxZ), h, mul_zero]
    · have hyZ : y ∈ Z := ⟨hy, hyx ▸ hxS⟩
      obtain ⟨hyθ, hyM, -, -⟩ := hψ y hy hyZ.2
      have heq : ψ y = ψ x := point_ext (hyM.trans (hyx.trans hxM.symm)) fun g =>
        (hρtr y hyZ g).symm.trans ((congrFun hχ g).trans (hρtr x hxZ g))
      exact Prod.ext (hyθ.symm.trans (heq ▸ hxθ)) hyx
  · obtain ⟨φ, hφ⟩ := exists_point_of_isIrreducible hirrQ hMt hind hσ
      (m := m) (mul_self_sub_trace_mul_add_one hv hσv)
    have hφM : φ (eigenvalueElement ι M) = m := (hφ _).2 rfl
    have hx : (φ θ, m) ∈ Z := ⟨by simpa [hφM] using hon φ, hm⟩
    obtain ⟨-, hxM, -, huniq⟩ := hψ _ hx.1 hx.2
    obtain ⟨A, hA, hconj⟩ := exists_conj_of_trace_eq hMt hxM (hc _ hx) (hρμ _ hx)
      (hρg _ hx) (hρtr _ hx) (hδ _ hx) hv hσv fun g => by
        rw [← huniq φ rfl hφM, (hφ (regularElement ι M (regularTraceFunction _ g))).1 _ rfl]
        rfl
    exact ⟨(φ θ, m), hx.1, rfl, A, hA, hconj⟩

/-- On the component of the irreducible characters the discriminant of the meridian is not a
square, not even after multiplication by a square. -/
theorem trace_sq_sub_four_not_square (hG : HasAbelianAndNonabelianComponent G)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {ρ₀ : ℂ → G →* SL(2, ℂ)}
    (han : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ₀ u g).1 i j) U)
    (hμ : ∀ u ∈ U, (ρ₀ u μ).1 = !![Complex.exp (u / 2), 1; 0, Complex.exp (-(u / 2))])
    (hirr : IsIrreducible (ρ₀ 0))
    (heven : ∀ u ∈ U, -u ∈ U ∧ ∀ g, (ρ₀ (-u) g).1.trace = (ρ₀ u g).1.trace)
    (hnear : ∃ T : Finset G, ∀ N ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ), ∀ σ : G →* SL(2, ℂ),
      (∀ g ∈ T, ‖(σ g).1.trace - (ρ₀ 0 g).1.trace‖ < ε) →
        ∃ u ∈ N, u ∈ U ∧ ∃ A : SL(2, ℂ), ∀ g, σ g = A * ρ₀ u g * A⁻¹)
    {Q : Ideal (coordinateRing G)} (hQ : Q ∈ componentIdeals G)
    {σ : G →* SL(2, ℂ)} (hσ : IsIrreducible σ)
    (hσQ : ∀ f ∈ Q, f.1 ⟨character σ, σ, rfl⟩ = 0)
    {x : coordinateRing G} (hx : x.1 = traceFunction G μ)
    (a b : coordinateRing G) (hb : b ∉ Q) : a * a - b * b * (x * x - 4) ∉ Q := by
  obtain ⟨Q', K, _, _, ι, M, hQ', hirrQ, hker, -, hMt, hind, -⟩ :=
    exists_functionField hG hU h0 han hμ hirr heven hnear
  obtain ⟨Q₁, -, -, -, hQ₁⟩ := exists_component_of_isIrreducible hG
  obtain rfl : Q = Q' := (hQ₁ Q hQ ⟨σ, hσ, hσQ⟩).trans (hQ₁ Q' hQ' ⟨ρ₀ 0, hirr, hirrQ _ hirr⟩).symm
  obtain rfl : x = regularTraceFunction _ μ := Subtype.ext hx
  intro hmem
  have h := (hker _).2 hmem
  simp only [map_sub, map_mul, map_ofNat] at h
  have hsq : ι a ^ 2 = (ι b * (2 * M - ι (regularTraceFunction _ μ))) ^ 2 := by
    linear_combination h - 4 * ι b ^ 2 * hMt
  have h2 : ∀ c : coordinateRing G, 2 * c ∈ Q → c ∈ Q := fun c hc => by
    have := Q.mul_mem_left (algebraMap ℂ (coordinateRing G) (2⁻¹)) hc
    rwa [← mul_assoc, ← map_ofNat (algebraMap ℂ (coordinateRing G)) 2, ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one, one_mul] at this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
  · refine hb (h2 b ((Q.neg_mem_iff).1 (hind (a + b * regularTraceFunction _ μ) (-(2 * b)) ?_).2))
    simp only [map_add, map_neg, map_mul, map_ofNat]
    linear_combination h'
  · refine hb (h2 b (hind (a - b * regularTraceFunction _ μ) (2 * b) ?_).2)
    simp only [map_sub, map_mul, map_ofNat]
    linear_combination h'

end Canon.CharacterVariety
