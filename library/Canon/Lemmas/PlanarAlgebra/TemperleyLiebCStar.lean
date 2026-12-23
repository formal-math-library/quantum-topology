/-
The Temperley–Lieb planar algebra with a loop value that is at least two is a C*-planar algebra.
-/
import Canon.PlanarAlgebra.Star
import Canon.Lemmas.PlanarAlgebra.Adjoint
import Canon.Lemmas.PlanarAlgebra.TracePositive
import Canon.Lemmas.PlanarAlgebra.TemperleyLiebPresentation
import Canon.Lemmas.TemperleyLieb.GramPositive

/-!
# The Temperley–Lieb C*-planar algebra

The Temperley–Lieb algebras with a real loop value are star algebras: diagrams are reflected in a
horizontal line and coefficients are conjugated.  The presentation of these algebras by flat tangles
respects the adjoints, and its closure around the right is the Markov trace.  When the loop value is
at least two, the form of this trace is positive definite, so that the presentation is a C*-planar
algebra.

## Main results

* `TemperleyLiebB.TL.presentation_partitionFunction_closure`: the closure is the Markov trace;
* `TemperleyLiebB.TL.presentation_isCStar`: the presentation is a C*-planar algebra.
-/

namespace TemperleyLiebB

open PlanarAlgebraB PlanarAlgebraB.WordCalc

/-! ### The star algebra -/

section Adjoint

variable {m n p : ℕ}

/-- The adjoint of a combination of diagrams: the diagrams are reflected in a horizontal line and
the coefficients are conjugated. -/
noncomputable def adjLin (u : Diagram m n →₀ ℂ) : Diagram n m →₀ ℂ :=
  flipLin (conjLin u)

/-- The adjoint of one diagram with a coefficient. -/
theorem adjLin_single (D : Diagram m n) (r : ℂ) :
    adjLin (Finsupp.single D r) = Finsupp.single D.flip (star r) := by
  simp [adjLin, conjLin, flipLin_single]

/-- The adjoint is additive. -/
theorem adjLin_add (u v : Diagram m n →₀ ℂ) : adjLin (u + v) = adjLin u + adjLin v :=
  (congrArg flipLin (Finsupp.mapRange_add star_add u v)).trans (map_add flipLin _ _)

/-- The adjoint is conjugate linear. -/
theorem adjLin_smul (r : ℂ) (u : Diagram m n →₀ ℂ) : adjLin (r • u) = star r • adjLin u := by
  have h : conjLin (r • u) = star r • conjLin u := by
    ext D
    simp [conjLin]
  exact (congrArg flipLin h).trans (map_smul flipLin _ _)

/-- The adjoint of the adjoint is the combination. -/
theorem adjLin_adjLin (u : Diagram m n →₀ ℂ) : adjLin (adjLin u) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp [adjLin, conjLin]
  | add u v hu hv => rw [adjLin_add, adjLin_add, hu, hv]
  | single D r => rw [adjLin_single, adjLin_single, star_star, Diagram.flip_flip]

/-- With a real loop value the adjoint reverses composition. -/
theorem adjLin_compose (δ : ℝ) (u : Diagram m n →₀ ℂ) (v : Diagram n p →₀ ℂ) :
    adjLin (compose (δ : ℂ) u v) = compose (δ : ℂ) (adjLin v) (adjLin u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [adjLin, conjLin]
  | add u u' hu hu' => rw [map_add, LinearMap.add_apply, adjLin_add, hu, hu', adjLin_add, map_add]
  | single D r =>
    induction v using Finsupp.induction_linear with
    | zero => simp [adjLin, conjLin]
    | add v v' hv hv' =>
      rw [map_add, adjLin_add, hv, hv', adjLin_add, map_add, LinearMap.add_apply]
    | single E s =>
      rw [adjLin_single, adjLin_single, compose_single_single, adjLin_single,
        compose_single_single, Diagram.flip_comp, Diagram.loops_flip]
      simp [mul_comm]

end Adjoint

/-- The Temperley–Lieb algebra with a real loop value is a star algebra: diagrams are reflected
in a horizontal line and coefficients are conjugated. -/
noncomputable instance (δ : ℝ) (n : ℕ) : StarRing (TL ℂ (δ : ℂ) n) where
  star := adjLin (m := n) (n := n)
  star_involutive := adjLin_adjLin (m := n) (n := n)
  star_mul x y := adjLin_compose (m := n) (n := n) (p := n) δ y x
  star_add := adjLin_add (m := n) (n := n)

instance (δ : ℝ) (n : ℕ) : StarModule ℂ (TL ℂ (δ : ℂ) n) where
  star_smul := adjLin_smul (m := n) (n := n)

/-- The adjoint of a basis diagram is the reflected diagram. -/
theorem TL.star_basis (δ : ℝ) {n : ℕ} (D : Diagram n n) :
    star (TL.basis ℂ (δ : ℂ) n D) = TL.basis ℂ (δ : ℂ) n D.flip := by
  rw [TL.basis_apply, TL.basis_apply]
  exact (adjLin_single D 1).trans (by rw [star_one])

/-! ### The presentation respects the adjoints -/

/-- The adjoint of a flat tangle leaves the reflected diagram and has as many circles. -/
theorem removeCircles_star [∀ k, InvolutiveStar (NoLabel k)] {a b : ℕ}
    (T : TangleB NoLabel false a b) :
    lin.removeCircles T.star = ((lin.removeCircles T).1.flip, (lin.removeCircles T).2) := by
  refine removeCircles_eq_of_eval fun β α => ?_
  have h : Tensor.eval noBox T.star β α = Tensor.eval noBox T α β := by
    obtain ⟨w, hw⟩ := T
    have e : starWord w = adjWord (fun _ x => x) w :=
      congrArg List.reverse (List.map_congr_left fun g _ => by
        rcases g with ⟨i, c | x⟩
        · rfl
        · exact x.2.elim)
    show toMat b a (wordOp noBox (starWord w)) β α = toMat a b (wordOp noBox w) α β
    rw [e, toMat_wordOp_adjWord noBox _ (fun _ x => x.elim) (Tensor.wf_of_valid hw),
      Matrix.conjTranspose_apply, star_trivial]
  rw [h, eval_noBox]
  exact congrArg (fun n : ℕ => ((2 ^ (lin.removeCircles T).2 * n : ℕ) : ℤ))
    (congrFun (congrFun (colMatrix_flipPartner Bool (lin.removeCircles T).1.1) α) β).symm

namespace TL

/-- The value of the adjoint of a flat tangle is the adjoint of its value. -/
theorem flatValue_star [∀ k, InvolutiveStar (NoLabel k)] (δ : ℝ) (k : ℕ)
    (T : TangleB NoLabel false k k) :
    flatValue ℂ (δ : ℂ) k T.star = star (flatValue ℂ (δ : ℂ) k T) := by
  show (δ : ℂ) ^ (lin.removeCircles T.star).2 • basis ℂ (δ : ℂ) k (lin.removeCircles T.star).1 =
    star ((δ : ℂ) ^ (lin.removeCircles T).2 • basis ℂ (δ : ℂ) k (lin.removeCircles T).1)
  rw [removeCircles_star, star_smul, star_basis]
  simp

/-! ### The closure is the Markov trace -/

/-- The partition function of the closure of a flat tangle is the Markov trace of its value. -/
theorem presentation_partitionFunction_closure {K : Type*} [CommRing K] (δ : K) (k : ℕ)
    (T : TangleB NoLabel false k k) :
    (presentation K δ).partitionFunction false (MonoidAlgebra.of K _ (TangleB.closure k T)) =
      markovTrace K δ k (flatValue K δ k T) := by
  let D := (lin.removeCircles T).1
  let c := (lin.removeCircles T).2
  have h : ∀ α β, Tensor.eval noBox (TangleB.closure k T) α β = 2 ^ (c + D.closureLoops) := by
    intro α β
    have h1 : Matrix.trace (Tensor.eval noBox T) =
        ((2 ^ c * (colMatrix Bool D.1).trace : ℕ) : ℤ) := by
      simp only [Matrix.trace, Matrix.diag_apply, eval_noBox, Finset.mul_sum]
      push_cast
      rfl
    rw [Tensor.eval_closure, h1, trace_colMatrix D.isPairing, Fintype.card_bool, ← pow_add]
    push_cast
    rfl
  have h2 : markovTrace K δ k (basis K δ k D) = δ ^ D.closureLoops := by
    rw [basis_apply]
    exact (markovTrace_single D 1).trans (one_mul _)
  rw [presentation_partitionFunction h, pow_add, ← h2]
  exact (map_smul (markovTrace K δ k) (δ ^ c) (basis K δ k D)).symm

/-- The closure of a combination of flat tangles is the Markov trace of what it presents. -/
theorem presentation_closureValue {K : Type*} [Field K] {δ : K} (hδ : δ ≠ 0) (k : ℕ)
    (z : MonoidAlgebra K (TangleB NoLabel false k k)) :
    (presentation K δ).closureValue k z =
      markovTrace K δ k ((presentation K δ).toFun k z) := by
  have hΦ := presentation_isPlanar hδ
  induction z using MonoidAlgebra.induction_linear with
  | zero =>
    have h := Presentation.IsPlanar.closureValue_smul hΦ k 0 0
    rw [zero_smul, zero_mul] at h
    rw [h, map_zero, map_zero]
  | add f g hf hg => rw [Presentation.IsPlanar.closureValue_add hΦ, hf, hg, map_add, map_add]
  | single T c =>
    have e : MonoidAlgebra.single T c = c • MonoidAlgebra.of K _ T := by simp
    rw [e, Presentation.IsPlanar.closureValue_smul hΦ, map_smul, map_smul, smul_eq_mul,
      presentation_toFun_of]
    refine congrArg (c * ·) (Eq.trans ?_ (presentation_partitionFunction_closure δ k T))
    rw [Presentation.closureValue, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    rfl

/-! ### The C*-planar algebra -/

/-- **The Temperley–Lieb planar algebra with a loop value `δ ≥ 2` is a C*-planar algebra.** -/
theorem presentation_isCStar [∀ k, InvolutiveStar (NoLabel k)] {δ : ℝ} (hδ : 2 ≤ δ) :
    (presentation ℂ (δ : ℂ)).IsCStar := by
  let Φ := presentation ℂ (δ : ℂ)
  have hpos : ∀ (k : ℕ) (x : TL ℂ (δ : ℂ) k), x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ markovTrace ℂ (δ : ℂ) k (star x * x) = (r : ℂ) := fun k x hx =>
    markovTrace_compose_flipLin_conj_pos hδ (m := k) (n := k) x hx
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hΦ := presentation_isPlanar hδ0
  have hstar := fun k => Φ.toFun_starCombination_of_star k fun T => by
    rw [presentation_toFun_of, presentation_toFun_of]
    exact flatValue_star δ k T
  refine ⟨hΦ, fun k => Module.Finite.of_basis (basis ℂ (δ : ℂ) k), fun k x hx => ?_, hstar,
    Presentation.IsPlanar.closureLeft_star_mul_self_nonneg hΦ fun k y => ?_⟩
  · by_contra hne
    have hzero : ∀ y, Φ.closureValue k (x * y) = 0 := by
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => rw [presentation_closureValue hδ0, mul_zero, map_zero, map_zero]
      | add f g hf hg => rw [mul_add, Presentation.IsPlanar.closureValue_add hΦ, hf, hg, add_zero]
      | single S c =>
        obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closure_mul S
        have e : ∀ z : MonoidAlgebra ℂ (TangleB NoLabel false k k),
            MonoidAlgebra.mapDomain (TangleB.closure k) (z * MonoidAlgebra.single S c) =
              c • MonoidAlgebra.mapDomain A.act z := by
          intro z
          induction z using MonoidAlgebra.induction_linear with
          | zero => simp only [zero_mul, MonoidAlgebra.mapDomain_zero, smul_zero]
          | add f g hf hg => simp only [add_mul, MonoidAlgebra.mapDomain_add, smul_add, hf, hg]
          | single T d =>
            rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomain_single,
              MonoidAlgebra.mapDomain_single, hA, MonoidAlgebra.smul_single, smul_eq_mul,
              mul_comm d]
        refine Presentation.IsPlanar.closureValue_eq_zero hΦ k _ ?_
        rw [e, map_smul, hx A, smul_zero]
    obtain ⟨y, hy⟩ := Φ.surjective k (star (Φ.toFun k x))
    obtain ⟨r, hr, e⟩ := hpos k _ hne
    have h0 := hzero y
    rw [presentation_closureValue hδ0, map_mul, hy, markovTrace_mul_comm, e] at h0
    exact hr.ne' (Complex.ofReal_eq_zero.1 h0)
  · rw [presentation_closureValue hδ0, map_mul, hstar]
    rcases eq_or_ne (Φ.toFun k y) 0 with h | h
    · exact ⟨0, le_rfl, by rw [h, mul_zero, map_zero, RCLike.ofReal_zero]⟩
    · obtain ⟨r, hr, e⟩ := hpos k _ h
      exact ⟨r, hr.le, e⟩

end TL

end TemperleyLiebB
