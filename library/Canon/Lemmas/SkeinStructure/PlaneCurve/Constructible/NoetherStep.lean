/-
A complex algebraic set as a finite family of roots over one coordinate fewer.
-/
import Canon.Lemmas.RealAlgebraic.AlgebraicSet
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.FibreCount
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# One step of Noether normalisation

A proper complex algebraic subset of `ℂ ^ (n + 1)` is, after a linear change of coordinates, the
family of common roots over `ℂ ^ n` of a monic polynomial and finitely many others.  The square of
the norm of the parameter is then proper on it, the roots being bounded by the coefficients.

## Main definitions

* `SkeinStructure.Constructible.realFormHom`: coefficients in complex parameters read in real
  ones.
* `SkeinStructure.Constructible.normSquare`: the sum of the squares of the coordinates.

## Main results

* `SkeinStructure.Constructible.exists_linearEquiv_rootFamily`.
* `SkeinStructure.Constructible.isCompact_rootFamily_sublevel`.
-/

open Set Polynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {ι : Type}

/-- Complex polynomial parameters read in real coordinates. -/
def realFormHom : MvPolynomial ι ℂ →+* MvPolynomial (ι × Bool) ℂ :=
  (MvPolynomial.bind₁ fun i => MvPolynomial.X (i, false) +
    MvPolynomial.C Complex.I * MvPolynomial.X (i, true)).toRingHom

/-- At real parameters a polynomial with parameters read in real coordinates is the polynomial
at the complex parameters. -/
theorem atPoint_map_realFormHom (q : (MvPolynomial ι ℂ)[X]) (x : ι × Bool → ℝ) :
    atPoint (q.map realFormHom) x = q.map (MvPolynomial.eval (complexCoord x)) := by
  rw [atPoint, Polynomial.map_map]
  exact congrArg (q.map ·) (RingHom.ext fun p => eval_realForm p x)

/-- The sum of the squares of the coordinates in a list. -/
def normSquare {σ τ : Type} [Fintype τ] (s : τ → σ) : MvPolynomial σ ℝ :=
  ∑ i, MvPolynomial.X (s i) ^ 2

/-- The value of the sum of squares. -/
theorem eval_normSquare {σ τ : Type} [Fintype τ] (s : τ → σ) (x : σ → ℝ) :
    MvPolynomial.eval x (normSquare s) = ∑ i, x (s i) ^ 2 := by
  simp [normSquare]

/-- A linear map of coordinates is regular. -/
theorem isRegularOn_linearMap {σ τ : Type} [Fintype σ] [DecidableEq σ]
    (L : (σ → ℝ) →ₗ[ℝ] τ → ℝ) (X : Set (σ → ℝ)) : IsRegularOn L X := by
  refine isRegularOn_of_polynomial (fun i => ∑ j, MvPolynomial.C (L (Pi.single j 1) i) *
    MvPolynomial.X j) fun x _ i => ?_
  have h := L.pi_apply_eq_sum_univ x
  simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, show (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 from
    funext fun k => by simp [Pi.single_apply, eq_comm]]

variable {n : ℕ}

/-- **The linear change.** A proper complex algebraic subset of `ℂ ^ (n + 1)` is carried by a
linear automorphism onto the common roots over `ℂ ^ n` of a monic polynomial and finitely many
others. -/
theorem exists_linearEquiv_rootFamily {F : Finset (MvPolynomial (Fin (n + 1)) ℂ)}
    (hF : ∃ q ∈ F, q ≠ 0) :
    ∃ (e : ((Fin n × Bool) ⊕ (Unit × Bool) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) × Bool → ℝ))
      (P : (MvPolynomial (Fin n) ℂ)[X]) (G : Finset (MvPolynomial (Fin n) ℂ)[X]), P.Monic ∧
        e ⁻¹' {x | ∀ q ∈ F, MvPolynomial.eval (complexCoord x) q = 0} =
          rootFamily (P.map realFormHom) (G.image fun g => g.map realFormHom) univ := by
  classical
  obtain ⟨q₀, hq₀, hne⟩ := hF
  set c₀ := MvPolynomial.homogeneousComponent q₀.totalDegree q₀
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → ℂ, MvPolynomial.eval v (MvPolynomial.X 0 * c₀) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (MvPolynomial.X_ne_zero _)
      (RealAlgebraic.homogeneousComponent_totalDegree_ne_zero hne)
      (MvPolynomial.funext fun x => by rw [h x, map_zero])
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hv
  obtain ⟨hv0, hvc⟩ := hv
  set c := MvPolynomial.eval v c₀
  let T : ((Fin n → ℂ) × ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun p => p.2 • v + Fin.cons (α := fun _ => ℂ) 0 p.1
      invFun := fun x => (fun i => x i.succ - x 0 / v 0 * v i.succ, x 0 / v 0)
      left_inv := fun p => by refine Prod.ext (funext fun i => ?_) ?_ <;> simp [hv0]
      right_inv := fun x => by
        refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [hv0]
      map_add' := fun p p' => by
        refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring
      map_smul' := fun a p => by
        refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring }
  let e : ((Fin n × Bool) ⊕ (Unit × Bool) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) × Bool → ℝ) :=
    { toFun := fun z => realCoord
        (T (complexCoord (z ∘ Sum.inl), complexCoord (z ∘ Sum.inr) ()))
      invFun := fun x => Sum.elim (realCoord (T.symm (complexCoord x)).1)
        (realCoord fun _ => (T.symm (complexCoord x)).2)
      left_inv := fun z => by
        funext t
        rcases t with t | t
        · simp
        · simp only [Sum.elim_inr, complexCoord_realCoord, LinearEquiv.symm_apply_apply]
          exact congrFun (realCoord_complexCoord (z ∘ Sum.inr)) t
      right_inv := fun x => by simp
      map_add' := fun z z' => by
        have h : (complexCoord ((z + z') ∘ Sum.inl), complexCoord ((z + z') ∘ Sum.inr) ()) =
            (complexCoord (z ∘ Sum.inl), complexCoord (z ∘ Sum.inr) ()) +
              (complexCoord (z' ∘ Sum.inl), complexCoord (z' ∘ Sum.inr) ()) :=
          Prod.ext (funext fun i => Complex.ext rfl rfl) (Complex.ext rfl rfl)
        rw [h, map_add]
        funext ⟨i, b⟩
        cases b <;> simp [realCoord]
      map_smul' := fun a z => by
        have h : (complexCoord ((a • z) ∘ Sum.inl), complexCoord ((a • z) ∘ Sum.inr) ()) =
            (a : ℂ) • (complexCoord (z ∘ Sum.inl), complexCoord (z ∘ Sum.inr) ()) := by
          refine Prod.ext (funext fun i => ?_) ?_ <;> simp [complexCoord, Complex.ext_iff]
        rw [h, map_smul]
        funext ⟨i, b⟩
        cases b <;> simp [realCoord] }
  refine ⟨e, Polynomial.C (MvPolynomial.C c⁻¹) * RealAlgebraic.sheared v q₀,
    F.image (RealAlgebraic.sheared v), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := RealAlgebraic.natDegree_sheared_le v q₀
    refine monic_of_natDegree_le_of_coeff_eq_one _ ((natDegree_C_mul_le _ _).trans h1) ?_
    rw [coeff_C_mul, h2, ← map_mul, inv_mul_cancel₀ hvc, map_one]
  · ext z
    simp only [mem_preimage, mem_ofPred_eq, rootFamily, mem_univ, true_and, commonRoots,
      Finset.forall_mem_image, atPoint_map_realFormHom, IsRoot.def]
    simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, Polynomial.eval_C,
      MvPolynomial.eval_C, RealAlgebraic.eval_sheared]
    simp only [e, T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, complexCoord_realCoord]
    exact ⟨fun h => ⟨by rw [h _ hq₀, mul_zero], fun q hq => h q hq⟩, fun h q hq => h.2 hq⟩

variable {σ : Type} [Fintype σ]

/-- The square of the norm of the parameter is proper on a family of roots of a monic
polynomial. -/
theorem isCompact_rootFamily_sublevel {P : (MvPolynomial σ ℂ)[X]} (hP : P.Monic)
    (F : Finset (MvPolynomial σ ℂ)[X]) (R : ℝ) :
    IsCompact {z ∈ rootFamily P F (univ : Set (σ → ℝ)) |
      MvPolynomial.eval z (normSquare Sum.inl) ≤ R} := by
  classical
  set K : Set (σ → ℝ) := {x | ∑ i, x i ^ 2 ≤ R}
  have hK : IsCompact K := by
    refine (Metric.isCompact_iff_isClosed_bounded).2
      ⟨isClosed_le (by fun_prop) continuous_const, isBounded_iff_forall_norm_le.2
        ⟨|R| + 1, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩⟩
    have h1 : x i ^ 2 ≤ R :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i), abs_nonneg (x i), le_abs_self R, sq_nonneg (|x i| - 1)]
  have hb : Continuous fun x : σ → ℝ =>
      (∑ k ∈ Finset.range P.natDegree, ‖(atPoint P x).coeff k‖) + 1 :=
    (continuous_finsetSum _ fun k _ => (continuous_coeff_atPoint P k).norm).add continuous_const
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine (Metric.isCompact_iff_isClosed_bounded).2 ⟨?_, ?_⟩
  · exact (isAlgebraic_rootFamily P F isAlgebraic_univ).isClosed.inter
      (isClosed_le (MvPolynomial.continuous_eval _) continuous_const)
  refine isBounded_iff_forall_norm_le.2 ⟨|R| + 1 + |B|, fun z hz => ?_⟩
  obtain ⟨⟨-, hroot, -⟩, hle⟩ := hz
  rw [eval_normSquare] at hle
  set x := z ∘ Sum.inl
  have hx : x ∈ K := hle
  set w := complexCoord (z ∘ Sum.inr) ()
  have hw : ‖w‖ ≤ |B| := by
    have hm : (atPoint P x).Monic := hP.map _
    have h := (hroot.norm_lt_cauchyBound hm.ne_zero).le
    rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, atPoint, hP.natDegree_map] at h
    refine le_trans ?_ ((hB x hx).trans (le_abs_self B))
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    calc ‖w‖ ≤ ((Finset.range P.natDegree).sup
          (fun k => ‖(atPoint P x).coeff k‖₊) + 1 : NNReal) := by exact_mod_cast h
      _ ≤ _ := by
        push_cast
        gcongr
        have hsup : (Finset.range P.natDegree).sup (fun k => ‖(atPoint P x).coeff k‖₊) ≤
            ∑ k ∈ Finset.range P.natDegree, ‖(atPoint P x).coeff k‖₊ :=
          Finset.sup_le fun k hk => Finset.single_le_sum
            (f := fun k => ‖(atPoint P x).coeff k‖₊) (fun j _ => zero_le) hk
        simpa [NNReal.coe_sum] using NNReal.coe_le_coe.2 hsup
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => ?_
  rw [Real.norm_eq_abs]
  rcases t with i | ⟨⟨⟩, b⟩
  · have h1 : x i ^ 2 ≤ R :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hle
    have : |z (Sum.inl i)| ≤ |R| + 1 := by
      show |x i| ≤ _
      nlinarith [sq_abs (x i), abs_nonneg (x i), le_abs_self R, sq_nonneg (|x i| - 1)]
    linarith [abs_nonneg B]
  · have hb' : |z (Sum.inr ((), b))| ≤ ‖w‖ := by
      cases b
      exacts [Complex.abs_re_le_norm w, Complex.abs_im_le_norm w]
    linarith [abs_nonneg R]

end SkeinStructure.Constructible

end
