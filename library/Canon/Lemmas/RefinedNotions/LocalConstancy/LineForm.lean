/-
Elliptic complexes on the line as systems of ordinary differential operators.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.PartialForm

/-!
# Elliptic complexes on the line

On the line a differential operator is a combination of the iterated derivatives with smooth
coefficients, and its symbol is the leading coefficient times a factorial.  So in an elliptic
complex of fields on the line the leading coefficients of the parts on the single degrees form an
exact sequence at every point.

## Main results

* `BVTheory.IsDiffOpOfOrder.exists_line_form`: the form of an operator.
* `BVTheory.IsEllipticComplex.exists_line_form`: the form of an elliptic complex.
-/

open scoped Manifold ContDiff Nat Matrix
open Set EllipticTorus DifferentialOperator

noncomputable section

namespace BVTheory

/-- On the line the derivative with a multi-index is an iterated derivative. -/
theorem multiPartial_eq_iteratedDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : (Fin 1 → ℝ) → V} (hg : ContDiff ℝ ∞ g) (α : Fin 1 → ℕ) (z : Fin 1 → ℝ) :
    multiPartial α g z = iteratedDeriv (α 0) (fun s => g fun _ => s) (z 0) := by
  have hl : indexList α = List.replicate (α 0) 0 := by simp [indexList]
  have hs : ContDiff ℝ ∞ fun s : ℝ => g fun _ => s := hg.comp (contDiff_pi' fun _ => contDiff_id)
  rw [multiPartial, hl]
  generalize α 0 = k
  induction k generalizing z with
  | zero =>
    rw [List.replicate_zero, partialList, iteratedDeriv_zero]
    exact congrArg g (funext fun i => by rw [Fin.fin_one_eq_zero i])
  | succ k ih =>
    have h0 : HasFDerivAt (fun y : Fin 1 → ℝ => y 0) (ContinuousLinearMap.proj (R := ℝ) 0) z :=
      hasFDerivAt_apply 0 z
    have hd := (hs.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top k))
      (z 0)).hasFDerivAt.comp z h0
    rw [List.replicate_succ, partialList, funext ih, iteratedDeriv_succ]
    show fderiv ℝ (iteratedDeriv k (fun s => g fun _ => s) ∘ fun y : Fin 1 → ℝ => y 0) z
      (Pi.single 0 1) = _
    rw [hd.fderiv]
    simp

/-- **A differential operator on the line is a combination of iterated derivatives** with smooth
coefficients. -/
theorem IsDiffOpOfOrder.exists_line_form {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ}
    {A : (EuclideanSpace ℝ (Fin 1) → V) → EuclideanSpace ℝ (Fin 1) → W}
    (h : IsDiffOpOfOrder (𝓡 1) r A) :
    ∃ a : ℕ → ℝ → V →L[ℝ] W, (∀ k, ContDiff ℝ ∞ (a k)) ∧
      ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ u → ∀ t : ℝ, A u (EuclideanSpace.single 0 t) =
        ∑ k ∈ Finset.range (r + 1),
          a k t (iteratedDeriv k (fun s => u (EuclideanSpace.single 0 s)) t) := by
  obtain ⟨a, ha, hform⟩ := h.exists_global_form
  have hmem : ∀ k ∈ Finset.range (r + 1), (fun _ : Fin 1 => k) ∈ multiIndices (Fin 1) r :=
    fun k hk => by simpa [Nat.lt_succ_iff] using hk
  refine ⟨fun k t => if k ∈ Finset.range (r + 1) then a (fun _ => k) (fun _ => t) else 0,
    fun k => ?_, fun u hu t => ?_⟩
  · by_cases hk : k ∈ Finset.range (r + 1)
    · simp only [if_pos hk]
      exact (ha _ (hmem k hk)).comp (contDiff_pi' fun _ => contDiff_id)
    · simp only [if_neg hk]
      exact contDiff_const
  · have hu' : ContDiff ℝ ∞ u := contMDiff_iff_contDiff.1 hu
    rw [hform u hu']
    refine (Finset.sum_bij (fun k _ _ => k) hmem (fun k _ l _ e => congrFun e 0)
      (fun α hα => ⟨α 0, ?_, funext fun i => by rw [Fin.fin_one_eq_zero i]⟩) fun k hk => ?_).symm
    · simpa [Nat.lt_succ_iff] using hα
    · simp only [if_pos hk]
      rw [multiPartial_eq_iteratedDeriv
        (hu'.comp (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff)]
      have e : ∀ s : ℝ, (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => s) =
          EuclideanSpace.single 0 s := fun s => by
        ext i
        simp [Fin.fin_one_eq_zero i]
      have e' : EuclideanSpace.equiv (Fin 1) ℝ (EuclideanSpace.single 0 t) = fun _ => t := by
        rw [← e t, ContinuousLinearEquiv.apply_symm_apply]
      simp only [Function.comp_apply, e, e']

/-- **An elliptic complex on the line**: the parts of the differential on the single degrees are
combinations of iterated derivatives with smooth matrices as coefficients, and the leading ones
form an exact sequence at every point. -/
theorem IsEllipticComplex.exists_line_form {E : FieldBundle 1 (EuclideanSpace ℝ (Fin 1))}
    {Q : FieldOp E} (hQ : IsEllipticComplex Q) :
    ∃ (r : ℤ → ℕ) (A : ℤ → ℕ → ℝ → Matrix (Fin E.size) (Fin E.size) ℝ),
      (∀ p k a b, ContDiff ℝ ∞ fun t => A p k t a b) ∧
      (∀ p u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ t : ℝ,
        Q.onDegree p u (EuclideanSpace.single 0 t) = ∑ k ∈ Finset.range (r p + 1),
          A p k t *ᵥ iteratedDeriv k (fun s => u (EuclideanSpace.single 0 s)) t) ∧
      ∀ (t : ℝ) (p : ℤ) (v : Fin E.size → ℝ), E.proj (EuclideanSpace.single 0 t) *ᵥ v = v →
        (∀ a, E.degree a ≠ p → v a = 0) → A p (r p) t *ᵥ v = 0 →
          ∃ w, A (p - 1) (r (p - 1)) t *ᵥ w = v := by
  obtain ⟨r, hr, hexact⟩ := hQ.exists_orders
  choose a ha hform using fun p => (hr p).exists_line_form
  have hmul : ∀ p k t v, LinearMap.toMatrix' (a p k t).toLinearMap *ᵥ v = a p k t v :=
    fun p k t v => LinearMap.toMatrix'_mulVec _ v
  refine ⟨r, fun p k t => LinearMap.toMatrix' (a p k t).toLinearMap, fun p k i j => ?_,
    fun p u hu t => ?_, fun t p v hv hv' h0 => ?_⟩
  · simp only [LinearMap.toMatrix'_apply]
    exact contDiff_pi.1 ((ha p k).clm_apply contDiff_const) i
  · simp only [hmul]
    exact hform p u hu t
  · let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y => y 0 - t
    have hd : ∀ x, HasFDerivAt f (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := fun x =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const t
    have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.sub contDiff_const).contMDiff
    have hsymb : ∀ q w, (Q.onDegree q).symbol (r q) f (EuclideanSpace.single 0 t) w =
        ((r q) ! : ℝ) • a q (r q) t w := fun q w => by
      have hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞
          ((List.replicate (r q) f).prod • fun _ => w) :=
        (contMDiff_list_prod fun g hg => by rwa [List.eq_of_mem_replicate hg]).smul contMDiff_const
      have hd : ∀ k, iteratedDeriv k (fun s => ((List.replicate (r q) f).prod • fun _ => w)
          (EuclideanSpace.single (0 : Fin 1) s)) t = if k = r q then ((r q) ! : ℝ) • w else 0 := by
        intro k
        have e : (fun s => ((List.replicate (r q) f).prod • fun _ => w)
            (EuclideanSpace.single (0 : Fin 1) s)) = fun s => (s - t) ^ r q • w :=
          funext fun s => by simp [f]
        rw [e, iteratedDeriv_comp_sub_const k (fun y : ℝ => y ^ r q • w) t]
        show iteratedDeriv k (fun y : ℝ => y ^ r q • w) (t - t) = _
        rw [sub_self, iteratedDeriv_smul_const (contDiff_id.pow _).contDiffAt,
          iteratedDeriv_fun_pow_zero]
        split_ifs <;> simp
      rw [FieldOp.symbol, iteratedCommutator_apply_of_eq_zero _ _ (fun g hg => by
        rw [List.eq_of_mem_replicate hg]; simp [f]), hform q _ hu t,
        Finset.sum_eq_single (r q) (fun k _ hk => by rw [hd, if_neg hk, map_zero])
          (fun h => absurd (Finset.self_mem_range_succ _) h), hd, if_pos rfl, map_smul]
    have hdf : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) f (EuclideanSpace.single 0 t) ≠ 0 := fun h => by
      rw [mfderiv_eq_fderiv, (hd _).fderiv] at h
      have h' : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) = 0 := h
      simpa using congrArg (fun L => L (EuclideanSpace.single 0 1)) h'
    obtain ⟨w, hw⟩ := hexact _ f hf hdf p v hv hv' (by rw [hsymb, ← hmul, h0, smul_zero])
    exact ⟨((r (p - 1)) ! : ℝ) • w, by rw [hmul, map_smul, ← hsymb, hw]⟩

end BVTheory
