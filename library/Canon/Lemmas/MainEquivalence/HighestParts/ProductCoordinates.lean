import Canon.Lemmas.LanglandsStatement.Satake.BlockFields
import Canon.Lemmas.MainEquivalence.HighestParts.ScaledEquations
import Canon.Lemmas.MainEquivalence.HighestParts.TriangularDerivations
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Product coordinates for derivations that lower weights

Let an affine space have coordinates with weights and triangular derivations that lower them. Let
`V` be a set of points stable under scaling whose ideal is stable under the derivations and on which
the coordinates of negative weight vanish. If the points of `V` that flow to the origin have
dimension at most the number of derivations, there are coordinates `z`, `s` such that `z` vanishes
at the fixed points, the points `(0, s)` of `V` near the origin are fixed, and closed sets with
stable ideals do not depend on `z`.

## Main results

* `GrassmannianChart.isWeightedHomogeneous_blockField`: the fields of matrices that shift
  weights.
* `MainEquivalence.exists_productCoordinates`: the coordinates.
-/

open MvPolynomial

namespace GrassmannianChart

variable {k : Type*} [Field k] {J : Type*} [Finite J] {ι κ : J → Type*} [∀ j, Fintype (ι j)]
  [∀ j, Fintype (κ j)]

/-- **The field of matrices that shift weights** shifts the weights of polynomials. -/
theorem isWeightedHomogeneous_blockField {A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k}
    {f : ∀ j, ι j ⊕ κ j → ℤ} {δ : ℤ} (hA : ∀ j p q, A j p q ≠ 0 → f j q = f j p + δ)
    {g : MvPolynomial (Σ j, ι j × κ j) k} {n : ℤ}
    (hg : IsWeightedHomogeneous (fun i => f i.1 (.inr i.2.2) - f i.1 (.inl i.2.1)) g n) :
    IsWeightedHomogeneous (fun i => f i.1 (.inr i.2.2) - f i.1 (.inl i.2.1)) (blockField A g)
      (n - δ) := by
  have := Fintype.ofFinite J
  set w : (Σ j, ι j × κ j) → ℤ := fun i => f i.1 (.inr i.2.2) - f i.1 (.inl i.2.1) with hw
  have hC {c : k} {m : ℤ} (h : c ≠ 0 → m = 0) : IsWeightedHomogeneous w (C c) m := by
    by_cases hc : c = 0
    · rw [hc, map_zero]
      exact isWeightedHomogeneous_zero k w m
    · exact h hc ▸ isWeightedHomogeneous_C w c
  have hX (i : Σ j, ι j × κ j) : IsWeightedHomogeneous w (blockField A (X i)) (w i - δ) := by
    obtain ⟨j, a, b⟩ := i
    have h12 : IsWeightedHomogeneous w (C (A j (.inl a) (.inr b))) (w ⟨j, a, b⟩ - δ) :=
      hC fun h => by have := hA j _ _ h; simp only [hw]; omega
    have h22 (c : κ j) := (isWeightedHomogeneous_X k w ⟨j, a, c⟩).mul
      (hC (c := A j (.inr c) (.inr b)) (m := w ⟨j, a, b⟩ - δ - w ⟨j, a, c⟩)
        fun h => by have := hA j _ _ h; simp only [hw]; omega)
    have h21 (c : ι j) (d : κ j) := (isWeightedHomogeneous_X k w ⟨j, a, d⟩).mul
      (hC (c := A j (.inr d) (.inl c)) (m := w ⟨j, a, b⟩ - δ - w ⟨j, c, b⟩ - w ⟨j, a, d⟩)
        fun h => by have := hA j _ _ h; simp only [hw]; omega)
    simp only [add_sub_cancel] at h22 h21
    have h1 (c : ι j) := hC (c := A j (.inl a) (.inl c)) (m := w ⟨j, a, b⟩ - δ - w ⟨j, c, b⟩)
      fun h => by have := hA j _ _ h; simp only [hw]; omega
    have h2 (c : ι j) : IsWeightedHomogeneous w
        ((C (A j (.inl a) (.inl c)) : MvPolynomial (Σ j, ι j × κ j) k) +
          ∑ d : κ j, (X ⟨j, a, d⟩ : MvPolynomial (Σ j, ι j × κ j) k) * C (A j (.inr d) (.inl c)))
        (w ⟨j, a, b⟩ - δ - w ⟨j, c, b⟩) :=
      Submodule.add_mem (weightedHomogeneousSubmodule k w (w ⟨j, a, b⟩ - δ - w ⟨j, c, b⟩)) (h1 c)
        (Submodule.sum_mem _ fun d _ => h21 c d)
    have h11 (c : ι j) := (h2 c).mul (isWeightedHomogeneous_X k w ⟨j, c, b⟩)
    simp only [sub_add_cancel] at h11
    rw [blockField_X]
    simp only [velocity, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    exact Submodule.sub_mem (weightedHomogeneousSubmodule k w (w ⟨j, a, b⟩ - δ))
      (Submodule.add_mem _ h12 (Submodule.sum_mem _ fun c _ => h22 c))
      (Submodule.sum_mem _ fun c _ => h11 c)
  have h := MainEquivalence.derivation_apply_eq_sum (blockField A) (AlgHom.id k _) g
  simp only [AlgHom.id_apply] at h
  rw [h]
  refine Submodule.sum_mem (weightedHomogeneousSubmodule k w (n - δ)) fun i _ => ?_
  have h2 := (hg.pderiv (i := i) (n' := n - w i) (sub_add_cancel _ _)).mul (hX i)
  rwa [sub_add_sub_cancel] at h2

end GrassmannianChart

namespace MainEquivalence

variable {k ι : Type*} [Field k]

/-- The value of a polynomial at a point given in other coordinates. -/
theorem eval_eval_symm {τ : Type*} (e : MvPolynomial τ k ≃ₐ[k] MvPolynomial ι k) (y : τ → k)
    (f : MvPolynomial ι k) : eval (fun i => eval y (e.symm (X i))) f = eval y (e.symm f) := by
  have h : aeval (R := k) (fun i => eval y (e.symm (X i))) = (aeval y).comp e.symm.toAlgHom :=
    algHom_ext fun i => by simp [aeval_eq_eval]
  simpa [aeval_eq_eval] using DFunLike.congr_fun h f

/-- A homogeneous polynomial whose weight is no sum of given weights vanishes where the variables of
the other weights do. -/
theorem mem_span_X_of_notMem (w : ι → ℤ) (A : AddSubmonoid ℤ) {f : MvPolynomial ι k} {n : ℤ}
    (hf : IsWeightedHomogeneous w f n) (hn : n ∉ A) :
    f ∈ Ideal.span (X '' {i | w i ∉ A} : Set (MvPolynomial ι k)) := by
  refine mem_ideal_span_X_image.2 fun m hm => ?_
  by_contra! h
  refine hn (hf (mem_support_iff.1 hm) ▸ ?_)
  rw [Finsupp.weight_apply]
  exact AddSubmonoidClass.finsuppSum_mem A m _ fun i hi =>
    A.nsmul_mem (by_contra fun h0 => hi (h i h0)) _

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable [Finite ι] (w : ι → ℤ) [CharZero k] {d p : ℕ}
  {D : Fin d → Derivation k (MvPolynomial ι k) (MvPolynomial ι k)}
  {e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] MvPolynomial ι k}

/-- **Product coordinates near the origin** for triangular derivations that lower weights. -/
theorem exists_productCoordinates (hs : ∀ a i, D a (e (X (Sum.inr i))) = 0)
    (hz : ∀ a b, a < b → D a (e (X (Sum.inl b))) = 0) (h₁ : ∀ a, D a (e (X (Sum.inl a))) = 1)
    (h₀ : ∀ i, constantCoeff (e (X i)) = 0) {δ : Fin d → ℤ} (hδ : ∀ a, 0 < δ a)
    (hD : ∀ a f n, IsWeightedHomogeneous w f n → IsWeightedHomogeneous w (D a f) (n - δ a))
    {V : Set (ι → k)} (hV : ∀ a, ∀ f ∈ vanishingIdeal k V, D a f ∈ vanishingIdeal k V)
    (hscale : ∀ y ∈ V, ∀ s : kˣ, (fun i => ((s ^ w i : kˣ) : k) * y i) ∈ V)
    (hneg : ∀ i, w i < 0 → ∀ y ∈ V, y i = 0)
    (hdim : ringKrullDim (MvPolynomial ι k ⧸
      vanishingIdeal k V ⊔ Ideal.span (X '' {i | w i ≤ 0})) ≤ d) :
    ∃ (e' : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] MvPolynomial ι k) (g : MvPolynomial (Fin p) k),
      (∀ i, constantCoeff (e' (X i)) = 0) ∧ constantCoeff g ≠ 0 ∧
      ∀ (z : Fin d → k) (s : Fin p → k),
        ((∀ i, w i ≠ 0 → eval (Sum.elim z s) (e'.symm (X i)) = 0) → z = 0) ∧
        (eval s g ≠ 0 → (fun i => eval (Sum.elim 0 s) (e'.symm (X i))) ∈ V →
          ∀ i, w i ≠ 0 → eval (Sum.elim 0 s) (e'.symm (X i)) = 0) ∧
        ∀ S : Set (ι → k), zeroLocus k (vanishingIdeal k S) ⊆ S →
          (∀ a, ∀ f ∈ vanishingIdeal k S, D a f ∈ vanishingIdeal k S) →
          ((fun i => eval (Sum.elim z s) (e'.symm (X i))) ∈ S ↔
            (fun i => eval (Sum.elim 0 s) (e'.symm (X i))) ∈ S) := by
  obtain ⟨e', h₀, hs, hz, h₁, hw⟩ := exists_weightedHomogeneous_slice hs hz h₁ h₀ w hD
  set I := vanishingIdeal k V
  set W : Ideal (MvPolynomial ι k) := Ideal.span (X '' {i | w i ≤ 0})
  set Z : Ideal (MvPolynomial ι k) := Ideal.span (Set.range fun a => e' (X (Sum.inl a)))
  have hW (a : Fin d) {f} (hf : f ∈ W) : D a f ∈ W := by
    refine Submodule.span_induction (p := fun f _ => D a f ∈ W) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, hi, rfl⟩
      have h := mem_span_X_of_notMem w (.nonneg ℤ) (hD a _ _ (isWeightedHomogeneous_X k w i))
        (not_le.2 (sub_neg_of_lt (lt_of_le_of_lt hi (hδ a))))
      have hsub : (X '' {i | w i ∉ AddSubmonoid.nonneg ℤ} : Set (MvPolynomial ι k)) ⊆
        X '' {i | w i ≤ 0} := Set.image_mono fun i (hi : ¬0 ≤ w i) => (not_le.1 hi).le
      exact Ideal.span_mono hsub h
    · rw [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro r x hx h
      rw [smul_eq_mul, Derivation.leibniz]
      exact add_mem (W.mul_mem_left _ h) (W.mul_mem_right _ hx)
  have hIW : ∀ a, ∀ f ∈ I ⊔ W, D a f ∈ I ⊔ W := fun a f hf => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hf
    rw [map_add]
    exact add_mem (Ideal.mem_sup_left (hV a u hu)) (Ideal.mem_sup_right (hW a hv))
  have hdim' : ringKrullDim (MvPolynomial ι k ⧸ (I ⊔ Z) ⊔ W) ≤ (0 : ℕ) := by
    rw [sup_right_comm]
    exact ringKrullDim_quotient_sup_span_le hs hz h₁ hIW hdim
  let 𝒜 := weightedHomogeneousSubmodule k w
  have hI : I.IsHomogeneous 𝒜 := fun n p hp => by
    have := weightedHomogeneousComponent_mem_vanishingIdeal w hscale hp n
    rwa [← weightedDecomposition.decompose'_apply] at this
  have hZ : Z.IsHomogeneous 𝒜 := Ideal.homogeneous_span 𝒜 _ (by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, hw a⟩)
  have : Infinite k := .of_injective _ Nat.cast_injective
  obtain ⟨f, -, g, hg, hfg⟩ := exists_equations_of_weights w
    (fun p hp n => weightedHomogeneousComponent_mem_of_mem k w (hI.sup hZ) hp n)
    (fun i hi => Ideal.mem_sup_left fun y hy => by simpa using hneg i hi y hy) hdim'
  have heval (s : Fin p → k) (q : MvPolynomial (Fin d ⊕ Fin p) k) :
      eval s (aeval (Sum.elim 0 X) q) = eval (Sum.elim 0 s) q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp [algebraMap_eq]
    | add q r hq hr => rw [map_add, map_add, hq, hr, map_add]
    | mul_X q i hq =>
      rw [map_mul, map_mul, hq, map_mul, aeval_X]
      rcases i with i | i <;> simp
  have hinl (z : Fin d → k) (s : Fin p → k) (a : Fin d) :
      eval (fun i => eval (Sum.elim z s) (e'.symm (X i))) (e' (X (Sum.inl a))) = z a := by
    rw [eval_eval_symm, e'.symm_apply_apply, eval_X, Sum.elim_inl]
  have hc (q : MvPolynomial (Fin d ⊕ Fin p) k) : constantCoeff (e' q) = constantCoeff q := by
    induction q using MvPolynomial.induction_on with
    | C r => rw [← algebraMap_eq, e'.commutes, algebraMap_eq, algebraMap_eq, constantCoeff_C,
        constantCoeff_C]
    | add q r hq hr => rw [map_add, map_add, hq, hr, map_add]
    | mul_X q i hq => rw [map_mul, map_mul, h₀, map_mul, constantCoeff_X, mul_zero, mul_zero]
  refine ⟨e', aeval (Sum.elim 0 X) (e'.symm g), h₀, fun h => hg ?_, fun z s => ⟨fun h =>
    funext fun a => ?_, fun hgs h i hi => ?_, fun S hS hSD => ?_⟩⟩
  · rw [← eval_zero, heval, Sum.elim_zero_zero, eval_zero] at h
    rw [← e'.apply_symm_apply g, hc, h]
  · rw [← hinl z s a]
    have h1 := mem_span_X_of_notMem w ⊥ (hw a) (hδ a).ne'
    have h2 : Ideal.span (X '' {i | w i ∉ (⊥ : AddSubmonoid ℤ)}) ≤
        RingHom.ker (eval fun i => eval (Sum.elim z s) (e'.symm (X i))) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      exact (eval_X i).trans (h i hi)
    exact h2 h1
  · obtain ⟨n, hn⟩ := hfg i hi
    have h2 : (I ⊔ Z) ⊔ Ideal.span (Set.range f) ≤
        RingHom.ker (eval fun i => eval (Sum.elim 0 s) (e'.symm (X i))) := by
      refine sup_le (sup_le (fun q hq => hq _ h) (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
      · rintro _ ⟨a, rfl⟩
        exact hinl 0 s a
      · rintro _ ⟨j, -⟩
        exact j.elim0
    have h3 := h2 hn
    rw [RingHom.mem_ker, map_mul, map_pow, eval_X, eval_eval_symm, ← heval] at h3
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h3).resolve_left hgs)
  · have key (z z' : Fin d → k) (h : (fun i => eval (Sum.elim z s) (e'.symm (X i))) ∈ S) :
        (fun i => eval (Sum.elim z' s) (e'.symm (X i))) ∈ S := hS fun f hf =>
      (eval_eval_symm e' _ f).trans (eval_symm_eq_zero_of_derivation_mem hs hz h₁ hSD
        (fun f hf => (eval_eval_symm e' _ f).symm.trans (hf _ h)) z' f hf)
    exact ⟨key z 0, key 0 z⟩

end MainEquivalence
