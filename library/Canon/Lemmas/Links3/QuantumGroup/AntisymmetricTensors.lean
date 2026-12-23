/-
The q-antisymmetric tensors in coordinates.
-/
import Canon.Lemmas.Links3.QuantumGroup.WordCoordinates
import Canon.Lemmas.QuantumMatrix.SignFunctional
import Canon.Published3.QuantumGroup.AntisymmetricTensors
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.LinearCombination

/-!
# The `q`-antisymmetric tensors in coordinates

* `Published3.QAntisymmetric.mem_iff`: the coordinates of a `q`-antisymmetric tensor.
* `Published3.QAntisymmetric.wedge`: the `q`-antisymmetrised tensor of an increasing word.
* `Published3.QAntisymmetric.equivIncreasing`: if `q + q⁻¹` is no zero divisor, the
  `q`-antisymmetric tensors are given by their coordinates at the increasing words.
-/

open scoped TensorProduct

namespace Published3.QAntisymmetric

open WordCoordinates

variable {R : Type*} [CommRing R] {N k : ℕ}

/-- A tensor is `q`-antisymmetric if and only if its coordinate at a word with two equal neighbours
is killed by `q + q⁻¹`, and exchanging two neighbours in increasing order multiplies the coordinate
by `-q⁻¹`. -/
theorem mem_iff (q : Rˣ) (t : ⨂[R]^k (Fin N → R)) :
    t ∈ qAntisymmetricTensors q N k ↔ ∀ (i : Fin (k - 1)) (w : Fin k → Fin N),
      (w (left i) = w (right i) → ((q : R) + ((q⁻¹ : Rˣ) : R)) * (wordBasis R N k).repr t w = 0) ∧
      (w (left i) < w (right i) →
        (wordBasis R N k).repr t (w ∘ Equiv.swap (left i) (right i)) =
          -((q⁻¹ : Rˣ) : R) * (wordBasis R N k).repr t w) := by
  simp only [qAntisymmetricTensors, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun i => ?_
  rw [← (wordBasis R N k).repr.map_eq_zero_iff, Finsupp.ext_iff]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, repr_adjacentOperator, Finsupp.zero_apply]
  constructor
  · intro h w
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have := h w
      rw [if_pos hw] at this
      linear_combination this
    · have := h w
      rw [if_neg hw.ne, if_neg hw.not_gt] at this
      linear_combination this
  · intro h w
    rcases lt_trichotomy (w (left i)) (w (right i)) with hw | hw | hw
    · rw [if_neg hw.ne, if_neg hw.not_gt, (h w).2 hw]
      ring
    · rw [if_pos hw]
      linear_combination (h w).1 hw
    · rw [if_neg hw.ne', if_pos hw]
      have := (h (w ∘ Equiv.swap (left i) (right i))).2 (by simpa using hw)
      rw [comp_swap_swap] at this
      linear_combination (q : R) * this -
        (wordBasis R N k).repr t (w ∘ Equiv.swap (left i) (right i)) * q.mul_inv

/-- The `q`-antisymmetrised tensor of a word: the sum over the permutations `σ` of
`(-q⁻¹)^ℓ(σ)` times the tensor of the permuted word. -/
noncomputable def wedge (q : Rˣ) (s : Fin k → Fin N) : ⨂[R]^k (Fin N → R) :=
  ∑ σ : Equiv.Perm (Fin k), (-((q⁻¹ : Rˣ) : R)) ^ QuantumGroup.inversions σ •
    wordBasis R N k (s ∘ σ)

/-- The coordinates of the `q`-antisymmetrised tensor of a word. -/
theorem repr_wedge (q : Rˣ) (s w : Fin k → Fin N) :
    (wordBasis R N k).repr (wedge q s) w = ∑ σ : Equiv.Perm (Fin k),
      if s ∘ σ = w then (-((q⁻¹ : Rˣ) : R)) ^ QuantumGroup.inversions σ else 0 := by
  simp only [wedge, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The `q`-antisymmetrised tensor of an increasing word is `q`-antisymmetric. -/
theorem wedge_mem (q : Rˣ) (s : Fin k ↪o Fin N) :
    wedge q s ∈ qAntisymmetricTensors (R := R) q N k := by
  refine (mem_iff q _).2 fun i w => ⟨fun hw => ?_, fun hw => ?_⟩
  · rw [repr_wedge, Finset.sum_eq_zero, mul_zero]
    intro σ _
    refine if_neg fun h => ?_
    rw [← h] at hw
    have := σ.injective (s.injective hw)
    simp [left, right, Fin.ext_iff] at this
  · rw [repr_wedge, repr_wedge, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (left i) (right i))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 : (s ∘ ⇑(Equiv.mulRight (Equiv.swap (left i) (right i)) τ) =
        w ∘ Equiv.swap (left i) (right i)) ↔ s ∘ τ = w :=
      ⟨fun h => (comp_swap_swap (s ∘ τ) (left i) (right i)).symm.trans
        ((congrArg (· ∘ Equiv.swap (left i) (right i)) h).trans (comp_swap_swap w _ _)),
        fun h => congrArg (· ∘ Equiv.swap (left i) (right i)) h⟩
    rw [if_congr h1 rfl rfl, mul_ite, mul_zero]
    split_ifs with h
    · have hlt : τ (left i) < τ (right i) := by
        rw [← h] at hw
        exact s.lt_iff_lt.1 hw
      have := QuantumGroup.inversions_comp_swap_of_lt τ (u := left i) (v := right i) rfl hlt
      rw [← pow_succ', ← this]
      rfl
    · rfl

/-- If `q + q⁻¹` is no zero divisor, a `q`-antisymmetric tensor is zero when its coordinates at the
increasing words are. -/
theorem eq_zero {q : Rˣ} (hq : IsLeftRegular ((q : R) + ((q⁻¹ : Rˣ) : R)))
    {t : ⨂[R]^k (Fin N → R)} (ht : t ∈ qAntisymmetricTensors q N k)
    (h : ∀ s : Fin k ↪o Fin N, (wordBasis R N k).repr t s = 0) : t = 0 := by
  rw [mem_iff] at ht
  have hswap : ∀ (i : Fin (k - 1)) (w : Fin k → Fin N), (wordBasis R N k).repr t w = 0 →
      (wordBasis R N k).repr t (w ∘ Equiv.swap (left i) (right i)) = 0 := by
    intro i w hw
    rcases lt_trichotomy (w (left i)) (w (right i)) with h1 | h1 | h1
    · rw [(ht i w).2 h1, hw, mul_zero]
    · convert hw using 2
      funext j
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h3 h4
      · rw [h3, h1]
      · rw [h4, h1]
      · rfl
    · have := (ht i (w ∘ Equiv.swap (left i) (right i))).2 (by simpa using h1)
      rw [comp_swap_swap, hw] at this
      have h2 := congrArg (fun x => -(q : R) * x) this
      simpa [← mul_assoc] using h2.symm
  have hperm : ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → Fin N), (wordBasis R N k).repr t w = 0 →
      (wordBasis R N k).repr t (w ∘ σ) = 0 := by
    cases k with
    | zero => exact fun σ w hw => by rwa [Subsingleton.elim σ 1]
    | succ k =>
      intro σ
      have hσ : σ ∈
          Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top σ
      induction hσ using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hswap i
      | one => exact fun w hw => hw
      | mul x y _ _ hx hy => exact fun w hw => hy _ (hx w hw)
  have hw : ∀ w, (wordBasis R N k).repr t w = 0 := by
    intro w
    have key : (wordBasis R N k).repr t (w ∘ Tuple.sort w) = 0 := by
      by_cases hmono : StrictMono (w ∘ Tuple.sort w)
      · exact h (OrderEmbedding.ofStrictMono _ hmono)
      · cases k with
        | zero => exact absurd (fun a => a.elim0) hmono
        | succ k =>
          rw [Fin.strictMono_iff_lt_succ, not_forall] at hmono
          obtain ⟨i, hi⟩ := hmono
          have heq := (Tuple.monotone_sort w i.castSucc_lt_succ.le).antisymm (not_lt.1 hi)
          exact hq (((ht i (w ∘ Tuple.sort w)).1 heq).trans (mul_zero _).symm)
    have := hperm (Tuple.sort w)⁻¹ _ key
    rwa [show (w ∘ Tuple.sort w) ∘ ⇑(Tuple.sort w)⁻¹ = w from funext fun j => by simp] at this
  exact (wordBasis R N k).ext_elem fun w => by rw [hw, map_zero, Finsupp.zero_apply]

open Classical in
/-- The coordinates of the `q`-antisymmetrised tensor of an increasing word at the increasing
words. -/
theorem repr_wedge_orderEmbedding (q : Rˣ) (s s' : Fin k ↪o Fin N) :
    (wordBasis R N k).repr (wedge q s) s' = if s = s' then 1 else 0 := by
  have hone : ∀ σ : Equiv.Perm (Fin k), s ∘ σ = s' → σ = 1 := fun σ h => by
    have hmono : StrictMono σ := fun a b hab => by
      rw [← s.lt_iff_lt]
      have := s'.lt_iff_lt.2 hab
      rwa [← h] at this
    have : (hmono.orderIsoOfSurjective σ σ.surjective) = OrderIso.refl _ := Subsingleton.elim _ _
    ext a
    exact congrArg Fin.val (DFunLike.congr_fun this a)
  rw [repr_wedge, Finset.sum_eq_single 1]
  · simp [QuantumGroup.inversions_id, DFunLike.coe_fn_eq]
  · exact fun σ _ hσ => if_neg fun h => hσ (hone σ h)
  · simp

/-- If `q + q⁻¹` is no zero divisor, a `q`-antisymmetric tensor is given by its coordinates at the
increasing words, which are arbitrary. -/
noncomputable def equivIncreasing {q : Rˣ} (hq : IsLeftRegular ((q : R) + ((q⁻¹ : Rˣ) : R)))
    (N k : ℕ) : qAntisymmetricTensors q N k ≃ₗ[R] ((Fin k ↪o Fin N) → R) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun s : Fin k ↪o Fin N =>
      ((wordBasis R N k).coord s).comp (qAntisymmetricTensors q N k).subtype) (by
    constructor
    · exact (injective_iff_map_eq_zero _).2 fun t ht =>
        Subtype.ext (eq_zero hq t.2 fun s => congrFun ht s)
    · intro f
      classical
      refine ⟨∑ s, f s • ⟨wedge q s, wedge_mem q s⟩, funext fun s => ?_⟩
      simp [repr_wedge_orderEmbedding])

end Published3.QAntisymmetric
