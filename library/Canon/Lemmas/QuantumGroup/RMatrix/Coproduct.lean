/-
The coproduct formulas for the quasi-R-matrix of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Multiplicative
import Canon.Lemmas.QuantumGroup.HighestWeight.Pairing
import Canon.Lemmas.QuantumGroup.PBW.BraidOp

/-!
# The coproduct of the quasi-R-matrix

Let `U = U_q(𝔤)` be the quantum group of the root lattice datum of a Cartan datum of finite
type over a field, with `q` not a root of unity, and let `Θ⁽ᵐ⁾` be the part of degree `m` of
the quasi-R-matrix `Θ = ∑_ν (-1) ^ |ν| ∑_s (b_s)°(E) ⊗ (b'_s)°(F)` (`Words.quasiLevel`).

The two coproduct formulas `(Δ ⊗ id) Θ = Θ₁₃ Θ₂₃ᴷ` and `(id ⊗ Δ) Θ = Θ₁₃ Θ₁₂ᴷ`, for the coproduct
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, are proved degree by degree, and
for the images of the three legs under any three algebra maps `ψ₁`, `ψ₂`, `ψ₃` from `U` to an
algebra with commuting images.  Here `Θ₂₃ᴷ` is `Θ₂₃` with `K_i ⊗ E_i ⊗ F_i` in the place of
`1 ⊗ E_i ⊗ F_i`, and `Θ₁₂ᴷ` is `Θ₁₂` with `E_i ⊗ F_i ⊗ K_i⁻¹` in the place of `E_i ⊗ F_i ⊗ 1`:
the conjugates of `Θ₂₃` and `Θ₁₂` by the Cartan part of the R-matrix in the legs `1`, `3`.

The proof is the uniqueness argument of `Words.quasiLevel_add_eq_quasiConv`; its input is that
an element of the positive part of `U` of positive degree that commutes with all `F j` is zero
(it kills the simple modules `L(n)`, on which the positive part acts faithfully in small
degrees), and the same for the negative part.

## Main results

* `Uq.eq_zero_of_mem_wordSpan_E`, `Uq.eq_zero_of_mem_wordSpan_F`: uniqueness.
* `Uq.one_tmul_E_mul_quasiLevel_succ`, `Uq.quasiLevel_succ_mul_F_tmul_one`: the relations of
  `Θ` with the `E i` and the `F i` in the tensor square, between consecutive degrees.
* `Uq.quasiLevel_comul_fst`: `Θ(Δ E, F₃)⁽ᵐ⁾ = ∑_{p + r = m} Θ(E₁, F₃)⁽ᵖ⁾ Θ(K₁ E₂, F₃)⁽ʳ⁾`.
* `Uq.quasiLevel_comul_snd`: `Θ(E₁, Δ F)⁽ᵐ⁾ = ∑_{p + r = m} Θ(E₁, F₃)⁽ᵖ⁾ Θ(E₁, F₂ K₃⁻¹)⁽ʳ⁾`.
-/

namespace QuantumGroup

open Triangular

namespace Words

section general

variable {I : Type*} {k : Type*} [Field k] {T T' : Type*} [Ring T] [Algebra k T] [Ring T']
  [Algebra k T']

/-- An element that commutes with all members of a family commutes with its evaluations. -/
theorem commute_eval {a : I → T} {z : T} (hz : ∀ j, Commute z (a j)) (y : List I →₀ k) :
    Commute z (eval a y) := by
  have h := commute_evalRev hz (rev y)
  rwa [evalRev_eq_eval_rev, rev_rev] at h

/-- An algebra map sends the span of the words of length `n` in a family to the span of the
words of length `n` in the image family. -/
theorem map_mem_wordSpan (f : T →ₐ[k] T') {φ : I → T} {n : ℕ} {u : T}
    (hu : u ∈ wordSpan (k := k) φ n) : f u ∈ wordSpan (k := k) (fun i => f (φ i)) n := by
  unfold wordSpan at hu ⊢
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    refine Submodule.subset_span ⟨w, hw, ?_⟩
    rw [map_list_prod, List.map_map]
    rfl
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- An element of the span of the words of length `n` in a family is the evaluation of a
combination of words of length `n`. -/
theorem exists_eval_eq_of_mem_wordSpan {φ : I → T} {n : ℕ} {u : T}
    (hu : u ∈ wordSpan (k := k) φ n) :
    ∃ x : List I →₀ k, (∀ w ∈ x.support, w.length = n) ∧ eval φ x = u := by
  classical
  unfold wordSpan at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    refine ⟨Finsupp.single w 1, fun w' hw' => ?_, by rw [eval_single, one_smul]⟩
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw')]
    exact hw
  | zero => exact ⟨0, fun w hw => by simp at hw, map_zero _⟩
  | add u v _ _ hu hv =>
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    refine ⟨x + y, fun w hw => ?_, map_add _ _ _⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    · exact hx w h
    · exact hy w h
  | smul c u _ hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    exact ⟨c • x, fun w hw => hx w (Finsupp.support_smul hw), map_smul _ _ _⟩

end general

section twist

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k]
  {q : kˣ} {C : CartanDatum I} {T : Type*} [Ring T] [Algebra k T]

/-- If the radical of the form acts by zero through a family, it acts by zero through the
family multiplied by group-like elements that commute with it. -/
theorem evalRev_mul_eq_zero_of_mem_radical {g : Λ → T} {a : I → T} (hg0 : g 0 = 1)
    (hg : ∀ μ ν, g (μ + ν) = g μ * g ν) (hga : ∀ μ j, Commute (g μ) (a j)) (ρ : I → Λ)
    (hr : ∀ y ∈ radical q C, evalRev a y = 0) {y : List I →₀ k} (hy : y ∈ radical q C) :
    evalRev (fun i => g (ρ i) * a i) y = 0 := by
  classical
  rw [← sum_comp y, map_sum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [evalRev_mul_of_mem_wt hg0 hg hga ρ (comp_mem_wt ν y), hr _ (comp_mem_radical q C ν hy),
    mul_zero]

end twist

end Words

namespace Uq

section uniqueness

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

omit [Fintype I] [DecidableEq I] in
/-- The value at the `E i` of a combination of words of a nonzero weight kills every vector
killed by all `E i`. -/
theorem eval_E_smul_eq_zero_of_ne_zero {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}
    {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
    [IsScalarTower k (Uq k q R) V] {v : V} (hE : ∀ i, E k q R i • v = 0) {ν : Multiset I}
    (hν : ν ≠ 0) {z : List I →₀ k} (hz : z ∈ Words.wt k ν) :
    Words.eval (E k q R) z • v = 0 := by
  have h := Words.wt_le_comap
    (((LinearMap.toSpanSingleton (Uq k q R) V v).restrictScalars k).comp
      (Words.eval (E k q R))) ⊥ ν (fun w hw => ?_) hz
  · exact (Submodule.mem_bot k).mp h
  · rw [Submodule.mem_bot, LinearMap.comp_apply, Words.eval_single, one_smul]
    show (w.map (E k q R)).prod • v = 0
    rcases List.eq_nil_or_concat' w with rfl | ⟨w', i, rfl⟩
    · exact absurd hw.symm hν
    · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_smul,
        hE, smul_zero]

/-- A homogeneous element of positive degree of the positive part of `U_q(𝔤)` that commutes
with all `F j` is zero. -/
theorem eval_E_eq_zero_of_commute_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {ν : Multiset I} (hν : ν ≠ 0) {z : List I →₀ k} (hz : z ∈ Words.wt k ν)
    (h : ∀ j, F k q (RootDatum.rootLattice C) j *
        Words.eval (E k q (RootDatum.rootLattice C)) z =
      Words.eval (E k q (RootDatum.rootLattice C)) z * F k q (RootDatum.rootLattice C) j) :
    Words.eval (E k q (RootDatum.rootLattice C)) z = 0 := by
  refine (Words.eval_E_eq_zero_iff q (RootDatum.rootLattice C) z).mpr
    (Words.mem_serreSub_of_eval_E_smul_evalVec_simpleVac_eq_zero hC hq (fun i => ν.count i)
      (fun i => le_rfl) hz fun x _ => ?_)
  have hcomm : Commute (Words.eval (E k q (RootDatum.rootLattice C)) z)
      (Words.eval (F k q (RootDatum.rootLattice C)) x) :=
    Words.commute_eval (fun j => (h j).symm) x
  rw [Uq.evalVec_apply, ← mul_smul, hcomm.eq, mul_smul,
    eval_E_smul_eq_zero_of_ne_zero (E_smul_simpleVac (q := q) (R := RootDatum.rootLattice C)
      (wt := C.weight fun i => ((ν.count i : ℕ) : ℤ))) hν hz, smul_zero]

/-- **Uniqueness for the positive part.**  An element of the span of the words of a positive
length in the `E i` that commutes with all `F j` is zero. -/
theorem eq_zero_of_mem_wordSpan_E (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {n : ℕ} (hn : n ≠ 0) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) n)
    (h : ∀ j, F k q (RootDatum.rootLattice C) j * u = u * F k q (RootDatum.rootLattice C) j) :
    u = 0 := by
  classical
  obtain ⟨x, hx, rfl⟩ := Words.exists_eval_eq_of_mem_wordSpan hu
  rw [← Words.sum_comp x, map_sum]
  refine Finset.sum_eq_zero fun ν hν => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hν
  have hne : (w : Multiset I) ≠ 0 := by
    intro h0
    apply hn
    rw [← hx w hw, ← Multiset.coe_card, h0, Multiset.card_zero]
  refine eval_E_eq_zero_of_commute_F hC hq hne (Words.comp_mem_wt _ x) fun j => ?_
  rw [eval_E_comp]
  let g : Uq k q (RootDatum.rootLattice C) →ₗ[k] Uq k q (RootDatum.rootLattice C) :=
    LinearMap.mulRight k (F k q (RootDatum.rootLattice C) j) -
      LinearMap.mulLeft k (F k q (RootDatum.rootLattice C) j)
  have hg := degreeProj_map_of_graded g (fun κ => κ + -(RootDatum.rootLattice C).root j)
    (add_left_injective _) (fun κ y hy => by
      refine Submodule.sub_mem _ (SetLike.mul_mem_graded hy (F_mem_gradedPart k q _ j)) ?_
      rw [add_comm]
      exact SetLike.mul_mem_graded (F_mem_gradedPart k q _ j) hy)
    (((w : Multiset I).map (RootDatum.rootLattice C).root).sum)
    (Words.eval (E k q (RootDatum.rootLattice C)) x)
  have hg0 : g (Words.eval (E k q (RootDatum.rootLattice C)) x) = 0 := by
    show Words.eval (E k q (RootDatum.rootLattice C)) x * F k q (RootDatum.rootLattice C) j -
      F k q (RootDatum.rootLattice C) j * Words.eval (E k q (RootDatum.rootLattice C)) x = 0
    rw [h j, sub_self]
  rw [hg0, map_zero] at hg
  exact (sub_eq_zero.mp hg.symm).symm

/-- **Uniqueness for the negative part.**  An element of the span of the words of a positive
length in the `F i` that commutes with all `E j` is zero. -/
theorem eq_zero_of_mem_wordSpan_F (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {n : ℕ} (hn : n ≠ 0) {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Words.wordSpan (k := k) (F k q (RootDatum.rootLattice C)) n)
    (h : ∀ j, E k q (RootDatum.rootLattice C) j * u = u * E k q (RootDatum.rootLattice C) j) :
    u = 0 := by
  have h1 := Words.map_mem_wordSpan (chevalleyHom k q (RootDatum.rootLattice C)) hu
  simp only [chevalleyHom_F] at h1
  have h2 := eq_zero_of_mem_wordSpan_E hC hq hn h1 fun j => by
    rw [← chevalleyHom_E, ← map_mul, ← map_mul, h j]
  have h3 := congrArg (chevalleyHom k q (RootDatum.rootLattice C)) h2
  rwa [← AlgHom.comp_apply, chevalleyHom_comp_self, AlgHom.id_apply, map_zero] at h3

end uniqueness

section coproduct

open TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {T : Type*} [Ring T] [Algebra k T]

/-- For a datum of finite type and `q` not a root of unity, the radical of the form on words
acts by zero through the reverse evaluation at the `E i`. -/
theorem evalRev_E_eq_zero_of_mem_radical (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {y : List I →₀ k} (hy : y ∈ Words.radical q C) :
    Words.evalRev (E k q (RootDatum.rootLattice C)) y = 0 := by
  rw [Words.evalRev_eq_eval_rev]
  exact eval_E_eq_zero_of_mem_radical hC hq (Words.rev_mem_radical q C hy)

/-- For a datum of finite type and `q` not a root of unity, the radical of the form on words
acts by zero through the reverse evaluation at the `F i`. -/
theorem evalRev_F_eq_zero_of_mem_radical (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {y : List I →₀ k} (hy : y ∈ Words.radical q C) :
    Words.evalRev (F k q (RootDatum.rootLattice C)) y = 0 := by
  rw [Words.evalRev_eq_eval_rev]
  exact eval_F_eq_zero_of_mem_radical hC hq (Words.rev_mem_radical q C hy)

/-- **The quasi-R-matrix and the `E i`.**  In the tensor square of `U_q(𝔤)` the parts
`Θ⁽ᵐ⁾` of the quasi-R-matrix satisfy
`(1 ⊗ E_i) Θ⁽ᵐ⁺¹⁾ - Θ⁽ᵐ⁺¹⁾ (1 ⊗ E_i) = Θ⁽ᵐ⁾ (E_i ⊗ K_i⁻¹) - (E_i ⊗ K_i) Θ⁽ᵐ⁾`; summed over `m`
this is `Θ (E_i ⊗ K_i⁻¹ + 1 ⊗ E_i) = (E_i ⊗ K_i + 1 ⊗ E_i) Θ`. -/
theorem one_tmul_E_mul_quasiLevel_succ (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (m : ℕ) :
    ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) i) *
          Words.quasiLevel q C
            (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
              (1 : Uq k q (RootDatum.rootLattice C)))
            (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
              F k q (RootDatum.rootLattice C) j) (m + 1) -
        Words.quasiLevel q C
            (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
              (1 : Uq k q (RootDatum.rootLattice C)))
            (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
              F k q (RootDatum.rootLattice C) j) (m + 1) *
          ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) i) =
      Words.quasiLevel q C
            (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
              (1 : Uq k q (RootDatum.rootLattice C)))
            (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
              F k q (RootDatum.rootLattice C) j) m *
          (E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
            K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) -
        (E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
            K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) *
          Words.quasiLevel q C
            (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
              (1 : Uq k q (RootDatum.rootLattice C)))
            (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
              F k q (RootDatum.rootLattice C) j) m := by
  have h₂ : IsPreRep (Words.preDatum q (RootDatum.rootLattice C))
      (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j)
      (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) j)
      (fun μ => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
        K k q (RootDatum.rootLattice C) μ) :=
    Words.isPreRep_map (Algebra.TensorProduct.includeRight :
      Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      isPreRep_generators
  have h := Words.e_mul_quasiLevel_succ (q := q) (C := C)
    (e₁ := fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
      (1 : Uq k q (RootDatum.rootLattice C))) h₂
    (fun _ _ => Words.commute_one_tmul_tmul_one _ _)
    (fun _ _ => Words.commute_one_tmul_tmul_one _ _)
    (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm)
    (fun y hy => by
      rw [Words.evalRev_tmul_one, evalRev_E_eq_zero_of_mem_radical hC hq hy,
        TensorProduct.zero_tmul])
    (fun y hy => by
      rw [Words.evalRev_one_tmul, evalRev_F_eq_zero_of_mem_radical hC hq hy,
        TensorProduct.tmul_zero])
    (Words.cst_ne_zero hq i) m
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

/-- **The quasi-R-matrix and the `F i`.**  In the tensor square of `U_q(𝔤)` the parts
`Θ⁽ᵐ⁾` of the quasi-R-matrix satisfy
`Θ⁽ᵐ⁺¹⁾ (F_i ⊗ 1) - (F_i ⊗ 1) Θ⁽ᵐ⁺¹⁾ = (K_i⁻¹ ⊗ F_i) Θ⁽ᵐ⁾ - Θ⁽ᵐ⁾ (K_i ⊗ F_i)`; summed over `m`
this is `Θ (F_i ⊗ 1 + K_i ⊗ F_i) = (F_i ⊗ 1 + K_i⁻¹ ⊗ F_i) Θ`. -/
theorem quasiLevel_succ_mul_F_tmul_one (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (m : ℕ) :
    Words.quasiLevel q C
            (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
              (1 : Uq k q (RootDatum.rootLattice C)))
            (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
              F k q (RootDatum.rootLattice C) j) (m + 1) *
          (F k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) -
        (F k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) *
          Words.quasiLevel q C
            (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
              (1 : Uq k q (RootDatum.rootLattice C)))
            (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
              F k q (RootDatum.rootLattice C) j) (m + 1) =
      (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) ⊗ₜ[k]
            F k q (RootDatum.rootLattice C) i) *
          Words.quasiLevel q C
            (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
              (1 : Uq k q (RootDatum.rootLattice C)))
            (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
              F k q (RootDatum.rootLattice C) j) m -
        Words.quasiLevel q C
            (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k]
              (1 : Uq k q (RootDatum.rootLattice C)))
            (fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
              F k q (RootDatum.rootLattice C) j) m *
          (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ⊗ₜ[k]
            F k q (RootDatum.rootLattice C) i) := by
  have h₁ : IsPreRep (Words.preDatum q (RootDatum.rootLattice C))
      (fun j => E k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
      (fun j => F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
      (fun μ => K k q (RootDatum.rootLattice C) μ ⊗ₜ[k]
        (1 : Uq k q (RootDatum.rootLattice C))) :=
    Words.isPreRep_map (Algebra.TensorProduct.includeLeft :
      Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      isPreRep_generators
  have h := Words.quasiLevel_succ_mul_f (q := q) (C := C)
    (f₂ := fun j => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
      F k q (RootDatum.rootLattice C) j) h₁
    (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm)
    (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm)
    (fun _ _ => (Words.commute_one_tmul_tmul_one _ _).symm)
    (fun y hy => by
      rw [Words.evalRev_tmul_one, evalRev_E_eq_zero_of_mem_radical hC hq hy,
        TensorProduct.zero_tmul])
    (fun y hy => by
      rw [Words.evalRev_one_tmul, evalRev_F_eq_zero_of_mem_radical hC hq hy,
        TensorProduct.tmul_zero])
    (Words.cst_ne_zero hq i) m
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

/-- **The coproduct of the quasi-R-matrix in the first leg.**  Let `ψ₁`, `ψ₂`, `ψ₃` be three
algebra maps from `U_q(𝔤)` to an algebra `T` whose images commute with each other (for instance
the three legs of a triple tensor product).  Then the quasi-R-matrix of the family
`ψ₁(E_i) + ψ₁(K_i) ψ₂(E_i)` (the coproduct `E_i ⊗ 1 + K_i ⊗ E_i` in the legs `1`, `2`) against
the `ψ₃(F_i)` is the convolution of the quasi-R-matrix of the legs `1`, `3` and of the
quasi-R-matrix of the legs `2`, `3` with the `K_i` in the leg `1`:
`Θ(Δ E, F₃)⁽ᵐ⁾ = ∑_{p + r = m} Θ(E₁, F₃)⁽ᵖ⁾ Θ(K₁ E₂, F₃)⁽ʳ⁾`. -/
theorem quasiLevel_comul_fst (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ : Uq k q (RootDatum.rootLattice C) →ₐ[k] T)
    (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y))
    (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) (m : ℕ) :
    Words.quasiLevel q C
        (fun i => ψ₁ (E k q (RootDatum.rootLattice C) i) +
          ψ₁ (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) *
            ψ₂ (E k q (RootDatum.rootLattice C) i))
        (fun i => ψ₃ (F k q (RootDatum.rootLattice C) i)) m =
      ∑ p ∈ Finset.antidiagonal m,
        Words.quasiLevel q C (fun i => ψ₁ (E k q (RootDatum.rootLattice C) i))
            (fun i => ψ₃ (F k q (RootDatum.rootLattice C) i)) p.1 *
          Words.quasiLevel q C
            (fun i => ψ₁ (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) *
              ψ₂ (E k q (RootDatum.rootLattice C) i))
            (fun i => ψ₃ (F k q (RootDatum.rootLattice C) i)) p.2 := by
  classical
  let Ψ₁₂ : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] T :=
    Algebra.TensorProduct.lift ψ₁ ψ₂ h₁₂
  have hΨ : ∀ (x : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      (y : Uq k q (RootDatum.rootLattice C)), Commute (Ψ₁₂ x) (ψ₃ y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Commute.zero_left _
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul]
      exact (h₁₃ a y).mul_left (h₂₃ b y)
    | add x x' hx hx' =>
      rw [map_add]
      exact hx.add_left hx'
  let Ψ : (Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) ⊗[k]
      Uq k q (RootDatum.rootLattice C) →ₐ[k] T := Algebra.TensorProduct.lift Ψ₁₂ ψ₃ hΨ
  have hqc : ∀ i j : I,
      (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ⊗ₜ[k]
          E k q (RootDatum.rootLattice C) i) *
        (E k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) =
      ((q ^ C.pairing j i : kˣ) : k) •
        ((E k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) *
          (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ⊗ₜ[k]
            E k q (RootDatum.rootLattice C) i)) := by
    intro i j
    have hp : (RootDatum.rootLattice C).pairing j ((RootDatum.rootLattice C).root i) =
        C.pairing j i := by
      rw [(RootDatum.rootLattice C).pairing_root, Words.pairing_comm C j i]
      rfl
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E, hp,
      mul_one, one_mul, TensorProduct.smul_tmul']
  have hr : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      E k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) y = 0 := by
    intro y hy
    rw [Words.evalRev_tmul_one, evalRev_E_eq_zero_of_mem_radical hC hq hy,
      TensorProduct.zero_tmul]
  have hr' : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ⊗ₜ[k]
        E k q (RootDatum.rootLattice C) i) y = 0 := by
    intro y hy
    have h := Words.evalRev_mul_eq_zero_of_mem_radical (q := q) (C := C)
      (g := fun μ : I →₀ ℤ => K k q (RootDatum.rootLattice C) μ ⊗ₜ[k]
        (1 : Uq k q (RootDatum.rootLattice C)))
      (a := fun i => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
        E k q (RootDatum.rootLattice C) i)
      (by rw [K_zero, Algebra.TensorProduct.one_def])
      (fun μ ν => by rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, mul_one])
      (fun μ j => by
        rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, one_mul])
      (RootDatum.rootLattice C).root
      (fun y hy => by
        rw [Words.evalRev_one_tmul, evalRev_E_eq_zero_of_mem_radical hC hq hy,
          TensorProduct.tmul_zero]) hy
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  have hrs : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      E k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)) +
        K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) ⊗ₜ[k]
          E k q (RootDatum.rootLattice C) i) y = 0 := by
    intro y hy
    have h := Words.map_evalRev
      ((Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
        (Uq k q (RootDatum.rootLattice C))).toAlgHom.comp (comul k q (RootDatum.rootLattice C)))
      (E k q (RootDatum.rootLattice C)) y
    rw [evalRev_E_eq_zero_of_mem_radical hC hq hy, map_zero] at h
    rw [h]
    congr 2
    funext i
    rw [AlgHom.comp_apply, comul_E, map_add, add_comm]
    rfl
  have key := Words.quasiLevel_add_eq_quasiConv
    (isPreRep_generators (q := q) (R := RootDatum.rootLattice C)) hqc hr hr' hrs
    (fun x hx => evalRev_F_eq_zero_of_mem_radical hC hq hx) (fun i => Words.cst_ne_zero hq i)
    (fun n hn u hu h => eq_zero_of_mem_wordSpan_F hC hq hn hu h) m
  have key' := congrArg Ψ key
  unfold Words.quasiConv at key'
  rw [Words.map_quasiLevel, map_sum] at key'
  simp only [map_mul, Words.map_quasiLevel] at key'
  simpa [Ψ, Ψ₁₂] using key'

/-- **The coproduct of the quasi-R-matrix in the second leg.**  Let `ψ₁`, `ψ₂`, `ψ₃` be three
algebra maps from `U_q(𝔤)` to an algebra `T` whose images commute with each other.  Then the
quasi-R-matrix of the `ψ₁(E_i)` against the family `ψ₂(F_i) ψ₃(K_i⁻¹) + ψ₃(F_i)` (the coproduct
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` in the legs `2`, `3`) is the convolution of the quasi-R-matrix of the
legs `1`, `3` and of the quasi-R-matrix of the legs `1`, `2` with the `K_i⁻¹` in the leg `3`:
`Θ(E₁, Δ F)⁽ᵐ⁾ = ∑_{p + r = m} Θ(E₁, F₃)⁽ᵖ⁾ Θ(E₁, F₂ K₃⁻¹)⁽ʳ⁾`. -/
theorem quasiLevel_comul_snd (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ : Uq k q (RootDatum.rootLattice C) →ₐ[k] T)
    (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y))
    (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y)) (m : ℕ) :
    Words.quasiLevel q C (fun i => ψ₁ (E k q (RootDatum.rootLattice C) i))
        (fun i => ψ₂ (F k q (RootDatum.rootLattice C) i) *
            ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) +
          ψ₃ (F k q (RootDatum.rootLattice C) i)) m =
      ∑ p ∈ Finset.antidiagonal m,
        Words.quasiLevel q C (fun i => ψ₁ (E k q (RootDatum.rootLattice C) i))
            (fun i => ψ₃ (F k q (RootDatum.rootLattice C) i)) p.1 *
          Words.quasiLevel q C (fun i => ψ₁ (E k q (RootDatum.rootLattice C) i))
            (fun i => ψ₂ (F k q (RootDatum.rootLattice C) i) *
              ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))) p.2 := by
  classical
  let Ψ₂₃ : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] T :=
    Algebra.TensorProduct.lift ψ₂ ψ₃ h₂₃
  have hΨ : ∀ (x : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      (y : Uq k q (RootDatum.rootLattice C)), Commute (Ψ₂₃ x) (ψ₁ y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Commute.zero_left _
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul]
      exact (h₁₂ y a).symm.mul_left (h₁₃ y b).symm
    | add x x' hx hx' =>
      rw [map_add]
      exact hx.add_left hx'
  let Ψ : (Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) ⊗[k]
      Uq k q (RootDatum.rootLattice C) →ₐ[k] T := Algebra.TensorProduct.lift Ψ₂₃ ψ₁ hΨ
  have hqc : ∀ i j : I,
      (F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) *
        ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) j) =
      ((q ^ C.pairing j i : kˣ) : k) •
        (((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) j) *
          (F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
            K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))) := by
    intro i j
    have hp : -(RootDatum.rootLattice C).pairing j (-(RootDatum.rootLattice C).root i) =
        C.pairing j i := by
      rw [map_neg, neg_neg, (RootDatum.rootLattice C).pairing_root, Words.pairing_comm C j i]
      rfl
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F, hp,
      mul_one, one_mul, TensorProduct.tmul_smul]
  have hr : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) y = 0 := by
    intro y hy
    rw [Words.evalRev_one_tmul, evalRev_F_eq_zero_of_mem_radical hC hq hy,
      TensorProduct.tmul_zero]
  have hr' : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
        K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) y = 0 := by
    intro y hy
    have h := Words.evalRev_mul_eq_zero_of_mem_radical (q := q) (C := C)
      (g := fun μ : I →₀ ℤ => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
        K k q (RootDatum.rootLattice C) μ)
      (a := fun i => F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
        (1 : Uq k q (RootDatum.rootLattice C)))
      (by rw [K_zero, Algebra.TensorProduct.one_def])
      (fun μ ν => by rw [Algebra.TensorProduct.tmul_mul_tmul, K_mul_K, mul_one])
      (fun μ j => Words.commute_one_tmul_tmul_one _ _)
      (fun i => -(RootDatum.rootLattice C).root i)
      (fun y hy => by
        rw [Words.evalRev_tmul_one, evalRev_F_eq_zero_of_mem_radical hC hq hy,
          TensorProduct.zero_tmul]) hy
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  have hrs : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i +
        F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) y = 0 := by
    intro y hy
    have h := Words.map_evalRev
      ((Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
        (Uq k q (RootDatum.rootLattice C))).toAlgHom.comp (comul k q (RootDatum.rootLattice C)))
      (F k q (RootDatum.rootLattice C)) y
    rw [evalRev_F_eq_zero_of_mem_radical hC hq hy, map_zero] at h
    rw [h]
    congr 2
    funext i
    rw [AlgHom.comp_apply, comul_F, map_add]
    rfl
  have key := Words.quasiLevel_add_right
    (isPreRep_generators (q := q) (R := RootDatum.rootLattice C)).swap hqc hr hr' hrs
    (fun x hx => evalRev_E_eq_zero_of_mem_radical hC hq hx) (fun i => Words.cst_ne_zero hq i)
    (fun n hn u hu h => eq_zero_of_mem_wordSpan_E hC hq hn hu h) m
  have key' := congrArg Ψ key
  rw [Words.map_quasiLevel, map_sum] at key'
  simp only [map_mul, Words.map_quasiLevel] at key'
  have e : (fun i => ψ₂ (F k q (RootDatum.rootLattice C) i) *
        ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) +
      ψ₃ (F k q (RootDatum.rootLattice C) i)) = fun i =>
      ψ₃ (F k q (RootDatum.rootLattice C) i) + ψ₂ (F k q (RootDatum.rootLattice C) i) *
        ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) :=
    funext fun i => add_comm _ _
  rw [e]
  simpa [Ψ, Ψ₂₃] using key'

end coproduct

end Uq

end QuantumGroup
