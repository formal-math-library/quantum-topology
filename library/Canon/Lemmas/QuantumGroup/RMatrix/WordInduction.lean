/-
The quasi-R-matrix of a word intertwines the coproducts along the braid automorphism of the word.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Intertwiner
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid

/-!
# The quasi-R-matrix of a word

For a word `w = [i_1, …, i_N]` in the index set of a Cartan datum of finite type, with root
vectors `E_r = T_(i_1) ⋯ T_(i_(r-1)) (E_(i_r))`, `F_r = T_(i_1) ⋯ T_(i_(r-1)) (F_(i_r))` and
roots `γ_r`, the quasi-R-matrix of `w` is the ordered product
`Ψ_w = ∏_r exp_(q_r⁻²) ((q_r - q_r⁻¹) E_r ⊗ F_r)`, `q_r = q ^ d_(i_r)`, taken in the Laurent
series over `U ⊗ U` in a variable that records the degree of the first factor through an
additive map `ℓ` positive on the roots of `w` (`Uq.wordFactor`).

* `Uq.gradedHom_comulBar_braidWord_mul_wordFactor`: for every `u`,
  `Δ̄(T_w u) Ψ_w = Ψ_w (T_w ⊗ T_w)(Δ̄ u)`.
* `Uq.gradedHom_comulBar_mul_wordFactor_E`, `_F`: for a longest word, `Δ̄(x) Ψ_w = Ψ_w Δ(x)` for
  the generators `x = E_j`, `F_j`;
* `Uq.gradedHom_comulBar_mul_wordFactor`: for a longest word, `Δ̄(u) Ψ_w = Ψ_w Δ(u)` for every
  `u`: the quasi-R-matrix of a longest word intertwines the two coproducts.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

open HahnSeries

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

omit [Fintype I] [DecidableEq I] in
/-- An algebra map `φ` of `U` that carries the part of degree `μ` to the part of degree `s μ`
turns the degree map of `U ⊗ U` along `ℓ ∘ s` into the degree map along `ℓ`. -/
theorem mapCoeff_map_gradedHom
    (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
    (s : (I →₀ ℤ) →+ (I →₀ ℤ))
    (hφ : ∀ μ x, x ∈ gradedPart k q (RootDatum.rootLattice C) μ →
      φ x ∈ gradedPart k q (RootDatum.rootLattice C) (s μ))
    (ℓ : (I →₀ ℤ) →+ ℤ)
    (x : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) :
    mapCoeff (Algebra.TensorProduct.map φ φ)
        (gradedHom k q (RootDatum.rootLattice C) (ℓ.comp s) x) =
      gradedHom k q (RootDatum.rootLattice C) ℓ (Algebra.TensorProduct.map φ φ x) := by
  have h1 : (1 : Uq k q (RootDatum.rootLattice C)) ∈
      gradedPart k q (RootDatum.rootLattice C) 0 :=
    SetLike.GradedOne.one_mem (A := gradedPart k q _)
  have h : (mapCoeff (Algebra.TensorProduct.map φ φ)).comp
      (gradedHom k q (RootDatum.rootLattice C) (ℓ.comp s)) =
      (gradedHom k q (RootDatum.rootLattice C) ℓ).comp (Algebra.TensorProduct.map φ φ) := by
    refine Algebra.TensorProduct.ext ?_ (AlgHom.ext fun y => ?_)
    · refine hom_ext (fun i => ?_) (fun i => ?_) (fun μ => ?_)
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
        rw [gradedHom_tmul _ (E_mem_gradedPart k q _ i), mapCoeff_single,
          Algebra.TensorProduct.map_tmul, map_one,
          gradedHom_tmul ℓ (hφ _ _ (E_mem_gradedPart k q _ i))]
        rfl
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
        rw [gradedHom_tmul _ (F_mem_gradedPart k q _ i), mapCoeff_single,
          Algebra.TensorProduct.map_tmul, map_one,
          gradedHom_tmul ℓ (hφ _ _ (F_mem_gradedPart k q _ i))]
        rfl
      · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
        rw [gradedHom_tmul _ (K_mem_gradedPart k q _ μ), mapCoeff_single,
          Algebra.TensorProduct.map_tmul, map_one,
          gradedHom_tmul ℓ (hφ _ _ (K_mem_gradedPart k q _ μ))]
        rfl
    · simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply]
      rw [gradedHom_tmul _ h1, mapCoeff_single, Algebra.TensorProduct.map_tmul, map_one,
        gradedHom_tmul ℓ h1, map_zero, map_zero]
  exact DFunLike.congr_fun h x

omit [Fintype I] [DecidableEq I] in
/-- Applying an algebra map `φ ⊗ φ` to the coefficients of a `q`-exponential of `e ⊗ f` gives
the `q`-exponential of `φ e ⊗ φ f`. -/
theorem mapCoeff_map_quasiFactor
    (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) (d : ℤ)
    (v : kˣ) (e f : Uq k q (RootDatum.rootLattice C)) :
    mapCoeff (Algebra.TensorProduct.map φ φ) (quasiFactor d v e f) =
      quasiFactor d v (φ e) (φ f) := by
  rw [quasiFactor, mapCoeff_scaledSeries, quasiFactor]
  congr 1
  funext n
  rw [quasiTerm, map_smul, Algebra.TensorProduct.map_tmul, map_pow, map_pow, quasiTerm]

variable (k q) in
/-- The quasi-R-matrix of a word `w`, as a Laurent series over `U ⊗ U`: the product, in
increasing order of the position `r`, of the `q`-exponentials
`∑_n (q_r - q_r⁻¹)^n / (n)_{q_r⁻²}! (E_r^n ⊗ F_r^n) z^(n ℓ(γ_r))` of the root vectors `E_r`, `F_r`
of `w`, where `q_r = q ^ d_(i_r)`, `γ_r` is the root of the position and `ℓ` is an additive map
on the root lattice. -/
noncomputable def wordFactor (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ℓ : (I →₀ ℤ) →+ ℤ) (w : List I) :
    HahnSeries ℤ (Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) :=
  (List.ofFn fun r : Fin w.length =>
    quasiFactor (ℓ (C.wordRoot w r)) (q ^ C.d (w.get r))
      (braidWord k q hC hq (w.take r) (E k q (RootDatum.rootLattice C) (w.get r)))
      (braidWord k q hC hq (w.take r) (F k q (RootDatum.rootLattice C) (w.get r)))).prod

/-- The quasi-R-matrix of the empty word is `1`. -/
theorem wordFactor_nil (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ℓ : (I →₀ ℤ) →+ ℤ) : wordFactor k q hC hq ℓ [] = 1 := by
  simp [wordFactor]

/-- The quasi-R-matrix of the word `i :: w` is the rank-one quasi-R-matrix of `i` times the
image under `T_i ⊗ T_i` of the quasi-R-matrix of `w`, taken along `ℓ ∘ s_i`. -/
theorem wordFactor_cons (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ℓ : (I →₀ ℤ) →+ ℤ) (i : I) (w : List I) :
    wordFactor k q hC hq ℓ (i :: w) = simpleFactor k q C ℓ i *
      mapCoeff (Algebra.TensorProduct.map
          (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _))
        (wordFactor k q hC hq (ℓ.comp (C.rootLatticeReflection i)) w) := by
  unfold wordFactor
  rw [map_list_prod, List.map_ofFn]
  change (List.ofFn fun r : Fin (w.length + 1) => _).prod = _
  rw [List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) ?_ (congrArg List.prod (congrArg List.ofFn (funext fun r => ?_)))
  · rfl
  · rw [Function.comp_apply, mapCoeff_map_quasiFactor, C.wordRoot_cons_succ]
    rfl

/-- `(T_i ⊗ T_i) ∘ (T_w ⊗ T_w) = T_(i :: w) ⊗ T_(i :: w)`. -/
theorem map_braid_map_braidWord (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (w : List I)
    (x : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) :
    Algebra.TensorProduct.map
        (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C))
        (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C))
        (Algebra.TensorProduct.map
          (braidWord k q hC hq w : Uq k q (RootDatum.rootLattice C) →ₐ[k]
            Uq k q (RootDatum.rootLattice C))
          (braidWord k q hC hq w : Uq k q (RootDatum.rootLattice C) →ₐ[k]
            Uq k q (RootDatum.rootLattice C)) x) =
      Algebra.TensorProduct.map
        (braidWord k q hC hq (i :: w) : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C))
        (braidWord k q hC hq (i :: w) : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C)) x := by
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  rfl

/-- **The quasi-R-matrix of a word and the braid automorphism of the word.**  For every word
`w`, every additive map `ℓ` positive on the roots of `w` and every `u` in `U`,
`Δ̄(T_w u) Ψ_w = Ψ_w (T_w ⊗ T_w)(Δ̄ u)`. -/
theorem gradedHom_comulBar_braidWord_mul_wordFactor (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) :
    ∀ ℓ : (I →₀ ℤ) →+ ℤ, (∀ r : Fin w.length, 0 < ℓ (C.wordRoot w r)) →
      ∀ u : Uq k q (RootDatum.rootLattice C),
        gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C)
            (braidWord k q hC hq w u)) * wordFactor k q hC hq ℓ w =
          wordFactor k q hC hq ℓ w * gradedHom k q (RootDatum.rootLattice C) ℓ
            (Algebra.TensorProduct.map
              (braidWord k q hC hq w : Uq k q (RootDatum.rootLattice C) →ₐ[k]
                Uq k q (RootDatum.rootLattice C))
              (braidWord k q hC hq w : Uq k q (RootDatum.rootLattice C) →ₐ[k]
                Uq k q (RootDatum.rootLattice C))
              (comulBar k q (RootDatum.rootLattice C) u)) := by
  induction w with
  | nil =>
    intro ℓ _ u
    have e : Algebra.TensorProduct.map
        (braidWord k q hC hq [] : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C))
        (braidWord k q hC hq [] : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C)) =
        AlgHom.id k _ := Algebra.TensorProduct.map_id
    rw [wordFactor_nil, mul_one, one_mul, e, braidWord_nil, AlgHom.id_apply]
  | cons i w ih =>
    intro ℓ hℓ u
    have h0 : 0 < ℓ (Finsupp.single i 1) := by
      have h := hℓ (0 : Fin (w.length + 1))
      rwa [show C.wordRoot (i :: w) (0 : Fin (w.length + 1)) = Finsupp.single i 1 from
        C.wordRoot_zero i w] at h
    have hℓ' : ∀ r : Fin w.length,
        0 < (ℓ.comp (C.rootLatticeReflection i)) (C.wordRoot w r) := fun r => by
      have h := hℓ r.succ
      rwa [C.wordRoot_cons_succ] at h
    have h2 := congrArg (fun x => mapCoeff (Algebra.TensorProduct.map
      (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C))
      (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C))) x)
      (ih (ℓ.comp (C.rootLatticeReflection i)) hℓ' u)
    have hgr : ∀ μ x, x ∈ gradedPart k q (RootDatum.rootLattice C) μ →
        (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k]
          Uq k q (RootDatum.rootLattice C)) x ∈
          gradedPart k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) :=
      fun μ x hx => (isBraidOp_braid hC hq i).map_gradedPart μ x hx
    simp only [map_mul] at h2
    rw [mapCoeff_map_gradedHom _ _ hgr ℓ, mapCoeff_map_gradedHom _ _ hgr ℓ,
      map_braid_map_braidWord] at h2
    have h3 := gradedHom_comulBar_braid_mul_simpleFactor hC hq ℓ i h0 (braidWord k q hC hq w u)
    rw [wordFactor_cons, braidWord_cons, ← mul_assoc, h3, mul_assoc, h2, ← mul_assoc]

/-- **The quasi-R-matrix of a longest word intertwines the coproducts of `E_j`**:
`Δ̄(E_j) Ψ_w = Ψ_w Δ(E_j)`. -/
theorem gradedHom_comulBar_mul_wordFactor_E (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w)
    (ℓ : (I →₀ ℤ) →+ ℤ) (hℓ : ∀ r : Fin w.length, 0 < ℓ (C.wordRoot w r)) (j : I) :
    gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C)
        (E k q (RootDatum.rootLattice C) j)) * wordFactor k q hC hq ℓ w =
      wordFactor k q hC hq ℓ w * gradedHom k q (RootDatum.rootLattice C) ℓ
        (comul k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) j)) := by
  have hroot : ∀ l, (RootDatum.rootLattice C).root l = Finsupp.single l 1 := fun _ => rfl
  obtain ⟨j', c, hj', hE⟩ := exists_braidWord_eq_E (k := k) (q := q) hC hq hw j
  have h := gradedHom_comulBar_braidWord_mul_wordFactor hC hq w ℓ hℓ
    (c • (K k q (RootDatum.rootLattice C) (Finsupp.single j' (-1)) *
      F k q (RootDatum.rootLattice C) j'))
  have hK : K k q (RootDatum.rootLattice C) (Finsupp.single j' (-1)) *
      K k q (RootDatum.rootLattice C) (Finsupp.single j' 1) = 1 := by
    rw [K_mul_K, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, K_zero]
  have hw' : C.wordProd w (Finsupp.single j' (-1)) = Finsupp.single j 1 := by
    rw [Finsupp.single_neg, map_neg, hj', neg_neg]
  have e : Algebra.TensorProduct.map
      (braidWord k q hC hq w : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C))
      (braidWord k q hC hq w : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C))
      (comulBar k q (RootDatum.rootLattice C)
        (c • (K k q (RootDatum.rootLattice C) (Finsupp.single j' (-1)) *
          F k q (RootDatum.rootLattice C) j'))) =
      comul k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) j) := by
    rw [map_smul, map_mul, comulBar_K, comulBar_F, hroot, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hK, mul_one,
      map_smul, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      map_one, AlgEquiv.coe_toAlgHom, braidWord_K, hw', smul_add, TensorProduct.smul_tmul',
      ← TensorProduct.tmul_smul, ← map_smul, hE, comul_E, hroot]
  rw [hE, e] at h
  exact h

/-- **The quasi-R-matrix of a longest word intertwines the coproducts of `F_j`**:
`Δ̄(F_j) Ψ_w = Ψ_w Δ(F_j)`. -/
theorem gradedHom_comulBar_mul_wordFactor_F (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w)
    (ℓ : (I →₀ ℤ) →+ ℤ) (hℓ : ∀ r : Fin w.length, 0 < ℓ (C.wordRoot w r)) (j : I) :
    gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C)
        (F k q (RootDatum.rootLattice C) j)) * wordFactor k q hC hq ℓ w =
      wordFactor k q hC hq ℓ w * gradedHom k q (RootDatum.rootLattice C) ℓ
        (comul k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) j)) := by
  have hroot : ∀ l, (RootDatum.rootLattice C).root l = Finsupp.single l 1 := fun _ => rfl
  obtain ⟨j', c, hj', hF⟩ := exists_braidWord_eq_F (k := k) (q := q) hC hq hw j
  have h := gradedHom_comulBar_braidWord_mul_wordFactor hC hq w ℓ hℓ
    (c • (E k q (RootDatum.rootLattice C) j' *
      K k q (RootDatum.rootLattice C) (Finsupp.single j' 1)))
  have hK : K k q (RootDatum.rootLattice C) (Finsupp.single j' (-1)) *
      K k q (RootDatum.rootLattice C) (Finsupp.single j' 1) = 1 := by
    rw [K_mul_K, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, K_zero]
  have e : Algebra.TensorProduct.map
      (braidWord k q hC hq w : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C))
      (braidWord k q hC hq w : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C))
      (comulBar k q (RootDatum.rootLattice C)
        (c • (E k q (RootDatum.rootLattice C) j' *
          K k q (RootDatum.rootLattice C) (Finsupp.single j' 1)))) =
      comul k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) j) := by
    rw [map_smul, map_mul, comulBar_K, comulBar_E, hroot, ← Finsupp.single_neg, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hK, one_mul,
      map_smul, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      map_one, AlgEquiv.coe_toAlgHom, braidWord_K, hj', smul_add, TensorProduct.smul_tmul',
      ← TensorProduct.tmul_smul, ← map_smul, hF, comul_F, hroot]
  rw [hF, e] at h
  exact h

/-- **The quasi-R-matrix of a longest word intertwines the two coproducts**:
`Δ̄(u) Ψ_w = Ψ_w Δ(u)` for every element `u` of the quantum group. -/
theorem gradedHom_comulBar_mul_wordFactor (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w)
    (ℓ : (I →₀ ℤ) →+ ℤ) (hℓ : ∀ r : Fin w.length, 0 < ℓ (C.wordRoot w r))
    (u : Uq k q (RootDatum.rootLattice C)) :
    gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C) u) *
        wordFactor k q hC hq ℓ w =
      wordFactor k q hC hq ℓ w * gradedHom k q (RootDatum.rootLattice C) ℓ
        (comul k q (RootDatum.rootLattice C) u) := by
  induction u using Uq.induction_on with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact Algebra.commutes c _
  | E j => exact gradedHom_comulBar_mul_wordFactor_E hC hq hw ℓ hℓ j
  | F j => exact gradedHom_comulBar_mul_wordFactor_F hC hq hw ℓ hℓ j
  | K μ =>
    have h := gradedHom_comulBar_braidWord_mul_wordFactor hC hq w ℓ hℓ
      (K k q (RootDatum.rootLattice C) (C.wordProd w.reverse μ))
    rw [braidWord_K, C.wordProd_apply_reverse, comulBar_K, comulBar_K,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, braidWord_K,
      C.wordProd_apply_reverse] at h
    rw [comulBar_K, comul_K]
    exact h
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, add_mul, mul_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end Uq

end QuantumGroup
