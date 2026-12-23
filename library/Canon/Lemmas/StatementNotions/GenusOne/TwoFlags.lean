/-
The number of parameters of a matrix that keeps two flags.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.Count
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Parameters of a matrix that keeps two flags

Lemmas only.  A grading of the basis defines a flag.  Let `𝔤` be the Lie algebra of a linear group,
and let `x = g y g⁻¹` keep the flags of `g` and of `g n`, where `n` is a constant matrix that
normalises a diagonal torus.  Then the triple of `x` and of the two flags has at most `dim 𝔤`
parameters, and fewer if the diagonal of `y` is not general.

## Main results

* `StatementNotions.GenusOne.finrank_derivation_add_le_of_flags`
-/

noncomputable section

open Matrix Module StatementNotions.SurfaceRelations

namespace StatementNotions.GenusOne

variable {N : ℕ}

/-- The matrices that keep the flag of a grading of the basis and act diagonally on its pieces. -/
def flagAlgebra (R : Type*) [CommRing R] (ρ : Fin N → ℤ) :
    Subalgebra R (Matrix (Fin N) (Fin N) R) where
  carrier := {M | ∀ i j, i ≠ j → ρ i ≤ ρ j → M i j = 0}
  mul_mem' {A B} hA hB i j hij h := by
    refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun l _ => ?_)
    obtain rfl | hl := eq_or_ne i l
    · rw [hB i j hij h, mul_zero]
    · obtain h' | h' := le_or_gt (ρ i) (ρ l)
      · rw [hA i l hl h', zero_mul]
      · rw [hB l j (fun e => (h'.trans_le h).ne (congrArg ρ e)) (h'.le.trans h), mul_zero]
  add_mem' {A B} hA hB i j hij h := by
    rw [Matrix.add_apply, hA i j hij h, hB i j hij h, add_zero]
  algebraMap_mem' c i j hij _ := by
    rw [Matrix.algebraMap_matrix_apply, if_neg hij]

/-- The diagonal is multiplicative on the matrices that keep the flag. -/
theorem mul_apply_self_of_mem {R : Type*} [CommRing R] {ρ : Fin N → ℤ}
    {A B : Matrix (Fin N) (Fin N) R} (hA : A ∈ flagAlgebra R ρ) (hB : B ∈ flagAlgebra R ρ)
    (i : Fin N) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    obtain h | h := le_total (ρ i) (ρ l)
    · rw [hA i l hl.symm h, zero_mul]
    · rw [hB l i hl h, mul_zero]
  · simp

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

variable {U : Type*} [AddCommGroup U] [Module E U] [FiniteDimensional E U]

/-- **The number of parameters of a matrix that keeps two flags.** -/
theorem finrank_derivation_add_le_of_flags {ρ : Fin N → ℤ}
    {𝔤 𝔱 : Submodule E (Matrix (Fin N) (Fin N) E)} (h𝔱 : 𝔱 ≤ 𝔤) {g y n : GL (Fin N) E}
    (ht : ∀ v ∈ 𝔱, v.IsDiag) (hnt : ∀ v ∈ 𝔱, ((n⁻¹).val * v * n.val).IsDiag)
    (hn : ∀ D : Derivation k E E, n.val.map D = 0)
    (hg : ∀ D : Derivation k E E, logDerivative g D ∈ 𝔤)
    (hy : ∀ D : Derivation k E E, logDerivative y D ∈ 𝔤)
    (hyg : ∀ v ∈ 𝔤, (y⁻¹).val * v * y.val ∈ 𝔤) (hyU : y.val ∈ flagAlgebra E ρ)
    (hyU' : (y⁻¹).val ∈ flagAlgebra E ρ) (hnyU : (n⁻¹ * y * n).val ∈ flagAlgebra E ρ)
    (hnyU' : (n⁻¹ * y * n)⁻¹.val ∈ flagAlgebra E ρ)
    (hinj : ∀ D : Derivation k E E, logDerivative (g * y * g⁻¹) D = 0 →
      logDerivative g D ∈ flagAlgebra E ρ → logDerivative (g * n) D ∈ flagAlgebra E ρ → D = 0)
    (τ : Derivation k E E →ₗ[E] U) (hτ : ∀ D, τ D = 0 → ∀ i, D (y.val i i) = 0) :
    finrank E (Derivation k E E) + finrank E 𝔱 ≤
      finrank E 𝔤 + finrank E (LinearMap.range τ) := by
  let M := Matrix (Fin N) (Fin N) E
  let c (z : GL (Fin N) E) : M →ₗ[E] M :=
    LinearMap.mulLeft E (z⁻¹).val ∘ₗ LinearMap.mulRight E z.val
  have hc (z : GL (Fin N) E) (v : M) : c z v = (z⁻¹).val * v * z.val := (mul_assoc ..).symm
  let 𝔥 : Submodule E M := 𝔤 ⊓ ((flagAlgebra E ρ).toSubmodule ⊓
    (flagAlgebra E ρ).toSubmodule.comap (c n))
  let f : Derivation k E E →ₗ[E] M ⧸ 𝔥 := 𝔥.mkQ ∘ₗ logDerivative g
  let A : Derivation k E E →ₗ[E] M := c y ∘ₗ logDerivative g - logDerivative g + logDerivative y
  have hA (D : Derivation k E E) : A D = c y (logDerivative g D) - logDerivative g D +
    logDerivative y D := rfl
  have hf {D : Derivation k E E} (h : f D = 0) : logDerivative g D ∈ 𝔥 :=
    (Submodule.Quotient.mk_eq_zero _).1 h
  have hone (D : Derivation k E E) : logDerivative (1 : GL (Fin N) E) D = 0 := by
    simpa using logDerivative_mul (1 : GL (Fin N) E) 1 D
  have hinv (z : GL (Fin N) E) (D : Derivation k E E) :
      logDerivative z⁻¹ D = -c z⁻¹ (logDerivative z D) := by
    have h := logDerivative_mul z z⁻¹ D
    rw [mul_inv_cancel, hone, ← hc] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hn₁ (D : Derivation k E E) : logDerivative n D = 0 := logDerivative_eq_zero_iff.2 (hn D)
  have hn₂ (D : Derivation k E E) : logDerivative n⁻¹ D = 0 := by rw [hinv, hn₁, map_zero, neg_zero]
  have hlog {z : GL (Fin N) E} (hz : z.val ∈ flagAlgebra E ρ) (hz' : (z⁻¹).val ∈ flagAlgebra E ρ)
      (D : Derivation k E E) : logDerivative z D ∈ flagAlgebra E ρ :=
    mul_mem hz' fun i j hij h => by rw [Matrix.map_apply, hz i j hij h, map_zero]
  have hcomp (z z' : GL (Fin N) E) (v : M) : c z (c z' v) = c (z' * z) v := by
    simp only [hc, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
  have hconj (D : Derivation k E E) : logDerivative (g * y * g⁻¹) D = c g⁻¹ (A D) := by
    rw [logDerivative_mul, logDerivative_mul, hinv, hA, ← hc, ← hc]
    simp only [map_add, map_sub]
    abel
  have hAmem {D : Derivation k E E} (h : f D = 0) : A D ∈ 𝔥 := by
    obtain ⟨h1, h2, h3⟩ := hf h
    refine ⟨add_mem (sub_mem ?_ h1) (hy D), add_mem (sub_mem ?_ h2) (hlog hyU hyU' D), ?_⟩
    · change c y _ ∈ _
      rw [hc]
      exact hyg _ h1
    · change c y _ ∈ flagAlgebra E ρ
      rw [hc]
      exact mul_mem (mul_mem hyU' h2) hyU
    · change c n (A D) ∈ flagAlgebra E ρ
      have h4 : c n (logDerivative y D) = logDerivative (n⁻¹ * y * n) D := by
        rw [logDerivative_mul, logDerivative_mul, hn₁, hn₂, mul_zero, zero_mul, zero_add, add_zero,
          hc]
      rw [hA, map_add, map_sub, h4, hcomp, show y * n = n * (n⁻¹ * y * n) by group, ← hcomp, hc]
      exact add_mem (sub_mem (mul_mem (mul_mem hnyU' h3) hnyU) h3) (hlog hnyU hnyU' D)
  have hyy (i : Fin N) : (y⁻¹).val i i * y.val i i = 1 := by
    rw [← mul_apply_self_of_mem hyU' hyU, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_apply_eq]
  have hdiag {D : Derivation k E E} (h : f D = 0) (i : Fin N) :
      A D i i = logDerivative y D i i := by
    have h2 := (hf h).2.1
    rw [hA, Matrix.add_apply, Matrix.sub_apply, hc, mul_apply_self_of_mem (mul_mem hyU' h2) hyU,
      mul_apply_self_of_mem hyU' h2, mul_right_comm, hyy, one_mul, sub_self, zero_add]
  have hinj' : Function.Injective (f.prod A) := by
    refine (injective_iff_map_eq_zero _).2 fun D hD => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hD
    refine hinj D ?_ (hf h1).2.1 ?_
    · rw [hconj, show A D = 0 from h2, map_zero]
    · rw [logDerivative_mul, hn₁, add_zero, ← hc]
      exact (hf h1).2.2
  have h1 := finrank_range_prod f A
  rw [LinearMap.finrank_range_of_inj hinj'] at h1
  have h2 : finrank E (LinearMap.range f) + finrank E 𝔥 ≤ finrank E 𝔤 := by
    have h := (𝔥.mkQ.domRestrict 𝔤).finrank_range_add_finrank_ker
    rw [← h]
    refine add_le_add (Submodule.finrank_mono ?_) ?_
    · rintro _ ⟨D, rfl⟩
      exact ⟨⟨_, hg D⟩, rfl⟩
    · rw [← (Submodule.comapSubtypeEquivOfLe (inf_le_left : 𝔥 ≤ 𝔤)).finrank_eq]
      exact Submodule.finrank_mono fun v hv => (Submodule.Quotient.mk_eq_zero _).2 hv
  have h3 : finrank E ((LinearMap.ker f).map A) + finrank E 𝔱 ≤
      finrank E 𝔥 + finrank E (LinearMap.range τ) := by
    let δ : M →ₗ[E] Fin N → E := Matrix.diagLinearMap (Fin N) E E
    let S : Submodule E M := (LinearMap.ker f).map A
    have hS : S ≤ 𝔥 := by
      rintro _ ⟨D, hD, rfl⟩
      exact hAmem hD
    have h4 := (δ.domRestrict S).finrank_range_add_finrank_ker
    have h5 : finrank E (LinearMap.range (δ.domRestrict S)) ≤ finrank E (LinearMap.range τ) := by
      have h := finrank_range_add_finrank_map_ker τ (δ ∘ₗ logDerivative y)
      have h0 : (LinearMap.ker τ).map (δ ∘ₗ logDerivative (k := k) y) = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 ?_
        rintro _ ⟨D, hD, rfl⟩
        refine funext fun i => (mul_apply_self_of_mem hyU' (fun i j hij h => ?_) i).trans ?_
        · rw [Matrix.map_apply, hyU i j hij h, map_zero]
        · rw [Matrix.map_apply, hτ D hD, mul_zero]
          rfl
      rw [h0, finrank_bot, add_zero] at h
      rw [h]
      refine (Submodule.finrank_mono ?_).trans (Nat.le_add_right _ _)
      rintro _ ⟨⟨_, D, hD, rfl⟩, rfl⟩
      exact ⟨D, funext fun i => (hdiag hD i).symm⟩
    have h6 : finrank E (LinearMap.ker (δ.domRestrict S)) + finrank E 𝔱 ≤ finrank E 𝔥 := by
      let S' := (LinearMap.ker (δ.domRestrict S)).map S.subtype
      have h7 := Submodule.finrank_sup_add_finrank_inf_eq S' 𝔱
      have h8 : S' ⊓ 𝔱 = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 ?_
        rintro _ ⟨⟨v, hv, rfl⟩, hv'⟩
        refine Matrix.ext fun i j => ?_
        obtain rfl | hij := eq_or_ne i j
        · exact congrFun hv i
        · exact ht _ hv' hij
      have h9 : S' ⊔ 𝔱 ≤ 𝔥 := by
        refine sup_le ?_ fun v hv => ⟨h𝔱 hv, fun i j hij _ => ht v hv hij, fun i j hij _ => ?_⟩
        · rintro _ ⟨v, -, rfl⟩
          exact hS v.2
        · rw [hc]
          exact hnt v hv hij
      rw [h8, finrank_bot, add_zero,
        ← (Submodule.equivMapOfInjective S.subtype S.injective_subtype _).finrank_eq] at h7
      exact h7.ge.trans (Submodule.finrank_mono h9)
    have h7 : finrank E S = finrank E ((LinearMap.ker f).map A) := rfl
    omega
  omega

end StatementNotions.GenusOne

end
