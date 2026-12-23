import Canon.Lemmas.Soergel.BlockBimodule.Splitting
import Canon.Published3.Frobenius.ResIndEquiv

/-!
# Maps into the model of `B ⊗ N`

Let `R` be a polynomial ring and `R^s` its subring of the polynomials invariant under the exchange
`s` of two variables `x_i` and `x_j`.  For `B = R ⊗_{R^s} R`, the proofs on Rouquier complexes turn
a map `t : W → N` of `(R^s, R)`-bimodules into a map from `W` to a model of `B ⊗ N`.  As `R` is a
Frobenius algebra over `R^s`, with the Demazure operator as its counit, this is the map
`W → R ⊗_{R^s} N` that the official adjunction attaches to `t`.

## Main results

* `Published3.Links.FrobeniusAdjunction.inducedEquiv`: the model is `R ⊗_{R^s} N`.
* `Published3.Links.FrobeniusAdjunction.homIn_eq`: the two maps agree.
-/

noncomputable section

open MvPolynomial Soergel BimoduleComplex
open scoped TensorProduct

namespace Published3.Links.FrobeniusAdjunction

variable {k : Type} [CommRing k] {n : ℕ} {i j : Fin n} {W N : BimoduleComplex k n}

variable (k i j) in
/-- The polynomials invariant under the exchange of `x_i` and `x_j`. -/
def invariantRing : Subalgebra k (MvPolynomial (Fin n) k) :=
  AlgHom.equalizer (rename (Equiv.swap i j)) (AlgHom.id k _)

/-- The Demazure operator as a linear form over the invariants. -/
def demazureForm (h : i ≠ j) :
    MvPolynomial (Fin n) k →ₗ[invariantRing k i j] invariantRing k i j where
  toFun f := ⟨demazure i j f, rename_swap_demazure h f⟩
  map_add' f g := Subtype.ext (map_add _ f g)
  map_smul' s f := Subtype.ext (demazure_invariant_mul h s.2 f)

theorem demazureForm_smul (h : i ≠ j) (f g : MvPolynomial (Fin n) k) :
    demazureForm h f • g = demazure i j f * g := rfl

theorem sum_demazureForm_mul (h : i ≠ j) (f : MvPolynomial (Fin n) k) :
    ∑ m : Fin 2, demazureForm h (f * ![X i, 1] m) • ![1, -X j] m = f := by
  have e := demazure_mul h f (X i)
  rw [demazure_X_left h] at e
  simp only [Fin.sum_univ_two, demazureForm_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one]
  linear_combination demazure_spec i j f + e

theorem sum_demazureForm_mul' (h : i ≠ j) (f : MvPolynomial (Fin n) k) :
    ∑ m : Fin 2, demazureForm h (![1, -X j] m * f) • ![X i, 1] m = f := by
  have e := demazure_mul h f (X j)
  rw [demazure_X_right h] at e
  simp only [Fin.sum_univ_two, demazureForm_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, neg_mul, map_neg, mul_comm (X j) f, mul_one]
  linear_combination demazure_spec i j f - e

/-- The coalgebra structure of the polynomial ring over the invariants, with the Demazure operator
as its counit and `Δ(1) = x_i ⊗ 1 - 1 ⊗ x_j`. -/
abbrev coalgebra (h : i ≠ j) : Coalgebra (invariantRing k i j) (MvPolynomial (Fin n) k) :=
  Frobenius.coalgebraOfCopairing (demazureForm h) Finset.univ ![X i, 1] ![1, -X j]
    (sum_demazureForm_mul h) (sum_demazureForm_mul' h)

/-- The polynomial ring is a Frobenius algebra over the invariants. -/
theorem frobeniusAlgebra (h : i ≠ j) :
    @FrobeniusAlgebra (invariantRing k i j) (MvPolynomial (Fin n) k) _ _ _ (coalgebra h) :=
  FrobeniusAlgebra.of_copairing _ _ _ _ _ _

attribute [local instance] lmod

/-- The map `x ↦ 1 ⊗ x` into the model, over the invariants. -/
def invariantInl (h : i ≠ j) (N : BimoduleComplex k n) :
    N.carrier →ₗ[invariantRing k i j] (Bfun i j N).carrier where
  toFun := Bfun.inl
  map_add' := map_add _
  map_smul' s x := (lact_Bfun_inl_of_invariant h N s.2 x).symm

/-- Every element of `R ⊗_{R^s} N` is `1 ⊗ x + x_i ⊗ y`. -/
theorem exists_eq_tmul_add_tmul (h : i ≠ j)
    (t : MvPolynomial (Fin n) k ⊗[invariantRing k i j] N.carrier) :
    ∃ x y, t = 1 ⊗ₜ x + X i ⊗ₜ y := by
  induction t with
  | zero => exact ⟨0, 0, by simp⟩
  | add t u ht hu =>
    obtain ⟨x, y, rfl⟩ := ht
    obtain ⟨x', y', rfl⟩ := hu
    exact ⟨x + x', y + y', by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩
  | tmul a x =>
    let b : invariantRing k i j :=
      ⟨a - demazure i j a * X i, rename_swap_sub_demazure_mul_X h a⟩
    refine ⟨b • x, demazureForm h a • x, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul,
      demazureForm_smul]
    congr 1
    change a = (a - demazure i j a * X i) * 1 + _
    ring

/-- **The model of `B ⊗ N`** is the `R`-module induced by `N`: it sends `a ⊗ x` to `a (1 ⊗ x)`. -/
def inducedEquiv (h : i ≠ j) (N : BimoduleComplex k n) :
    MvPolynomial (Fin n) k ⊗[invariantRing k i j] N.carrier ≃ₗ[MvPolynomial (Fin n) k]
      (Bfun i j N).carrier :=
  have key x y : (invariantInl h N).liftBaseChange (MvPolynomial (Fin n) k)
      (1 ⊗ₜ x + X i ⊗ₜ y) = Bfun.inl x + Bfun.inr y := by
    rw [map_add, ← Bfun.xl_left_inl h, xl_eq_smul, LinearMap.liftBaseChange_one_tmul]
    rfl
  .ofBijective ((invariantInl h N).liftBaseChange (MvPolynomial (Fin n) k))
    ⟨(injective_iff_map_eq_zero _).2 fun t ht => by
      obtain ⟨x, y, rfl⟩ := exists_eq_tmul_add_tmul h t
      rw [key] at ht
      have h1 := congrArg Bfun.fst ht
      have h2 := congrArg Bfun.snd ht
      simp at h1 h2
      simp [h1, h2],
    fun u => ⟨_, (key _ _).trans (Bfun.inl_fst_add_inr_snd u)⟩⟩

theorem inducedEquiv_tmul (h : i ≠ j) (a : MvPolynomial (Fin n) k) (x : N.carrier) :
    inducedEquiv h N (a ⊗ₜ x) = lact (Bfun i j N) a (Bfun.inl x) := rfl

variable {a b : ℤ} {t : W.carrier →ₗ[k] N.carrier}

/-- A map of `(R^s, R)`-bimodules commutes with the invariants. -/
theorem map_lact_of_mem (h : i ≠ j) (ht : IsSymHom i j W N a b t) {s : MvPolynomial (Fin n) k}
    (hs : s ∈ invariantRing k i j) (w : W.carrier) : t (lact W s w) = lact N s (t w) := by
  let T : Subalgebra k (MvPolynomial (Fin n) k) :=
    { carrier := {s | s ∈ invariantRing k i j ∧ ∀ w, t (lact W s w) = lact N s (t w)}
      mul_mem' := fun {s s'} hs hs' => ⟨mul_mem hs.1 hs'.1, fun w => by
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hs.2, hs'.2]⟩
      add_mem' := fun {s s'} hs hs' => ⟨add_mem hs.1 hs'.1, fun w => by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hs.2, hs'.2]⟩
      algebraMap_mem' := fun c => ⟨algebraMap_mem _ c, fun w => by
        rw [AlgHom.commutes, AlgHom.commutes]; exact map_smul t c w⟩ }
  have hp (p : Fin n) (hi : p ≠ i) (hj : p ≠ j) : (X p : MvPolynomial (Fin n) k) ∈ T :=
    ⟨by simp [invariantRing, Equiv.swap_apply_of_ne_of_ne hi hj],
      fun w => by rw [lact_X, lact_X, ht.xl_of_ne p hi hj]⟩
  have h1 : (X i + X j : MvPolynomial (Fin n) k) ∈ T :=
    ⟨by simp [invariantRing, add_comm], fun w => by
      simpa only [map_add, lact_X, LinearMap.add_apply] using ht.xl_add w⟩
  have h2 : (X i * X j : MvPolynomial (Fin n) k) ∈ T :=
    ⟨by simp [invariantRing, mul_comm], fun w => by
      simpa only [map_mul, lact_X, Module.End.mul_apply] using ht.xl_mul w⟩
  have key (f : MvPolynomial (Fin n) k) : ∃ c ∈ T, ∃ d ∈ T, f = c + d * X i := by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨C c, T.algebraMap_mem c, 0, zero_mem T, by ring⟩
    | add f g hf hg =>
      obtain ⟨c, hc, d, hd, rfl⟩ := hf
      obtain ⟨c', hc', d', hd', rfl⟩ := hg
      exact ⟨_, add_mem hc hc', _, add_mem hd hd', by ring⟩
    | mul_X f p hf =>
      obtain ⟨c, hc, d, hd, rfl⟩ := hf
      rcases eq_or_ne p i with rfl | hi
      · exact ⟨_, neg_mem (mul_mem hd h2), _, add_mem hc (mul_mem hd h1), by ring⟩
      · rcases eq_or_ne p j with rfl | hj
        · exact ⟨_, add_mem (mul_mem hc h1) (mul_mem hd h2), _, neg_mem hc, by ring⟩
        · exact ⟨_, mul_mem hc (hp p hi hj), _, mul_mem hd (hp p hi hj), by ring⟩
  obtain ⟨c, hc, d, hd, rfl⟩ := key s
  have hd0 : d = 0 := by
    have e := demazure_of_invariant h hs
    rwa [map_add, demazure_of_invariant h hc.1, demazure_invariant_mul h hd.1, demazure_X_left h,
      zero_add, mul_one] at e
  rw [hd0, zero_mul, add_zero]
  exact hc.2 w

/-- A map of `(R^s, R)`-bimodules, as a linear map over the invariants. -/
def overInvariants (h : i ≠ j) (ht : IsSymHom i j W N a b t) :
    W.carrier →ₗ[invariantRing k i j] N.carrier where
  toFun := t
  map_add' := map_add t
  map_smul' s w := map_lact_of_mem h ht s.2 w

/-- **The map into the model of `B ⊗ N`** that the proofs attach to a map `t : W → N` of
`(R^s, R)`-bimodules is the image of `t` under the official adjunction. -/
theorem homIn_eq (h : i ≠ j) (ht : IsSymHom i j W N a b t) (w : W.carrier) :
    letI := coalgebra (k := k) h
    haveI := frobeniusAlgebra (k := k) h
    Bfun.homIn i j t w = inducedEquiv h N (Published3.resIndEquiv (overInvariants h ht) w) := by
  let := coalgebra (k := k) h
  have := frobeniusAlgebra (k := k) h
  have e : Published3.resIndEquiv (overInvariants h ht) w =
      (X i : MvPolynomial (Fin n) k) ⊗ₜ[invariantRing k i j] t w +
        1 ⊗ₜ[invariantRing k i j] t ((-X j : MvPolynomial (Fin n) k) • w) := by
    have e1 : Coalgebra.comul (R := invariantRing k i j) (1 : MvPolynomial (Fin n) k) =
        X i ⊗ₜ 1 + 1 ⊗ₜ (-X j) :=
      (Frobenius.copairingComul_apply _ _ _ _).trans (by simp)
    change LinearMap.lTensor _ _
      (Coalgebra.comul (R := invariantRing k i j) (1 : MvPolynomial (Fin n) k)) = _
    rw [e1, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    exact congrArg (fun v => X i ⊗ₜ t v + _) (one_smul (MvPolynomial (Fin n) k) w)
  rw [e, map_add, inducedEquiv_tmul, inducedEquiv_tmul, map_one, lact_X, Bfun.xl_left_inl h,
    neg_smul, ← xl_eq_smul, map_neg, map_neg]
  exact sub_eq_add_neg _ _

end Published3.Links.FrobeniusAdjunction
