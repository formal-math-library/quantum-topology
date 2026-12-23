/-
Juxtaposition of operators on polynomials.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Defs
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Juxtaposition

The variables of weight `ν' + ν''` are those of weight `ν'`, on the low levels, and those of
weight `ν''`, on the high levels, so a pair of operators on `Pol ν'` and `Pol ν''` gives an
operator on `Pol (ν' + ν'')`.  It commutes with the polynomials symmetric in both parts and keeps
divisibility by products.  The entries of a concatenated word are those of the two words and all
pairs of a low and a high level.

## Main results

* `QuantumGroup.PositivityRoute.juxt`: the juxtaposition of two operators.
* `QuantumGroup.PositivityRoute.juxt_mul`, `QuantumGroup.PositivityRoute.juxt_dvd`.
* `QuantumGroup.PositivityRoute.entryProduct_appendWord`.
-/

open MvPolynomial
open scoped TensorProduct

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} (ν' ν'' : I → ℕ)

/-- The variables of the sum of two weights: the low and the high levels. -/
def levelEquiv : Var ν' ⊕ Var ν'' ≃ Var (ν' + ν'') :=
  (Equiv.sigmaSumDistrib (fun i => Fin (ν' i)) (fun i => Fin (ν'' i))).symm.trans
    (Equiv.sigmaCongrRight fun _ => finSumFinEquiv)

@[simp]
theorem levelEquiv_inl (i : I) (a : Fin (ν' i)) :
    levelEquiv ν' ν'' (Sum.inl ⟨i, a⟩) = ⟨i, Fin.castAdd (ν'' i) a⟩ := rfl

@[simp]
theorem levelEquiv_inr (i : I) (a : Fin (ν'' i)) :
    levelEquiv ν' ν'' (Sum.inr ⟨i, a⟩) = ⟨i, Fin.natAdd (ν' i) a⟩ := rfl

/-- The polynomials of the sum of two weights are the tensor product of those of the parts. -/
noncomputable def splitEquiv : Pol ν' ⊗[ℝ] Pol ν'' ≃ₐ[ℝ] Pol (ν' + ν'') :=
  (tensorEquivSum ℝ (Var ν') (Var ν'') ℝ).trans (renameEquiv ℝ (levelEquiv ν' ν''))

/-- The polynomials of the low levels. -/
noncomputable def leftInj : Pol ν' →ₐ[ℝ] Pol (ν' + ν'') :=
  rename fun v => levelEquiv ν' ν'' (Sum.inl v)

/-- The polynomials of the high levels. -/
noncomputable def rightInj : Pol ν'' →ₐ[ℝ] Pol (ν' + ν'') :=
  rename fun v => levelEquiv ν' ν'' (Sum.inr v)

@[simp]
theorem splitEquiv_tmul (a : Pol ν') (b : Pol ν'') :
    splitEquiv ν' ν'' (a ⊗ₜ[ℝ] b) = leftInj ν' ν'' a * rightInj ν' ν'' b := by
  have hl : (splitEquiv ν' ν'').toAlgHom.comp Algebra.TensorProduct.includeLeft =
      leftInj ν' ν'' := MvPolynomial.algHom_ext fun v => by
    simp [splitEquiv, leftInj]
  have hr : (splitEquiv ν' ν'').toAlgHom.comp Algebra.TensorProduct.includeRight =
      rightInj ν' ν'' := MvPolynomial.algHom_ext fun v => by
    simp [splitEquiv, rightInj]
  rw [← hl, ← hr]
  change _ = splitEquiv ν' ν'' (a ⊗ₜ 1) * splitEquiv ν' ν'' (1 ⊗ₜ b)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Operators on the polynomials of the parts act on those of the sum. -/
noncomputable def juxt :
    Module.End ℝ (Pol ν') →ₗ[ℝ] Module.End ℝ (Pol ν'') →ₗ[ℝ] Module.End ℝ (Pol (ν' + ν'')) :=
  (TensorProduct.mapBilinear (RingHom.id ℝ) (Pol ν') (Pol ν'') (Pol ν') (Pol ν'')).compr₂
    (splitEquiv ν' ν'').toLinearEquiv.conj.toLinearMap

theorem juxt_apply (f : Module.End ℝ (Pol ν')) (g : Module.End ℝ (Pol ν''))
    (x : Pol (ν' + ν'')) :
    juxt ν' ν'' f g x =
      splitEquiv ν' ν'' (TensorProduct.map f g ((splitEquiv ν' ν'').symm x)) := rfl

@[simp]
theorem juxt_apply_mul (f : Module.End ℝ (Pol ν')) (g : Module.End ℝ (Pol ν'')) (a : Pol ν')
    (b : Pol ν'') :
    juxt ν' ν'' f g (leftInj ν' ν'' a * rightInj ν' ν'' b) =
      leftInj ν' ν'' (f a) * rightInj ν' ν'' (g b) := by
  rw [← splitEquiv_tmul, juxt_apply, AlgEquiv.symm_apply_apply, TensorProduct.map_tmul,
    splitEquiv_tmul]

/-- Induction on products of polynomials of the two parts. -/
theorem split_induction {P : Pol (ν' + ν'') → Prop} (x : Pol (ν' + ν''))
    (h : ∀ a b, P (leftInj ν' ν'' a * rightInj ν' ν'' b))
    (hadd : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨t, rfl⟩ := (splitEquiv ν' ν'').surjective x
  induction t using TensorProduct.induction_on with
  | zero => simpa using h 0 0
  | tmul a b => rw [splitEquiv_tmul]; exact h a b
  | add s t hs ht => rw [map_add]; exact hadd _ _ hs ht

/-- Linear maps agreeing on products of the two parts are equal. -/
theorem split_ext {M : Type*} [AddCommMonoid M] [Module ℝ M] {F G : Pol (ν' + ν'') →ₗ[ℝ] M}
    (h : ∀ a b, F (leftInj ν' ν'' a * rightInj ν' ν'' b) =
      G (leftInj ν' ν'' a * rightInj ν' ν'' b)) : F = G :=
  LinearMap.ext fun x => split_induction ν' ν'' (P := fun x => F x = G x) x h fun x y hx hy => by
    rw [map_add, map_add, hx, hy]

/-- Juxtaposition is compatible with composition. -/
theorem juxt_mul_juxt (f f' : Module.End ℝ (Pol ν')) (g g' : Module.End ℝ (Pol ν'')) :
    juxt ν' ν'' f g * juxt ν' ν'' f' g' = juxt ν' ν'' (f * f') (g * g') :=
  split_ext ν' ν'' fun a b => by simp [Module.End.mul_apply]

/-- The juxtaposition of identities is the identity. -/
@[simp]
theorem juxt_one : juxt ν' ν'' 1 1 = 1 :=
  split_ext ν' ν'' fun a b => by simp

/-- The juxtaposition of two multiplications is a multiplication. -/
theorem juxt_mulLeft (p : Pol ν') (q : Pol ν'') :
    juxt ν' ν'' (LinearMap.mulLeft ℝ p) (LinearMap.mulLeft ℝ q) =
      LinearMap.mulLeft ℝ (leftInj ν' ν'' p * rightInj ν' ν'' q) :=
  split_ext ν' ν'' fun a b => by simp; ring

/-- A permutation of the levels of each vertex within the two parts. -/
def glueLevels (σ : ∀ i, Equiv.Perm (Fin (ν' i))) (τ : ∀ i, Equiv.Perm (Fin (ν'' i))) (i : I) :
    Equiv.Perm (Fin ((ν' + ν'') i)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (σ i) (τ i))

/-- The action on polynomials of permutations of levels. -/
noncomputable def permLevels {ν : I → ℕ} (σ : ∀ i, Equiv.Perm (Fin (ν i))) :
    Pol ν →ₐ[ℝ] Pol ν :=
  rename fun v => ⟨v.1, σ v.1 v.2⟩

/-- Glued permutations act factorwise. -/
theorem permLevels_glueLevels (σ : ∀ i, Equiv.Perm (Fin (ν' i)))
    (τ : ∀ i, Equiv.Perm (Fin (ν'' i))) (a : Pol ν') (b : Pol ν'') :
    permLevels (glueLevels ν' ν'' σ τ) (leftInj ν' ν'' a * rightInj ν' ν'' b) =
      leftInj ν' ν'' (permLevels σ a) * rightInj ν' ν'' (permLevels τ b) := by
  simp only [permLevels, leftInj, rightInj, map_mul, rename_rename]
  congr 1
  · congr 2
    funext ⟨i, c⟩
    simp only [Function.comp_apply, levelEquiv_inl, glueLevels, Sigma.mk.injEq, heq_eq_eq, true_and]
    erw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · congr 2
    funext ⟨i, c⟩
    simp only [Function.comp_apply, levelEquiv_inr, glueLevels, Sigma.mk.injEq, heq_eq_eq, true_and]
    erw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl

variable [Fintype I] [LinearOrder I]

/-- The juxtaposition of operators linear over the symmetric polynomials of their weights commutes
with the multiplication by polynomials symmetric in both parts. -/
theorem juxt_mul {f : Module.End ℝ (Pol ν')} {g : Module.End ℝ (Pol ν'')}
    (hf : ∀ s ∈ symmetricPart ν', ∀ a, f (s * a) = s * f a)
    (hg : ∀ s ∈ symmetricPart ν'', ∀ b, g (s * b) = s * g b) {s : Pol (ν' + ν'')}
    (hs : ∀ σ τ, permLevels (glueLevels ν' ν'' σ τ) s = s) (x : Pol (ν' + ν'')) :
    juxt ν' ν'' f g (s * x) = s * juxt ν' ν'' f g x := by
  classical
  have hsym : ∀ {ν : I → ℕ} (p : Pol ν), (∑ σ, permLevels σ p) ∈ symmetricPart ν := by
    intro ν p π
    change permLevels π (∑ σ, permLevels σ p) = _
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
    simp only [permLevels, rename_rename, Equiv.coe_mulLeft]
    rfl
  have hl : ∀ x, juxt ν' ν'' f 1 (s * x) = s * juxt ν' ν'' f 1 x := by
    have h : ∀ y : Pol (ν' + ν''), ∀ x,
        juxt ν' ν'' f 1 ((∑ σ, permLevels (glueLevels ν' ν'' σ 1) y) * x) =
          (∑ σ, permLevels (glueLevels ν' ν'' σ 1) y) * juxt ν' ν'' f 1 x := by
      intro y
      induction y using split_induction ν' ν'' with
      | h a b =>
        intro x
        have e : ∑ σ, permLevels (glueLevels ν' ν'' σ 1) (leftInj ν' ν'' a * rightInj ν' ν'' b) =
            leftInj ν' ν'' (∑ σ, permLevels σ a) * rightInj ν' ν'' b := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [permLevels_glueLevels]
          congr
          exact rename_id_apply b
        rw [e]
        induction x using split_induction ν' ν'' with
        | h c d =>
          rw [mul_mul_mul_comm, ← map_mul, ← map_mul, juxt_apply_mul, juxt_apply_mul,
            hf _ (hsym a), Module.End.one_apply, Module.End.one_apply, map_mul, map_mul]
          ring
        | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
      | hadd y z hy hz =>
        intro x
        simp only [map_add, Finset.sum_add_distrib, add_mul]
        exact congrArg₂ (· + ·) (hy x) (hz x)
    intro x
    have := h s x
    simp only [hs, Finset.sum_const, Finset.card_univ, smul_mul_assoc, map_nsmul] at this
    exact (smul_right_injective _ Fintype.card_ne_zero) this
  have hr : ∀ x, juxt ν' ν'' 1 g (s * x) = s * juxt ν' ν'' 1 g x := by
    have h : ∀ y : Pol (ν' + ν''), ∀ x,
        juxt ν' ν'' 1 g ((∑ τ, permLevels (glueLevels ν' ν'' 1 τ) y) * x) =
          (∑ τ, permLevels (glueLevels ν' ν'' 1 τ) y) * juxt ν' ν'' 1 g x := by
      intro y
      induction y using split_induction ν' ν'' with
      | h a b =>
        intro x
        have e : ∑ τ, permLevels (glueLevels ν' ν'' 1 τ) (leftInj ν' ν'' a * rightInj ν' ν'' b) =
            leftInj ν' ν'' a * rightInj ν' ν'' (∑ τ, permLevels τ b) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [permLevels_glueLevels]
          congr
          exact rename_id_apply a
        rw [e]
        induction x using split_induction ν' ν'' with
        | h c d =>
          rw [mul_mul_mul_comm, ← map_mul, ← map_mul, juxt_apply_mul, juxt_apply_mul,
            hg _ (hsym b), Module.End.one_apply, Module.End.one_apply, map_mul, map_mul]
          ring
        | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
      | hadd y z hy hz =>
        intro x
        simp only [map_add, Finset.sum_add_distrib, add_mul]
        exact congrArg₂ (· + ·) (hy x) (hz x)
    intro x
    have := h s x
    simp only [hs, Finset.sum_const, Finset.card_univ, smul_mul_assoc, map_nsmul] at this
    exact (smul_right_injective _ Fintype.card_ne_zero) this
  rw [show juxt ν' ν'' f g = juxt ν' ν'' f 1 * juxt ν' ν'' 1 g by
    rw [juxt_mul_juxt, mul_one, one_mul], Module.End.mul_apply, Module.End.mul_apply, hr, hl]

/-- The juxtaposition of operators linear over symmetric polynomials is linear over symmetric
polynomials. -/
theorem juxt_mul_symmetricPart {f : Module.End ℝ (Pol ν')} {g : Module.End ℝ (Pol ν'')}
    (hf : ∀ s ∈ symmetricPart ν', ∀ a, f (s * a) = s * f a)
    (hg : ∀ s ∈ symmetricPart ν'', ∀ b, g (s * b) = s * g b) {s : Pol (ν' + ν'')}
    (hs : s ∈ symmetricPart (ν' + ν'')) (x : Pol (ν' + ν'')) :
    juxt ν' ν'' f g (s * x) = s * juxt ν' ν'' f g x :=
  juxt_mul ν' ν'' hf hg (fun σ τ => hs (glueLevels ν' ν'' σ τ)) x

omit [Fintype I] [LinearOrder I] in
/-- Juxtaposition keeps divisibility by products of polynomials of the two parts. -/
theorem juxt_dvd {f : Module.End ℝ (Pol ν')} {g : Module.End ℝ (Pol ν'')} {d e : Pol ν'}
    {d' e' : Pol ν''} (hf : ∀ a, e ∣ f (d * a)) (hg : ∀ b, e' ∣ g (d' * b))
    (x : Pol (ν' + ν'')) :
    leftInj ν' ν'' e * rightInj ν' ν'' e' ∣
      juxt ν' ν'' f g (leftInj ν' ν'' d * rightInj ν' ν'' d' * x) := by
  induction x using split_induction ν' ν'' with
  | h a b =>
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, juxt_apply_mul]
    exact mul_dvd_mul (map_dvd _ (hf a)) (map_dvd _ (hg b))
  | hadd x y hx hy => rw [mul_add, map_add]; exact dvd_add hx hy

/-- The concatenation of two words. -/
def appendWord (w : Word ν') (w' : Word ν'') : Word (ν' + ν'') :=
  ⟨w.1 ++ w'.1, fun i => by rw [List.count_append, w.2 i, w'.2 i, Pi.add_apply]⟩

/-- The factors of the pairs of a low and a high level in the entry product of a concatenation. -/
noncomputable def crossProduct (C : CartanDatum I) (t : Polynomial (Pol (ν' + ν''))) :
    Polynomial (Pol (ν' + ν'')) :=
  ∏ i : I, ∏ k : I, (∏ r : Fin (ν'' i), ∏ s : Fin (ν' k),
    (t + Polynomial.C (X (levelEquiv ν' ν'' (Sum.inl ⟨k, s⟩)) -
      X (levelEquiv ν' ν'' (Sum.inr ⟨i, r⟩))))) ^ arrows C i k

omit [Fintype I] in
theorem positions_append (w w' : List I) (i : I) :
    (((w ++ w').zipIdx.filter (fun p => p.1 == i)).map Prod.snd) =
      ((w.zipIdx.filter (fun p => p.1 == i)).map Prod.snd) ++
        (((w'.zipIdx.filter (fun p => p.1 == i)).map Prod.snd).map (w.length + ·)) := by
  rw [List.zipIdx_append, List.filter_append, List.map_append, List.map_map]
  congr 1
  rw [zero_add, List.zipIdx_eq_map_add, List.filter_map, List.map_map]
  exact List.map_congr_left fun p _ => by simp [add_comm]

omit [Fintype I] in
theorem length_positions (w : List I) (i : I) :
    ((w.zipIdx.filter (fun p => p.1 == i)).map Prod.snd).length = w.count i := by
  have h : ∀ n, ((w.zipIdx n).filter (fun p => p.1 == i)).length = w.count i := by
    induction w with
    | nil => simp
    | cons a w ih =>
      intro n
      rw [List.zipIdx_cons, List.filter_cons, List.count_cons]
      by_cases h : a == i <;> simp [h, ih]
  rw [List.length_map]
  exact h 0

omit [Fintype I] in
theorem stair_le_count (w : List I) (i k : I) (r : ℕ) : stair w i k r ≤ w.count k :=
  (List.take_sublist _ _).count_le k

omit [Fintype I] in
/-- The staircase of a concatenation at a low level. -/
theorem stair_append_low (w w' : List I) (i k : I) {r : ℕ} (hr : r < w.count i) :
    stair (w ++ w') i k r = stair w i k r := by
  have hl := (length_positions w i).symm ▸ hr
  rw [stair, stair, positions_append, getElem!_pos _ r (by rw [List.length_append]; omega),
    getElem!_pos _ r hl, List.getElem_append_left hl, List.take_append_of_le_length]
  have hm := List.getElem_mem hl
  rw [List.mem_map] at hm
  obtain ⟨p, hp, he⟩ := hm
  rw [← he]
  exact (List.snd_lt_of_mem_zipIdx (List.mem_of_mem_filter hp)).le.trans (by simp)

omit [Fintype I] in
/-- The staircase of a concatenation at a high level. -/
theorem stair_append_high (w w' : List I) (i k : I) {r : ℕ} (hr : r < w'.count i) :
    stair (w ++ w') i k (w.count i + r) = w.count k + stair w' i k r := by
  have hl := (length_positions w' i).symm ▸ hr
  rw [stair, stair, positions_append, getElem!_pos _ (w.count i + r) (by
      simp only [List.length_append, List.length_map]
      have := length_positions w i
      simp only [List.length_map] at this hl
      omega),
    getElem!_pos _ r hl, List.getElem_append_right (by rw [length_positions]; omega),
    List.getElem_map]
  simp only [length_positions, add_tsub_cancel_left, List.take_length_add_append,
    List.count_append]

/-- The entry product of a concatenation. -/
theorem entryProduct_appendWord (C : CartanDatum I) (w : Word ν') (w' : Word ν'') :
    entryProduct C (ν' + ν'') (appendWord ν' ν'' w w') Polynomial.X =
      (entryProduct C ν' w Polynomial.X).map (leftInj ν' ν'').toRingHom *
        (entryProduct C ν'' w' Polynomial.X).map (rightInj ν' ν'').toRingHom *
          crossProduct ν' ν'' C Polynomial.X := by
  simp only [entryProduct, crossProduct, Polynomial.map_prod, Polynomial.map_pow,
    ← Finset.prod_mul_distrib, ← mul_pow]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
  congr 1
  change (∏ r : Fin (ν' i + ν'' i), ∏ s : Fin (ν' k + ν'' k), _) = _
  simp only [Fin.prod_univ_add, Finset.prod_mul_distrib]
  have h1 : ∀ (r : Fin (ν' i)) (s : Fin (ν'' k)),
      ¬ ((Fin.natAdd (ν' k) s : Fin _) : ℕ) <
        stair (appendWord ν' ν'' w w').1 i k ((Fin.castAdd (ν'' i) r : Fin _) : ℕ) := fun r s => by
    simp only [appendWord, Fin.val_natAdd, Fin.val_castAdd]
    rw [stair_append_low _ _ _ _ (by rw [w.2]; exact r.2)]
    have := stair_le_count w.1 i k r
    rw [w.2] at this
    omega
  have h2 : ∀ (r : Fin (ν' i)) (s : Fin (ν' k)),
      ((Fin.castAdd (ν'' k) s : Fin _) : ℕ) <
        stair (appendWord ν' ν'' w w').1 i k ((Fin.castAdd (ν'' i) r : Fin _) : ℕ) ↔
      (s : ℕ) < stair w.1 i k r := fun r s => by
    simp only [appendWord, Fin.val_castAdd]
    rw [stair_append_low _ _ _ _ (by rw [w.2]; exact r.2)]
  have h3 : ∀ (r : Fin (ν'' i)) (s : Fin (ν' k)),
      ((Fin.castAdd (ν'' k) s : Fin _) : ℕ) <
        stair (appendWord ν' ν'' w w').1 i k ((Fin.natAdd (ν' i) r : Fin _) : ℕ) := fun r s => by
    simp only [appendWord, Fin.val_castAdd, Fin.val_natAdd]
    rw [← w.2 i, stair_append_high _ _ _ _ (by rw [w'.2]; exact r.2), w.2]
    omega
  have h4 : ∀ (r : Fin (ν'' i)) (s : Fin (ν'' k)),
      ((Fin.natAdd (ν' k) s : Fin _) : ℕ) <
        stair (appendWord ν' ν'' w w').1 i k ((Fin.natAdd (ν' i) r : Fin _) : ℕ) ↔
      (s : ℕ) < stair w'.1 i k r := fun r s => by
    simp only [appendWord, Fin.val_natAdd]
    rw [← w.2 i, stair_append_high _ _ _ _ (by rw [w'.2]; exact r.2), w.2]
    omega
  simp only [if_neg (h1 _ _), if_pos (h3 _ _), h2, h4,
    apply_ite (Polynomial.map _), Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_one, Finset.prod_const_one]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, leftInj, rightInj, rename_X,
    levelEquiv_inl, levelEquiv_inr]
  ring

end PositivityRoute

end QuantumGroup
