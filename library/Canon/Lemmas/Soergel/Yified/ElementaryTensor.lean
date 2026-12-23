import Canon.Soergel.TwistedAction

/-!
# The second higher homotopy on a tensor product of elementary actions

A twisted action is elementary if its higher homotopies vanish, as for the complexes of crossings.
On a tensor product of elementary actions `u 2` is the sum over the pairs of factors of the
products of their homotopies `ξ`, the index carried along by the permutations of the factors in
between. It is stated for three factors, in both bracketings, as a recursion for words, and in
closed form for any number of factors.

## Main results

* `Soergel.TwistedAction.u_two_tensor_tensor`, `u_two_tensor_tensor'`: three factors.
* `Soergel.TwistedAction.word_u_two_cons`: the words of crossings.
* `Soergel.TwistedAction.Elementary.u_two_eq`: any number of factors, in particular every word.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}
  {σ τ ρ : Equiv.Perm (Fin n)}

/-- The value of `u 2` of a tensor product on a pure tensor. -/
theorem tensor_u_two_tmul (S : TwistedAction M σ) (T : TwistedAction N τ) (m : M.carrier)
    (m' : N.carrier) :
    (S.tensor T).u 2 (tmul M N m m') = tmul M N (S.u 2 m) m' + tmul M N m (T.u 2 m') +
      ∑ i, tmul M N (S.ξ i (M.sign m)) (T.ξ (σ i) m') := by
  simp only [tensor_u _ _ le_top, tensorHigher, LinearMap.add_apply, LinearMap.sum_apply,
    hThree_two, one_mul]
  rfl

/-- On three elementary factors bracketed from the right `u 2` is the sum over the three pairs of
factors of the products of their homotopies. -/
theorem u_two_tensor_tensor (S : TwistedAction M σ) (T : TwistedAction N τ)
    (U : TwistedAction P ρ) (hS : S.u 2 = 0) (hT : T.u 2 = 0) (hU : U.u 2 = 0) (m : M.carrier)
    (m' : N.carrier) (p : P.carrier) :
    (S.tensor (T.tensor U)).u 2 (tmul M (N.tensor P) m (tmul N P m' p)) =
      (∑ j, tmul M (N.tensor P) m (tmul N P (T.ξ j (N.sign m')) (U.ξ (τ j) p))) +
      (∑ j, tmul M (N.tensor P) (S.ξ j (M.sign m)) (tmul N P (T.ξ (σ j) m') p)) +
      ∑ j, tmul M (N.tensor P) (S.ξ j (M.sign m)) (tmul N P (N.sign m') (U.ξ (τ (σ j)) p)) := by
  rw [tensor_u_two_tmul, tensor_u_two_tmul, hS, hT, hU]
  simp only [LinearMap.zero_apply, BimoduleComplex.zero_tmul, BimoduleComplex.tmul_zero, zero_add]
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · exact map_sum (tmulₗ M (N.tensor P) m) _ _
  · exact (congrArg _ (show (T.tensor U).ξ (σ j) (tmul N P m' p) =
      tmul N P (T.ξ (σ j) m') p + tmul N P (N.sign m') (U.ξ (τ (σ j)) p) from rfl)).trans
      (BimoduleComplex.tmul_add _ _ _ _ _)

/-- On three elementary factors bracketed from the left `u 2` is given by the same sums. -/
theorem u_two_tensor_tensor' (S : TwistedAction M σ) (T : TwistedAction N τ)
    (U : TwistedAction P ρ) (hS : S.u 2 = 0) (hT : T.u 2 = 0) (hU : U.u 2 = 0) (m : M.carrier)
    (m' : N.carrier) (p : P.carrier) :
    assocEquiv M N P (((S.tensor T).tensor U).u 2 (tmul (M.tensor N) P (tmul M N m m') p)) =
      (∑ j, tmul M (N.tensor P) m (tmul N P (T.ξ j (N.sign m')) (U.ξ (τ j) p))) +
      (∑ j, tmul M (N.tensor P) (S.ξ j (M.sign m)) (tmul N P (T.ξ (σ j) m') p)) +
      ∑ j, tmul M (N.tensor P) (S.ξ j (M.sign m)) (tmul N P (N.sign m') (U.ξ (τ (σ j)) p)) := by
  rw [tensor_u_two_tmul, tensor_u_two_tmul, hS, hT, hU]
  simp only [LinearMap.zero_apply, BimoduleComplex.zero_tmul, BimoduleComplex.tmul_zero, zero_add,
    add_zero, map_add, tensor_sign_tmul]
  rw [show tmul (M.tensor N) P (∑ i, tmul M N (S.ξ i (M.sign m)) (T.ξ (σ i) m')) p =
      ∑ i, tmul (M.tensor N) P (tmul M N (S.ξ i (M.sign m)) (T.ξ (σ i) m')) p from
    map_sum ((tmulₗ (M.tensor N) P).flip p) _ _]
  simp only [map_sum, assocEquiv_tmul]
  have hξ : ∀ j, (S.tensor T).ξ j (tmul M N (M.sign m) (N.sign m')) =
      tmul M N (S.ξ j (M.sign m)) (N.sign m') + tmul M N m (T.ξ (σ j) (N.sign m')) := fun j => by
    refine Eq.trans (show _ = tmul M N (S.ξ j (M.sign m)) (N.sign m') +
      tmul M N (M.sign (M.sign m)) (T.ξ (σ j) (N.sign m')) from rfl) ?_
    rw [sign_sign_apply]
  simp only [hξ, BimoduleComplex.add_tmul, map_add, assocEquiv_tmul, Finset.sum_add_distrib,
    Equiv.Perm.mul_apply]
  rw [Equiv.sum_comp σ fun j => tmul M (N.tensor P) m (tmul N P (T.ξ j (N.sign m')) (U.ξ (τ j) p))]
  abel

/-- For a word of crossings `u 2` pairs the homotopies of each letter with those of the letters
after it. -/
theorem word_u_two_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (m : (if a.2 then positiveEH k n a.1 else negativeEH k n a.1).carrier)
    (t : (rouquierEH k n w).carrier) :
    (TwistedAction.word k n (a :: w)).u 2 (tmul _ _ m t) =
      tmul _ _ m ((TwistedAction.word k n w).u 2 t) +
        ∑ i, tmul _ _ ((TwistedAction.letter k n a).ξ i
          ((if a.2 then positiveEH k n a.1 else negativeEH k n a.1).sign m))
          ((TwistedAction.word k n w).ξ (Braid.BraidGroup.adjSwap n a.1 i) t) := by
  refine (tensor_u_two_tmul (TwistedAction.letter k n a) (TwistedAction.word k n w) m t).trans ?_
  rw [show (TwistedAction.letter k n a).u 2 = 0 by rcases a with ⟨i, _ | _⟩ <;> rfl]
  simp only [LinearMap.zero_apply, BimoduleComplex.zero_tmul, zero_add]

/-- A tensor product of elementary factors, bracketed from the right. -/
inductive Elementary : ∀ {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)},
    TwistedAction M σ → Type 1
  | nil : Elementary (TwistedAction.regular k n)
  | cons {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)} (S : TwistedAction M σ)
      (hS : S.u 2 = 0) {T : TwistedAction N τ} : Elementary T → Elementary (S.tensor T)

namespace Elementary

/-- The number of factors. -/
def length : ∀ {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {T : TwistedAction M σ},
    Elementary T → ℕ
  | _, _, _, .nil => 0
  | _, _, _, .cons _ _ c => c.length + 1

theorem tensorLeftEnd_mem_leftCentralizer (f : M.rightCentralizer)
    (hf : (f : Module.End k M.carrier) ∈ M.leftCentralizer) :
    tensorLeftEnd M N f ∈ (M.tensor N).leftCentralizer :=
  mem_leftCentralizer.mpr fun i => tensor_ext M N fun m m' => by
    have h := LinearMap.congr_fun (mem_leftCentralizer.mp hf i).eq m
    simp only [Module.End.mul_apply] at h
    change tmul M N ((f : Module.End k M.carrier) (M.xl i m)) m' =
      tmul M N (M.xl i ((f : Module.End k M.carrier) m)) m'
    rw [h]

theorem tensorRightEnd_mem_leftCentralizer (g : N.leftCentralizer) :
    tensorRightEnd M N g ∈ (M.tensor N).leftCentralizer :=
  mem_leftCentralizer.mpr fun _ => tensor_ext M N fun _ _ => rfl

/-- The homotopy `ξ` of the `m`-th factor at the strand that enters the first factor as `i`, with
the sign of the degrees of the factors before it. -/
def factorHomotopy : ∀ {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {T : TwistedAction M σ},
    Elementary T → ℕ → Fin n → M.leftCentralizer
  | _, _, _, .nil, _, _ => 0
  | _, _, _, .cons (M := M) (N := N) S _ _, 0, i =>
    ⟨tensorLeftEnd M N ⟨S.ξ i, xi_mem_rightCentralizer S.isTwistedAction i⟩,
      tensorLeftEnd_mem_leftCentralizer _ (xi_mem_leftCentralizer S.isTwistedAction i)⟩
  | _, _, _, .cons (M := M) (N := N) (σ := σ) _ _ c, m + 1, i =>
    ⟨tensorSign M N * tensorRightEnd M N (c.factorHomotopy m (σ i)),
      mul_mem (tensorLeftEnd_mem_leftCentralizer _
          (mem_leftCentralizer.mpr M.sign_comp_xl))
        (tensorRightEnd_mem_leftCentralizer _)⟩

/-- The homotopies of the product are the sums of those of the factors. -/
theorem xi_eq {T : TwistedAction M σ} (c : Elementary T) (i : Fin n) :
    T.ξ i = ∑ m ∈ Finset.range c.length,
      ((c.factorHomotopy m i : M.leftCentralizer) : Module.End k M.carrier) := by
  induction c generalizing i with
  | nil => rfl
  | @cons M N σ τ S hS T c ih =>
    rw [length, Finset.sum_range_succ', add_comm]
    refine Eq.trans (congrArg (_ + ·) (congrArg (tensorSign M N * ·)
      ((congrArg (tensorRightEnd M N) (Subtype.ext ((ih (σ i)).trans
        (AddSubmonoidClass.coe_finsetSum _ _).symm))).trans (map_sum _ _ _)))) ?_
    rw [Finset.mul_sum]
    rfl

/-- For any number of elementary factors `u 2` is the sum over the strands and the pairs of factors
`m < l` of the composite of the homotopies of the two factors at that strand. -/
theorem u_two_eq {T : TwistedAction M σ} (c : Elementary T) :
    T.u 2 = ∑ i, ∑ l ∈ Finset.range c.length, ∑ m ∈ Finset.range l,
      ((c.factorHomotopy m i * c.factorHomotopy l i : M.leftCentralizer) :
        Module.End k M.carrier) := by
  induction c with
  | nil => simp [TwistedAction.regular, length]
  | @cons M N σ τ S hS T c ih =>
    have hs : tensorSign M N * tensorSign M N = 1 := by
      rw [tensorSign, ← map_mul]
      exact (congrArg _ (Subtype.ext M.sign_mul_sign)).trans (map_one _)
    have hR : ∀ a b : N.leftCentralizer,
        tensorSign M N * tensorRightEnd M N a * (tensorSign M N * tensorRightEnd M N b) =
          tensorRightEnd M N (a * b) := fun a b => by
      have hc : Commute (tensorSign M N) (tensorRightEnd M N a) :=
        commute_tensorLeftEnd_tensorRightEnd M N _ a
      rw [hc.symm.mul_mul_mul_comm, hs, one_mul, map_mul]
    have h0 : tensorLeftEnd M N ⟨S.u 2, u_mem_rightCentralizer S.isTwistedAction 2⟩ = 0 :=
      (congrArg _ (Subtype.ext hS)).trans (map_zero _)
    have hU : (⟨T.u 2, u_mem_leftCentralizer T.isTwistedAction 2⟩ : N.leftCentralizer) =
        ∑ i, ∑ l ∈ Finset.range c.length, ∑ m ∈ Finset.range l,
          c.factorHomotopy m i * c.factorHomotopy l i :=
      Subtype.ext (ih.trans (by simp [AddSubmonoidClass.coe_finsetSum]))
    have hξ : ∀ i, (⟨T.ξ i, xi_mem_leftCentralizer T.isTwistedAction i⟩ : N.leftCentralizer) =
        ∑ l ∈ Finset.range c.length, c.factorHomotopy l i := fun i =>
      Subtype.ext ((c.xi_eq i).trans (AddSubmonoidClass.coe_finsetSum _ _).symm)
    refine (tensor_u S T le_top).trans ?_
    rw [tensorHigher, h0, zero_add, hU, ← Equiv.sum_comp σ, map_sum]
    simp only [hThree_two, one_mul, hξ, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [length, Finset.sum_range_succ', Finset.sum_range_zero, add_zero]
    simp only [Finset.sum_range_succ', Finset.sum_add_distrib]
    simp only [factorHomotopy, MulMemClass.coe_mul, hR]

/-- Every word of crossings is such a product. -/
def ofWord : ∀ w : List (Fin (n - 1) × Bool), Elementary (TwistedAction.word k n w)
  | [] => .nil
  | (i, true) :: w => .cons (TwistedAction.positive k n i) rfl (ofWord w)
  | (i, false) :: w => .cons (TwistedAction.negative k n i) rfl (ofWord w)

theorem length_ofWord : ∀ w : List (Fin (n - 1) × Bool), (ofWord (k := k) w).length = w.length
  | [] => rfl
  | (_, true) :: w => congrArg (· + 1) (length_ofWord w)
  | (_, false) :: w => congrArg (· + 1) (length_ofWord w)

end Elementary

end TwistedAction

end Soergel
