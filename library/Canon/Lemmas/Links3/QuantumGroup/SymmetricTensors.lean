/-
The q-symmetric tensors in coordinates.
-/
import Canon.Lemmas.Links3.QuantumGroup.WordCoordinates
import Canon.Lemmas.QuantumMatrix.SignFunctional
import Canon.Published3.QuantumGroup.SymmetricTensors
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.LinearCombination

/-!
# The `q`-symmetric tensors in coordinates

* `Published3.QSymmetric.mem_iff`: the coordinates of a `q`-symmetric tensor.
* `Published3.QSymmetric.equivSym`: a `q`-symmetric tensor is given by one coordinate for each
  multiset of letters.
-/

open scoped TensorProduct

namespace Published3.QSymmetric

open WordCoordinates

/-- The number of inversions of a word. -/
def inv {α : Type*} [LinearOrder α] {k : ℕ} (w : Fin k → α) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- Exchanging two neighbouring letters in increasing order adds one inversion. -/
theorem inv_comp_swap_of_lt {α : Type*} [LinearOrder α] {k : ℕ} (w : Fin k → α) {u v : Fin k}
    (huv : v.val = u.val + 1) (h : w u < w v) : inv (w ∘ Equiv.swap u v) = inv w + 1 := by
  have hu : u < v := by
    rw [Fin.lt_def]
    omega
  have key : (Finset.univ.filter fun p : Fin k × Fin k =>
        p.1 < p.2 ∧ (w ∘ Equiv.swap u v) p.2 < (w ∘ Equiv.swap u v) p.1) =
      insert (u, v) ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ w p.2 < w p.1).image
        (Prod.map (Equiv.swap u v) (Equiv.swap u v))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      Prod.mk.injEq, Function.comp_apply, Prod.exists, Prod.map_apply]
    constructor
    · rintro ⟨hab, hw⟩
      by_cases hne : a = u ∧ b = v
      · exact Or.inl hne
      · exact Or.inr ⟨Equiv.swap u v a, Equiv.swap u v b,
          ⟨QuantumGroup.swap_lt_swap_of_ne huv hab hne, hw⟩, Equiv.swap_apply_self u v a,
          Equiv.swap_apply_self u v b⟩
    · rintro (⟨rfl, rfl⟩ | ⟨a', b', ⟨hab', hw'⟩, rfl, rfl⟩)
      · exact ⟨hu, by simpa using h⟩
      · have hne : ¬(a' = u ∧ b' = v) := by
          rintro ⟨rfl, rfl⟩
          exact lt_asymm h hw'
        exact ⟨QuantumGroup.swap_lt_swap_of_ne huv hab' hne, by simpa using hw'⟩
  have hnot : (u, v) ∉ (Finset.univ.filter fun p : Fin k × Fin k =>
      p.1 < p.2 ∧ w p.2 < w p.1).image (Prod.map (Equiv.swap u v) (Equiv.swap u v)) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
      Prod.map_apply, Prod.mk.injEq, not_exists, not_and]
    rintro a b ⟨hab, -⟩ ha hb
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at ha
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hb
    rw [ha, hb] at hab
    exact lt_asymm hab hu
  rw [inv, key, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _
    ((Equiv.swap u v).injective.prodMap (Equiv.swap u v).injective)]
  rfl

variable {R : Type*} [CommRing R] {N k : ℕ}

/-- A tensor is `q`-symmetric if and only if exchanging two neighbours in increasing order
multiplies its coordinate by `q`. -/
theorem mem_iff (q : Rˣ) (t : ⨂[R]^k (Fin N → R)) :
    t ∈ qSymmetricTensors q N k ↔ ∀ (i : Fin (k - 1)) (w : Fin k → Fin N),
      w (left i) < w (right i) →
        (wordBasis R N k).repr t (w ∘ Equiv.swap (left i) (right i)) =
          (q : R) * (wordBasis R N k).repr t w := by
  simp only [qSymmetricTensors, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun i => ?_
  rw [← (wordBasis R N k).repr.map_eq_zero_iff, Finsupp.ext_iff]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
    Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, repr_adjacentOperator, Finsupp.zero_apply]
  constructor
  · intro h w hw
    have := h w
    rw [if_neg hw.ne, if_neg hw.not_gt] at this
    linear_combination this
  · intro h w
    rcases lt_trichotomy (w (left i)) (w (right i)) with hw | hw | hw
    · rw [if_neg hw.ne, if_neg hw.not_gt, h w hw]
      ring
    · rw [if_pos hw, sub_self]
    · rw [if_neg hw.ne', if_pos hw]
      have := h (w ∘ Equiv.swap (left i) (right i)) (by simpa using hw)
      rw [comp_swap_swap] at this
      linear_combination -((q⁻¹ : Rˣ) : R) * this -
        (wordBasis R N k).repr t (w ∘ Equiv.swap (left i) (right i)) * q.inv_mul

/-- The coordinates of a `q`-symmetric tensor, divided by `q` to the number of inversions, do not
change when the letters are rearranged. -/
theorem mem_iff_perm (q : Rˣ) (t : ⨂[R]^k (Fin N → R)) :
    t ∈ qSymmetricTensors q N k ↔ ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → Fin N),
      ((q⁻¹ ^ inv (w ∘ σ) : Rˣ) : R) * (wordBasis R N k).repr t (w ∘ σ) =
        ((q⁻¹ ^ inv w : Rˣ) : R) * (wordBasis R N k).repr t w := by
  have hne : ∀ i : Fin (k - 1), (right i : Fin k).val = (left i : Fin k).val + 1 := fun i => rfl
  rw [mem_iff]
  constructor
  · intro ht
    have hlt : ∀ (i : Fin (k - 1)) (w : Fin k → Fin N), w (left i) < w (right i) →
        ((q⁻¹ ^ inv (w ∘ Equiv.swap (left i) (right i)) : Rˣ) : R) *
          (wordBasis R N k).repr t (w ∘ Equiv.swap (left i) (right i)) =
        ((q⁻¹ ^ inv w : Rˣ) : R) * (wordBasis R N k).repr t w := by
      intro i w hw
      rw [ht i w hw, inv_comp_swap_of_lt w (hne i) hw, pow_succ, Units.val_mul, mul_assoc,
        Units.inv_mul_cancel_left]
    have hswap : ∀ (i : Fin (k - 1)) (w : Fin k → Fin N),
        ((q⁻¹ ^ inv (w ∘ Equiv.swap (left i) (right i)) : Rˣ) : R) *
          (wordBasis R N k).repr t (w ∘ Equiv.swap (left i) (right i)) =
        ((q⁻¹ ^ inv w : Rˣ) : R) * (wordBasis R N k).repr t w := by
      intro i w
      rcases lt_trichotomy (w (left i)) (w (right i)) with hw | hw | hw
      · exact hlt i w hw
      · have : w ∘ Equiv.swap (left i) (right i) = w := by
          funext j
          simp only [Function.comp_apply, Equiv.swap_apply_def]
          split_ifs with h3 h4
          · rw [h3, hw]
          · rw [h4, hw]
          · rfl
        rw [this]
      · have := hlt i (w ∘ Equiv.swap (left i) (right i)) (by simpa using hw)
        rw [comp_swap_swap] at this
        exact this.symm
    cases k with
    | zero => exact fun σ w => by rw [Subsingleton.elim (w ∘ σ) w]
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
      | one => exact fun w => rfl
      | mul x y _ _ hx hy => exact fun w => (hy (w ∘ x)).trans (hx w)
  · intro h i w hw
    have := h (Equiv.swap (left i) (right i)) w
    rw [inv_comp_swap_of_lt w (hne i) hw, pow_succ, Units.val_mul, mul_assoc] at this
    have := congrArg (fun x => (q : R) * x) ((Units.isUnit _).mul_left_cancel this)
    simpa using this

/-- The multiset of the letters of a word. -/
def letters (w : Fin k → Fin N) : Sym (Fin N) k :=
  ⟨(List.ofFn w : Multiset (Fin N)), by simp⟩

/-- Two words have the same letters if and only if they are rearrangements of each other. -/
theorem letters_eq_iff (v w : Fin k → Fin N) :
    letters v = letters w ↔ ∃ σ : Equiv.Perm (Fin k), w ∘ σ = v := by
  constructor
  · intro h
    have h1 : (List.ofFn v).Perm (List.ofFn w) := Multiset.coe_eq_coe.1 (congrArg Subtype.val h)
    have h2 : v ∘ Tuple.sort v = w ∘ Tuple.sort w := List.ofFn_injective
      ((((Tuple.sort v).ofFn_comp_perm v).trans
        (h1.trans ((Tuple.sort w).ofFn_comp_perm w).symm)).eq_of_pairwise'
          (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
          (Tuple.monotone_sort w).sortedLE_ofFn.pairwise)
    refine ⟨(Tuple.sort v)⁻¹.trans (Tuple.sort w), ?_⟩
    funext j
    have := congrFun h2 ((Tuple.sort v)⁻¹ j)
    simpa using this.symm
  · rintro ⟨σ, rfl⟩
    exact Subtype.ext (Multiset.coe_eq_coe.2 (σ.ofFn_comp_perm w))

/-- Every multiset of letters comes from a word. -/
theorem letters_surjective : Function.Surjective (letters : (Fin k → Fin N) → Sym (Fin N) k) := by
  rintro ⟨s, hs⟩
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  obtain rfl : l.length = k := hs
  exact ⟨l.get, Subtype.ext (congrArg (fun l : List (Fin N) => (l : Multiset (Fin N)))
    (List.ofFn_get l))⟩

/-- The tensor whose coordinate at a word is `q` to the number of inversions times the value of a
function of its letters. -/
noncomputable def ofSym (q : Rˣ) (N k : ℕ) : (Sym (Fin N) k → R) →ₗ[R] ⨂[R]^k (Fin N → R) :=
  (wordBasis R N k).equivFun.symm.toLinearMap ∘ₗ
    LinearMap.pi fun w => ((q ^ inv w : Rˣ) : R) • LinearMap.proj (letters w)

/-- The coordinates of this tensor. -/
theorem repr_ofSym (q : Rˣ) (f : Sym (Fin N) k → R) (w : Fin k → Fin N) :
    (wordBasis R N k).repr (ofSym q N k f) w = ((q ^ inv w : Rˣ) : R) * f (letters w) := by
  rw [← Module.Basis.equivFun_apply, ofSym, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

/-- These are the `q`-symmetric tensors. -/
theorem range_ofSym (q : Rˣ) (N k : ℕ) :
    LinearMap.range (ofSym q N k) = qSymmetricTensors q N k := by
  ext t
  rw [mem_iff_perm, LinearMap.mem_range]
  constructor
  · rintro ⟨f, rfl⟩ σ w
    rw [repr_ofSym, repr_ofSym, (letters_eq_iff (w ∘ σ) w).2 ⟨σ, rfl⟩, inv_pow, inv_pow,
      Units.inv_mul_cancel_left, Units.inv_mul_cancel_left]
  · intro h
    refine ⟨fun s => ((q⁻¹ ^ inv (letters_surjective s).choose : Rˣ) : R) *
      (wordBasis R N k).repr t (letters_surjective s).choose,
      (wordBasis R N k).ext_elem fun w => ?_⟩
    obtain ⟨σ, hσ⟩ := (letters_eq_iff _ w).1 (letters_surjective (letters w)).choose_spec
    rw [repr_ofSym, ← hσ, h σ w, inv_pow, Units.mul_inv_cancel_left]

/-- A function of the letters is determined by its tensor. -/
theorem ofSym_injective (q : Rˣ) (N k : ℕ) : Function.Injective (ofSym q N k) := by
  intro f g h
  funext s
  obtain ⟨w, rfl⟩ := letters_surjective s
  have := congrArg (fun t => (wordBasis R N k).repr t w) h
  simp only [repr_ofSym] at this
  exact (Units.isUnit _).mul_left_cancel this

/-- A `q`-symmetric tensor is given by one coordinate for each multiset of letters. -/
noncomputable def equivSym (q : Rˣ) (N k : ℕ) :
    (Sym (Fin N) k → R) ≃ₗ[R] qSymmetricTensors q N k :=
  (LinearEquiv.ofInjective _ (ofSym_injective q N k)).trans (LinearEquiv.ofEq _ _ (range_ofSym q N k))

/-- The coordinates of the `q`-symmetrised tensor of a word. -/
theorem repr_qSymmetrisedTensor (q : Rˣ) (w v : Fin k → Fin N) :
    (wordBasis R N k).repr (qSymmetrisedTensor q w) v =
      if letters v = letters w then (q : R) ^ inv v else 0 := by
  have hb : ∀ v : Fin k → Fin N,
      (PiTensorProduct.tprod R fun j => Pi.single (v j) (1 : R)) = wordBasis R N k v := fun v => by
    simp [wordBasis]
  simp only [qSymmetrisedTensor, hb, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_image, Finset.mem_univ, true_and,
    letters_eq_iff]
  rfl

/-- The `q`-symmetrised tensors of words are the tensors of the multisets of letters. -/
theorem qSymmetrisedTensor_eq [DecidableEq (Sym (Fin N) k)] (q : Rˣ) (w : Fin k → Fin N) :
    qSymmetrisedTensor q w = ofSym q N k (Pi.single (letters w) 1) := by
  refine (wordBasis R N k).ext_elem fun v => ?_
  rw [repr_qSymmetrisedTensor, repr_ofSym, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp

end Published3.QSymmetric
