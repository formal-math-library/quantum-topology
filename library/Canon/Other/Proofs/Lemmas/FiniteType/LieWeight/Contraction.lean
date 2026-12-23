import Canon.Other.Proofs.FiniteType.LieWeightSystem.Contraction

/-!
# Properties of super contractions

The contraction along a chord word does not depend on the homogeneous basis, on the names of the
chords or, for a trace form, on the starting point of the word.
-/

namespace Canon.FiniteType

open Module

variable {R : Type*} [CommRing R]

theorem koszulSign_comm (i j : ZMod 2) : koszulSign R i j = koszulSign R j i := by
  rw [koszulSign, koszulSign, mul_comm]

@[simp] theorem koszulSign_zero_left (i : ZMod 2) : koszulSign R 0 i = 1 := by
  simp [koszulSign]

@[simp] theorem koszulSign_zero_right (i : ZMod 2) : koszulSign R i 0 = 1 := by
  simp [koszulSign]

@[simp] theorem koszulSign_one_one : koszulSign R 1 1 = -1 := by
  simp [koszulSign, ZMod.val_one]

theorem koszulSign_mul_self (i j : ZMod 2) : koszulSign R i j * koszulSign R i j = 1 := by
  rw [koszulSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem zmod_two_eq (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i; decide

namespace SuperGrading

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (G : SuperGrading K V)

theorem eq_zero_of_mem {i j : ZMod 2} (hij : i ≠ j) {x : V} (hi : x ∈ G.part i)
    (hj : x ∈ G.part j) : x = 0 := by
  rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq j with rfl | rfl
  · exact absurd rfl hij
  · exact Submodule.disjoint_def.1 G.isCompl.disjoint x hi hj
  · exact Submodule.disjoint_def.1 G.isCompl.disjoint x hj hi
  · exact absurd rfl hij

/-- A vector is the sum of an even and an odd one. -/
theorem exists_add_eq (v : V) : ∃ a ∈ G.part 0, ∃ b ∈ G.part 1, a + b = v :=
  Submodule.mem_sup.1 (G.isCompl.sup_eq_top ▸ Submodule.mem_top)

theorem parityOperator_apply_mem {i : ZMod 2} {x : V} (hx : x ∈ G.part i) :
    G.parityOperator x = koszulSign K i i • x := by
  rcases zmod_two_eq i with rfl | rfl
  · have h₀ : (G.part 0).projection (G.part 1) G.isCompl x = x :=
      Submodule.projection_apply_left G.isCompl ⟨x, hx⟩
    have h₁ : (G.part 1).projection (G.part 0) G.isCompl.symm x = 0 :=
      Submodule.projection_apply_right G.isCompl.symm ⟨x, hx⟩
    simp [parityOperator, h₀, h₁]
  · have h₀ : (G.part 1).projection (G.part 0) G.isCompl.symm x = x :=
      Submodule.projection_apply_left G.isCompl.symm ⟨x, hx⟩
    have h₁ : (G.part 0).projection (G.part 1) G.isCompl x = 0 :=
      Submodule.projection_apply_right G.isCompl ⟨x, hx⟩
    simp [parityOperator, h₀, h₁]

theorem linearMap_ext {W : Type*} [AddCommGroup W] [Module K W] {f g : V →ₗ[K] W}
    (h : ∀ i, ∀ v ∈ G.part i, f v = g v) : f = g := by
  ext v
  rw [← Submodule.projection_add_projection_eq_self G.isCompl v, map_add, map_add,
    h 0 _ (Submodule.projection_apply_mem _ _), h 1 _ (Submodule.projection_apply_mem _ _)]

theorem parityOperator_mul {a : ZMod 2} {f : Module.End K V} (hf : f ∈ G.endPart a) :
    G.parityOperator * f = koszulSign K a a • (f * G.parityOperator) := by
  refine G.linearMap_ext fun i v hv => ?_
  rw [Module.End.mul_apply, G.parityOperator_apply_mem (hf i v hv), LinearMap.smul_apply,
    Module.End.mul_apply, G.parityOperator_apply_mem hv, map_smul, smul_smul]
  rcases zmod_two_eq i with rfl | rfl <;> rcases zmod_two_eq a with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The supertrace is cyclic up to sign. -/
theorem supertrace_mul_comm [FiniteDimensional K V] {a : ZMod 2} {f : Module.End K V}
    (hf : f ∈ G.endPart a) (h : Module.End K V) :
    G.supertrace (f * h) = koszulSign K a a * G.supertrace (h * f) := by
  simp only [supertrace, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
  rw [← mul_assoc, G.parityOperator_mul hf, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc,
    LinearMap.trace_mul_comm K f, mul_assoc]

end SuperGrading

/-- The vectors of `b` are homogeneous, of the parities `p`. -/
def IsHomogeneousBasis {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G : SuperGrading K V) (b : Basis I K V) (p : I → ZMod 2) : Prop :=
  ∀ i, b i ∈ G.part (p i)

theorem SuperGrading.isHomogeneousBasis_homogeneousBasis {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (G : SuperGrading K V) :
    IsHomogeneousBasis G G.homogeneousBasis G.homogeneousParity := by
  rintro (i | i) <;>
    simp [SuperGrading.homogeneousBasis, SuperGrading.homogeneousParity]

/-- A form at a vector and a basis vector, through the matrix of the form. -/
theorem bilin_apply_basis {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
    [DecidableEq I] (b : Basis I K V) (B : LinearMap.BilinForm K V) (u : V) (c : I) :
    B u (b c) = ∑ z, b.repr u z * LinearMap.BilinForm.toMatrix b B z c := by
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.BilinForm.toMatrix_apply]

namespace IsHomogeneousBasis

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] {G : SuperGrading K V}
  {b : Basis I K V} {p : I → ZMod 2}

/-- A homogeneous vector has no coordinates at basis vectors of the other parity. -/
theorem repr_eq_zero (hb : IsHomogeneousBasis G b p) {k : ZMod 2} {x : V} (hx : x ∈ G.part k)
    {j : I} (hj : p j ≠ k) : b.repr x j = 0 := by
  classical
  set u := Finsupp.linearCombination K b ((b.repr x).filter fun t => p t = k) with hu_def
  set v := Finsupp.linearCombination K b ((b.repr x).filter fun t => ¬ p t = k) with hv_def
  have huv : u + v = x := by
    rw [hu_def, hv_def, ← map_add, Finsupp.filter_add_filter_not, b.linearCombination_repr]
  have hu : u ∈ G.part k := by
    rw [hu_def, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
    simp only [Finsupp.support_filter, Finset.mem_filter] at ht
    exact ht.2 ▸ hb t
  have hv : v ∈ G.part (k + 1) := by
    rw [hv_def, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
    simp only [Finsupp.support_filter, Finset.mem_filter] at ht
    have : p t = k + 1 := by
      rcases zmod_two_eq (p t) with h | h <;> rcases zmod_two_eq k with h' | h' <;>
        rw [h, h'] at ht ⊢ <;> simp_all <;> rfl
    exact this ▸ hb t
  have hv' : v ∈ G.part k := by
    rw [eq_sub_of_add_eq' huv]
    exact sub_mem hx hu
  have hne : k + 1 ≠ k := by
    rcases zmod_two_eq k with rfl | rfl <;> decide
  have h0 : v = 0 := G.eq_zero_of_mem hne hv hv'
  have := congrArg (fun y => b.repr y j) h0
  simpa [hv_def, hj] using this

/-- The parity operator multiplies the coordinates in a homogeneous basis by the parity signs. -/
theorem repr_parityOperator (hb : IsHomogeneousBasis G b p) (x : V) (k : I) :
    b.repr (G.parityOperator x) k = koszulSign K (p k) (p k) * b.repr x k := by
  classical
  refine LinearMap.congr_fun (f := b.coord k ∘ₗ G.parityOperator)
    (g := koszulSign K (p k) (p k) • b.coord k) (b.ext fun j => ?_) x
  rw [LinearMap.comp_apply, G.parityOperator_apply_mem (hb j), map_smul]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · simp [Finsupp.single_eq_of_ne' hjk]

/-- The supertrace in a homogeneous basis is the sum of the diagonal entries with parity signs. -/
theorem supertrace_eq_sum [Fintype I] [FiniteDimensional K V] (hb : IsHomogeneousBasis G b p)
    (f : Module.End K V) :
    G.supertrace f = ∑ k, koszulSign K (p k) (p k) * b.repr (f (b k)) k := by
  classical
  rw [SuperGrading.supertrace, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply, hb.repr_parityOperator]

variable [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm K V}

theorem toMatrix_eq_zero (hb : IsHomogeneousBasis G b p)
    (hB : ∀ ⦃i j : ZMod 2⦄, i ≠ j → ∀ x ∈ G.part i, ∀ y ∈ G.part j, B x y = 0)
    {j k : I} (h : p j ≠ p k) : LinearMap.BilinForm.toMatrix b B j k = 0 := by
  rw [LinearMap.BilinForm.toMatrix_apply]
  exact hB h _ (hb j) _ (hb k)

theorem inv_toMatrix_eq_zero (hb : IsHomogeneousBasis G b p) (hn : B.Nondegenerate)
    (hB : ∀ ⦃i j : ZMod 2⦄, i ≠ j → ∀ x ∈ G.part i, ∀ y ∈ G.part j, B x y = 0)
    {j k : I} (h : p j ≠ p k) : (LinearMap.BilinForm.toMatrix b B)⁻¹ j k = 0 := by
  set M := LinearMap.BilinForm.toMatrix b B with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hn)
  set D : Matrix I I K := Matrix.diagonal fun t => if p t = 0 then 1 else 0 with hD
  have hc : M * D = D * M := by
    ext s t
    rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hst : p s = p t
    · rw [hst, mul_comm]
    · simp [hM, hb.toMatrix_eq_zero hB hst]
  have hc' : M⁻¹ * D = D * M⁻¹ := by
    calc M⁻¹ * D = M⁻¹ * (D * M) * M⁻¹ := by
          rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
      _ = M⁻¹ * (M * D) * M⁻¹ := by rw [hc]
      _ = D * M⁻¹ := by rw [← mul_assoc M⁻¹, Matrix.nonsing_inv_mul _ hu, one_mul]
  have := congrFun₂ hc' j k
  rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  rcases zmod_two_eq (p j) with hj | hj <;> rcases zmod_two_eq (p k) with hk | hk <;>
    simp_all

theorem inv_toMatrix_comm (hb : IsHomogeneousBasis G b p) (hn : B.Nondegenerate)
    (hB : ∀ ⦃i j : ZMod 2⦄, i ≠ j → ∀ x ∈ G.part i, ∀ y ∈ G.part j, B x y = 0)
    (hs : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ G.part i, ∀ y ∈ G.part j,
      B x y = koszulSign K i j * B y x) (j k : I) :
    (LinearMap.BilinForm.toMatrix b B)⁻¹ j k =
      koszulSign K (p j) (p k) * (LinearMap.BilinForm.toMatrix b B)⁻¹ k j := by
  set M := LinearMap.BilinForm.toMatrix b B with hM
  set D : Matrix I I K := Matrix.diagonal fun t => koszulSign K (p t) (p t) with hD
  have hD2 : D * D = 1 := by
    simp [hD, koszulSign_mul_self]
  have hT : M.transpose = M * D := by
    ext s t
    rw [hD, Matrix.mul_diagonal, Matrix.transpose_apply, hM, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply]
    by_cases hst : p s = p t
    · rw [hs _ (hb t) _ (hb s), hst, mul_comm]
    · rw [hB (Ne.symm hst) _ (hb t) _ (hb s), hB hst _ (hb s) _ (hb t), zero_mul]
  have h' : M⁻¹.transpose = D * M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hT, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hD2]
  have h'' := congrFun₂ h' k j
  rw [Matrix.transpose_apply, hD, Matrix.diagonal_mul] at h''
  by_cases hjk : p j = p k
  · rw [h'', hjk]
  · rw [hb.inv_toMatrix_eq_zero hn hB hjk, hb.inv_toMatrix_eq_zero hn hB (Ne.symm hjk), mul_zero]

end IsHomogeneousBasis

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {m : ℕ}

@[simp] theorem mem_chordEnds {w : Fin m → α} {q : Fin m × Fin m} :
    q ∈ chordEnds w ↔ q.1 < q.2 ∧ w q.1 = w q.2 := by
  simp [chordEnds]

@[simp] theorem mem_chordCrossings {w : Fin m → α} {r : (Fin m × Fin m) × (Fin m × Fin m)} :
    r ∈ chordCrossings w ↔ (r.1 ∈ chordEnds w ∧ r.2 ∈ chordEnds w) ∧
      r.1.1 < r.2.1 ∧ r.2.1 < r.1.2 ∧ r.1.2 < r.2.2 := by
  simp [chordCrossings]

/-- Every letter of the word occurs at exactly two positions. -/
def IsChordWord (w : Fin m → α) : Prop :=
  ∀ k, ∃! k', k' ≠ k ∧ w k' = w k

theorem isChordWord_get {l : List α} (h : ∀ a ∈ l, l.count a = 2) : IsChordWord l.get := by
  intro k
  have hc : (Finset.univ.filter fun j => l.get j = l.get k).card = 2 := by
    rw [← h _ (l.get_mem k)]
    have h1 : (Finset.univ : Finset (Fin l.length)).val.map l.get = (l : Multiset α) := by
      rw [Fin.univ_val_map, List.ofFn_get]
    rw [← Multiset.coe_count, ← h1, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => eq_comm)
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1 hc
  have hk : k = x ∨ k = y := by
    simpa [he] using Finset.ext_iff.1 he k
  have hmem : ∀ j, l.get j = l.get k ↔ j = x ∨ j = y := fun j => by
    simpa using Finset.ext_iff.1 he j
  rcases hk with rfl | rfl
  · exact ⟨y, ⟨hxy.symm, (hmem y).2 (.inr rfl)⟩, fun j hj =>
      ((hmem j).1 hj.2).resolve_left hj.1⟩
  · exact ⟨x, ⟨hxy, (hmem x).2 (.inl rfl)⟩, fun j hj =>
      ((hmem j).1 hj.2).resolve_right hj.1⟩

theorem IsChordWord.bijective {w : Fin m → α} (h : IsChordWord w) :
    Function.Bijective (fun x : {q // q ∈ chordEnds w} × Bool =>
      if x.2 then x.1.1.2 else x.1.1.1) := by
  constructor
  · rintro ⟨⟨⟨a, c⟩, hq⟩, u⟩ ⟨⟨⟨a', c'⟩, hq'⟩, u'⟩ he
    simp only [mem_chordEnds] at hq hq'
    obtain ⟨_, _, huniq⟩ := h (if u then c else a)
    cases u <;> cases u' <;>
      simp only [Bool.false_eq_true, if_false, if_true] at he huniq <;> subst he
    · obtain rfl : c = c' := (huniq c ⟨hq.1.ne', hq.2.symm⟩).trans
        (huniq c' ⟨hq'.1.ne', hq'.2.symm⟩).symm
      rfl
    · have := (huniq c ⟨hq.1.ne', hq.2.symm⟩).trans (huniq a' ⟨hq'.1.ne, hq'.2⟩).symm
      exact absurd (this ▸ hq.1) (not_lt.2 hq'.1.le)
    · have := (huniq a ⟨hq.1.ne, hq.2⟩).trans (huniq c' ⟨hq'.1.ne', hq'.2.symm⟩).symm
      exact absurd (this ▸ hq.1) (not_lt.2 hq'.1.le)
    · obtain rfl : a = a' := (huniq a ⟨hq.1.ne, hq.2⟩).trans
        (huniq a' ⟨hq'.1.ne, hq'.2⟩).symm
      rfl
  · intro k
    obtain ⟨k', ⟨hne, hw⟩, _⟩ := h k
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨(⟨(k', k), mem_chordEnds.2 ⟨hlt, hw⟩⟩, true), rfl⟩
    · exact ⟨(⟨(k, k'), mem_chordEnds.2 ⟨hlt, hw.symm⟩⟩, false), rfl⟩

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- A change of basis transforms the inverse Gram matrix as a tensor of two vectors. -/
theorem inv_toMatrix_change {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (b : Basis I K L) (b' : Basis J K L) {B : LinearMap.BilinForm K L} (hn : B.Nondegenerate) :
    (LinearMap.BilinForm.toMatrix b' B)⁻¹ =
      b'.toMatrix b * (LinearMap.BilinForm.toMatrix b B)⁻¹ * (b'.toMatrix b).transpose := by
  have hu : IsUnit (LinearMap.BilinForm.toMatrix b B).det := isUnit_iff_ne_zero.2
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hn)
  set P := b'.toMatrix b
  set M := LinearMap.BilinForm.toMatrix b B with hM
  set M' := LinearMap.BilinForm.toMatrix b' B with hM'
  have hMM : P.transpose * M' * P = M :=
    LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b' b B
  have hPQ : P * b.toMatrix b' = 1 := b'.toMatrix_mul_toMatrix_flip b
  refine Matrix.inv_eq_left_inv ?_
  calc P * M⁻¹ * P.transpose * M'
      = P * M⁻¹ * P.transpose * M' * (P * b.toMatrix b') := by rw [hPQ, Matrix.mul_one]
    _ = P * (M⁻¹ * (P.transpose * M' * P)) * b.toMatrix b' := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hMM, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, hPQ]

/-- A weighted sum along a chord word transforms as a tensor: a parity-preserving matrix `U` moves
from the labels at the positions onto the pairing matrix at the chords, over any coefficient
ring. -/
theorem sum_chordWord_mul_congr {A : Type*} [CommRing A] {I J : Type*} [Fintype I]
    [Fintype J] {p : I → ZMod 2} {p' : J → ZMod 2} {w : Fin m → α} (hw : IsChordWord w)
    {U : Matrix J I A} (hU : ∀ j i, p' j ≠ p i → U j i = 0) (C : Matrix I I A)
    (F : (Fin m → J) → A) :
    ∑ i : Fin m → I, crossingSign A w (p ∘ i) * (∏ q ∈ chordEnds w, C (i q.1) (i q.2)) *
        ∑ j : Fin m → J, (∏ k, U (j k) (i k)) * F j =
      ∑ j : Fin m → J, crossingSign A w (p' ∘ j) *
        (∏ q ∈ chordEnds w, (U * C * U.transpose) (j q.1) (j q.2)) * F j := by
  classical
  let e : {q // q ∈ chordEnds w} × Bool ≃ Fin m := Equiv.ofBijective _ hw.bijective
  have he₀ : ∀ q, e (q, false) = q.1.1 := fun q => rfl
  have he₁ : ∀ q, e (q, true) = q.1.2 := fun q => rfl
  have hsum : ∀ j : Fin m → J, ∑ i : Fin m → I,
      (∏ q ∈ chordEnds w, C (i q.1) (i q.2)) * ∏ k, U (j k) (i k) =
        ∏ q ∈ chordEnds w, (U * C * U.transpose) (j q.1) (j q.2) := by
    intro j
    have h1 : ∀ i : Fin m → I, (∏ q ∈ chordEnds w, C (i q.1) (i q.2)) * ∏ k, U (j k) (i k) =
        ∏ q : {q // q ∈ chordEnds w}, U (j q.1.1) (i q.1.1) * C (i q.1.1) (i q.1.2) *
          U (j q.1.2) (i q.1.2) := by
      intro i
      rw [← Finset.prod_coe_sort, ← e.prod_comp (fun k => U (j k) (i k)), Fintype.prod_prod_type,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [Fintype.prod_bool, he₀, he₁]
      ring
    let T : ({q // q ∈ chordEnds w} → I × I) ≃ (Fin m → I) :=
      ((Equiv.refl _).arrowCongr (Equiv.boolArrowEquivProd I).symm).trans
        ((Equiv.curry _ _ I).symm.trans (e.arrowCongr (Equiv.refl I)))
    have hT₀ : ∀ f q, T f q.1.1 = (f q).1 := by
      intro f q
      rw [← he₀ q]
      simp [T, Equiv.boolArrowEquivProd]
    have hT₁ : ∀ f q, T f q.1.2 = (f q).2 := by
      intro f q
      rw [← he₁ q]
      simp [T, Equiv.boolArrowEquivProd]
    simp only [h1]
    rw [← T.sum_comp, ← Finset.prod_coe_sort]
    simp only [hT₀, hT₁]
    rw [← Fintype.prod_sum fun (q : {q // q ∈ chordEnds w}) (x : I × I) =>
      U (j q.1.1) x.1 * C x.1 x.2 * U (j q.1.2) x.2]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hpar : ∀ (i : Fin m → I) (j : Fin m → J),
      crossingSign A w (p ∘ i) * ∏ k, U (j k) (i k) =
        crossingSign A w (p' ∘ j) * ∏ k, U (j k) (i k) := by
    intro i j
    by_cases hk : p ∘ i = p' ∘ j
    · rw [hk]
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hk
      rw [Finset.prod_eq_zero (f := fun k => U (j k) (i k)) (Finset.mem_univ k)
        (hU _ _ (Ne.symm hk)), mul_zero, mul_zero]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hsum j, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ((∏ q ∈ chordEnds w, C (i q.1) (i q.2)) * F j) * hpar i j

/-- Every homogeneous basis gives the same contraction. -/
theorem contractInBasis_congr_basis {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {G : SuperGrading K L} {b : Basis I K L} {p : I → ZMod 2}
    {b' : Basis J K L} {p' : J → ZMod 2} (hb : IsHomogeneousBasis G b p)
    (hb' : IsHomogeneousBasis G b' p') {B : LinearMap.BilinForm K L} (hn : B.Nondegenerate)
    {w : Fin m → α} (hw : IsChordWord w) (F : MultilinearMap K (fun _ : Fin m => L) K) :
    contractInBasis b p B w F = contractInBasis b' p' B w F := by
  set P := b'.toMatrix b with hP
  have hU : ∀ j i, p' j ≠ p i → P j i = 0 := fun j i h => by
    rw [hP, Basis.toMatrix_apply]
    exact hb'.repr_eq_zero (hb i) h
  have hF : ∀ i : Fin m → I, F (b ∘ i) =
      ∑ j : Fin m → J, (∏ k, P (j k) (i k)) * F (b' ∘ j) := by
    intro i
    have : b ∘ i = fun k => ∑ t, P t (i k) • b' t :=
      funext fun k => (b'.sum_toMatrix_smul_self (v := b) (i k)).symm
    rw [this, F.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F.map_smul_univ, smul_eq_mul]
    rfl
  simp only [contractInBasis, hF, inv_toMatrix_change b b' hn, ← hP]
  exact sum_chordWord_mul_congr hw hU _ _

/-- The choice of basis in `contract` is harmless. -/
theorem contractInBasis_eq_contract [FiniteDimensional K L] {I : Type*} [Fintype I]
    [DecidableEq I] {G : SuperGrading K L} {b : Basis I K L} {p : I → ZMod 2}
    (hb : IsHomogeneousBasis G b p) {B : LinearMap.BilinForm K L} (hn : B.Nondegenerate)
    {w : Fin m → α} (hw : IsChordWord w) (F : MultilinearMap K (fun _ : Fin m => L) K) :
    contractInBasis b p B w F = contract G B w F :=
  contractInBasis_congr_basis hb G.isHomogeneousBasis_homogeneousBasis hn hw F

theorem chordEnds_comp {f : α → β} (hf : Function.Injective f) (w : Fin m → α) :
    chordEnds (f ∘ w) = chordEnds w := by
  ext q
  simp [hf.eq_iff]

theorem chordCrossings_comp {f : α → β} (hf : Function.Injective f) (w : Fin m → α) :
    chordCrossings (f ∘ w) = chordCrossings w := by
  simp [chordCrossings, chordEnds_comp hf w]

theorem contractInBasis_comp {I : Type*} [Fintype I] [DecidableEq I] (b : Basis I K L)
    (p : I → ZMod 2) (B : LinearMap.BilinForm K L) {f : α → β} (hf : Function.Injective f)
    (w : Fin m → α) (F : MultilinearMap K (fun _ : Fin m => L) K) :
    contractInBasis b p B (f ∘ w) F = contractInBasis b p B w F := by
  simp [contractInBasis, crossingSign, chordCrossings_comp hf w, chordEnds_comp hf w]

theorem val_finRotate_of_ne_last {k : Fin (m + 1)} (h : k ≠ Fin.last m) :
    (finRotate (m + 1) k : ℕ) = k + 1 := by
  rw [finRotate_apply, Fin.val_add_one, if_neg h]

theorem finRotate_eq_zero_iff {k : Fin (m + 1)} :
    finRotate (m + 1) k = 0 ↔ k = Fin.last m := by
  rw [← (finRotate (m + 1)).injective.eq_iff (a := k) (b := Fin.last m), finRotate_apply,
    finRotate_apply, Fin.last_add_one]

theorem finRotate_symm_eq_last_iff {k : Fin (m + 1)} :
    (finRotate (m + 1)).symm k = Fin.last m ↔ k = 0 := by
  rw [Equiv.symm_apply_eq, finRotate_apply, Fin.last_add_one]

theorem val_finRotate_symm_of_ne_zero {k : Fin (m + 1)} (h : k ≠ 0) :
    ((finRotate (m + 1)).symm k : ℕ) + 1 = k := by
  rw [← val_finRotate_of_ne_last (mt finRotate_symm_eq_last_iff.1 h), Equiv.apply_symm_apply]

section Rotate

variable {w : Fin (m + 1) → α}

/-- Moving the first position of a word to the end leaves the crossing sign unchanged, provided
the two ends of the chord at that position have one parity. -/
theorem crossingSign_rotate (hw : IsChordWord w) {c : Fin (m + 1)} (hc : c ≠ 0)
    (hwc : w c = w 0) (s : Fin (m + 1) → ZMod 2) (hs : s c = s 0) :
    crossingSign R (w ∘ finRotate (m + 1)) (s ∘ finRotate (m + 1)) = crossingSign R w s := by
  have hu : ∀ j, j ≠ 0 → w j = w 0 → j = c := fun j hj hj' =>
    (hw 0).unique ⟨hj, hj'⟩ ⟨hc, hwc⟩
  set σ := finRotate (m + 1) with hσ
  refine Finset.prod_nbij'
    (fun r => if r.2.2 = Fin.last m then ((0, σ r.2.1), (σ r.1.1, σ r.1.2))
      else ((σ r.1.1, σ r.1.2), (σ r.2.1, σ r.2.2)))
    (fun r => if r.1.1 = 0 then ((σ.symm r.2.1, σ.symm r.2.2), (σ.symm r.1.2, Fin.last m))
      else ((σ.symm r.1.1, σ.symm r.1.2), (σ.symm r.2.1, σ.symm r.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hr
    simp only [mem_chordCrossings, mem_chordEnds, Function.comp_apply] at hr
    obtain ⟨⟨⟨haa, hwa⟩, hbb, hwb⟩, h1, h2, h3⟩ := hr
    have ha := val_finRotate_of_ne_last (k := a) (Fin.ne_last_of_lt haa)
    have ha' := val_finRotate_of_ne_last (k := a') (Fin.ne_last_of_lt h3)
    have hb := val_finRotate_of_ne_last (k := b) (Fin.ne_last_of_lt hbb)
    simp only [Fin.lt_def] at haa hbb h1 h2 h3
    rw [← hσ] at ha ha' hb
    dsimp only
    split_ifs with hl
    · subst hl
      have hl' := Fin.val_last m
      have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
      rw [hσ, finRotate_last, ← hσ] at hwb
      simp only [mem_chordCrossings, mem_chordEnds, hwa, hwb, and_true, Fin.lt_def]
      omega
    · have hb' := val_finRotate_of_ne_last hl
      rw [← hσ] at hb'
      simp only [mem_chordCrossings, mem_chordEnds, hwa, hwb, and_true, Fin.lt_def]
      omega
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hr
    simp only [mem_chordCrossings, mem_chordEnds] at hr
    obtain ⟨⟨⟨haa, hwa⟩, hbb, hwb⟩, h1, h2, h3⟩ := hr
    simp only [Fin.lt_def] at haa hbb h1 h2 h3
    have hne : ∀ k : Fin (m + 1), 0 < (k : ℕ) → (σ.symm k : ℕ) + 1 = k := fun k hk =>
      val_finRotate_symm_of_ne_zero fun h => by simp [h] at hk
    have hl := Fin.val_last m
    have ha' := hne a' (by omega)
    have hb := hne b (by omega)
    have hb' := hne b' (by omega)
    have hb'' := (σ.symm b').isLt
    dsimp only
    split_ifs with hz
    · subst hz
      simp only [mem_chordCrossings, mem_chordEnds, Function.comp_apply, Equiv.apply_symm_apply,
        hσ, finRotate_last, hwa, hwb, and_true, Fin.lt_def]
      simp only [← hσ]
      omega
    · have ha := val_finRotate_symm_of_ne_zero hz
      rw [← hσ] at ha
      simp only [mem_chordCrossings, mem_chordEnds, Function.comp_apply, Equiv.apply_symm_apply,
        hwa, hwb, and_true, Fin.lt_def]
      omega
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hr
    simp only [mem_chordCrossings, mem_chordEnds] at hr
    have hσa : σ a ≠ 0 := fun h => Fin.ne_last_of_lt hr.1.1.1 (finRotate_eq_zero_iff.1 h)
    dsimp only
    by_cases h : b' = Fin.last m
    · rw [if_pos h]
      simp only [if_true, Equiv.symm_apply_apply, h]
    · simp only [if_neg h, if_neg hσa, Equiv.symm_apply_apply]
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hr
    simp only [mem_chordCrossings, mem_chordEnds] at hr
    have hσb : σ.symm b' ≠ Fin.last m := fun h => by
      have := finRotate_symm_eq_last_iff.1 h
      simp [this] at hr
    dsimp only
    by_cases h : a = 0
    · rw [if_pos h]
      simp only [if_true, Equiv.apply_symm_apply, h]
    · simp only [if_neg h, if_neg hσb, Equiv.apply_symm_apply]
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hr
    simp only [mem_chordCrossings, mem_chordEnds, Function.comp_apply] at hr
    dsimp only
    split_ifs with h
    · subst h
      have hb0 : σ b ≠ 0 := fun h => hr.1.2.1.ne (finRotate_eq_zero_iff.1 h)
      rw [hσ, finRotate_last, ← hσ] at hr
      have := hu _ hb0 hr.1.2.2
      simp only [Function.comp_apply, this, hs]
      exact koszulSign_comm _ _
    · rfl

theorem contractInBasis_rotate {I : Type*} [Fintype I] [DecidableEq I] {G : SuperGrading K L}
    {b : Basis I K L} {p : I → ZMod 2} (hb : IsHomogeneousBasis G b p)
    {B : LinearMap.BilinForm K L} (hn : B.Nondegenerate)
    (hB : ∀ ⦃i j : ZMod 2⦄, i ≠ j → ∀ x ∈ G.part i, ∀ y ∈ G.part j, B x y = 0)
    (hsym : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ G.part i, ∀ y ∈ G.part j,
      B x y = koszulSign K i j * B y x)
    (hw : IsChordWord w) (F F' : MultilinearMap K (fun _ : Fin (m + 1) => L) K)
    (hF : ∀ i : Fin (m + 1) → I, F' (b ∘ (i ∘ finRotate (m + 1))) =
      koszulSign K (p (i 0)) (p (i 0)) * F (b ∘ i)) :
    contractInBasis b p B (w ∘ finRotate (m + 1)) F' = contractInBasis b p B w F := by
  obtain ⟨c, ⟨hc, hwc⟩, -⟩ := hw 0
  set σ := finRotate (m + 1) with hσ
  simp only [contractInBasis]
  set C := (LinearMap.BilinForm.toMatrix b B)⁻¹ with hCdef
  rw [← (σ.arrowCongr (Equiv.refl I)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (σ.arrowCongr (Equiv.refl I)).symm i = i ∘ σ := rfl
  rw [hi, hF]
  have hq : (0, c) ∈ chordEnds w :=
    mem_chordEnds.2 ⟨Fin.pos_iff_ne_zero.2 hc, hwc.symm⟩
  have hq' : (σ.symm c, Fin.last m) ∈ chordEnds (w ∘ σ) := by
    simp only [mem_chordEnds, Function.comp_apply, Equiv.apply_symm_apply, hσ, finRotate_last,
      hwc, and_true]
    exact lt_of_le_of_ne (Fin.le_last _) (mt finRotate_symm_eq_last_iff.1 hc)
  have huniq : ∀ j, j ≠ 0 → w j = w 0 → j = c := fun j hj hj' =>
    (hw 0).unique ⟨hj, hj'⟩ ⟨hc, hwc⟩
  have hrest : ∏ q ∈ (chordEnds (w ∘ σ)).erase (σ.symm c, Fin.last m),
      C (i (σ q.1)) (i (σ q.2)) =
        ∏ q ∈ (chordEnds w).erase (0, c), C (i q.1) (i q.2) := by
    refine Finset.prod_nbij' (fun q => (σ q.1, σ q.2)) (fun q => (σ.symm q.1, σ.symm q.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, a'⟩ hr
      simp only [Finset.mem_erase, ne_eq, mem_chordEnds, Function.comp_apply] at hr ⊢
      obtain ⟨hne, haa, hwa⟩ := hr
      have hl : a' ≠ Fin.last m := by
        rintro rfl
        rw [hσ, finRotate_last] at hwa
        exact hne (Prod.ext (by
          rw [← huniq (σ a) (fun h => haa.ne (finRotate_eq_zero_iff.1 h)) hwa,
            Equiv.symm_apply_apply]) rfl)
      have h₀ : (σ a : ℕ) = a + 1 := val_finRotate_of_ne_last (Fin.ne_last_of_lt haa)
      have h₁ : (σ a' : ℕ) = a' + 1 := val_finRotate_of_ne_last hl
      refine ⟨fun h => ?_, by simpa only [Fin.lt_def, h₀, h₁, Nat.add_lt_add_iff_right] using haa,
        hwa⟩
      have := congrArg (fun q => (q.1 : Fin (m + 1)).val) h
      simp [h₀] at this
    · rintro ⟨a, a'⟩ hr
      simp only [Finset.mem_erase, ne_eq, mem_chordEnds, Function.comp_apply,
        Equiv.apply_symm_apply] at hr ⊢
      obtain ⟨hne, haa, hwa⟩ := hr
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hne (Prod.ext rfl (huniq a' haa.ne' hwa.symm))
      have h₀ : (σ.symm a : ℕ) + 1 = a := val_finRotate_symm_of_ne_zero ha0
      have h₁ : (σ.symm a' : ℕ) + 1 = a' :=
        val_finRotate_symm_of_ne_zero fun h => by simp [h] at haa
      refine ⟨fun h => ?_, by simp only [Fin.lt_def] at haa ⊢; omega, hwa⟩
      have h2 := finRotate_symm_eq_last_iff.1 (congrArg Prod.snd h)
      simp [h2] at haa
    · intro q _; simp
    · intro q _; simp
    · intro q _; rfl
  rw [← Finset.mul_prod_erase _ _ hq, ← Finset.mul_prod_erase _ _ hq']
  simp only [Function.comp_apply, Equiv.apply_symm_apply, hσ, finRotate_last]
  simp only [← hσ]
  rw [hrest]
  by_cases hp : p (i c) = p (i 0)
  · have hsgn : crossingSign K (w ∘ σ) (p ∘ (i ∘ σ)) = crossingSign K w (p ∘ i) :=
      crossingSign_rotate hw hc hwc (p ∘ i) hp
    rw [hsgn, show C (i c) (i 0) = koszulSign K (p (i 0)) (p (i 0)) * C (i 0) (i c) by
      rw [← hp]; simpa only [hp] using hb.inv_toMatrix_comm hn hB hsym (i c) (i 0)]
    linear_combination (crossingSign K w (p ∘ i) * C (i 0) (i c) *
      (∏ q ∈ (chordEnds w).erase (0, c), C (i q.1) (i q.2)) * F (b ∘ i)) *
      koszulSign_mul_self (R := K) (p (i 0)) (p (i 0))
  · rw [show C (i c) (i 0) = 0 from hb.inv_toMatrix_eq_zero hn hB hp,
      show C (i 0) (i c) = 0 from hb.inv_toMatrix_eq_zero hn hB (Ne.symm hp)]
    ring

end Rotate

end Canon.FiniteType
