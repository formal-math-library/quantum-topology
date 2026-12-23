/-
Restriction of ribbon data to a set of labels closed under the fusion rule.
-/
import Canon.Lemmas.ModularData.RibbonData

/-!
# Restriction of ribbon data, and the invertible labels

* `ModularData.IsRibbonData.restrict`: ribbon data restrict to a set of labels closed under the
  fusion rule (the data of a fusion subcategory).
* `ModularData.IsRibbonData.invMul`, `ModularData.IsRibbonData.invGroup`: the labels of
  dimension one form an abelian group under the fusion rule; the twist is a quadratic function
  on it with the `S`-matrix as its bicharacter, and the subgroups are sets of labels closed under
  the fusion rule.
-/

namespace ModularData

open Finset

namespace IsRibbonData

variable {I : Type*} [Fintype I] {N : I → I → I → ℕ} {dual : I → I} {one : I} {n : I → ℕ}
  {θ : I → ℂ} {S : Matrix I I ℂ}

/-! ### Restriction -/

/-- A sum over a subtype of a function that vanishes outside the subtype. -/
theorem sum_subtype_eq_sum {M : Type*} [AddCommMonoid M] {P : I → Prop} [Fintype {x // P x}]
    (f : I → M) (hf : ∀ z, ¬ P z → f z = 0) : ∑ c : {x // P x}, f c = ∑ z, f z := by
  classical
  rw [← sum_subtype (univ.filter P) (fun x => by simp) f]
  exact sum_filter_of_ne fun z _ hz => by_contra fun hP => hz (hf z hP)

/-- **Restriction.** Ribbon data restrict to a set of labels closed under the fusion rule. -/
theorem restrict (h : IsRibbonData N dual one n θ S) {P : I → Prop}
    (hP : IsFusionClosed N dual one P) [Fintype {x // P x}] :
    IsRibbonData (I := {x // P x}) (fun a b c => N a b c)
      (fun a => ⟨dual a, hP.dual_mem a a.2⟩) ⟨one, hP.one_mem⟩ (fun a => n a) (fun a => θ a)
      (Matrix.of fun a b => S a b) where
  hdual a := Subtype.ext (h.hdual a)
  hN1 a := h.hN1 a
  hfrob a b c := h.hfrob a b c
  hcomm a b c := h.hcomm a b c
  hassoc x y z u := by
    have h1 := sum_subtype_eq_sum (P := P) (fun w => N x y w * N w z u) fun w hw => by
      have : N x y w = 0 := by
        by_contra h0
        exact hw (hP.mul_mem x y w x.2 y.2 h0)
      rw [this, zero_mul]
    have h2 := sum_subtype_eq_sum (P := P) (fun w => N y z w * N x w u) fun w hw => by
      have : N y z w = 0 := by
        by_contra h0
        exact hw (hP.mul_mem y z w y.2 z.2 h0)
      rw [this, zero_mul]
    exact h1.trans ((h.hassoc x y z u).trans h2.symm)
  hn x y := by
    have h1 := sum_subtype_eq_sum (P := P) (fun w => N x y w * n w) fun w hw => by
      have : N x y w = 0 := by
        by_contra h0
        exact hw (hP.mul_mem x y w x.2 y.2 h0)
      rw [this, zero_mul]
    exact (h.hn x y).trans h1.symm
  hn1 := h.hn1
  hndual a := h.hndual a
  hnpos a := h.hnpos a
  hθ a := h.hθ a
  hθ1 := h.hθ1
  hθdual a := h.hθdual a
  hbal x y := by
    have h1 := sum_subtype_eq_sum (P := P) (fun w => (N x y w : ℂ) * (θ w * n w)) fun w hw => by
      have : N x y w = 0 := by
        by_contra h0
        exact hw (hP.mul_mem x y w x.2 y.2 h0)
      rw [this, Nat.cast_zero, zero_mul]
    exact (h.hbal x y).trans h1.symm
  hS x y z := by
    have h1 := sum_subtype_eq_sum (P := P) (fun w => (N y z w : ℂ) * S x w) fun w hw => by
      have : N y z w = 0 := by
        by_contra h0
        exact hw (hP.mul_mem y z w y.2 z.2 h0)
      rw [this, Nat.cast_zero, zero_mul]
    change S x y * S x z = n x * ∑ w : {x // P x}, (N y z w : ℂ) * S x w
    rw [h1]
    exact h.hS x y z

omit [Fintype I] in
/-- A set of labels of the restriction that is closed under the fusion rule is closed under
the fusion rule as a set of labels of the whole. -/
theorem isFusionClosed_of_restrict {P : I → Prop} (hP : IsFusionClosed N dual one P)
    {Q : {x // P x} → Prop}
    (hQ : IsFusionClosed (I := {x // P x}) (fun a b c => N a b c)
      (fun a => ⟨dual a, hP.dual_mem a a.2⟩) ⟨one, hP.one_mem⟩ Q) :
    IsFusionClosed N dual one fun x => ∃ hx : P x, Q ⟨x, hx⟩ where
  one_mem := ⟨hP.one_mem, hQ.one_mem⟩
  dual_mem := fun x ⟨hx, hq⟩ => ⟨hP.dual_mem x hx, hQ.dual_mem ⟨x, hx⟩ hq⟩
  mul_mem := fun x y z ⟨hx, hqx⟩ ⟨hy, hqy⟩ hz =>
    ⟨hP.mul_mem x y z hx hy hz,
      hQ.mul_mem ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hP.mul_mem x y z hx hy hz⟩ hqx hqy hz⟩

/-! ### Labels of dimension one -/

/-- The product of a label `a` of dimension one with a label `x` is a single label, of the
dimension of `x`. -/
theorem exists_mul_of_natDim_eq_one (h : IsRibbonData N dual one n θ S) {a : I} (ha : n a = 1)
    (x : I) : ∃ z, N a x z = 1 ∧ n z = n x ∧ ∀ w, N a x w ≠ 0 → w = z := by
  classical
  have hsum := h.hn a x
  rw [ha, one_mul] at hsum
  obtain ⟨z, hz⟩ : ∃ z, N a x z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [sum_eq_zero fun z _ => by rw [hcon z, zero_mul]] at hsum
    exact (h.hnpos x).ne' hsum
  have hz' : N (dual a) z x = N a x z := by
    rw [h.hcomm (dual a) z x, ← h.hfrob x a z, h.hcomm]
  have h1 : n x ≤ n z := by
    have h2 := h.hn (dual a) z
    rw [h.hndual, ha, one_mul] at h2
    have h3 : N (dual a) z x * n x ≤ ∑ w, N (dual a) z w * n w :=
      single_le_sum (f := fun w => N (dual a) z w * n w) (fun _ _ => Nat.zero_le _) (mem_univ x)
    rw [← h2, hz'] at h3
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)).trans h3
  have h4 : N a x z * n z ≤ n x := by
    rw [hsum]
    exact single_le_sum (f := fun w => N a x w * n w) (fun _ _ => Nat.zero_le _) (mem_univ z)
  have h5 : n z = n x :=
    le_antisymm ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)).trans h4) h1
  have h6 : N a x z = 1 := by
    rw [h5] at h4
    have h7 : N a x z ≤ 1 := by
      by_contra h8
      push Not at h8
      have := Nat.mul_le_mul_right (n x) h8
      have := h.hnpos x
      nlinarith
    omega
  refine ⟨z, h6, h5, fun w hw => ?_⟩
  by_contra hwz
  rw [← add_sum_erase univ _ (mem_univ z), h6, one_mul, h5] at hsum
  have h7 : ∑ w ∈ univ.erase z, N a x w * n w = 0 := by omega
  have h8 := (sum_eq_zero_iff.mp h7) w (mem_erase.mpr ⟨hwz, mem_univ w⟩)
  rcases Nat.mul_eq_zero.mp h8 with h9 | h9
  · exact hw h9
  · exact (h.hnpos w).ne' h9

/-- The labels of dimension one are closed under the fusion rule. -/
theorem isFusionClosed_natDim_eq_one (h : IsRibbonData N dual one n θ S) :
    IsFusionClosed N dual one fun x => n x = 1 where
  one_mem := h.hn1
  dual_mem x hx := (h.hndual x).trans hx
  mul_mem x y z hx hy hz := by
    obtain ⟨w, -, hw, hall⟩ := h.exists_mul_of_natDim_eq_one hx y
    rw [hall z hz, hw, hy]

/-- The product of two labels of dimension one, a label of dimension one. -/
noncomputable def invMul (h : IsRibbonData N dual one n θ S) (a b : {x : I // n x = 1}) :
    {x : I // n x = 1} :=
  ⟨(h.exists_mul_of_natDim_eq_one a.2 b).choose,
    (h.exists_mul_of_natDim_eq_one a.2 b).choose_spec.2.1.trans b.2⟩

theorem N_invMul (h : IsRibbonData N dual one n θ S) (a b : {x : I // n x = 1}) :
    N a b (h.invMul a b) = 1 :=
  (h.exists_mul_of_natDim_eq_one a.2 b).choose_spec.1

theorem eq_invMul_of_ne_zero (h : IsRibbonData N dual one n θ S) (a b : {x : I // n x = 1})
    {w : I} (hw : N a b w ≠ 0) : w = h.invMul a b :=
  (h.exists_mul_of_natDim_eq_one a.2 b).choose_spec.2.2 w hw

/-- A label of dimension one that occurs in the product of two labels of dimension one is
their product. -/
theorem eq_invMul_of_ne_zero' (h : IsRibbonData N dual one n θ S) (a b c : {x : I // n x = 1})
    (hw : N a b c ≠ 0) : c = h.invMul a b :=
  Subtype.ext (h.eq_invMul_of_ne_zero a b hw)

/-- The labels of dimension one form an abelian group under the fusion rule. -/
@[reducible]
noncomputable def invGroup (h : IsRibbonData N dual one n θ S) :
    CommGroup {x : I // n x = 1} where
  mul := h.invMul
  one := ⟨one, h.hn1⟩
  inv a := ⟨dual a, (h.hndual a).trans a.2⟩
  mul_assoc a b c := by
    classical
    change h.invMul (h.invMul a b) c = h.invMul a (h.invMul b c)
    refine h.eq_invMul_of_ne_zero' _ _ _ ?_
    have h1 := h.hassoc a b c (h.invMul (h.invMul a b) c)
    rw [sum_eq_single (h.invMul a b : I) (fun w _ hw => by
        have : N a b w = 0 := by
          by_contra h0
          exact hw (h.eq_invMul_of_ne_zero a b h0)
        rw [this, zero_mul]) (fun hx => absurd (mem_univ _) hx), h.N_invMul, h.N_invMul,
      sum_eq_single (h.invMul b c : I) (fun w _ hw => by
        have : N b c w = 0 := by
          by_contra h0
          exact hw (h.eq_invMul_of_ne_zero b c h0)
        rw [this, zero_mul]) (fun hx => absurd (mem_univ _) hx), h.N_invMul, one_mul,
      one_mul] at h1
    rw [← h1]
    exact one_ne_zero
  one_mul a := by
    classical
    change h.invMul ⟨one, h.hn1⟩ a = a
    refine (h.eq_invMul_of_ne_zero' _ _ _ ?_).symm
    change N one a a ≠ 0
    rw [h.N_one_left, if_pos rfl]
    exact one_ne_zero
  mul_one a := by
    classical
    change h.invMul a ⟨one, h.hn1⟩ = a
    refine (h.eq_invMul_of_ne_zero' _ _ _ ?_).symm
    change N a one a ≠ 0
    rw [h.N_one_right, if_pos rfl]
    exact one_ne_zero
  inv_mul_cancel a := by
    change h.invMul ⟨dual a, _⟩ a = ⟨one, h.hn1⟩
    refine (h.eq_invMul_of_ne_zero' _ _ _ ?_).symm
    change N (dual a) a one ≠ 0
    rw [h.hcomm, h.hN1]
    exact one_ne_zero
  mul_comm a b := by
    change h.invMul a b = h.invMul b a
    refine h.eq_invMul_of_ne_zero' _ _ _ ?_
    rw [h.hcomm, h.N_invMul]
    exact one_ne_zero

/-- The twist of a product of labels of dimension one. -/
theorem twist_invMul (h : IsRibbonData N dual one n θ S) (a b : {x : I // n x = 1}) :
    θ (h.invMul a b) = θ a * θ b * S a b := by
  classical
  rw [h.hbal a b, sum_eq_single (h.invMul a b : I) (fun w _ hw => by
      have : N a b w = 0 := by
        by_contra h0
        exact hw (h.eq_invMul_of_ne_zero a b h0)
      rw [this, Nat.cast_zero, zero_mul]) (fun hx => absurd (mem_univ _) hx), h.N_invMul,
    (h.invMul a b).2]
  simp

/-- The row of a label at a product of labels of dimension one. -/
theorem S_invMul (h : IsRibbonData N dual one n θ S) (a b : {x : I // n x = 1}) (c : I) :
    (n c : ℂ) * S c (h.invMul a b) = S c a * S c b := by
  classical
  rw [h.hS c a b, sum_eq_single (h.invMul a b : I) (fun w _ hw => by
      have : N a b w = 0 := by
        by_contra h0
        exact hw (h.eq_invMul_of_ne_zero a b h0)
      rw [this, Nat.cast_zero, zero_mul]) (fun hx => absurd (mem_univ _) hx), h.N_invMul]
  simp

/-- A subgroup of the group of labels of dimension one is a set of labels closed under the
fusion rule. -/
theorem isFusionClosed_of_subgroup (h : IsRibbonData N dual one n θ S)
    (H : @Subgroup {x : I // n x = 1} h.invGroup.toGroup) :
    IsFusionClosed N dual one fun x => ∃ hx : n x = 1, (⟨x, hx⟩ : {x : I // n x = 1}) ∈ H := by
  let _ := h.invGroup
  refine ⟨⟨h.hn1, H.one_mem⟩, fun x ⟨hx, hxH⟩ => ⟨(h.hndual x).trans hx, H.inv_mem hxH⟩,
    fun x y z ⟨hx, hxH⟩ ⟨hy, hyH⟩ hz => ?_⟩
  have h1 : z = h.invMul ⟨x, hx⟩ ⟨y, hy⟩ := h.eq_invMul_of_ne_zero ⟨x, hx⟩ ⟨y, hy⟩ hz
  have h2 : n z = 1 := by rw [h1]; exact (h.invMul ⟨x, hx⟩ ⟨y, hy⟩).2
  refine ⟨h2, ?_⟩
  have h3 : (⟨z, h2⟩ : {x : I // n x = 1}) = (⟨x, hx⟩ : {x : I // n x = 1}) * ⟨y, hy⟩ :=
    Subtype.ext h1
  rw [h3]
  exact H.mul_mem hxH hyH

end IsRibbonData

end ModularData
