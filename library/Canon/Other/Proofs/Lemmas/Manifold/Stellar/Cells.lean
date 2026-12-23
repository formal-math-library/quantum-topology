import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Shelling
import Mathlib.Data.Sign.Basic

/-!
# Sign cells on a cone over a simplicial complex

A family of functions on the cone over a complex which, with the coordinates, is linear on each
closed cell of constant signs cuts the cone into convex polyhedral cells, each recorded by its
vector of signs.
-/

open Set Filter
open scoped Topology

namespace Canon.Stellar

variable {V κ : Type*} [Fintype V] [Fintype κ]

/-- The cone over a complex: the vectors with non-negative coordinates and support in the complex.
-/
def coneOn (K : Set (Finset V)) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∃ s ∈ K, ∀ v, x v ≠ 0 → v ∈ s}

/-- The coordinates followed by a family of functions. -/
def withCoords (F : κ → (V → ℝ) → ℝ) : V ⊕ κ → (V → ℝ) → ℝ :=
  Sum.elim (fun v x => x v) F

/-- The vector of signs of the coordinates and of the functions of a family. -/
noncomputable def signs (F : κ → (V → ℝ) → ℝ) (x : V → ℝ) : V ⊕ κ → SignType :=
  fun i => SignType.sign (withCoords F i x)

/-- A sign is below another when it is zero or equal to it. -/
def SignLE (a b : SignType) : Prop := a = 0 ∨ a = b

/-- A sign vector is a face of another when each sign is zero or agrees. -/
def IsFace {ι : Type*} (c d : ι → SignType) : Prop := ∀ i, SignLE (c i) (d i)

/-- The cells: the sign vectors of the non-zero points of the cone. -/
def cells (K : Set (Finset V)) (F : κ → (V → ℝ) → ℝ) : Set (V ⊕ κ → SignType) :=
  signs F '' (coneOn K \ {0})

open Classical in
/-- The vertices of the base on which the coordinates of a cell are non-zero. -/
noncomputable def cellSupport (c : V ⊕ κ → SignType) : Finset V :=
  Finset.univ.filter fun v => c (Sum.inl v) ≠ 0

/-- The coordinates and the family are linear on each closed cell, and each closed cell is the set
of solutions of the corresponding weak linear conditions. -/
def IsPiecewiseLinearFamily (K : Set (Finset V)) (F : κ → (V → ℝ) → ℝ) : Prop :=
  ∀ c ∈ cells K F, ∃ A : V ⊕ κ → (V → ℝ) →ₗ[ℝ] ℝ, ∀ x,
    ((x ∈ coneOn K ∧ IsFace (signs F x) c) ↔ ∀ i, SignLE (SignType.sign (A i x)) (c i)) ∧
      (x ∈ coneOn K → IsFace (signs F x) c → ∀ i, A i x = withCoords F i x)

section Signs

omit [Fintype V] [Fintype κ]

theorem signLE_refl (a : SignType) : SignLE a a := Or.inr rfl

theorem SignLE.trans {a b c : SignType} (h : SignLE a b) (h' : SignLE b c) : SignLE a c := by
  rcases h with rfl | rfl
  exacts [Or.inl rfl, h']

theorem SignLE.antisymm {a b : SignType} (h : SignLE a b) (h' : SignLE b a) : a = b := by
  rcases h with rfl | rfl
  · rcases h' with rfl | rfl <;> rfl
  · rfl

theorem signLE_zero {a : SignType} : SignLE a 0 ↔ a = 0 := by simp [SignLE]

theorem IsFace.refl {ι : Type*} (c : ι → SignType) : IsFace c c := fun _ => signLE_refl _

theorem IsFace.trans {ι : Type*} {c d e : ι → SignType} (h : IsFace c d) (h' : IsFace d e) :
    IsFace c e := fun i => (h i).trans (h' i)

theorem IsFace.antisymm {ι : Type*} {c d : ι → SignType} (h : IsFace c d) (h' : IsFace d c) :
    c = d := funext fun i => (h i).antisymm (h' i)

/-- A positive combination of numbers of a given weak sign, the first of that sign, has that sign.
-/
theorem sign_add_mul {a b u w : ℝ} {c : SignType} (ha : 0 < a) (hb : 0 ≤ b)
    (hu : SignType.sign u = c) (hw : SignLE (SignType.sign w) c) :
    SignType.sign (a * u + b * w) = c := by
  subst hu
  rcases lt_trichotomy u 0 with h | h | h
  · have hw' : w ≤ 0 := by
      rcases hw with hw | hw
      · exact (sign_eq_zero_iff.1 hw).le
      · exact (sign_eq_neg_one_iff.1 (hw.trans (sign_neg h))).le
    rw [sign_neg h]
    exact sign_neg (by nlinarith)
  · subst h
    rw [sign_zero, signLE_zero, sign_eq_zero_iff] at hw
    simp [hw]
  · have hw' : 0 ≤ w := by
      rcases hw with hw | hw
      · exact (sign_eq_zero_iff.1 hw).ge
      · exact (sign_eq_one_iff.1 (hw.trans (sign_pos h))).le
    rw [sign_pos h]
    exact sign_pos (by nlinarith)

/-- The sign times the number is positive for non-zero numbers. -/
theorem sign_mul_self_pos {u : ℝ} (h : SignType.sign u ≠ 0) :
    0 < ((SignType.sign u : SignType) : ℝ) * u := by
  have hu : u ≠ 0 := fun e => h (by simp [e])
  rcases hu.lt_or_gt with h' | h'
  · simp [sign_neg h', h']
  · simp [sign_pos h', h']

/-- A number has a given non-zero sign exactly when their product is positive. -/
theorem sign_eq_iff_mul_pos {u : ℝ} {c : SignType} (hc : c ≠ 0) :
    SignType.sign u = c ↔ 0 < (c : ℝ) * u := by
  cases c with
  | zero => exact absurd rfl hc
  | neg => simp [sign_eq_neg_one_iff]
  | pos => simp [sign_eq_one_iff]

/-- A number has weak sign `c` exactly when it vanishes for `c = 0` and else agrees weakly. -/
theorem signLE_sign_iff {u : ℝ} {c : SignType} :
    SignLE (SignType.sign u) c ↔ (c = 0 → u = 0) ∧ 0 ≤ (c : ℝ) * u := by
  cases c with
  | zero => simp [SignLE, sign_eq_zero_iff]
  | neg =>
    simp only [SignLE, sign_eq_zero_iff, SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
    simp [le_iff_lt_or_eq, or_comm]
  | pos =>
    simp only [SignLE, sign_eq_zero_iff, SignType.pos_eq_one, sign_eq_one_iff]
    simp [le_iff_lt_or_eq, or_comm, eq_comm]

end Signs

variable {K : Set (Finset V)} {F : κ → (V → ℝ) → ℝ} {c d : V ⊕ κ → SignType} {x y : V → ℝ}

omit [Fintype V] [Fintype κ] in
theorem signs_inl (v : V) : signs F x (Sum.inl v) = SignType.sign (x v) := rfl

omit [Fintype κ] in
theorem mem_cellSupport {v : V} : v ∈ cellSupport (signs F x) ↔ x v ≠ 0 := by
  simp [cellSupport, signs_inl, sign_eq_zero_iff]

omit [Fintype κ] in
/-- The support of a cell is a member of the base. -/
theorem cellSupport_mem (hK : IsLowerSet K) (hc : c ∈ cells K F) : cellSupport c ∈ K := by
  obtain ⟨x, ⟨⟨-, s, hs, hsupp⟩, -⟩, rfl⟩ := hc
  exact hK (fun v hv => hsupp v (mem_cellSupport.1 hv)) hs

omit [Fintype κ] in
theorem cellSupport_nonempty (hc : c ∈ cells K F) : (cellSupport c).Nonempty := by
  obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hc
  obtain ⟨v, hv⟩ := Function.ne_iff.1 (show x ≠ 0 from hx)
  exact ⟨v, mem_cellSupport.2 hv⟩

omit [Fintype κ] in
theorem cellSupport_mono (h : IsFace c d) : cellSupport c ⊆ cellSupport d := fun v hv => by
  simp only [cellSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases h (Sum.inl v) with h | h
  exacts [absurd h hv, h ▸ hv]

omit [Fintype V] [Fintype κ] in
/-- A point with the signs of a cell lies off zero. -/
theorem ne_zero_of_signs (hc : c ∈ cells K F) (h : ∀ v, SignType.sign (x v) = c (Sum.inl v)) :
    x ≠ 0 := by
  obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hc
  obtain ⟨v, hv⟩ := Function.ne_iff.1 (show y ≠ 0 from hy)
  refine Function.ne_iff.2 ⟨v, fun hxv => hv ?_⟩
  have := h v
  rw [hxv, Pi.zero_apply, sign_zero, signs_inl, eq_comm, sign_eq_zero_iff] at this
  exact this

omit [Fintype V] [Fintype κ] in
/-- A positive multiple of a point of a cell plus a non-negative multiple of a point of its closure
lies in the cell. -/
theorem IsPiecewiseLinearFamily.combination (hF : IsPiecewiseLinearFamily K F)
    (hx : x ∈ coneOn K \ {0}) (hy : y ∈ coneOn K) (hyx : IsFace (signs F y) (signs F x))
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a • x + b • y ∈ coneOn K \ {0} ∧ signs F (a • x + b • y) = signs F x := by
  obtain ⟨A, hA⟩ := hF _ ⟨x, hx, rfl⟩
  have hAx := (hA x).2 hx.1 (IsFace.refl _)
  have hAy := (hA y).2 hy hyx
  have hsgn : ∀ i, SignType.sign (A i (a • x + b • y)) = signs F x i := fun i => by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hAx i, hAy i]
    exact sign_add_mul ha hb rfl (hyx i)
  have hz := (hA (a • x + b • y)).1.2 fun i => Or.inr (hsgn i)
  have hzA := (hA (a • x + b • y)).2 hz.1 hz.2
  have he : signs F (a • x + b • y) = signs F x := funext fun i => by
    rw [← hsgn i, hzA i]
    rfl
  exact ⟨⟨hz.1, ne_zero_of_signs ⟨x, hx, rfl⟩ fun v => congrFun he (Sum.inl v)⟩, he⟩

omit [Fintype V] [Fintype κ] in
/-- A non-negative combination of points of a closed cell lies in it. -/
theorem IsPiecewiseLinearFamily.sum_mem (hF : IsPiecewiseLinearFamily K F)
    (hc : c ∈ cells K F) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (p : ι → V → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hp : ∀ i ∈ s, p i ∈ coneOn K ∧ IsFace (signs F (p i)) c) :
    ∑ i ∈ s, a i • p i ∈ coneOn K ∧ IsFace (signs F (∑ i ∈ s, a i • p i)) c := by
  obtain ⟨A, hA⟩ := hF c hc
  refine (hA _).1.2 fun k => signLE_sign_iff.2 ⟨fun h0 => ?_, ?_⟩ <;>
    simp only [map_sum, map_smul, smul_eq_mul]
  · exact Finset.sum_eq_zero fun i hi => by
      rw [(signLE_sign_iff.1 ((hA (p i)).1.1 (hp i hi) k)).1 h0, mul_zero]
  · rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i hi => by
      rw [mul_left_comm]
      exact mul_nonneg (ha i hi) (signLE_sign_iff.1 ((hA (p i)).1.1 (hp i hi) k)).2

omit [Fintype V] in
/-- Near a point of a cell, in every direction keeping its linear equations, is the cell. -/
theorem perturb
    (hx : x ∈ coneOn K \ {0}) [Fintype V] {v : V → ℝ}
    {A : V ⊕ κ → (V → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ z, ((z ∈ coneOn K ∧ IsFace (signs F z) (signs F x)) ↔
      ∀ i, SignLE (SignType.sign (A i z)) (signs F x i)) ∧
      (z ∈ coneOn K → IsFace (signs F z) (signs F x) → ∀ i, A i z = withCoords F i z))
    (hv : ∀ i, signs F x i = 0 → A i v = 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), x + ε • v ∈ coneOn K \ {0} ∧ signs F (x + ε • v) = signs F x := by
  have hAx := (hA x).2 hx.1 (IsFace.refl _)
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, SignType.sign (A i (x + ε • v)) = signs F x i := by
    refine eventually_all.2 fun i => ?_
    simp only [map_add, map_smul, smul_eq_mul, hAx i]
    by_cases h0 : signs F x i = 0
    · refine Eventually.of_forall fun ε => ?_
      rw [hv i h0, mul_zero, add_zero]
      rfl
    · refine (((continuous_const.mul (continuous_const.add
        (continuous_id.mul continuous_const))).tendsto' (0 : ℝ)
        ((signs F x i : ℝ) * withCoords F i x) ?_).eventually
          (lt_mem_nhds (sign_mul_self_pos h0))).mono fun ε hε => (sign_eq_iff_mul_pos h0).2 hε
      simp
  refine this.mono fun ε hε => ?_
  have hz := (hA (x + ε • v)).1.2 fun i => Or.inr (hε i)
  have hzA := (hA (x + ε • v)).2 hz.1 hz.2
  have he : signs F (x + ε • v) = signs F x := funext fun i => by
    rw [← hε i, hzA i]
    rfl
  exact ⟨⟨hz.1, ne_zero_of_signs ⟨x, hx, rfl⟩ fun w => congrFun he (Sum.inl w)⟩, he⟩

end Canon.Stellar
