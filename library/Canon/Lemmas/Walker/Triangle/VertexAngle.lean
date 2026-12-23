/-
The angle between the two sides of a splitting at a vertex of the sweep.
-/
import Canon.Lemmas.Walker.Triangle.Vertex
import Canon.Lemmas.Walker.Turning.SweepArgument

/-!
# The angle at a vertex of the sweep

In a sweep the second side has, at every character, a product of lines as its space of normal
vectors.  At a vertex, where the character is central on one handle, all lines of this handle are
possible.  The first side meets those of the two handlebodies on which one of the generators is
central cleanly.  The angles with these two and with the line in between are related.

## Main results

* `ComparisonTheorems.Walker.HasMatrix.isFixedProjection`: common vectors of two spaces.
* `ComparisonTheorems.Walker.meetingAngle_vertex`
-/

open Matrix Set Complex
open scoped ComplexOrder Topology Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {w : Additive F →+ ℝ}
  {B : FreeGroupBasis (Fin g ⊕ Fin g) F}

/-- A common vector of two spaces gives a fixed vector of a unitary matrix. -/
theorem HasMatrix.mulVec_coordinate {L L' : Set (F → ℂ)} {V W : unitaryGroup (Fin g) ℂ}
    (hV : HasMatrix a b w V.1 L) (hW : HasMatrix a b w W.1 L') {c : F → ℂ} (hc : c ∈ L)
    (hc' : c ∈ L') : (W⁻¹ * V).1 *ᵥ coordinate a b w 1 c = coordinate a b w 1 c := by
  have h1 : W⁻¹.1 * W.1 = 1 := congrArg Subtype.val (inv_mul_cancel W)
  change (W⁻¹.1 * V.1) *ᵥ _ = _
  rw [← mulVec_mulVec, ← hV.2 c hc, hW.2 c hc', mulVec_mulVec, h1, one_mulVec]

/-- The common vectors of two spaces of crossed homomorphisms are given by the fixed vectors of a
unitary matrix. -/
theorem HasMatrix.isFixedProjection (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i))
    {L L' : Set (F → ℂ)} {V W : unitaryGroup (Fin g) ℂ} (hV : HasMatrix a b w V.1 L)
    (hW : HasMatrix a b w W.1 L') (hL : ∀ z ∈ L, IsCrossed (character w) z)
    (hL' : ∀ z ∈ L', IsCrossed (character w) z) {c : F → ℂ} (hc : c ∈ L) (hc' : c ∈ L')
    (h : ∀ z ∈ L, z ∈ L' → ∃ r : ℂ, z = r • c) :
    IsFixedProjection (W⁻¹ * V).1 (lineProjection (coordinate a b w 1 c)) := by
  have h2 : W.1 * W⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel W)
  have hM (y : Fin g → ℂ) : (W⁻¹ * V).1 *ᵥ y = W⁻¹.1 *ᵥ (V.1 *ᵥ y) := (mulVec_mulVec _ _ _).symm
  refine (isFixedProjection_lineProjection_iff (hV.mulVec_coordinate hW hc hc')).2 fun y hy => ?_
  have hy' : V.1 *ᵥ y = W.1 *ᵥ y := by
    nth_rw 2 [← hy]
    rw [hM, mulVec_mulVec, h2, one_mulVec]
  obtain ⟨z, hz, rfl⟩ : y ∈ coordinate a b w 1 '' L := by rw [hV.1]; trivial
  obtain ⟨z', hz', h3⟩ : coordinate a b w 1 z ∈ coordinate a b w 1 '' L' := by
    rw [hW.1]; trivial
  obtain rfl : z' = z := eq_of_coordinate_eq ha hb (hL' z' hz') (hL z hz) h3 (by
    rw [hV.2 z hz, hW.2 z' hz', h3, hy'])
  obtain ⟨r, rfl⟩ := h z' hz hz'
  exact ⟨r, map_smul _ _ _⟩

/-- A space of crossed homomorphisms that has a matrix contains zero. -/
theorem HasMatrix.zero_mem (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i))
    {L : Set (F → ℂ)} {V : Matrix (Fin g) (Fin g) ℂ} (hV : HasMatrix a b w V L)
    (hL : ∀ z ∈ L, IsCrossed (character w) z) : (0 : F → ℂ) ∈ L := by
  obtain ⟨z, hz, h1⟩ : 0 ∈ coordinate a b w 1 '' L := by rw [hV.1]; trivial
  obtain rfl : z = 0 := eq_of_coordinate_eq ha hb (hL z hz) (fun _ _ => by simp)
    (by rw [h1, map_zero]) (by rw [hV.2 z hz, h1, mulVec_zero, map_zero])
  exact hz

/-- A diagonal matrix with entries of absolute value one is unitary. -/
theorem diagonal_exp_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] (t : n → ℝ) :
    diagonal (fun i => exp (t i * I)) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, star_def, ← exp_conj, ← exp_add]
  simp

/-- A reflection of one coordinate. -/
theorem complexReflection_single {n : Type*} [Fintype n] [DecidableEq n] (j : n) (z : ℂ) :
    complexReflection (Pi.single j 1) z = diagonal (Function.update 1 j z) := by
  have h1 : star (Pi.single j 1 : n → ℂ) = Pi.single j 1 := by
    rw [← Pi.single_star, star_one]
  ext i k
  rw [complexReflection, h1, single_dotProduct, one_mul, Pi.single_eq_same, div_one]
  rcases eq_or_ne i k with rfl | hik
  · rcases eq_or_ne i j with rfl | hij
    · simp [vecMulVec_apply]
    · simp [vecMulVec_apply, hij]
  · rcases eq_or_ne i j with rfl | hij
    · simp [vecMulVec_apply, hik, hik.symm]
    · simp [vecMulVec_apply, hik, hij]

/-- **The lines at a vertex** in coordinates: one vector is turned. -/
theorem exists_hasMatrix_vertex (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i))
    {j : Fin g} (hwb : ∀ i ≠ j, w (.ofMul (b i)) = 0)
    (hx : Real.sin (2 * π * w (.ofMul (a j))) = 0) (hy : Real.sin (2 * π * w (.ofMul (b j))) = 0)
    (hxy : |w (.ofMul (a j)) + w (.ofMul (b j))| = 1 / 2) :
    ∃ W : unitaryGroup (Fin g) ℂ, ∀ X Y : ℝ, X ≠ 0 ∨ Y ≠ 0 →
      HasMatrix a b w (W * unitaryReflection (Pi.single j 1) (by simp)
          (Circle.exp (2 * π * -(arg (X + Y * I) / π)))).1
        (angleSide a b w (Function.update 1 j X) (Function.update 0 j Y)) := by
  let k (i : Fin g) : ℤ := round (2 * (w (.ofMul (a i)) + w (.ofMul (b i))))
  have hk : k j = 1 ∨ k j = -1 := by
    rcases (abs_eq (by norm_num)).1 hxy with h | h <;> simp only [k, h]
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num [show (2 : ℝ) * -(1 / 2) = (-1 : ℤ) by norm_num])
  refine ⟨⟨diagonal fun i => exp ((π - 8 * π * k i * w (.ofMul (a i)) : ℝ) * I),
    diagonal_exp_mem_unitaryGroup _⟩, fun X Y hXY => ?_⟩
  have h0 (i : Fin g) : Function.update (1 : Fin g → ℝ) j X i ≠ 0 ∨
      Function.update (0 : Fin g → ℝ) j Y i ≠ 0 := by
    rcases eq_or_ne i j with rfl | hi
    · simpa using hXY
    · simp [hi]
  have hs (i : Fin g) : Function.update (1 : Fin g → ℝ) j X i *
      Real.sin (2 * π * w (.ofMul (b i))) =
        Function.update (0 : Fin g → ℝ) j Y i * Real.sin (2 * π * w (.ofMul (a i))) := by
    rcases eq_or_ne i j with rfl | hi
    · rw [hx, hy, mul_zero, mul_zero]
    · simp [hi, hwb i hi]
  have key : HasMatrix a b w (Matrix.diagonal fun i => -(exp (-(8 * π * k i *
      w (.ofMul (a i))) * I) * (((-1) ^ k i * Function.update (1 : Fin g → ℝ) j X i +
        Function.update (0 : Fin g → ℝ) j Y i * I) / ((-1) ^ k i *
          Function.update (1 : Fin g → ℝ) j X i - Function.update (0 : Fin g → ℝ) j Y i * I))))
      (angleSide a b w (Function.update 1 j X) (Function.update 0 j Y)) :=
    hasMatrix_diagonal B (fun i => (congrFun ha i).symm) (fun i => (congrFun hb i).symm)
      (fun i => (handleForm_angleVector (hs i) (h0 i)).1)
      (fun i => (handleForm_angleVector (hs i) (h0 i)).2)
  convert key using 1
  change Matrix.diagonal _ * complexReflection _ _ = _
  rw [complexReflection_single, diagonal_mul_diagonal]
  congr 1
  funext i
  have h1 (x : ℝ) : exp ((π - 8 * π * k i * x : ℝ) * I) = -exp (-(8 * π * k i * x) * I) := by
    rw [← exp_add_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [h1, neg_mul]
  congr 2
  rcases eq_or_ne i j with rfl | hi
  · have hz : (X + Y * I : ℂ) ≠ 0 := fun h0 => by
      have h1 := congrArg re h0
      have h2 := congrArg im h0
      simp at h1 h2
      exact hXY.elim (fun h => h h1) fun h => h h2
    have h2 := div_conj_eq_exp hz
    rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg] at h2
    have h3 : (-X + Y * I : ℂ) / (-X - Y * I) = exp (-(2 * arg (X + Y * I) * I)) := by
      rw [Complex.exp_neg, ← h2, inv_div, ← neg_div_neg_eq]
      ring_nf
    have h4 : (-1 : ℂ) ^ k i = -1 := by rcases hk with hk | hk <;> rw [hk] <;> simp
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [Function.update_self, h4, neg_one_mul, h3, Circle.coe_exp]
    congr 1
    push_cast
    field_simp
  · simp [hi, div_self, zpow_ne_zero]

/-- The argument of a point in the open fourth quadrant. -/
theorem arg_mem_Ioo {X Y : ℝ} (hX : 0 < X) (hY : Y < 0) :
    arg (X + Y * I) / π ∈ Ioo (-(1 / 2)) 0 := by
  have hπ := Real.pi_pos
  have h1 : -(π / 2) < arg (X + Y * I) := neg_pi_div_two_lt_arg_iff.2 (Or.inl (by simpa using hX))
  have h2 : arg (X + Y * I) < 0 := arg_neg_iff.2 (by simpa using hY)
  exact ⟨by rw [lt_div_iff₀ hπ]; linarith, div_neg_of_neg_of_pos h2 hπ⟩

section Vertex

variable (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i)) {j : Fin g}
  (hwb : ∀ i ≠ j, w (.ofMul (b i)) = 0) (hx : Real.sin (2 * π * w (.ofMul (a j))) = 0)
  (hy : Real.sin (2 * π * w (.ofMul (b j))) = 0)
  (hxy : |w (.ofMul (a j)) + w (.ofMul (b j))| = 1 / 2) {L : Set (F → ℂ)}
  {V : unitaryGroup (Fin g) ℂ} (hV : HasMatrix a b w V.1 L)
  (hL : ∀ z ∈ L, IsCrossed (character w) z) {X Y : ℝ} (hX : 0 < X) (hY : Y < 0) {c : F → ℂ}
  (hc : c ∈ L) (hc' : c ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y))
include ha hb hwb hx hy hxy hV hL hX hY hc hc'

/-- **The angles at a central vertex.**  The first side has one common vector with a line in the
open quadrant and none with the lines at its two ends.  The angle with this line is the average of
the angles with the two others, up to the angles between the lines. -/
theorem meetingAngle_vertex (hc₀ : c ≠ 0)
    (h : ∀ z ∈ L, z ∈ angleSide a b w (Function.update 1 j 1) (Function.update 0 j 0) → z = 0) :
    meetingAngle a b w L (angleSide a b w (Function.update 1 j 1) (Function.update 0 j 0)) +
      meetingAngle a b w L (angleSide a b w (Function.update 1 j 0) (Function.update 0 j (-1))) +
        1 / 2 =
      2 * (meetingAngle a b w L
        (angleSide a b w (Function.update 1 j X) (Function.update 0 j Y)) -
          arg (X + Y * I) / π) := by
  obtain ⟨W, hW⟩ := exists_hasMatrix_vertex ha hb hwb hx hy hxy
  have hα := arg_mem_Ioo hX hY
  set α := arg (X + Y * I) / π with hα'
  have hd : (Pi.single j 1 : Fin g → ℂ) ≠ 0 := by simp
  have hW₀ := hW X Y (Or.inl hX.ne')
  have hW₁ := hW 1 0 (Or.inl one_ne_zero)
  have hW₂ := hW 0 (-1) (Or.inr (by norm_num))
  set W₀ := W * unitaryReflection (Pi.single j 1) hd (Circle.exp (2 * π * -α)) with hW₀'
  have hR (r : ℝ) : W * unitaryReflection (Pi.single j 1) hd (Circle.exp (2 * π * r)) =
      W₀ * unitaryReflection (Pi.single j 1) hd (Circle.exp (2 * π * (r + α))) := by
    rw [hW₀', mul_assoc W]
    congr 1
    refine Subtype.ext ?_
    let d : Fin g → ℂ := Pi.single j 1
    change complexReflection d _ = complexReflection d _ * complexReflection d _
    rw [complexReflection_mul hd, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    ring
  have h1 : arg ((1 : ℝ) + (0 : ℝ) * I) / π = 0 := by simp
  have h2 : -(arg ((0 : ℝ) + (-1 : ℝ) * I) / π) = 1 / 2 := by
    have h3 : ((0 : ℝ) + (-1 : ℝ) * I : ℂ) = -I := by push_cast; ring
    have := Real.pi_ne_zero
    rw [h3, arg_neg_I]
    field_simp
  rw [h1, neg_zero, hR, zero_add] at hW₁
  rw [h2, hR] at hW₂
  have hfix := hV.mulVec_coordinate hW₀ hc hc'
  have hc₁ : coordinate a b w 1 c ≠ 0 := fun h0 => hc₀ (eq_of_coordinate_eq ha hb (hL c hc)
    (fun _ _ => by simp) (by rw [h0, map_zero]) (by rw [hV.2 c hc, h0, mulVec_zero, map_zero]))
  have key := sub_phase_add_sub_phase hc₁ hfix hd (r₁ := α) (r₂ := 1 / 2 + α)
    ⟨by linarith [hα.1], hα.2⟩ ⟨by linarith [hα.1], by linarith [hα.2]⟩ ?_
  · rw [hV.meetingAngle_eq hW₀, hV.meetingAngle_eq hW₁, hV.meetingAngle_eq hW₂]
    have h3 (U : unitaryGroup (Fin g) ℂ) : (U⁻¹ * V).1 = U.1ᴴ * V.1 := rfl
    simp only [h3] at key
    linarith
  · have hL' : ∀ z ∈ angleSide a b w (Function.update 1 j 1) (Function.update 0 j 0),
        IsCrossed (character w) z := fun z hz => hz.1
    have h3 := hV.isFixedProjection ha hb hW₁ hL hL' (hV.zero_mem ha hb hL)
      (hW₁.zero_mem ha hb hL') fun z hz hz' => ⟨0, by rw [h z hz hz', smul_zero]⟩
    rwa [map_zero, lineProjection, star_zero, vecMulVec_zero, smul_zero] at h3

end Vertex

/-- The velocities of conjugation are in all products of null lines. -/
theorem sq_sub_one_mem_angleSide {X Y : Fin g → ℝ}
    (h : ∀ i, X i * Real.sin (2 * π * w (.ofMul (b i))) =
      Y i * Real.sin (2 * π * w (.ofMul (a i)))) (h0 : ∀ i, X i ≠ 0 ∨ Y i ≠ 0) :
    (fun γ => (character w γ : ℂ) ^ 2 - 1) ∈ angleSide a b w X Y := by
  have h1 (γ : F) : (character w γ : ℂ) ^ 2 - 1 =
      2 * I * Real.sin (2 * π * w (.ofMul γ)) * exp (2 * π * w (.ofMul γ) * I) := by
    have h2 : (character w γ : ℂ) = exp (2 * π * w (.ofMul γ) * I) := by
      rw [character, MonoidHom.coe_mk, OneHom.coe_mk, Circle.coe_exp]
      push_cast
      rfl
    have h3 := Complex.two_sin (2 * π * w (.ofMul γ))
    have h4 : exp (-(2 * π * w (.ofMul γ)) * I) * exp (2 * π * w (.ofMul γ) * I) = 1 := by
      rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
    rw [h2]
    push_cast
    generalize exp (-(2 * π * w (.ofMul γ)) * I) = E' at h3 h4
    generalize exp (2 * π * w (.ofMul γ) * I) = E at h3 h4 ⊢
    linear_combination (-I * E) * h3 - (E' * E - E ^ 2) * I_sq + h4
  refine ⟨isCrossed_sq_sub_one _, fun i => ?_⟩
  have h2 : (character w (SU2Rep.commutatorProd a b i) : ℂ) ^ 2 - 1 = 0 := by
    rw [← squareCharacter_apply, squareCharacter_commutatorProd i i.2.le, sub_self]
  simp only [handleValue, h2, zero_div, zero_mul, sub_zero, h1, angleVector]
  have h3 : (X i : ℂ) * Real.sin (2 * π * w (.ofMul (b i))) =
      Y i * Real.sin (2 * π * w (.ofMul (a i))) := by exact_mod_cast h i
  rcases h0 i with hX | hY
  · have hX' : (X i : ℂ) ≠ 0 := by exact_mod_cast hX
    refine ⟨2 * I * Real.sin (2 * π * w (.ofMul (a i))) / X i, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination h3
  · have hY' : (Y i : ℂ) ≠ 0 := by exact_mod_cast hY
    refine ⟨2 * I * Real.sin (2 * π * w (.ofMul (b i))) / Y i, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
      linear_combination -h3
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp

/-- **The angles at a vertex that is not central.**  The common vectors of the first side with all
lines in the closed quadrant are the multiples of one. -/
theorem meetingAngle_vertex_of_ne (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i))
    {j : Fin g} (hwb : ∀ i ≠ j, w (.ofMul (b i)) = 0)
    (hx : Real.sin (2 * π * w (.ofMul (a j))) = 0) (hy : Real.sin (2 * π * w (.ofMul (b j))) = 0)
    (hxy : |w (.ofMul (a j)) + w (.ofMul (b j))| = 1 / 2) {L : Set (F → ℂ)}
    {V : unitaryGroup (Fin g) ℂ} (hV : HasMatrix a b w V.1 L)
    (hL : ∀ z ∈ L, IsCrossed (character w) z) {c : F → ℂ} (hc : c ∈ L)
    (h : ∀ X Y : ℝ, 0 ≤ X → Y ≤ 0 → X ≠ 0 ∨ Y ≠ 0 →
      c ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y) ∧
        ∀ z ∈ L, z ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y) →
          ∃ r : ℂ, z = r • c) {X Y : ℝ} (hX : 0 ≤ X) (hY : Y ≤ 0) (h0 : X ≠ 0 ∨ Y ≠ 0) :
    meetingAngle a b w L (angleSide a b w (Function.update 1 j X) (Function.update 0 j Y)) -
        arg (X + Y * I) / π =
      meetingAngle a b w L (angleSide a b w (Function.update 1 j 1) (Function.update 0 j 0)) := by
  obtain ⟨W, hW⟩ := exists_hasMatrix_vertex ha hb hwb hx hy hxy
  have : PreconnectedSpace (Icc (-(1 / 2) : ℝ) 0) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hd : (Pi.single j 1 : Fin g → ℂ) ≠ 0 := by simp
  let W' : Icc (-(1 / 2) : ℝ) 0 → unitaryGroup (Fin g) ℂ := fun α =>
    W * unitaryReflection (Pi.single j 1) hd (Circle.exp (2 * π * -α))
  have hW' : Continuous W' := continuous_const.mul
    ((continuous_unitaryReflection _ hd).comp (by fun_prop))
  -- the line with the argument `α`
  have hα (α : Icc (-(1 / 2) : ℝ) 0) : 0 ≤ Real.cos (π * α) ∧ Real.sin (π * α) ≤ 0 ∧
      (Real.cos (π * α) ≠ 0 ∨ Real.sin (π * α) ≠ 0) ∧
      arg (Real.cos (π * α) + Real.sin (π * α) * I) / π = α := by
    have hπ := Real.pi_pos
    have h1 := α.2.1
    have h2 := α.2.2
    refine ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith),
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith), ?_, ?_⟩
    · by_contra! h3
      have h4 := Real.sin_sq_add_cos_sq (π * α)
      rw [h3.1, h3.2] at h4
      norm_num at h4
    · rw [ofReal_cos, ofReal_sin, arg_cos_add_sin_mul_I ⟨by nlinarith, by nlinarith⟩,
        mul_div_cancel_left₀ _ hπ.ne']
  obtain ⟨A, hA⟩ := Circle.exp_surjective (unitaryDet V)
  obtain ⟨D, hD⟩ := Circle.exp_surjective (unitaryDet W)
  have key := isLocallyConstant_sub_phase (S := Icc (-(1 / 2) : ℝ) 0) (V := fun _ => V) (W := W')
    continuous_const hW' (A := fun _ => A / (2 * π)) (B := fun α => D / (2 * π) - α)
    continuous_const (by fun_prop) (fun _ => ?_) (fun α => ?_)
    (P := fun _ => lineProjection (coordinate a b w 1 c)) continuous_const fun α => ?_
  · have hα₀ : arg (X + Y * I) / π ∈ Icc (-(1 / 2)) 0 := by
      have hπ := Real.pi_pos
      have h1 : -(π / 2) ≤ arg (X + Y * I) :=
        neg_pi_div_two_le_arg_iff.2 (Or.inl (by simpa using hX))
      have h2 : arg (X + Y * I) ≤ 0 := by
        rcases hY.lt_or_eq with h3 | h3
        · exact (arg_neg_iff.2 (by simpa using h3)).le
        · rw [h3, ofReal_zero, zero_mul, add_zero, arg_ofReal_of_nonneg hX]
      exact ⟨by rw [le_div_iff₀ hπ]; linarith, div_nonpos_of_nonpos_of_nonneg h2 hπ.le⟩
    have h1 := key.apply_eq_of_preconnectedSpace ⟨_, hα₀⟩ ⟨0, by constructor <;> norm_num⟩
    have h2 := hW 1 0 (Or.inl one_ne_zero)
    have h3 : arg ((1 : ℝ) + (0 : ℝ) * I) / π = 0 := by simp
    rw [h3] at h2
    rw [hV.meetingAngle_eq (hW X Y h0), hV.meetingAngle_eq h2]
    change _ - (_ - _) - phase (1 - (W * _).1ᴴ * V.1) / π =
      _ - (_ - _) - phase (1 - (W * _).1ᴴ * V.1) / π at h1
    linarith
  · rw [← hA]
    congr 1
    field_simp
  · have h1 : unitaryDet (W' α) = unitaryDet W * Circle.exp (2 * π * -α) := by
      refine Subtype.ext ?_
      let d : Fin g → ℂ := Pi.single j 1
      change (W.1 * complexReflection d _).det = W.1.det * _
      rw [det_mul, det_complexReflection hd]
    rw [h1, ← hD, ← Circle.exp_add]
    congr 1
    field_simp
    ring
  · have h1 := hW _ _ (hα α).2.2.1
    rw [(hα α).2.2.2] at h1
    obtain ⟨h2, h3⟩ := h _ _ (hα α).1 (hα α).2.1 (hα α).2.2.1
    exact hV.isFixedProjection ha hb h1 hL (fun z hz => hz.1) hc h2 h3

end ComparisonTheorems.Walker

end
