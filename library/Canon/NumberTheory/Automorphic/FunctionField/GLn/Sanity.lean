import Canon.NumberTheory.Automorphic.FunctionField.GLn
import Canon.NumberTheory.Automorphic.FunctionField.Satake
import Mathlib.LinearAlgebra.Matrix.Transvection

open Matrix Matrix.GeneralLinearGroup FunctionField

noncomputable section

namespace GLnSanity

/-- The elementary unipotent `1 + c E_{ij}` (`i ≠ j`) as an element of `GL_n(R)`. -/
def tv {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (h : i ≠ j) (c : R) : GL (Fin n) R :=
  ⟨transvection i j c, transvection i j (-c),
    by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩

/-- The diagonal matrix `diag(2, 3)` in `GL_2(ℚ)`. -/
def diagTwoThree : GL (Fin 2) ℚ :=
  ⟨diagonal ![2, 3], diagonal ![1 / 2, 1 / 3], by
    rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal],
    by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal]⟩

/-- `M_{0} ⊆ Mat_2(ℚ)`, the radical of the upper parabolic with `S = {0}`. -/
abbrev S0 : Set (Fin 2) := {0}

/-- The matrix `E_{01}` as an element of `M_{0}`. -/
def e01 : offBlock ℚ S0 :=
  ⟨single 0 1 1, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The upper unipotent `[[1, 1], [0, 1]]` lies in the Borel subgroup. -/
theorem tv01_mem_borel : tv (0 : Fin 2) 1 (by decide) (1 : ℚ) ∈ borel (Fin 2) ℚ := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [tv, transvection]

/-- The lower unipotent `[[1, 0], [1, 1]]` does not lie in the Borel subgroup. -/
theorem tv10_not_mem_borel : tv (1 : Fin 2) 0 (by decide) (1 : ℚ) ∉ borel (Fin 2) ℚ := by
  intro h; have := h (i := 1) (j := 0) (by decide); simp [tv, transvection] at this

/-- The upper unipotent `[[1, 1], [0, 1]]` is not in the diagonal torus. -/
theorem tv01_not_mem_diagonalTorus :
    tv (0 : Fin 2) 1 (by decide) (1 : ℚ) ∉ diagonalTorus (Fin 2) ℚ := by
  intro h
  have := (Subgroup.mem_inf.1 h).2 (i := 0) (j := 1) (by decide)
  simp [tv, transvection] at this

/-- The non-scalar diagonal matrix `diag(2, 3)` is in the diagonal torus. -/
theorem diagTwoThree_mem_diagonalTorus : diagTwoThree ∈ diagonalTorus (Fin 2) ℚ :=
  Subgroup.mem_inf.2 ⟨blockTriangular_diagonal _, blockTriangular_diagonal _⟩

/-- `P ⊆ GL_3` contains the lower unipotent `1 + E_{10}`, so `P` is strictly larger than `B`. -/
theorem tv10_mem_lastRowParabolic :
    tv (1 : Fin 3) 0 (by decide) (1 : ℚ) ∈ lastRowParabolic ℚ 3 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [tv, transvection]

/-- `P ⊆ GL_3` does not contain `1 + E_{20}`: its last row must be `(0, 0, *)`. -/
theorem tv20_not_mem_lastRowParabolic :
    tv (2 : Fin 3) 0 (by decide) (1 : ℚ) ∉ lastRowParabolic ℚ 3 := by
  intro h; have := h (i := 2) (j := 0) (by decide); simp [tv, transvection] at this

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A scalar matrix with nonzero integral (not necessarily unit) entry lies in `GL^J_n(K_x)^+`. -/
theorem scalar_mem_twistedIntegralGL (n : ℕ) (x : Place k F) (δ c : x.Completionˣ)
    (hc : (c : x.Completion) ∈ x.integers) :
    GeneralLinearGroup.scalar (Fin n) c ∈ x.twistedIntegralGL n δ := by
  intro i j
  by_cases h : i = j
  · subst h; simpa [GeneralLinearGroup.scalar] using hc
  · simp [GeneralLinearGroup.scalar, h]

/-- `[[1, δ], [0, 1]]` lies in `GL^J_2(K_x)^+`: the `(0, 1)` entry may lie in `δ O_x`. -/
theorem tv01_mem_twistedIntegralGL (x : Place k F) (δ : x.Completionˣ) :
    tv (0 : Fin 2) 1 (by decide) (δ : x.Completion) ∈ x.twistedIntegralGL 2 δ := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [tv, transvection]

/-- `[[1, c], [0, 1]]` with `c ∉ O_x` is not in the untwisted `GL_2(K_x)^+`. -/
theorem tv01_not_mem_twistedIntegralGL_one (x : Place k F) (c : x.Completion)
    (hc : c ∉ x.integers) : tv (0 : Fin 2) 1 (by decide) c ∉ x.twistedIntegralGL 2 1 := by
  intro h; have := h 0 1; simp [tv, transvection] at this; exact hc this

/-- `[[1, δ], [0, 1]]` lies in `GL^J_2(A)^+` for the idèle `δ`. -/
theorem tv01_mem_twistedIntegralAdelicGL (δ : (AdeleRing k F)ˣ) :
    tv (0 : Fin 2) 1 (by decide) (δ : AdeleRing k F) ∈ twistedIntegralAdelicGL 2 δ := by
  refine Submonoid.mem_iInf.2 fun x => Submonoid.mem_comap.2 ?_
  have hx : (δ : AdeleRing k F) x ≠ 0 :=
    (Units.map (RestrictedProduct.evalMonoidHom (fun y : Place k F => y.Completion) x) δ).ne_zero
  intro i j; fin_cases i <;> fin_cases j <;> simp [tv, transvection, hx]

/-- `E_{01}` lies in `M_{0}`, the radical of the parabolic stabilising `span(e_0)`. -/
theorem single01_mem_offBlock : single (0 : Fin 2) 1 (1 : ℚ) ∈ offBlock ℚ S0 := e01.2

/-- `E_{10}` does not lie in `M_{0}` (it is in the opposite radical). -/
theorem single10_not_mem_offBlock : single (1 : Fin 2) 0 (1 : ℚ) ∉ offBlock ℚ S0 := by
  intro h; have := h 1 0 (by simp); simp at this

/-- The unipotent `1 + E_{01}` has `(0, 1)` entry `+1`. -/
theorem offBlockUnipotent_e01 : offBlockUnipotent S0 e01 0 1 = 1 := by
  change (1 + single (0 : Fin 2) 1 (1 : ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 1
  simp

/-- A rational adelic matrix vanishing at one place vanishes at every place (`F ↪ K_x`). -/
theorem IsRationalMatrix.eq_zero_of_eq_zero {ι : Type*} {X : Matrix ι ι (AdeleRing k F)}
    (hX : IsRationalMatrix k F X) {i j : ι} {x : Place k F} (h : X i j x = 0) (y : Place k F) :
    X i j y = 0 := by
  obtain ⟨γ, hγ⟩ := hX
  rw [hγ] at h ⊢
  have : γ i j = 0 := by simpa using h
  simp [this]

/-- A nonzero cuspidal function forces `χ(z) = 1` on every rational scalar idèle `z`. -/
theorem central_character_eq_one {E : Type*} [Field E] {n : ℕ} {χ : (AdeleRing k F)ˣ →* Eˣ}
    {f : GL (Fin n) (AdeleRing k F) → E} (hf : f ∈ cuspidalAutomorphicForms k F E n χ)
    (z : (AdeleRing k F)ˣ)
    (hz : IsRationalMatrix k F
      (GeneralLinearGroup.scalar (Fin n) z : Matrix (Fin n) (Fin n) (AdeleRing k F)))
    (g : GL (Fin n) (AdeleRing k F)) (hg : f g ≠ 0) : χ z = 1 := by
  obtain ⟨r, -, c, -⟩ := hf
  have hcomm : GeneralLinearGroup.scalar (Fin n) z * g = g * GeneralLinearGroup.scalar (Fin n) z :=
    Units.ext (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _)
  have h := c z g
  rw [hcomm, r g _ hz] at h
  have h0 : ((χ z : E) - 1) * f g = 0 := by rw [sub_mul, ← h, one_mul, sub_self]
  exact Units.ext (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hg))

/-- For `GL_1` (no proper parabolic) the constant `1` is cuspidal of trivial central character. -/
theorem one_mem_cuspidalAutomorphicForms_one (E : Type*) [Field E] :
    (fun _ => (1 : E)) ∈ cuspidalAutomorphicForms k F E 1 1 :=
  ⟨fun _ _ _ => rfl, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩, fun _ _ => by simp,
    fun _ ⟨i, hi⟩ ⟨j, hj⟩ _ => (hj (Subsingleton.elim i j ▸ hi)).elim⟩

/-- `F = k` has no places, since a valuation subring containing `k = F` is everything. -/
instance : IsEmpty (Place ℚ ℚ) :=
  ⟨fun x => x.2.1 (ValuationSubring.ext _ _ fun c =>
    ⟨fun _ => ValuationSubring.mem_top c, fun _ => by simpa using x.2.2 c⟩)⟩

/-- With no places `L_0(GL_2)` is zero: the constant `1` is not cuspidal. -/
theorem one_not_mem_cuspidalAutomorphicForms_rat :
    (fun _ => (1 : ℚ)) ∉ cuspidalAutomorphicForms ℚ ℚ ℚ 2 1 := by
  rintro ⟨-, -, -, hc⟩
  have hsub : ∀ X Y : offBlock (AdeleRing ℚ ℚ) S0, X = Y := fun X Y =>
    Subtype.ext (Matrix.ext fun i j => RestrictedProduct.ext _ _ fun x => isEmptyElim x)
  have key := hc S0 ⟨0, rfl⟩ ⟨1, by simp⟩ 1
  have : ∀ φ ∈ Submodule.span ℚ {φ : offBlock (AdeleRing ℚ ℚ) S0 → ℚ |
      ∃ (ψ : _ → ℚ) (Y : _),
      IsLocallyConstant ψ ∧ (∀ X Z : offBlock (AdeleRing ℚ ℚ) S0,
        IsRationalMatrix ℚ ℚ (Z : Matrix (Fin 2) (Fin 2) (AdeleRing ℚ ℚ)) →
          ψ (X + Z) = ψ X) ∧
      φ = fun X => ψ X - ψ (X + Y)}, φ 0 = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ h =>
      obtain ⟨ψ, Y, -, -, rfl⟩ := h
      simp [hsub (0 + Y) 0]
    | zero => rfl
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul _ _ _ h => simp [h]
  exact one_ne_zero (this _ key)

/-- `L_0` is stable under left translation `f ↦ f(h⁻¹ ·)` by `GL_n(A)`: it is a representation. -/
theorem leftTranslate_mem_cuspidalAutomorphicForms {E : Type*} [Field E] {n : ℕ}
    {χ : (AdeleRing k F)ˣ →* Eˣ} {f : GL (Fin n) (AdeleRing k F) → E}
    (hf : f ∈ cuspidalAutomorphicForms k F E n χ) (h : GL (Fin n) (AdeleRing k F)) :
    (fun g => f (h⁻¹ * g)) ∈ cuspidalAutomorphicForms k F E n χ := by
  obtain ⟨r, ⟨H, hH, s⟩, c, u⟩ := hf
  refine ⟨fun g γ hγ => ?_, ⟨H.comap (MulAut.conj h⁻¹).toMonoidHom, ?_, fun h' hh' g => ?_⟩,
    fun z g => ?_, fun S h1 h2 g => ?_⟩
  · simp only [← mul_assoc, r _ γ hγ]
  · exact hH.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · have e : h⁻¹ * (h' * g) = (h⁻¹ * h' * h⁻¹⁻¹) * (h⁻¹ * g) := by group
    show f (h⁻¹ * (h' * g)) = f (h⁻¹ * g)
    rw [e]; exact s _ hh' _
  · have hcomm : h⁻¹ * (GeneralLinearGroup.scalar (Fin n) z * g) =
        GeneralLinearGroup.scalar (Fin n) z * (h⁻¹ * g) := by
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      exact Units.ext (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm
    simp only [hcomm, c z]
  · simpa only [mul_assoc] using u S h1 h2 (h⁻¹ * g)

section Agreement

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The rows `{i | i < r}`: `P_S` for this `S` is the standard parabolic of type `(r, n - r)`. -/
abbrev firstRows (n r : ℕ) : Set (Fin n) := {i | (i : ℕ) < r}

/-- The `S × Sᶜ` block of a matrix, as an element of `M_S`. -/
def offBlockPart (S : Set (Fin n)) [DecidablePred (· ∈ S)] (M : Matrix (Fin n) (Fin n) A) :
    offBlock A S :=
  ⟨fun i j => if i ∈ S ∧ j ∉ S then M i j else 0, fun _ _ h => if_neg h⟩

/-- Two elements of `M_S` multiply to zero (`M_S · M_S = 0`). -/
theorem offBlock_mul_eq_zero {S : Set (Fin n)} (X Y : offBlock A S) :
    (X : Matrix (Fin n) (Fin n) A) * Y = 0 := by
  ext i j
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l ∈ S
  · rw [X.2 i l (fun h => h.2 hl), zero_mul]
  · rw [Y.2 l j (fun h => hl h.1), mul_zero]

/-- `X ↦ 1 + X` is a homomorphism `(M_S, +) → GL`. -/
theorem offBlockUnipotent_add (S : Set (Fin n)) (X Y : offBlock A S) :
    offBlockUnipotent S (X + Y) = offBlockUnipotent S X * offBlockUnipotent S Y := by
  refine Units.ext ?_
  change 1 + ((X : Matrix (Fin n) (Fin n) A) + Y) = (1 + X) * (1 + Y)
  rw [mul_add, add_mul, add_mul, offBlock_mul_eq_zero, one_mul, mul_one, one_mul]; abel

/-- `(1 + X)⁻¹ = 1 - X`. -/
theorem offBlockUnipotent_neg (S : Set (Fin n)) (X : offBlock A S) :
    offBlockUnipotent S (-X) = (offBlockUnipotent S X)⁻¹ :=
  Units.ext (sub_eq_add_neg (1 : Matrix (Fin n) (Fin n) A) X).symm

/-- The `S × Sᶜ` block of `1 + X` is `X`. -/
theorem offBlockPart_offBlockUnipotent (S : Set (Fin n)) [DecidablePred (· ∈ S)]
    (X : offBlock A S) : offBlockPart S (offBlockUnipotent S X : Matrix (Fin n) (Fin n) A) = X := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change (if i ∈ S ∧ j ∉ S then (1 + (X : Matrix (Fin n) (Fin n) A)) i j else 0) =
    (X : Matrix (Fin n) (Fin n) A) i j
  split_ifs with h
  · rw [Matrix.add_apply, one_apply_ne (by rintro rfl; exact h.2 h.1), zero_add]
  · exact (X.2 i j h).symm

/-- The entries of `1 + X`. -/
theorem offBlockUnipotent_apply (S : Set (Fin n)) (X : offBlock A S) (i j : Fin n) :
    (offBlockUnipotent S X : Matrix (Fin n) (Fin n) A) i j =
      (1 : Matrix (Fin n) (Fin n) A) i j + (X : Matrix (Fin n) (Fin n) A) i j :=
  rfl

/-- `1 + X` with `X ∈ M_{firstRows n r}` lies in the standard radical `N_r`. -/
theorem isInUnipotentRadical_offBlockUnipotent (r : ℕ) (X : offBlock A (firstRows n r)) :
    IsInUnipotentRadical r (offBlockUnipotent _ X) := by
  intro i j
  have hX : ∀ i j : Fin n, ¬((i : ℕ) < r ∧ ¬(j : ℕ) < r) → (X : Matrix (Fin n) (Fin n) A) i j = 0 :=
    X.2
  rw [offBlockUnipotent_apply]
  split_ifs with h1 h2
  · subst h1; rw [one_apply_eq, hX i i fun h => h.2 h.1, add_zero]
  · rfl
  · rw [one_apply_ne h1, zero_add]
    exact hX i j fun h => h2 ⟨h.1, not_lt.1 h.2⟩

/-- Every `y ∈ N_r` is `1 + X` with `X` its `firstRows n r × (firstRows n r)ᶜ` block. -/
theorem eq_offBlockUnipotent_of_isInUnipotentRadical {r : ℕ} {y : GL (Fin n) A}
    (hy : IsInUnipotentRadical r y) :
    y = offBlockUnipotent (firstRows n r) (offBlockPart _ (y : Matrix _ _ A)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change y i j = (1 : Matrix (Fin n) (Fin n) A) i j + (if (i : ℕ) < r ∧ ¬(j : ℕ) < r then
    y i j else 0)
  rw [hy i j]
  by_cases hij : i = j
  · subst hij; simp
  · rw [one_apply_ne hij, zero_add, if_neg hij]
    by_cases h : (i : ℕ) < r ∧ r ≤ j
    · rw [if_pos h, if_pos ⟨h.1, not_lt.2 h.2⟩, hy i j, if_neg hij, if_pos h]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, not_lt.1 h'.2⟩]

/-- On `N_r` the block projection is additive: `(ab)_S = a_S + b_S`. -/
theorem offBlockPart_mul {r : ℕ} {a b : GL (Fin n) A} (ha : IsInUnipotentRadical r a)
    (hb : IsInUnipotentRadical r b) :
    offBlockPart (firstRows n r) ((a * b : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) =
      offBlockPart _ (a : Matrix (Fin n) (Fin n) A) +
        offBlockPart _ (b : Matrix (Fin n) (Fin n) A) := by
  conv_lhs => rw [eq_offBlockUnipotent_of_isInUnipotentRadical ha,
    eq_offBlockUnipotent_of_isInUnipotentRadical hb, ← offBlockUnipotent_add,
    offBlockPart_offBlockUnipotent]

/-- A ring homomorphism maps `N_r` into `N_r`. -/
theorem isInUnipotentRadical_map {B : Type*} [CommRing B] (φ : A →+* B) {r : ℕ}
    {γ : GL (Fin n) A} (hγ : IsInUnipotentRadical r γ) :
    IsInUnipotentRadical r (GeneralLinearGroup.map φ γ) := by
  intro i j
  show φ ((γ : Matrix (Fin n) (Fin n) A) i j) = if i = j then 1 else
    if (i : ℕ) < r ∧ r ≤ j then φ ((γ : Matrix (Fin n) (Fin n) A) i j) else 0
  rw [hγ i j]
  split_ifs <;> simp

end Agreement

/-- Agreement with `Satake.lean`'s cuspidality: if `f ∈ L_0(GL_n(A)/GL_n(K), χ)` (right quotient,
all two-block parabolics), then `g ↦ f(g⁻¹)` is cuspidal in the sense of
`Matrix.GeneralLinearGroup.IsCuspidal` (left quotient, standard radicals `N_r`) for the diagonal
`ι : F → A`. -/
theorem isCuspidal_inv_of_mem_cuspidalAutomorphicForms {E : Type*} [Field E] {n : ℕ}
    {χ : (AdeleRing k F)ˣ →* Eˣ} {f : GL (Fin n) (AdeleRing k F) → E}
    (hf : f ∈ cuspidalAutomorphicForms k F E n χ) (ι : F →+* AdeleRing k F)
    (hι : ∀ (c : F) (x : Place k F), ι c x = (c : x.Completion)) :
    IsCuspidal ι (fun g => f g⁻¹) := by
  intro r hr0 hrn g
  obtain ⟨-, -, -, hc⟩ := hf
  obtain ⟨m, c, φ, hsum⟩ := Submodule.mem_span_set'.1
    (hc (firstRows n r) ⟨⟨0, by omega⟩, hr0⟩ ⟨⟨r, hrn⟩, lt_irrefl r⟩ g⁻¹)
  choose ψ Y hlc hinv hφ using fun j => (φ j).2
  have hP : Continuous fun y : GL (Fin n) (AdeleRing k F) =>
      offBlockPart (firstRows n r) (y : Matrix (Fin n) (Fin n) (AdeleRing k F)) :=
    Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
      continuous_if_const _ (fun _ => Units.continuous_val.matrix_elem i j)
        (fun _ => continuous_const)) _
  refine ⟨m, fun j y => c j * ψ j (-offBlockPart (firstRows n r)
      (y : Matrix (Fin n) (Fin n) (AdeleRing k F))),
    fun j => offBlockUnipotent (firstRows n r) (-Y j), fun j => ⟨?_,
      isInUnipotentRadical_offBlockUnipotent r _, fun γ y hγ hy => ?_⟩, fun y hy => ?_⟩
  · exact ((hlc j).comp_continuous (continuous_neg.comp hP)).comp (c j * ·)
  · have hrat : IsRationalMatrix k F (offBlockPart (firstRows n r)
        ((GeneralLinearGroup.map ι γ : GL (Fin n) (AdeleRing k F)) :
          Matrix (Fin n) (Fin n) (AdeleRing k F)) : Matrix (Fin n) (Fin n) (AdeleRing k F)) := by
      refine ⟨fun i j => if (i : ℕ) < r ∧ ¬(j : ℕ) < r then (γ : Matrix (Fin n) (Fin n) F) i j
        else 0, fun i j x => ?_⟩
      show (if (i : ℕ) < r ∧ ¬(j : ℕ) < r then ι ((γ : Matrix (Fin n) (Fin n) F) i j) else 0) x = _
      beta_reduce
      by_cases h : (i : ℕ) < r ∧ ¬(j : ℕ) < r
      · rw [if_pos h, if_pos h, hι]
      · rw [if_neg h, if_neg h]; simpa using UniformSpace.Completion.coe_zero.symm
    simp only
    rw [← hinv j _ _ hrat, offBlockPart_mul (isInUnipotentRadical_map ι hγ) hy]
    congr 2
    abel
  · have h1 : f (y * g)⁻¹ = (∑ j, c j • (φ j : offBlock (AdeleRing k F) (firstRows n r) → E))
        (-offBlockPart (firstRows n r) (y : Matrix (Fin n) (Fin n) (AdeleRing k F))) := by
      rw [hsum]
      beta_reduce
      rw [offBlockUnipotent_neg, ← eq_offBlockUnipotent_of_isInUnipotentRadical hy,
        _root_.mul_inv_rev]
    beta_reduce
    rw [h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [offBlockPart_mul hy (isInUnipotentRadical_offBlockUnipotent r _),
      offBlockPart_offBlockUnipotent, Pi.smul_apply, hφ j, smul_eq_mul, mul_sub, neg_add,
      neg_neg]

end GLnSanity

end
