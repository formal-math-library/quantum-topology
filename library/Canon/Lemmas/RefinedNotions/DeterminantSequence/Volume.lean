/-
Volume elements of the groups in an exact sequence.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.ExactBases
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.ExteriorLine

/-!
# Volume elements in exact sequences

The product of the members of a basis of a free group of finite rank generates its top exterior
power, the determinant of the group.  An exact sequence `0 → A₀ → C₀ → B₀ → A₁ → C₁ → B₁ → 0`
consists of four short exact sequences, and each of these makes the determinant of its middle term
the tensor product of the determinants of the other two.

## Main definitions

* `RefinedNotions.DeterminantSequence.volume`: the product of the members of a basis.
* `RefinedNotions.DeterminantSequence.Corresponds`: bases whose volume elements correspond under the
  isomorphisms of determinants that an exact sequence gives.

## Main statements

* `RefinedNotions.DeterminantSequence.corresponds_of_adapted`: adapted bases correspond.
* `RefinedNotions.DeterminantSequence.Corresponds.unit_det_eq`: the determinants of the changes of
  corresponding bases multiply.
-/

open Module StatementNotions.OpenModuli

universe w

noncomputable section

namespace RefinedNotions.DeterminantSequence

section Pieces

variable {V W : Type w} [AddCommGroup V] [AddCommGroup W] {m n : ℕ}

theorem mul_ιMulti_left (v : Basis (Fin (m + n)) ℤ V) (x : Fin n → V) :
    ExteriorAlgebra.ιMulti ℤ m (v ∘ Fin.castAdd n) * ExteriorAlgebra.ιMulti ℤ n x =
      (Matrix.of fun i j => v.repr (x j) (Fin.natAdd m i)).det •
        ExteriorAlgebra.ιMulti ℤ (m + n) v := by
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, alternatingMap_eq v]
  congr 1
  rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self finSumFinEquiv,
    show (v.toMatrix (Fin.append (v ∘ Fin.castAdd n) x)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks 1 (Matrix.of fun i j => v.repr (x j) (Fin.castAdd n i)) 0
        (Matrix.of fun i j => v.repr (x j) (Fin.natAdd m i)) from ?_, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul]
  ext (i | i) (j | j) <;>
    simp [Basis.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm, Fin.ext_iff]
  omega

theorem mul_ιMulti_right (v : Basis (Fin (m + n)) ℤ V) (x : Fin m → V) :
    ExteriorAlgebra.ιMulti ℤ m x * ExteriorAlgebra.ιMulti ℤ n (v ∘ Fin.natAdd m) =
      (Matrix.of fun i j => v.repr (x j) (Fin.castAdd n i)).det •
        ExteriorAlgebra.ιMulti ℤ (m + n) v := by
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, alternatingMap_eq v]
  congr 1
  rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self finSumFinEquiv,
    show (v.toMatrix (Fin.append x (v ∘ Fin.natAdd m))).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (Matrix.of fun i j => v.repr (x j) (Fin.castAdd n i)) 0
        (Matrix.of fun i j => v.repr (x j) (Fin.natAdd m i)) 1 from ?_,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  ext (i | i) (j | j) <;>
    simp [Basis.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm, Fin.ext_iff]
  omega

/-- A map takes the product of `k` vectors to a multiple of the product of `k` others whose
combinations are its values. -/
theorem map_ιMulti {k : ℕ} (g : V →ₗ[ℤ] W) (x : Fin k → V) (y : Fin k → W) (a : Fin k → Fin k → ℤ)
    (h : ∀ j, g (x j) = ∑ i, a i j • y i) : ExteriorAlgebra.map g (ExteriorAlgebra.ιMulti ℤ k x) =
      (Matrix.of a).det • ExteriorAlgebra.ιMulti ℤ k y := by
  let u : (Fin k → ℤ) →ₗ[ℤ] W := Fintype.linearCombination ℤ y
  have hx : g ∘ x = u ∘ fun j i => a i j := funext fun j => by
    simp [u, h, Fintype.linearCombination_apply]
  have hy : y = u ∘ Pi.basisFun ℤ (Fin k) := funext fun j => by simp [u]
  rw [ExteriorAlgebra.map_apply_ιMulti, hx, hy, ← ExteriorAlgebra.map_apply_ιMulti,
    ← ExteriorAlgebra.map_apply_ιMulti, alternatingMap_eq (Pi.basisFun ℤ (Fin k)), map_zsmul,
    Basis.det_apply]
  rfl

/-- For a short exact sequence, the product of the volume element of the first term and an element
of the exterior power of the second one depends on the image of this element only. -/
theorem exists_smul_left (v : Basis (Fin (m + n)) ℤ V) {g : V →ₗ[ℤ] W}
    (hg : ∀ i, g (v (Fin.castAdd n i)) = 0) {x : ExteriorAlgebra ℤ V} (hx : x ∈ ⋀[ℤ]^n V) :
    ∃ c : ℤ, ExteriorAlgebra.ιMulti ℤ m (v ∘ Fin.castAdd n) * x =
        c • ExteriorAlgebra.ιMulti ℤ (m + n) v ∧
      ExteriorAlgebra.map g x = c • ExteriorAlgebra.ιMulti ℤ n (g ∘ v ∘ Fin.natAdd m) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    refine ⟨_, mul_ιMulti_left v x, map_ιMulti g x _ _ fun j => ?_⟩
    conv_lhs => rw [← v.sum_repr (x j), map_sum, Fin.sum_univ_add]
    simp [hg]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    exact ⟨a + b, by rw [mul_add, ha, hb, add_smul], by rw [map_add, ha', hb', add_smul]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, ha'⟩ := hx
    exact ⟨r * a, by rw [mul_smul_comm, ha, mul_smul], by rw [map_zsmul, ha', mul_smul]⟩

/-- The same for products in the other order. -/
theorem exists_smul_right (v : Basis (Fin (m + n)) ℤ V) {g : V →ₗ[ℤ] W}
    (hg : ∀ i, g (v (Fin.natAdd m i)) = 0) {x : ExteriorAlgebra ℤ V} (hx : x ∈ ⋀[ℤ]^m V) :
    ∃ c : ℤ, x * ExteriorAlgebra.ιMulti ℤ n (v ∘ Fin.natAdd m) =
        c • ExteriorAlgebra.ιMulti ℤ (m + n) v ∧
      ExteriorAlgebra.map g x = c • ExteriorAlgebra.ιMulti ℤ m (g ∘ v ∘ Fin.castAdd n) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    refine ⟨_, mul_ιMulti_right v x, map_ιMulti g x _ _ fun j => ?_⟩
    conv_lhs => rw [← v.sum_repr (x j), map_sum, Fin.sum_univ_add]
    simp [hg]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    exact ⟨a + b, by rw [add_mul, ha, hb, add_smul], by rw [map_add, ha', hb', add_smul]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, ha'⟩ := hx
    exact ⟨r * a, by rw [smul_mul_assoc, ha, mul_smul], by rw [map_zsmul, ha', mul_smul]⟩

/-- Multiples of a volume element are equal only if the factors are. -/
theorem smul_ιMulti_injective (v : Basis (Fin m) ℤ V) {a b : ℤ}
    (h : a • ExteriorAlgebra.ιMulti ℤ m v = b • ExteriorAlgebra.ιMulti ℤ m v) : a = b := by
  obtain ⟨e, he⟩ := exists_topEquiv v
  have h' : a • exteriorPower.ιMulti ℤ m v = b • exteriorPower.ιMulti ℤ m v := Subtype.ext h
  rw [← he, ← map_zsmul, ← map_zsmul] at h'
  simpa using e.symm.injective h'

end Pieces

section Sequence

variable {A₀ B₀ C₀ A₁ B₁ C₁ : Type w} [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
  [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]

/-- The product of the members of a basis in the exterior algebra: a generator of the determinant of
the group. -/
abbrev volume {V : Type w} [AddCommGroup V] {n : ℕ} (b : Basis (Fin n) ℤ V) : ExteriorAlgebra ℤ V :=
  ExteriorAlgebra.ιMulti ℤ n b

/-- The volume elements of bases of the groups in an exact sequence
`0 → A₀ → C₀ → B₀ → A₁ → C₁ → B₁ → 0` correspond under the isomorphisms of determinants that the
sequence gives.  It consists of four short exact sequences `0 → V' → V → V'' → 0`, with `V` one of
the groups `C₀`, `B₀`, `A₁` and `C₁`.  Each of them identifies `det V' ⊗ det V''` with `det V`: the
image of an element of `det V'` is multiplied by an element over that of `det V''`. -/
def Corresponds (f₀ : A₀ →ₗ[ℤ] C₀) (g₀ : C₀ →ₗ[ℤ] B₀) (δ : B₀ →ₗ[ℤ] A₁) (f₁ : A₁ →ₗ[ℤ] C₁)
    (g₁ : C₁ →ₗ[ℤ] B₁) {p q r t e : ℕ} (a₀ : Basis (Fin p) ℤ A₀) (c₀ : Basis (Fin (p + q)) ℤ C₀)
    (b₀ : Basis (Fin (r + q)) ℤ B₀) (a₁ : Basis (Fin (r + t)) ℤ A₁)
    (c₁ : Basis (Fin (t + e)) ℤ C₁) (b₁ : Basis (Fin e) ℤ B₁) : Prop :=
  ∃ u ∈ ⋀[ℤ]^q C₀, ∃ w ∈ ⋀[ℤ]^r B₀, ∃ v ∈ ⋀[ℤ]^t A₁, ∃ u' ∈ ⋀[ℤ]^e C₁,
    volume c₀ = ExteriorAlgebra.map f₀ (volume a₀) * u ∧
    volume b₀ = w * ExteriorAlgebra.map g₀ u ∧
    volume a₁ = ExteriorAlgebra.map δ w * v ∧
    volume c₁ = ExteriorAlgebra.map f₁ v * u' ∧
    volume b₁ = ExteriorAlgebra.map g₁ u'

variable {f₀ : A₀ →ₗ[ℤ] C₀} {g₀ : C₀ →ₗ[ℤ] B₀} {δ : B₀ →ₗ[ℤ] A₁} {f₁ : A₁ →ₗ[ℤ] C₁}
  {g₁ : C₁ →ₗ[ℤ] B₁} {p q r t e : ℕ} {x₀ y₀ : Basis (Fin p) ℤ A₀} {x₁ y₁ : Basis (Fin (p + q)) ℤ C₀}
  {x₂ y₂ : Basis (Fin (r + q)) ℤ B₀} {x₃ y₃ : Basis (Fin (r + t)) ℤ A₁}
  {x₄ y₄ : Basis (Fin (t + e)) ℤ C₁} {x₅ y₅ : Basis (Fin e) ℤ B₁}

theorem volume_eq_append {V : Type w} [AddCommGroup V] {m n : ℕ} (v : Basis (Fin (m + n)) ℤ V) :
    volume v = ExteriorAlgebra.ιMulti ℤ m (v ∘ Fin.castAdd n) *
      ExteriorAlgebra.ιMulti ℤ n (v ∘ Fin.natAdd m) := by
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact congrArg _ (Fin.append_castAdd_natAdd (f := v)).symm

/-- Bases that the maps of the sequence send to each other correspond. -/
theorem corresponds_of_adapted (h₀ : ∀ k, f₀ (x₀ k) = x₁ (k.castAdd q))
    (h₁ : ∀ k : Fin q, g₀ (x₁ (k.natAdd p)) = x₂ (k.natAdd r))
    (h₂ : ∀ k : Fin r, δ (x₂ (k.castAdd q)) = x₃ (k.castAdd t))
    (h₃ : ∀ k : Fin t, f₁ (x₃ (k.natAdd r)) = x₄ (k.castAdd e))
    (h₄ : ∀ k, g₁ (x₄ (k.natAdd t)) = x₅ k) : Corresponds f₀ g₀ δ f₁ g₁ x₀ x₁ x₂ x₃ x₄ x₅ := by
  have mem : ∀ {V : Type w} [AddCommGroup V] {n : ℕ} (v : Fin n → V),
      ExteriorAlgebra.ιMulti ℤ n v ∈ ⋀[ℤ]^n V := fun v =>
    ExteriorAlgebra.ιMulti_range ℤ _ ⟨v, rfl⟩
  refine ⟨_, mem (x₁ ∘ Fin.natAdd p), _, mem (x₂ ∘ Fin.castAdd q), _, mem (x₃ ∘ Fin.natAdd r), _,
    mem (x₄ ∘ Fin.natAdd t), ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [volume_eq_append (m := p), volume_eq_append (m := r), volume_eq_append (m := t),
      ExteriorAlgebra.map_apply_ιMulti]
  · rw [show f₀ ∘ x₀ = x₁ ∘ Fin.castAdd q from funext h₀]
  · rw [show g₀ ∘ x₁ ∘ Fin.natAdd p = x₂ ∘ Fin.natAdd r from funext h₁]
  · rw [show δ ∘ x₂ ∘ Fin.castAdd q = x₃ ∘ Fin.castAdd t from funext h₂]
  · rw [show f₁ ∘ x₃ ∘ Fin.natAdd r = x₄ ∘ Fin.castAdd e from funext h₃]
  · rw [show g₁ ∘ x₄ ∘ Fin.natAdd t = x₅ from funext h₄]

/-- Bases that correspond differ from adapted bases by determinants that multiply. -/
theorem Corresponds.unit_det_eq_of_adapted (H : Corresponds f₀ g₀ δ f₁ g₁ y₀ y₁ y₂ y₃ y₄ y₅)
    (hf : ∀ x, g₀ (f₀ x) = 0) (hg : ∀ x, δ (g₀ x) = 0) (hδ : ∀ x, f₁ (δ x) = 0)
    (hf₁ : ∀ x, g₁ (f₁ x) = 0) (h₀ : ∀ k, f₀ (x₀ k) = x₁ (k.castAdd q))
    (h₁ : ∀ k : Fin q, g₀ (x₁ (k.natAdd p)) = x₂ (k.natAdd r))
    (h₂ : ∀ k : Fin r, δ (x₂ (k.castAdd q)) = x₃ (k.castAdd t))
    (h₃ : ∀ k : Fin t, f₁ (x₃ (k.natAdd r)) = x₄ (k.castAdd e))
    (h₄ : ∀ k, g₁ (x₄ (k.natAdd t)) = x₅ k) :
    (x₁.isUnit_det y₁).unit * (x₄.isUnit_det y₄).unit =
      ((x₂.isUnit_det y₂).unit * (x₅.isUnit_det y₅).unit) *
        ((x₀.isUnit_det y₀).unit * (x₃.isUnit_det y₃).unit) := by
  obtain ⟨u, hu, w, hw, v, hv, u', hu', l₁, l₂, l₃, l₄, l₅⟩ := H
  obtain ⟨a, ha, ha'⟩ := exists_smul_left x₁ (fun k => by rw [← h₀, hf]) hu
  obtain ⟨b, hb, hb'⟩ := exists_smul_right x₂ (fun k => by rw [← h₁, hg]) hw
  obtain ⟨c, hc, hc'⟩ := exists_smul_left x₃ (fun k => by rw [← h₂, hδ]) hv
  obtain ⟨d, hd, hd'⟩ := exists_smul_left x₄ (fun k => by rw [← h₃, hf₁]) hu'
  rw [show g₀ ∘ x₁ ∘ Fin.natAdd p = x₂ ∘ Fin.natAdd r from funext h₁] at ha'
  rw [show δ ∘ x₂ ∘ Fin.castAdd q = x₃ ∘ Fin.castAdd t from funext h₂] at hb'
  rw [show f₁ ∘ x₃ ∘ Fin.natAdd r = x₄ ∘ Fin.castAdd e from funext h₃] at hc'
  rw [show g₁ ∘ x₄ ∘ Fin.natAdd t = x₅ from funext h₄] at hd'
  have d₁ : x₁.det y₁ = x₀.det y₀ * a := smul_ιMulti_injective x₁
    ((alternatingMap_eq x₁ (ExteriorAlgebra.ιMulti ℤ _) y₁).symm.trans (l₁.trans (by
      rw [volume, alternatingMap_eq x₀ (ExteriorAlgebra.ιMulti ℤ _) y₀, map_zsmul,
        ExteriorAlgebra.map_apply_ιMulti, show f₀ ∘ x₀ = x₁ ∘ Fin.castAdd q from funext h₀,
        smul_mul_assoc, ha, mul_smul])))
  have d₂ : x₂.det y₂ = a * b := smul_ιMulti_injective x₂
    ((alternatingMap_eq x₂ (ExteriorAlgebra.ιMulti ℤ _) y₂).symm.trans (l₂.trans (by
      rw [ha', mul_smul_comm, hb, mul_smul])))
  have d₃ : x₃.det y₃ = b * c := smul_ιMulti_injective x₃
    ((alternatingMap_eq x₃ (ExteriorAlgebra.ιMulti ℤ _) y₃).symm.trans (l₃.trans (by
      rw [hb', smul_mul_assoc, hc, mul_smul])))
  have d₄ : x₄.det y₄ = c * d := smul_ιMulti_injective x₄
    ((alternatingMap_eq x₄ (ExteriorAlgebra.ιMulti ℤ _) y₄).symm.trans (l₄.trans (by
      rw [hc', smul_mul_assoc, hd, mul_smul])))
  have d₅ : x₅.det y₅ = d := smul_ιMulti_injective x₅
    ((alternatingMap_eq x₅ (ExteriorAlgebra.ιMulti ℤ _) y₅).symm.trans (l₅.trans hd'))
  have hb₁ : b * b = 1 :=
    Int.isUnit_mul_self (isUnit_of_mul_isUnit_left (d₃ ▸ x₃.isUnit_det y₃))
  refine Units.ext ?_
  simp only [Units.val_mul, IsUnit.unit_spec]
  rw [d₁, d₂, d₃, d₄, d₅]
  linear_combination (-(x₀.det y₀ * a * c * d)) * hb₁

/-- The determinants of the changes of bases that correspond multiply. -/
theorem Corresponds.unit_det_eq (H : Corresponds f₀ g₀ δ f₁ g₁ x₀ x₁ x₂ x₃ x₄ x₅)
    (H' : Corresponds f₀ g₀ δ f₁ g₁ y₀ y₁ y₂ y₃ y₄ y₅) (h₀ : Function.Injective f₀)
    (h₁ : Function.Exact f₀ g₀) (h₂ : Function.Exact g₀ δ) (h₃ : Function.Exact δ f₁)
    (h₄ : Function.Exact f₁ g₁) (h₅ : Function.Surjective g₁) :
    (x₁.isUnit_det y₁).unit * (x₄.isUnit_det y₄).unit =
      ((x₂.isUnit_det y₂).unit * (x₅.isUnit_det y₅).unit) *
        ((x₀.isUnit_det y₀).unit * (x₃.isUnit_det y₃).unit) := by
  have := Module.Finite.of_basis x₀
  have := Module.Finite.of_basis x₁
  have := Module.Finite.of_basis x₂
  have := Module.Finite.of_basis x₃
  have := Module.Finite.of_basis x₅
  have := Module.Free.of_basis x₀
  have := Module.Free.of_basis x₂
  have := Module.Free.of_basis x₃
  have := Module.Free.of_basis x₄
  have := Module.Free.of_basis x₅
  obtain ⟨p', q', r', t', e', z₀, z₃, z₂, z₅, z₁, z₄, k₀, k₁, k₂, k₃, k₄⟩ :=
    exists_bases_of_exact h₀ h₁ h₂ h₃ h₄ h₅
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x₀.indexEquiv z₀⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x₅.indexEquiv z₅⟩
  obtain rfl := Nat.add_left_cancel (Fin.equiv_iff_eq.1 ⟨x₁.indexEquiv z₁⟩)
  obtain rfl := Nat.add_right_cancel (Fin.equiv_iff_eq.1 ⟨x₄.indexEquiv z₄⟩)
  obtain rfl := Nat.add_right_cancel (Fin.equiv_iff_eq.1 ⟨x₂.indexEquiv z₂⟩)
  have K := H.unit_det_eq_of_adapted h₁.apply_apply_eq_zero h₂.apply_apply_eq_zero
    h₃.apply_apply_eq_zero h₄.apply_apply_eq_zero k₀ k₁ k₂ k₃ k₄
  have K' := H'.unit_det_eq_of_adapted h₁.apply_apply_eq_zero h₂.apply_apply_eq_zero
    h₃.apply_apply_eq_zero h₄.apply_apply_eq_zero k₀ k₁ k₂ k₃ k₄
  rw [unit_det_mul z₀ x₀ y₀, unit_det_mul z₁ x₁ y₁, unit_det_mul z₂ x₂ y₂, unit_det_mul z₃ x₃ y₃,
    unit_det_mul z₄ x₄ y₄, unit_det_mul z₅ x₅ y₅, mul_mul_mul_comm, K] at K'
  exact mul_right_cancel (K'.trans ((congrArg₂ (· * ·) (mul_mul_mul_comm _ _ _ _)
    (mul_mul_mul_comm _ _ _ _)).trans (mul_mul_mul_comm _ _ _ _)))

end Sequence

end RefinedNotions.DeterminantSequence

end
