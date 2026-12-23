/-
The adjoint of the exterior derivative for a star operator.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.L2

/-!
# The adjoint of the exterior derivative

By Stokes' theorem an operator `δ` with `d (star x) = star (δ x)` is the adjoint of the exterior
derivative for the scalar products of a star operator.  The exterior derivative squares to zero
and commutes with the product by a closed form of even degree.

## Main definitions and results

* `HodgeRiemann.ChartAtlas.integral_extD_mul`: integration by parts.
* `HodgeRiemann.HodgeStar.diff`, `HodgeRiemann.HodgeStar.mulMap`: the exterior derivative and
  the product by a form between the spaces of global forms.
* `HodgeRiemann.HodgeStar.inner_diff`: adjointness.
* `HodgeRiemann.HodgeStar.diff_diff`, `HodgeRiemann.HodgeStar.exists_mulMap_diff_eq`.
-/

open scoped ContDiff InnerProductSpace

noncomputable section

namespace HodgeRiemann

theorem hodgeSign_succ (k : ℕ) : hodgeSign (k + 1) = (-1) ^ (k + 1) * hodgeSign k := by
  have h : (k + 1) * (k + 1 + 1) / 2 = (k + 1) + k * (k + 1) / 2 := by
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos, add_comm]
  rw [hodgeSign, hodgeSign, h, pow_add]

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {a b w : ι → (Fin d → ℂ) → Form d}

/-- Integration by parts. -/
theorem integral_extD_mul {k : ℕ} (ha : X.IsGlobal a) (hk : a ∈ gr k) (hb : X.IsGlobal b) :
    X.integral (extD a * b) = (-1) ^ (k + 1) * X.integral (a * extD b) := by
  have h := X.integral_extD (X.globalForms.mul_mem ha hb)
  rw [X.extD_mul ha hb hk, X.integral_add (X.globalForms.mul_mem (X.isGlobal_extD ha) hb)
    (X.globalForms.smul_mem (X.globalForms.mul_mem ha (X.isGlobal_extD hb)) _),
    X.integral_smul] at h
  rw [pow_succ]
  linarith

theorem extD_mem_globalGr {k l : ℕ} (h : k + 1 = l) (ha : a ∈ X.globalGr k) :
    extD a ∈ X.globalGr l :=
  ⟨X.isGlobal_extD ha.1, h ▸ extD_mem_gr ha.2⟩

/-- The product by a closed form of even degree commutes with the exterior derivative. -/
theorem extD_closed_mul {p : ℕ} (hw : w ∈ X.globalGr p) (hp : Even p) (hcl : extD w = 0)
    (ha : X.IsGlobal a) : extD (w * a) = w * extD a := by
  rw [X.extD_mul hw.1 ha hw.2, hcl, zero_mul, zero_add, hp.neg_one_pow, one_smul]

end ChartAtlas

namespace HodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} (S : HodgeStar X)

/-- The global form as an element of the space of its degree. -/
def ofForm {k : ℕ} (a : ι → (Fin d → ℂ) → Form d) (ha : a ∈ X.globalGr k) : S.Smooth k :=
  ⟨a, ha⟩

@[simp]
theorem toForm_ofForm {k : ℕ} (a : ι → (Fin d → ℂ) → Form d) (ha : a ∈ X.globalGr k) :
    S.toForm k (S.ofForm a ha) = a :=
  rfl

/-- The exterior derivative from the degree `k` to the degree `l = k + 1`. -/
def diff {k l : ℕ} (h : k + 1 = l) : S.Smooth k →ₗ[ℝ] S.Smooth l where
  toFun a := S.ofForm (ChartAtlas.extD (S.toForm k a))
    (ChartAtlas.extD_mem_globalGr h (S.toForm_mem a))
  map_add' a b := S.toForm_injective <| by
    simp only [map_add, toForm_ofForm]
    exact X.extD_add (S.toForm_mem a).1 (S.toForm_mem b).1
  map_smul' r a := S.toForm_injective <| by
    simp only [map_smul, RingHom.id_apply, toForm_ofForm]
    exact X.extD_smul r (S.toForm_mem a).1

@[simp]
theorem toForm_diff {k l : ℕ} (h : k + 1 = l) (a : S.Smooth k) :
    S.toForm l (S.diff h a) = ChartAtlas.extD (S.toForm k a) :=
  rfl

/-- The product by a global form of degree `p`, from the degree `k` to the degree `l = p + k`. -/
def mulMap {p k l : ℕ} (w : ι → (Fin d → ℂ) → Form d) (hw : w ∈ X.globalGr p) (h : p + k = l) :
    S.Smooth k →ₗ[ℝ] S.Smooth l where
  toFun a := S.ofForm (w * S.toForm k a) (h ▸ ChartAtlas.mul_mem_globalGr hw (S.toForm_mem a))
  map_add' a b := S.toForm_injective <| by simp only [map_add, toForm_ofForm, mul_add]
  map_smul' r a := S.toForm_injective <| by
    simp only [map_smul, RingHom.id_apply, toForm_ofForm, mul_smul_comm]

@[simp]
theorem toForm_mulMap {p k l : ℕ} (w : ι → (Fin d → ℂ) → Form d) (hw : w ∈ X.globalGr p)
    (h : p + k = l) (a : S.Smooth k) : S.toForm l (S.mulMap w hw h a) = w * S.toForm k a :=
  rfl

/-- An operator `δ` with `d (star x) = star (δ x)` is adjoint to the exterior derivative. -/
theorem inner_diff {k l : ℕ} (h : k + 1 = l) (δ : S.Smooth l →ₗ[ℝ] S.Smooth k)
    (hδ : ∀ x, ChartAtlas.extD (S.star (S.toForm l x)) = S.star (S.toForm k (δ x)))
    (a : S.Smooth k) (x : S.Smooth l) : ⟪S.diff h a, x⟫_ℝ = ⟪a, δ x⟫_ℝ := by
  subst h
  rw [inner_eq, inner_eq, toForm_diff, ChartAtlas.integral_extD_mul (S.toForm_mem a).1
    (S.toForm_mem a).2 (S.star_mem _ _ (S.toForm_mem x)).1, hδ, hodgeSign_succ]
  have h1 : (-1 : ℝ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by simp [← mul_pow]
  linear_combination (hodgeSign k * X.integral (S.toForm k a * S.star (S.toForm k (δ x)))) * h1

/-- The exterior derivative squares to zero. -/
theorem diff_diff {k l j : ℕ} (h : k + 1 = l) (h' : l + 1 = j) (a : S.Smooth k) :
    S.diff h' (S.diff h a) = 0 :=
  S.toForm_injective <| by
    rw [toForm_diff, toForm_diff, map_zero]
    exact X.extD_extD (S.toForm_mem a).1

/-- The product of an exact form by a closed form of even degree is exact. -/
theorem exists_mulMap_diff_eq {p k l j i : ℕ} {w : ι → (Fin d → ℂ) → Form d}
    (hw : w ∈ X.globalGr p) (hp : Even p) (hcl : ChartAtlas.extD w = 0) (h : k + 1 = l)
    (h' : p + l = j) (hi : i + 1 = j) (a : S.Smooth k) :
    ∃ b, S.mulMap w hw h' (S.diff h a) = S.diff hi b := by
  refine ⟨S.mulMap w hw (by omega) a, S.toForm_injective ?_⟩
  simp only [toForm_mulMap, toForm_diff]
  exact (ChartAtlas.extD_closed_mul hw hp hcl (S.toForm_mem a).1).symm

end HodgeStar

end HodgeRiemann
