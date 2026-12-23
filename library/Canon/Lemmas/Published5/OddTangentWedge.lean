/-
The functions on the odd tangent bundle multiply as differential forms.
-/
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.Supergeometry.OddTangentForms

/-!
# The algebra of functions on `ΠTX`

The functions on the supermanifold `ΠTX` are the differential forms on `X` as an algebra: the
product of functions is the wedge product of forms.

## Main result

* `Published5.OddTangentWedge.formsLinearEquiv_mul`: the forms of a product of functions.
-/

open TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Published5.OddTangentWedge

open Supermanifold Supermanifold.OddTangent Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- The form of a product of as many covectors as its degree is a determinant. -/
private theorem toForm_self {n : ℕ} (f : Fin n → Module.Dual ℝ E) (v : Fin n → E) :
    ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n
      (ExteriorAlgebra.ιMulti ℝ n f) v = Matrix.det (Matrix.of fun j i => f i (v j)) := by
  change (ExteriorAlgebra.formCoeff (LinearEquiv.refl ℝ (Module.Dual ℝ E)) :
    ⋀[ℝ]^n E →ₗ[ℝ] ExteriorAlgebra ℝ (Module.Dual ℝ E) →ₗ[ℝ] ℝ)
      (exteriorPower.ιMulti ℝ n v) (ExteriorAlgebra.ιMulti ℝ n f) = _
  unfold ExteriorAlgebra.formCoeff
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ExteriorAlgebra.liftAlternating_apply_ιMulti,
    Pi.single_eq_same]
  first
    | exact exteriorPower.pairingDual_ιMulti_ιMulti _ _
    | (simp [ExteriorAlgebra.pairingForm, exteriorPower.pairingDual_ιMulti_ιMulti]; done)
    | (rw [← Matrix.det_transpose]
       exact exteriorPower.pairingDual_ιMulti_ιMulti _ _)
    | (rw [← Matrix.det_transpose]
       simp [ExteriorAlgebra.pairingForm, exteriorPower.pairingDual_ιMulti_ιMulti,
         Matrix.transpose]
       done)
    | (simp [ExteriorAlgebra.pairingForm, exteriorPower.pairingDual_ιMulti_ιMulti]
       rfl)
    | unfold ExteriorAlgebra.pairingForm

/-- A product of covectors has no form in other degrees. -/
private theorem toForm_of_ne {m n : ℕ} (h : m ≠ n) (f : Fin m → Module.Dual ℝ E)
    (v : Fin n → E) :
    ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n
      (ExteriorAlgebra.ιMulti ℝ m f) v = 0 := by
  change (ExteriorAlgebra.formCoeff (LinearEquiv.refl ℝ (Module.Dual ℝ E)) :
    ⋀[ℝ]^n E →ₗ[ℝ] ExteriorAlgebra ℝ (Module.Dual ℝ E) →ₗ[ℝ] ℝ)
      (exteriorPower.ιMulti ℝ n v) (ExteriorAlgebra.ιMulti ℝ m f) = _
  simp [ExteriorAlgebra.formCoeff, h, h.symm]

private theorem toForm_zero (n : ℕ) :
    ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n 0 = 0 :=
  congrFun (map_zero (ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E)))) n

private theorem toForm_add (n : ℕ) (x y : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
    ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n (x + y) =
      ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n x +
        ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n y :=
  congrFun (map_add (ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))) x y) n

private theorem toForm_smul (n : ℕ) (c : ℝ) (x : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
    ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n (c • x) =
      c • ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n x :=
  congrFun (map_smul (ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))) c x) n

/-- The wedge product as a sum over permutations. -/
private theorem wedgeAt_eq_sum {p q : ℕ} (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (p + q) → E) :
    Manifold.wedgeAt a b v = (q.factorial : ℝ)⁻¹ * ((p.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (p + q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (a (fun i => v (σ (Fin.castAdd q i))) * b (fun i => v (σ (Fin.natAdd p i))))) := by
  have h : ContinuousMultilinearMap.alternatization
      (ContinuousMultilinearMap.domDomCongr finSumFinEquiv
        (Manifold.mulDomCoprod a.toContinuousMultilinearMap b.toContinuousMultilinearMap)) v =
      ∑ σ : Equiv.Perm (Fin (p + q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (a (fun i => v (σ (Fin.castAdd q i))) * b (fun i => v (σ (Fin.natAdd p i)))) := by
    rw [ContinuousMultilinearMap.alternatization_apply_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [← h]
  simp [Manifold.wedgeAt, mul_assoc]

/-- The Laplace expansion, summed over all permutations. -/
private theorem sum_det_mul_det {p q : ℕ} (f : Fin p → Module.Dual ℝ E)
    (g : Fin q → Module.Dual ℝ E) (v : Fin (p + q) → E) :
    ∑ σ : Equiv.Perm (Fin (p + q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (Matrix.det (Matrix.of fun j i => f i (v (σ (Fin.castAdd q j)))) *
        Matrix.det (Matrix.of fun j i => g i (v (σ (Fin.natAdd p j))))) =
      p.factorial * q.factorial *
        Matrix.det (Matrix.of fun j i => Fin.append f g i (v j)) := by
  have key (τ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) :
      ∑ σ : Equiv.Perm (Fin (p + q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, f i (v (σ (Fin.castAdd q (τ i))))) *
          (((Equiv.Perm.sign ρ : ℤ) : ℝ) * ∏ i, g i (v (σ (Fin.natAdd p (ρ i)))))) =
        Matrix.det (Matrix.of fun j i => Fin.append f g i (v j)) := by
    rw [Matrix.det_apply']
    refine Fintype.sum_equiv
      (Equiv.mulRight (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ ρ))) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, Matrix.of_apply, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      Units.val_mul, Int.cast_mul]
    ring
  calc
    _ = ∑ σ : Equiv.Perm (Fin (p + q)), ∑ τ : Equiv.Perm (Fin p), ∑ ρ : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, f i (v (σ (Fin.castAdd q (τ i))))) *
          (((Equiv.Perm.sign ρ : ℤ) : ℝ) * ∏ i, g i (v (σ (Fin.natAdd p (ρ i)))))) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      rfl
    _ = ∑ τ : Equiv.Perm (Fin p), ∑ ρ : Equiv.Perm (Fin q), ∑ σ : Equiv.Perm (Fin (p + q)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, f i (v (σ (Fin.castAdd q (τ i))))) *
          (((Equiv.Perm.sign ρ : ℤ) : ℝ) * ∏ i, g i (v (σ (Fin.natAdd p (ρ i)))))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
    _ = _ := by
      simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- The wedge product of the forms of two products of covectors. -/
private theorem wedgeAt_toForm {p q i j n : ℕ} (hij : i + j = n) (f : Fin p → Module.Dual ℝ E)
    (g : Fin q → Module.Dual ℝ E) (v : Fin n → E) :
    Manifold.wedgeAt
      (ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) i
        (ExteriorAlgebra.ιMulti ℝ p f))
      (ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) j
        (ExteriorAlgebra.ιMulti ℝ q g)) (v ∘ Fin.cast hij) =
      if p = i ∧ q = j then ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n
        (ExteriorAlgebra.ιMulti ℝ (p + q) (Fin.append f g)) v else 0 := by
  subst hij
  change Manifold.wedgeAt _ _ v = _
  rw [wedgeAt_eq_sum]
  by_cases hp : p = i
  · by_cases hq : q = j
    · subst hp
      subst hq
      rw [if_pos ⟨rfl, rfl⟩]
      simp only [toForm_self]
      rw [sum_det_mul_det]
      have h₁ : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.factorial_ne_zero
      have h₂ : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.factorial_ne_zero
      field_simp
    · rw [if_neg fun h => hq h.2]
      simp only [toForm_of_ne hq, mul_zero, Finset.sum_const_zero]
  · rw [if_neg fun h => hp h.1]
    simp only [toForm_of_ne hp, zero_mul, mul_zero, Finset.sum_const_zero]

/-- The forms of a product in the exterior algebra are the wedge products of the forms. -/
private theorem toForm_mul (w w' : ExteriorAlgebra ℝ (Module.Dual ℝ E)) (n : ℕ)
    (v : Fin n → E) :
    ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) n (w * w') v =
      ∑ i : Fin (n + 1), Manifold.wedgeAt
        (ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) i w)
        (ExteriorAlgebra.toForm (LinearEquiv.refl ℝ (Module.Dual ℝ E)) (n - i) w')
        (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))) := by
  have hs (z : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
      z ∈ Submodule.span ℝ (Set.range fun x : Σ n, (Fin n → Module.Dual ℝ E) =>
        ExteriorAlgebra.ιMulti ℝ x.1 x.2) := by
    rw [ExteriorAlgebra.ιMulti_span]
    trivial
  have hw := hs w
  induction hw using Submodule.span_induction with
  | zero => simp [toForm_zero, wedgeAt_eq_sum]
  | add x y _ _ hx hy =>
    simp only [add_mul, toForm_add, ContinuousAlternatingMap.add_apply, hx, hy, wedgeAt_eq_sum,
      mul_add, Finset.sum_add_distrib]
  | smul c x _ hx =>
    simp only [smul_mul_assoc, toForm_smul, ContinuousAlternatingMap.smul_apply, hx,
      wedgeAt_eq_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
  | mem x hx =>
    obtain ⟨⟨p, f⟩, rfl⟩ := hx
    dsimp only
    have hw' := hs w'
    induction hw' using Submodule.span_induction with
    | zero => simp [toForm_zero, wedgeAt_eq_sum]
    | add x y _ _ hx hy =>
      simp only [mul_add, toForm_add, ContinuousAlternatingMap.add_apply, hx, hy, wedgeAt_eq_sum,
        Finset.sum_add_distrib]
    | smul c x _ hx =>
      simp only [mul_smul_comm, toForm_smul, ContinuousAlternatingMap.smul_apply, hx,
        wedgeAt_eq_sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
    | mem y hy =>
      obtain ⟨⟨q, g⟩, rfl⟩ := hy
      dsimp only
      have hm : ExteriorAlgebra.ιMulti ℝ p f * ExteriorAlgebra.ιMulti ℝ q g =
          ExteriorAlgebra.ιMulti ℝ (p + q) (Fin.append f g) := by
        rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
          ExteriorAlgebra.ιMulti_apply, ← List.prod_append, ← List.ofFn_fin_append]
        refine congrArg (fun l => (List.ofFn l).prod) (funext fun i => ?_)
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      simp only [hm, wedgeAt_toForm]
      by_cases h : p + q = n
      · rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
        · exact Eq.symm (if_pos ⟨rfl, by change q = n - p; omega⟩)
        · exact fun i _ hi => if_neg fun h' => hi (Fin.ext h'.1.symm)
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · rw [toForm_of_ne h]
        refine Eq.symm (Finset.sum_eq_zero fun i _ => if_neg fun h' => h ?_)
        have h₁ := h'.1
        have h₂ := h'.2
        have h₃ := i.2
        omega

/-- **The product of functions on `ΠTX` is the wedge product of forms on `X`**: in degree `n` it
is the sum over `i ≤ n` of the wedge products of the parts of degrees `i` and `n - i`. -/
theorem formsLinearEquiv_mul (a b : (base I X).functions ⊤) (n : ℕ) (x : X)
    (v : Fin n → TangentSpace I x) :
    (formsLinearEquiv I X (a * b)).1 n x v = ∑ i : Fin (n + 1),
      Manifold.wedgeForms ((formsLinearEquiv I X a).1 i) ((formsLinearEquiv I X b).1 (n - i)) x
        (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))) := by
  have h : globalValue (a * b) x = globalValue a x * globalValue b x :=
    map_mul (modelExterior E).symm _ _
  let u : Fin n → E := v
  exact (congrArg (fun w => cotangentForms w n u) h).trans
    (toForm_mul (globalValue a x) (globalValue b x) n u)

end Published5.OddTangentWedge

end
