/-
Forms of degree one and two on `ℂ^d` from linear and bilinear forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FormBasic

/-!
# Forms of degree one and two from linear and bilinear forms

A covector gives a form of degree one and a bilinear form `B` on `ℂ^d` gives the two-form
`∑ B (e_a) (e_b) dx_a ∧ dx_b`.  Both commute with pullbacks; symmetrical bilinear forms give zero.

* `HodgeRiemann.Form.covForm`: the form of degree one of a covector.
* `HodgeRiemann.Form.twoForm`: the form of degree two of a bilinear form.
-/

open Module

noncomputable section

namespace HodgeRiemann.Form

variable {d e : ℕ}

/-- The form of degree one of a covector. -/
def covForm : (Coord d → ℝ) →ₗ[ℝ] Form d :=
  (exteriorEquiv d).toLinearMap ∘ₗ ExteriorAlgebra.ι ℝ

theorem covForm_apply (x : Coord d → ℝ) :
    covForm x = exteriorEquiv d (ExteriorAlgebra.ι ℝ x) := rfl

theorem covForm_mul (x y : Coord d → ℝ) :
    covForm x * covForm y =
      exteriorEquiv d (ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) := by
  simp [mul_def, covForm_apply]

theorem covForm_single (a : Coord d) : covForm (Pi.single a 1) = coordForm a :=
  (coordForm_eq a).symm

theorem coordForm_mul_coordForm_of_lt {a b : Coord d} (h : a < b) :
    coordForm a * coordForm b = monomial {a, b} := by
  have hc : ({a, b} : Finset (Coord d)).card = 2 := Finset.card_pair h.ne
  have e : (Pi.basisFun ℝ (Coord d)).ExteriorAlgebra {a, b} =
      ExteriorAlgebra.ι ℝ (Pi.single a 1 : Coord d → ℝ) *
        ExteriorAlgebra.ι ℝ (Pi.single b 1 : Coord d → ℝ) := by
    have ho : (![a, b] : Fin 2 → Coord d) = ({a, b} : Finset (Coord d)).orderEmbOfFin hc :=
      Finset.orderEmbOfFin_unique hc (fun i => by fin_cases i <;> simp)
        (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact h)
    rw [ExteriorAlgebra.basis_apply_ofCard _ hc]
    simp [ExteriorAlgebra.ιMulti_family,
      ExteriorAlgebra.ιMulti_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Set.powersetCard.ofCard, ← ho, Matrix.vecTail]
  rw [← covForm_single, ← covForm_single, covForm_mul, ← e]
  funext s
  change (Pi.basisFun ℝ (Coord d)).ExteriorAlgebra.repr _ s = (Pi.single {a, b} 1 : _ → ℝ) s
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem pullback_covForm (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (x : Coord e → ℝ) :
    pullback f (covForm x) = covForm (dualMap f x) := by
  change exteriorEquiv d (ExteriorAlgebra.map (dualMap f)
    ((exteriorEquiv e).symm (exteriorEquiv e (ExteriorAlgebra.ι ℝ x)))) = _
  rw [LinearEquiv.symm_apply_apply, ExteriorAlgebra.map_apply_ι, covForm_apply]

theorem dualMap_apply_linear (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ))
    (l : (Fin e → ℂ) →ₗ[ℝ] ℝ) :
    dualMap f (fun a => l (coordVec a)) = fun b => l (f (coordVec b)) := by
  funext b
  conv_rhs => rw [← sum_coordFun (f (coordVec b))]
  simp [dualMap, map_sum, mul_comm]

/-- The form `∑ B (e_a) (e_b) dx_a ∧ dx_b` of degree two of a bilinear form. -/
def twoForm : ((Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ) →ₗ[ℝ] Form d where
  toFun B := ∑ a, coordForm a * covForm fun b => B (coordVec a) (coordVec b)
  map_add' B C := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_add, ← map_add]
    rfl
  map_smul' r B := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.id_apply, ← mul_smul_comm, ← map_smul]
    rfl

theorem twoForm_apply (B : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ) :
    twoForm B = ∑ a, coordForm a * covForm fun b => B (coordVec a) (coordVec b) := rfl

theorem covForm_eq_sum (x : Coord d → ℝ) : covForm x = ∑ b, x b • coordForm b := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [covForm_single]

theorem twoForm_eq_sum (B : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ) :
    twoForm B = ∑ a, ∑ b, B (coordVec a) (coordVec b) • (coordForm a * coordForm b) := by
  simp [twoForm_apply, covForm_eq_sum, Finset.mul_sum]

theorem twoForm_flip (B : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ) :
    twoForm B.flip = -twoForm B := by
  rw [twoForm_eq_sum, twoForm_eq_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coordForm_mul_coordForm, smul_neg]
  rfl

theorem twoForm_eq_zero_of_symm {B : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ}
    (h : ∀ u v, B u v = B v u) : twoForm B = 0 := by
  have e : B.flip = B := LinearMap.ext₂ fun u v => h v u
  have h2 := twoForm_flip B
  rw [e] at h2
  have h3 : (2 : ℝ) • twoForm B = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h2
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

theorem pullback_twoForm (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ))
    (B : (Fin e → ℂ) →ₗ[ℝ] (Fin e → ℂ) →ₗ[ℝ] ℝ) :
    pullback f (twoForm B) = twoForm (B.compl₁₂ f f) := by
  calc pullback f (twoForm B)
      = ∑ a, ∑ b, coordFun a (f (coordVec b)) •
          (coordForm b * covForm fun c => B (coordVec a) (f (coordVec c))) := by
        rw [twoForm_apply, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, ← covForm_single, pullback_covForm, pullback_covForm,
          dualMap_apply_linear, covForm_eq_sum (dualMap f _), Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_mul_assoc]
        congr 1
        simp [dualMap, Pi.single_apply]
    _ = twoForm (B.compl₁₂ f f) := by
        rw [Finset.sum_comm, twoForm_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [← mul_smul_comm, ← map_smul, ← Finset.mul_sum, ← map_sum]
        congr 2
        funext c
        conv_rhs => rw [LinearMap.compl₁₂_apply, ← sum_coordFun (f (coordVec b))]
        simp

theorem twoForm_mem_gr (B : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ) :
    twoForm B ∈ gr d 2 := by
  rw [twoForm_eq_sum]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (mul_mem_gr (coordForm_mem_gr a) (coordForm_mem_gr b))

/-- The value of a two-form on the pair `1, i` of `ℂ`. -/
theorem top_twoForm (B : (Fin 1 → ℂ) →ₗ[ℝ] (Fin 1 → ℂ) →ₗ[ℝ] ℝ) :
    top 1 (twoForm B) =
      B (fun _ => 1) (fun _ => Complex.I) - B (fun _ => Complex.I) (fun _ => 1) := by
  have h0 : coordVec (toLex ((0 : Fin 1), (0 : Fin 2))) = fun _ => 1 := by
    funext k
    simp [coordVec, Fin.fin_one_eq_zero k]
  have h1 : coordVec (toLex ((0 : Fin 1), (1 : Fin 2))) = fun _ => Complex.I := by
    funext k
    simp [coordVec, Fin.fin_one_eq_zero k]
  have hlt : toLex ((0 : Fin 1), (0 : Fin 2)) < toLex ((0 : Fin 1), (1 : Fin 2)) := by decide
  have hu : ({toLex ((0 : Fin 1), (0 : Fin 2)), toLex ((0 : Fin 1), (1 : Fin 2))} :
      Finset (Coord 1)) = Finset.univ := by decide
  have hswap : coordForm (toLex ((0 : Fin 1), (1 : Fin 2))) *
      coordForm (toLex ((0 : Fin 1), (0 : Fin 2))) = -monomial Finset.univ := by
    rw [coordForm_mul_coordForm, coordForm_mul_coordForm_of_lt hlt, hu]
  rw [twoForm_eq_sum]
  simp only [← Equiv.sum_comp toLex, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
    coordForm_mul_self, hswap, coordForm_mul_coordForm_of_lt hlt, hu, h0, h1]
  have htop : top 1 (monomial (Finset.univ : Finset (Coord 1))) = 1 := by
    change (Pi.single Finset.univ 1 : Finset (Coord 1) → ℝ) Finset.univ = 1
    simp
  simp only [map_add, map_smul, map_neg, smul_zero, zero_add, add_zero, htop,
    smul_eq_mul]
  ring

end HodgeRiemann.Form
