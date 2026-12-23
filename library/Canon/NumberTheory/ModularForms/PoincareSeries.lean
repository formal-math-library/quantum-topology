import Canon.NumberTheory.ModularForms.LineBundle
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.Petersson

open Matrix Set
open scoped ComplexConjugate MatrixGroups Real UpperHalfPlane

noncomputable section

namespace MulAction

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- The averaging sum `f(x) = ∑_{γ ∈ Γ'} h(γx)` of a function `h` over a group `G` acting on `X`.
Here `Γ'` is `G` modulo the subgroup acting trivially, i.e. the group of transformations of `X`
induced by `G`. For `Γ ⊆ SL(2, ℤ)` acting on `ℍ` this is the image of `Γ` in `Γ(1)/{±1}`.
The value is `0` where the sum does not converge absolutely.
Original citation: Milne, Modular Functions and Modular Forms, §4.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003).
Catalogue: nt-con-averaging-construction-of-a-invariant-function. -/
def averagingSum (h : X → ℂ) (x : X) : ℂ :=
  ∑' c : Quotient (QuotientGroup.rightRel (fixingSubgroup G (univ : Set X))),
    Quotient.lift (fun γ : G ↦ h (γ • x)) (fun γ γ' hγ ↦ by
      have hk := (mem_fixingSubgroup_iff G).mp (QuotientGroup.rightRel_apply.mp hγ) (γ • x) trivial
      simp only [smul_smul, inv_mul_cancel_right] at hk
      rw [hk]) c

end MulAction

namespace AutomorphyFactor

variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The Poincaré-type series `f(z) = ∑_{σ ∈ Γ₀ \ G} h(σz) / j_σ(z)` of an automorphy factor `j`
for `G`. Here `Γ₀ ≤ G` is a subgroup on which `j ≡ 1` and `h : M → ℂ` is `Γ₀`-invariant, so the
term depends only on the right coset `Γ₀σ` by the cocycle condition. One usually takes `Γ₀` to be
the whole kernel `Γ_{σ₀} = ker j` and `h` holomorphic. The value is `0` where the sum does not
converge absolutely. Where it converges, `f(γz) = j_γ(z) f(z)`.
Original citation: Milne, Modular Functions and Modular Forms, p. 61.
See more: Foth, Bohr-Sommerfeld tori and relative Poincaré series on a complex hyperbolic space,
arXiv:math/9910183, §1.1, (4).
Catalogue: nt-con-averaging-construction-of-a-series-with-prescribed-automorph. -/
def poincareSeries (j : AutomorphyFactor G M) (Γ₀ : Subgroup G) (hΓ₀ : Γ₀ ≤ j.ker) (h : M → ℂ)
    (hh : ∀ σ ∈ Γ₀, ∀ z, h (σ • z) = h z) (z : M) : ℂ :=
  ∑' c : Quotient (QuotientGroup.rightRel Γ₀),
    Quotient.lift (fun σ : G ↦ h (σ • z) / (j.toFun σ z : ℂ)) (fun σ σ' hσ ↦ by
      have hm : σ' * σ⁻¹ ∈ Γ₀ := QuotientGroup.rightRel_apply.mp hσ
      have hj : j.toFun (σ' * σ⁻¹) (σ • z) = 1 := hΓ₀ hm (σ • z)
      rw [show σ' = σ' * σ⁻¹ * σ by group, j.cocycle, hj, one_mul, mul_smul, hh _ hm]) c

/-- The Poincaré series `f(z) = ∑_{γ ∈ Γ'} h(γz) / j_γ(z)` of a function `h` and an automorphy
factor `j` for `G`. Here `Γ'` is `G` modulo the elements acting trivially with `j ≡ 1`, which is
the image of `Γ` in `Γ(1)/{±1}` when `j_{-1} = 1`, as for `j_γ(z) = (cz + d)^{2k}`. When
`j_{-1} ≠ 1` the terms for `±γ` are kept apart; `h(γz)/j_γ(z)` is not defined on `Γ'` then.
Original citation: Milne, Modular Functions and Modular Forms, §4.
See more: Ribet, Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003).
Catalogue: nt-con-poincar-series. -/
def averagingSeries (j : AutomorphyFactor G M) (h : M → ℂ) (z : M) : ℂ :=
  j.poincareSeries (j.ker ⊓ fixingSubgroup G (univ : Set M)) inf_le_left h
    (fun σ hσ w ↦ by rw [(mem_fixingSubgroup_iff G).mp (Subgroup.mem_inf.mp hσ).2 w trivial]) z

end AutomorphyFactor

namespace UpperHalfPlane

open SpecialLinearGroup in
/-- The automorphy factor `j_γ(z) = (cz + d)^k` of weight `k` of a subgroup `Γ` of `SL(2, ℤ)`
acting on `ℍ`, `γ = (a b; c d)`. For `k = 2m` this is Milne's factor of weight `2m`.
Original citation: Milne, Modular Functions and Modular Forms, Definition 4.27.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 6, Definition 6.1.
Catalogue: nt-def-poincar-series. -/
def denomAutomorphyFactor (Γ : Subgroup SL(2, ℤ)) (k : ℤ) : AutomorphyFactor Γ ℍ where
  toFun γ τ := Units.mk0 (denom (mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) (zpow_ne_zero k (denom_ne_zero _ τ))
  mdifferentiable γ := by
    simpa only [Units.val_mk0] using mdifferentiable_denom_zpow (mapGL ℝ (γ : SL(2, ℤ))) k
  cocycle γ γ' τ := Units.ext <| by
    simp only [Units.val_mul, Units.val_mk0, Subgroup.coe_mul, map_mul, ← mul_zpow]
    rw [denom_cocycle_σ]
    simp only [σ, det_mapGL, Units.val_one, zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply,
      Subgroup.smul_def, ModularGroup.sl_moeb]
    rfl

end UpperHalfPlane

namespace ModularForm

open SpecialLinearGroup in
/-- The Poincaré series `φ_n(z) = ∑_{σ ∈ Γ_∞ \ Γ} exp(2πinσ(z)/w) / (cz + d)^{2k}` of weight `2k`
and character `n` for a subgroup `Γ` of `SL(2, ℤ)`. Here `σ = (a b; c d)`, `Γ_∞` is the stabiliser
of the cusp `∞` in `Γ`, and `w` is the width of `∞` for `Γ`: the least `w > 0` with
`±(1 w; 0 1) ∈ Γ`, Mathlib's `Subgroup.widthInfty`. `Γ_∞` lies in the kernel of the factor and
fixes `exp(2πinz/w)`, so the terms depend only on `Γ_∞ σ`. The usual definition takes `Γ` of finite index.
Original citation: Milne, Modular Functions and Modular Forms, Definition 4.27.
See more: Sutherland, 18.786 Number Theory II (Spring 2024), Lecture 6, Definition 6.1.
Catalogue: nt-def-poincar-series. -/
def poincareSeriesExp (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (n : ℕ) (z : ℍ) : ℂ :=
  (UpperHalfPlane.denomAutomorphyFactor Γ (2 * k)).poincareSeries
    ((MulAction.stabilizer (GL (Fin 2) ℝ) (OnePoint.infty : OnePoint ℝ)).comap
      ((mapGL ℝ).comp Γ.subtype))
    (fun σ hσ ↦ by
      intro τ
      have hc : (σ : SL(2, ℤ)) 1 0 = 0 := by
        simpa only [Fin.isValue, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
          mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, RingHom.mapMatrix_apply,
          Int.coe_castRingHom, map_apply, Int.cast_eq_zero] using
          OnePoint.smul_infty_eq_self_iff.mp
            (MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp hσ))
      have hdet := (σ : SL(2, ℤ)).det_coe
      rw [det_fin_two, hc, mul_zero, sub_zero] at hdet
      ext
      obtain ⟨-, hd⟩ | ⟨-, hd⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hdet <;>
        simp only [UpperHalfPlane.denomAutomorphyFactor, UpperHalfPlane.denom, Fin.isValue,
          mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, RingHom.mapMatrix_apply,
          Int.coe_castRingHom, map_apply, Complex.ofReal_intCast, hc, Int.cast_zero, zero_mul, hd,
          Int.cast_one, zero_add, one_zpow, Units.mk0_one, Units.val_one, Int.reduceNeg,
          Int.cast_neg, (even_two_mul k).neg_one_zpow])
    (fun τ : ℍ ↦ Complex.exp (2 * π * Complex.I * n * τ / (Γ : Subgroup (GL (Fin 2) ℝ)).widthInfty))
    (fun σ hσ τ ↦ by
      set w := (Γ : Subgroup (GL (Fin 2) ℝ)).widthInfty
      have key : ∀ t ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).periods,
          Complex.exp (2 * π * Complex.I * n * (τ + t) / w) =
            Complex.exp (2 * π * Complex.I * n * τ / w) := by
        intro t ht
        have : DiscreteTopology (Γ : Subgroup (GL (Fin 2) ℝ)) :=
          DiscreteTopology.of_subset (s := ((mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range : Set _))
            discreteSpecialLinearGroupIntRange (Subgroup.map_le_range (mapGL ℝ) Γ)
        rw [Subgroup.periods_eq_zmultiples_widthInfty, AddSubgroup.mem_zmultiples_iff] at ht
        obtain ⟨m, rfl⟩ := ht
        by_cases hw : (w : ℂ) = 0
        · simp only [zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast, hw, div_zero,
            Complex.exp_zero]
        · rw [show 2 * π * Complex.I * n * (τ + ((m • w : ℝ) : ℂ)) / w =
              2 * π * Complex.I * n * τ / w + ((n * m : ℤ) : ℂ) * (2 * π * Complex.I) by
              push_cast; field_simp; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hc : (σ : SL(2, ℤ)) 1 0 = 0 := by
        simpa only [Fin.isValue, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
          mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, RingHom.mapMatrix_apply,
          Int.coe_castRingHom, map_apply, Int.cast_eq_zero] using
          OnePoint.smul_infty_eq_self_iff.mp
            (MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp hσ))
      have hdet := (σ : SL(2, ℤ)).det_coe
      rw [det_fin_two, hc, mul_zero, sub_zero] at hdet
      have hmem : mapGL ℝ (σ : SL(2, ℤ)) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) :=
        Subgroup.mem_map_of_mem _ σ.2
      rw [Subgroup.smul_def, UpperHalfPlane.coe_specialLinearGroup_apply]
      obtain ⟨ha, hd⟩ | ⟨ha, hd⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hdet
      · convert key ((σ : SL(2, ℤ)) 0 1 : ℝ) (Or.inl (by
          convert hmem using 1
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.isValue, AddChar.toAddMonoidHom_apply,
              GeneralLinearGroup.upperRightHom_apply, toMul_ofMul, Fin.zero_eta, of_apply,
              cons_val', cons_val_zero, cons_val_fin_one, mapGL_coe_matrix, algebraMap_int_eq,
              map_apply_coe, RingHom.mapMatrix_apply, Int.coe_castRingHom, map_apply, ha,
              Int.cast_one, Fin.mk_one, cons_val_one, hc, Int.cast_zero, hd])) using 3
        simp only [algebraMap_int_eq, Fin.isValue, ha, eq_intCast, Int.cast_one, Complex.ofReal_one,
          one_mul, Complex.ofReal_intCast, hc, Int.cast_zero, Complex.ofReal_zero, zero_mul, hd,
          zero_add, div_one]
      · convert key (-((σ : SL(2, ℤ)) 0 1 : ℝ)) (Or.inr (by
          convert hmem using 1
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.isValue, AddChar.toAddMonoidHom_apply,
              GeneralLinearGroup.upperRightHom_apply, neg_neg, toMul_ofMul, Fin.zero_eta,
              Units.val_neg, Matrix.neg_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
              mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, RingHom.mapMatrix_apply,
              Int.coe_castRingHom, map_apply, ha, Int.reduceNeg, Int.cast_neg, Int.cast_one,
              Fin.mk_one, cons_val_one, neg_zero, hc, Int.cast_zero, hd])) using 3
        simp only [algebraMap_int_eq, Fin.isValue, ha, Int.reduceNeg, eq_intCast, Int.cast_neg,
          Int.cast_one, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
          Complex.ofReal_intCast, hc, Int.cast_zero, Complex.ofReal_zero, zero_mul, hd, zero_add,
          mul_eq_mul_left_iff, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
          Real.pi_ne_zero, or_self, Complex.I_ne_zero, Nat.cast_eq_zero, false_or]
        ring_nf
        simp only [true_or]) z

end ModularForm

namespace UpperHalfPlane

/-- The Petersson inner product `⟨f, g⟩ = ∬_D f(z) conj(g(z)) y^{k-2} dx dy` of weight `k`
(Milne's weight `2k` is `k = 2k`) over a region `D ⊆ ℍ`. In the usual definition `D` is any fundamental
domain for a finite-index `Γ ⊆ Γ(1)`, with `f, g` modular forms of weight `k` for `Γ`, one of them
a cusp form. With `dμ = y⁻² dx dy` (Mathlib's measure on `ℍ`) the integrand is Mathlib's
`petersson k g f = conj(g) f y^k`. Linear in `f`, semilinear in `g`; `0` where not integrable.
Original citation: Milne, Modular Functions and Modular Forms, p. 64.
See more: Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture 24, Definition 24.18; Ribet,
Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003), Definition 7.1.3;
Darmon, Diamond, Taylor, Fermat's Last Theorem.
Catalogue: nt-def-petersson-inner-product-2. -/
def peterssonInner (k : ℤ) (D : Set ℍ) (f g : ℍ → ℂ) : ℂ :=
  ∫ τ in D, petersson k g f τ

end UpperHalfPlane
