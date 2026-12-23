import Canon.Lemmas.Manifold.FlatTorusAtlas
import Canon.Models.FirstHomology.Transport
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Signature

noncomputable section

namespace LagrangianTorusModel

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

open Module FirstHomology FirstHomology.Transport QuadraticMap QuadraticForm

/-- In a plane with a non-degenerate alternating form, the line through a non-zero vector is its
own orthogonal. -/
theorem orthogonal_span_singleton_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 2) {B : LinearMap.BilinForm ℝ V} (hA : B.IsAlt)
    (hN : B.Nondegenerate) {v : V} (hv : v ≠ 0) : B.orthogonal (ℝ ∙ v) = ℝ ∙ v := by
  have hle : ℝ ∙ v ≤ B.orthogonal (ℝ ∙ v) := by
    intro m hm
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hn
    simp only [map_smul, LinearMap.smul_apply, hA.self_eq_zero,
      smul_zero]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [LinearMap.BilinForm.finrank_orthogonal hN, hV, finrank_span_singleton hv]

/-- The homeomorphism `h : S¹ × S¹ ≃ T² = (ℝ/ℤ)²`, `e^{2πis} ↦ s` in each factor. -/
def torusHomeo : FirstHomology.Torus ≃ₜ torus2 :=
  ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
    (AddCircle.homeomorphCircle one_ne_zero)).symm

/-- The form on `H₁(T²; ℝ)`: `ω` of `FirstHomology`, with `ω([μ], [λ]) = 1`,
carried over by `h`. -/
def torusH1Form : LinearMap.BilinForm ℝ (realH1 torus2) := realH1Form torusHomeo

/-- `torusH1Form` is alternating. -/
theorem torusH1Form_isAlt : LinearMap.BilinForm.IsAlt torusH1Form := realH1Form_isAlt _

/-- `torusH1Form` is non-degenerate. -/
theorem torusH1Form_nondegenerate : LinearMap.BilinForm.Nondegenerate torusH1Form :=
  realH1Form_nondegenerate _

/-- The class of the meridian `h ∘ μ` in `H₁(T²; ℝ)`. -/
def meridian : realH1 torus2 := realH1Basis torusHomeo 0

/-- The class of the longitude `h ∘ λ` in `H₁(T²; ℝ)`. -/
def longitude : realH1 torus2 := realH1Basis torusHomeo 1

/-- The meridian is the class of the loop `h ∘ μ`. -/
theorem meridian_eq : meridian = cls ℝ (muLoop.map torusHomeo.continuous) :=
  realH1Basis_zero _

/-- The longitude is the class of the loop `h ∘ λ`. -/
theorem longitude_eq : longitude = cls ℝ (lamLoop.map torusHomeo.continuous) :=
  realH1Basis_one _

/-- `ω(μ, λ) = 1`. -/
theorem torusH1Form_meridian_longitude : torusH1Form meridian longitude = 1 := by
  simp only [torusH1Form, meridian, longitude, realH1Basis, basisOf, Module.Basis.map_apply]
  exact (formOf_apply ℝ torusHomeo _ _).trans (by
    rw [torusBasis_zero, torusBasis_one]; exact torusForm_mu_lam ℝ)

/-- `H₁(T²; ℝ)` is a plane. -/
theorem finrank_realH1_torus2 : finrank ℝ (realH1 torus2) = 2 := by
  rw [finrank_eq_card_basis (realH1Basis torusHomeo), Fintype.card_fin]

/-- `H₁(T²; ℝ)` is finite-dimensional. -/
scoped instance : FiniteDimensional ℝ (realH1 torus2) :=
  Module.Finite.of_basis (realH1Basis torusHomeo)

/-- The line spanned by `a μ + b λ`. -/
def torusLine (a b : ℝ) : Submodule ℝ (realH1 torus2) := ℝ ∙ (a • meridian + b • longitude)

/-- `μ`, `λ` are linearly independent: `a μ + b λ = 0` forces `a = b = 0`. -/
theorem eq_zero_of_smul_add_smul {a b : ℝ} (h : a • meridian + b • longitude = 0) :
    a = 0 ∧ b = 0 := by
  have hli := Fintype.linearIndependent_iff.1 (realH1Basis torusHomeo).linearIndependent ![a, b]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, meridian,
      longitude] using h)
  exact ⟨hli 0, hli 1⟩

/-- `a μ + b λ ≠ 0` unless `a = b = 0`. -/
theorem smul_add_smul_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    a • meridian + b • longitude ≠ 0 := by
  intro h0
  exact h.elim (fun ha => ha (eq_zero_of_smul_add_smul h0).1) fun hb =>
    hb (eq_zero_of_smul_add_smul h0).2

/-- Every line `ℝ (a μ + b λ)`, `(a, b) ≠ 0`, is its own orthogonal for `torusH1Form`. -/
theorem orthogonal_torusLine {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    LinearMap.BilinForm.orthogonal torusH1Form (torusLine a b) = torusLine a b :=
  orthogonal_span_singleton_eq finrank_realH1_torus2 torusH1Form_isAlt torusH1Form_nondegenerate
    (smul_add_smul_ne_zero h)

/-- The meridian line `L = ℝ μ`. -/
def meridianLine : Submodule ℝ (realH1 torus2) := ℝ ∙ meridian

/-- The meridian line is its own orthogonal: it is a Lagrangian. -/
theorem orthogonal_meridianLine :
    LinearMap.BilinForm.orthogonal torusH1Form meridianLine = meridianLine := by
  have h := orthogonal_torusLine (a := 1) (b := 0) (Or.inl one_ne_zero)
  simpa only [torusLine, one_smul, zero_smul, add_zero, meridianLine] using h

/-- The inclusion `T² → D² × S¹` of the boundary of the solid torus, through `h⁻¹`. -/
def solidTorusMap : C(torus2, ClosedSolidTorus) :=
  bdryIncl.comp ⟨torusHomeo.symm, torusHomeo.symm.continuous⟩

/-- The meridian line is the kernel of `H₁(T²; ℝ) → H₁(D² × S¹; ℝ)`. -/
theorem ker_solidTorusMap : LinearMap.ker (realH1Map solidTorusMap) = meridianLine := by
  ext x
  have e : realH1Map solidTorusMap x =
      H1map ℝ bdryIncl ((realH1Equiv torusHomeo).symm x) := by
    rw [realH1Map_eq, solidTorusMap, H1map_comp]; rfl
  rw [LinearMap.mem_ker, e, ← LinearMap.mem_ker, ker_bdryIncl, meridianLine, meridian_eq,
    ← realH1Equiv_cls, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [← map_smul, hr, LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [← hr, map_smul, LinearEquiv.symm_apply_apply]⟩

/-- The kernel of `H₁(T²; ℝ) → H₁(D² × S¹; ℝ)` is its own orthogonal: it is a Lagrangian. -/
theorem orthogonal_ker_solidTorusMap :
    LinearMap.BilinForm.orthogonal torusH1Form (LinearMap.ker (realH1Map solidTorusMap)) =
      LinearMap.ker (realH1Map solidTorusMap) := by
  rw [ker_solidTorusMap]
  exact orthogonal_meridianLine

/-- The meridian line is not all of `H₁(T²; ℝ)`: the longitude is not in it. -/
theorem longitude_not_mem_meridianLine : longitude ∉ meridianLine := by
  intro h
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
  have := smul_add_smul_ne_zero (a := r) (b := -1) (Or.inr (by norm_num))
  exact this (by rw [hr, neg_one_smul, add_neg_cancel])

/-- The lines of `μ`, `λ` and `μ + λ` are three different Lagrangians. -/
theorem torusLine_ne :
    torusLine 1 0 ≠ torusLine 0 1 ∧ torusLine 1 0 ≠ torusLine 1 1 ∧
      torusLine 0 1 ≠ torusLine 1 1 := by
  have key : ∀ {a b c d : ℝ}, (a ≠ 0 ∨ b ≠ 0) → a * d - b * c ≠ 0 →
      torusLine a b ≠ torusLine c d := by
    intro a b c d hab hdet hEq
    have hm : a • meridian + b • longitude ∈ torusLine c d :=
      hEq ▸ Submodule.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
    have h0 : (r * c - a) • meridian + (r * d - b) • longitude = 0 :=
      calc _ = r • (c • meridian + d • longitude) - (a • meridian + b • longitude) := by module
        _ = 0 := by rw [hr, sub_self]
    obtain ⟨h1, h2⟩ := eq_zero_of_smul_add_smul h0
    apply hdet
    have ha : a = r * c := by linarith
    have hb : b = r * d := by linarith
    rw [ha, hb]; ring
  exact ⟨key (Or.inl one_ne_zero) (by norm_num), key (Or.inl one_ne_zero) (by norm_num),
    key (Or.inr one_ne_zero) (by norm_num)⟩

end LagrangianTorusModel
