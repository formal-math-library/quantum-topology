/-
Smooth and global families of forms as graded differential algebras.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.GradedDifferential
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Cut
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.PairPotential

/-!
# Differential algebras of families of forms

A subalgebra of smooth families of fields of forms that the exterior derivative preserves has a
graded differential.  Families of matrices of real functions give matrices over it of degree zero.

* `HodgeRiemann.ChartAtlas.formDifferential`: the differential of a subalgebra.
* `HodgeRiemann.ChartAtlas.smoothDifferential`, `HodgeRiemann.ChartAtlas.globalDifferential`:
  those of the smooth and of the global families.
* `HodgeRiemann.ChartAtlas.formMatrix`: the matrices of functions.
-/

open scoped ContDiff

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable (ι : Type) (d : ℕ)

/-- The families of smooth fields of forms. -/
def smoothForms : Subalgebra ℝ (ι → (Fin d → ℂ) → Form d) where
  carrier := {f | ∀ σ, ContDiff ℝ ∞ (f σ)}
  mul_mem' ha hb σ :=
    contDiff_iff_contDiffAt.2 fun _ => Form.contDiffAt_mul (ha σ).contDiffAt (hb σ).contDiffAt
  one_mem' _ := contDiff_const
  add_mem' ha hb σ := (ha σ).add (hb σ)
  zero_mem' _ := contDiff_const
  algebraMap_mem' _ _ := contDiff_const

/-- Real functions as families of forms of degree zero. -/
def scalarForms : (ι → (Fin d → ℂ) → ℝ) →ₐ[ℝ] (ι → (Fin d → ℂ) → Form d) :=
  ((Algebra.ofId ℝ (Form d)).compLeft (Fin d → ℂ)).compLeft ι

variable {ι d}

theorem scalarForms_apply (f : ι → (Fin d → ℂ) → ℝ) (σ : ι) (z : Fin d → ℂ) :
    scalarForms ι d f σ z = algebraMap ℝ (Form d) (f σ z) :=
  rfl

theorem scalarForms_mem_gr (f : ι → (Fin d → ℂ) → ℝ) :
    scalarForms ι d f ∈ gr (ι := ι) (d := d) 0 :=
  fun _ _ => Form.algebraMap_mem_gr _

theorem scalarForms_mem_smoothForms {f : ι → (Fin d → ℂ) → ℝ}
    (hf : ∀ σ, ContDiff ℝ ∞ (f σ)) : scalarForms ι d f ∈ smoothForms ι d := fun σ => by
  have : scalarForms ι d f σ = fun z => f σ z • (1 : Form d) :=
    funext fun z => (scalarForms_apply f σ z).trans (Algebra.algebraMap_eq_smul_one (f σ z))
  rw [this]
  exact (hf σ).smul contDiff_const

theorem extD_scalarForms {f : ι → (Fin d → ℂ) → ℝ} {σ : ι} {z : Fin d → ℂ}
    (hf : DifferentiableAt ℝ (f σ) z) :
    extD (scalarForms ι d f) σ z = covecMap d (fderiv ℝ (f σ) z) := by
  have : scalarForms ι d f σ = fun z => f σ z • (1 : Form d) :=
    funext fun z => (scalarForms_apply f σ z).trans (Algebra.algebraMap_eq_smul_one (f σ z))
  rw [extD, this, Form.extD_smul_const hf, mul_one, covecMap_apply, Form.covForm_eq_sum]

theorem extD_mem_smoothForms {f : ι → (Fin d → ℂ) → Form d} (hf : f ∈ smoothForms ι d) :
    extD f ∈ smoothForms ι d :=
  fun σ => contDiff_iff_contDiffAt.2 fun _ => Form.contDiffAt_extD (hf σ).contDiffAt le_rfl

theorem differentiable_of_mem_smoothForms {f : ι → (Fin d → ℂ) → Form d}
    (hf : f ∈ smoothForms ι d) (σ : ι) : Differentiable ℝ (f σ) :=
  (hf σ).differentiable (by simp)

/-- A subalgebra of smooth families that the exterior derivative preserves, with that
derivative. -/
def formDifferential (S : Subalgebra ℝ (ι → (Fin d → ℂ) → Form d))
    (hS : S ≤ smoothForms ι d) (hd : ∀ f ∈ S, extD f ∈ S) : GradedDifferential S where
  gr k := (gr k).comap S.val.toLinearMap
  d :=
    { toFun := fun f => ⟨extD f.1, hd _ f.2⟩
      map_add' := fun f g => Subtype.ext (funext fun σ => funext fun z =>
        Form.extD_add (differentiable_of_mem_smoothForms (hS f.2) σ z)
          (differentiable_of_mem_smoothForms (hS g.2) σ z))
      map_smul' := fun r f => Subtype.ext (funext fun σ => funext fun z =>
        Form.extD_const_smul r (differentiable_of_mem_smoothForms (hS f.2) σ z)) }
  one_mem := fun _ _ => Form.one_mem_gr
  mul_mem ha hb σ z := Form.mul_mem_gr (ha σ z) (hb σ z)
  d_mem {_ a} ha σ _ := Form.extD_mem_gr (f := a.1 σ) fun w => ha σ w
  leibniz {_ a} ha b := Subtype.ext (funext fun σ => funext fun z =>
    Form.extD_mul (f := a.1 σ) (g := b.1 σ) (differentiable_of_mem_smoothForms (hS a.2) σ z)
      (differentiable_of_mem_smoothForms (hS b.2) σ z) (ha σ z))
  d_d a := Subtype.ext (funext fun σ => funext fun _ =>
    Form.extD_extD ((hS a.2 σ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  comm {_ _ a b} ha hb := Subtype.ext (funext fun σ => funext fun z =>
    Form.mul_comm_of_mem_gr (a := a.1 σ z) (b := b.1 σ z) (ha σ z) (hb σ z))

variable (ι d) in
/-- The differential of the smooth families. -/
def smoothDifferential : GradedDifferential (smoothForms ι d) :=
  formDifferential _ le_rfl fun _ => extD_mem_smoothForms

section Matrices

variable {n m l : Type*} {S : Subalgebra ℝ (ι → (Fin d → ℂ) → Form d)}

/-- A family of matrices of functions as a matrix of families of forms. -/
def formMatrix (M : ι → (Fin d → ℂ) → Matrix n m ℝ)
    (h : ∀ i j, scalarForms ι d (fun σ z => M σ z i j) ∈ S) : Matrix n m S :=
  Matrix.of fun i j => ⟨_, h i j⟩

theorem isMatHom_formMatrix [Fintype n] [Fintype m] {hS : S ≤ smoothForms ι d}
    {hd : ∀ f ∈ S, extD f ∈ S} {M : ι → (Fin d → ℂ) → Matrix n m ℝ}
    (h : ∀ i j, scalarForms ι d (fun σ z => M σ z i j) ∈ S) :
    (formDifferential S hS hd).IsMatHom 0 (formMatrix M h) :=
  fun i j => scalarForms_mem_gr (fun σ z => M σ z i j)

theorem formMatrix_transpose {M : ι → (Fin d → ℂ) → Matrix n m ℝ}
    (h : ∀ i j, scalarForms ι d (fun σ z => M σ z i j) ∈ S) :
    (formMatrix M h).transpose = formMatrix (fun σ z => (M σ z).transpose) fun i j => h j i :=
  rfl

theorem coe_mul_formMatrix [Fintype m] {M : ι → (Fin d → ℂ) → Matrix n m ℝ}
    {N : ι → (Fin d → ℂ) → Matrix m l ℝ}
    (h : ∀ i j, scalarForms ι d (fun σ z => M σ z i j) ∈ S)
    (h' : ∀ i j, scalarForms ι d (fun σ z => N σ z i j) ∈ S) (i : n) (j : l) :
    ((formMatrix M h * formMatrix N h') i j : ι → (Fin d → ℂ) → Form d) =
      scalarForms ι d fun σ z => (M σ z * N σ z) i j := by
  funext σ z
  simp [formMatrix, Matrix.mul_apply, scalarForms_apply, Finset.sum_apply]

/-- Products are taken pointwise. -/
theorem formMatrix_mul [Fintype m] {M : ι → (Fin d → ℂ) → Matrix n m ℝ}
    {N : ι → (Fin d → ℂ) → Matrix m l ℝ} {P : ι → (Fin d → ℂ) → Matrix n l ℝ}
    (h : ∀ i j, scalarForms ι d (fun σ z => M σ z i j) ∈ S)
    (h' : ∀ i j, scalarForms ι d (fun σ z => N σ z i j) ∈ S)
    (h'' : ∀ i j, scalarForms ι d (fun σ z => P σ z i j) ∈ S)
    (he : ∀ σ z, M σ z * N σ z = P σ z) :
    formMatrix M h * formMatrix N h' = formMatrix P h'' :=
  Matrix.ext fun i j => Subtype.ext <| by
    rw [coe_mul_formMatrix]
    simp only [he]
    rfl

theorem formMatrix_eq_zero {M : ι → (Fin d → ℂ) → Matrix n m ℝ}
    (h : ∀ i j, scalarForms ι d (fun σ z => M σ z i j) ∈ S) (he : ∀ σ z, M σ z = 0) :
    formMatrix M h = 0 := by
  refine Matrix.ext fun i j => Subtype.ext ?_
  funext σ z
  simp [formMatrix, scalarForms_apply, he]

theorem formMatrix_eq_one [DecidableEq n] {M : ι → (Fin d → ℂ) → Matrix n n ℝ}
    (h : ∀ i j, scalarForms ι d (fun σ z => M σ z i j) ∈ S) (he : ∀ σ z, M σ z = 1) :
    formMatrix M h = 1 := by
  refine Matrix.ext fun i j => Subtype.ext ?_
  funext σ z
  simp only [formMatrix, Matrix.of_apply, scalarForms_apply, he, Matrix.one_apply]
  split_ifs <;> simp

end Matrices

section Global

variable [Fintype ι] (X : ChartAtlas ι d)

/-- The differential of the global forms. -/
def globalDifferential : GradedDifferential X.globalForms :=
  formDifferential _ (fun _ hf => hf.1) fun _ => X.isGlobal_extD

theorem scalarForms_mem_globalForms {f : ι → (Fin d → ℂ) → ℝ} (hf : ∀ σ, ContDiff ℝ ∞ (f σ))
    (ht : ∀ σ τ, ∀ z ∈ X.dom σ τ, f τ (X.trans σ τ z) = f σ z) :
    scalarForms ι d f ∈ X.globalForms :=
  ⟨scalarForms_mem_smoothForms hf, fun σ τ z hz => by
    rw [scalarForms_apply, scalarForms_apply, AlgHom.commutes, ht σ τ z hz]⟩

/-- The global forms among the smooth ones. -/
def globalToSmooth : X.globalForms →ₐ[ℝ] smoothForms ι d :=
  Subalgebra.inclusion fun _ hf => hf.1

end Global

end HodgeRiemann.ChartAtlas
