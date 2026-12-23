import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Basic
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.SphereGenus


open Set Topology Filter TopologicalSpace OnePoint
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Models.RiemannSphereOnePoint

scoped instance chartedSpace : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {chartZero, chartInfty}
  chartAt x := x.elim chartInfty fun _ => chartZero
  mem_chart_source x := by
    induction x using OnePoint.rec with
    | infty => simp [chartInfty_source]
    | coe z => simp [chartZero_source]
  chart_mem_atlas x := by
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp

theorem contDiffOn_transition (e e' : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (he' : e' ∈ atlas ℂ (OnePoint ℂ)) :
    ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have hid : ∀ w : ℂ, chartZero (sphereInv (sphereInv (w : OnePoint ℂ))) = w := fun w => by
    rw [sphereInv_sphereInv, chartZero_coe]
  have hinv : ContDiffOn ℂ ω (fun w : ℂ => chartZero (sphereInv (w : OnePoint ℂ)))
      {w | sphereInv (w : OnePoint ℂ) ∈ range ((↑) : ℂ → _)} :=
    (contDiffOn_inv ℂ).congr_mono (fun w hw => (chartZero_sphereInv hw).2)
      (fun w hw => (chartZero_sphereInv hw).1)
  simp only [atlas] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id.congr fun w _ => by simp
  · refine hinv.mono fun w hw => ?_
    simpa [chartInfty_source] using hw.2
  · refine hinv.congr_mono (fun w _ => ?_) fun w hw => ?_
    · simp [chartInfty_symm_apply]
    · simpa [chartInfty_symm_apply, chartZero_source] using hw.2
  · exact contDiffOn_id.congr fun w _ => by simp [chartInfty_apply, chartInfty_symm_apply, hid]

scoped instance isManifold : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) :=
  isManifold_of_contDiffOn 𝓘(ℂ) ω (OnePoint ℂ) fun e e' he he' => by
    simpa using contDiffOn_transition e e' he he'

scoped instance riemannSurface : _root_.RiemannSurface (OnePoint ℂ) where




def subtypeHomeomorphOfForall {X : Type*} [TopologicalSpace X] {p : X → Prop} (h : ∀ x, p x) :
    {x // p x} ≃ₜ X where
  toFun x := x.1
  invFun x := ⟨x, h x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

theorem connectedComponent_sphere (x : OnePoint ℂ) : connectedComponent x = univ :=
  PreconnectedSpace.connectedComponent_eq_univ x


theorem circleExp_im (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem one_ne_circleExp_pi : (1 : Circle) ≠ Circle.exp Real.pi := by
  rw [← Circle.exp_zero]
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  simp only [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.one_re,
    Complex.exp_pi_mul_I, Complex.neg_re] at this
  norm_num at this

theorem eq_exp_zero_or_pi_of_im_eq_zero (ζ : Circle) (h : (ζ : ℂ).im = 0) :
    ζ = Circle.exp 0 ∨ ζ = Circle.exp Real.pi := by
  have hζ : (ζ : ℂ) = (((ζ : ℂ).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
  have hn := Circle.norm_coe ζ
  rw [hζ, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases abs_eq (zero_le_one' ℝ) |>.1 hn with hr | hr
  · left; ext1; rw [hζ, hr, Circle.coe_exp]; simp
  · right; ext1; rw [hζ, hr, Circle.coe_exp, Complex.exp_pi_mul_I]; simp

def stripLabel (p : Fin 1 × Circle) : Fin 2 := if 0 < (p.2 : ℂ).im then 1 else 0

theorem stripLabel_eq_of_sin_pos {t : ℝ} (ht : 0 < Real.sin t) :
    stripLabel (0, Circle.exp t) = 1 := by
  simp [stripLabel, ht]

theorem stripLabel_eq_of_sin_neg {t : ℝ} (ht : Real.sin t < 0) :
    stripLabel (0, Circle.exp t) = 0 := by
  simp [stripLabel, not_lt.2 ht.le]

theorem eventually_sin_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.sin t := by
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2


theorem nodal_injective_branch : Function.Injective fun p : Fin 1 × Bool =>
    if p.2 then (∞ : OnePoint ℂ) else ((0 : ℂ) : OnePoint ℂ) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hij : i = j := Subsingleton.elim i j
  subst hij
  cases b <;> cases c <;> simp_all

theorem nodal_mark_ne_branch : ∀ (_ : Fin 1) (p : Fin 1 × Bool),
    ((1 : ℂ) : OnePoint ℂ) ≠ if p.2 then (∞ : OnePoint ℂ) else ((0 : ℂ) : OnePoint ℂ) := by
  rintro _ ⟨k, b⟩
  cases b <;> simp

theorem connectedSpace_quot (r : OnePoint ℂ → OnePoint ℂ → Prop) : ConnectedSpace (Quot r) :=
  Quot.mk_surjective.connectedSpace continuous_quot_mk

theorem nodal_genus_eq : (∑ᶠ K : ConnectedComponents (OnePoint ℂ),
    Surface.genus {x // ConnectedComponents.mk x = K}) + 1 + 1 =
      1 + Nat.card (ConnectedComponents (OnePoint ℂ)) := by
  have h0 : ∀ K : ConnectedComponents (OnePoint ℂ),
      Surface.genus {x // ConnectedComponents.mk x = K} = 0 := fun K =>
    genus_eq_zero_of_homeomorph (subtypeHomeomorphOfForall fun _ => Subsingleton.elim _ _)
  have h1 : Nat.card (ConnectedComponents (OnePoint ℂ)) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk (∞ : OnePoint ℂ)⟩⟩
  simp only [h0, finsum_zero, h1]

theorem nodal_stable : ∀ x : OnePoint ℂ, Surface.genus (connectedComponent x) ≤ 1 →
    3 - 2 * Surface.genus (connectedComponent x) ≤
      Nat.card {_i : Fin 1 // ((1 : ℂ) : OnePoint ℂ) ∈ connectedComponent x} +
        Nat.card {p : Fin 1 × Bool // (if p.2 then (∞ : OnePoint ℂ) else
          ((0 : ℂ) : OnePoint ℂ)) ∈ connectedComponent x} := by
  intro x _
  simp only [connectedComponent_sphere, mem_univ]
  have hm : Nat.card {i : Fin 1 // True} = 1 := by simp
  have hb : Nat.card {p : Fin 1 × Bool // True} = 2 := by simp
  omega


theorem threeMarks_injective :
    Function.Injective ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

theorem smooth_genus_eq : (∑ᶠ K : ConnectedComponents (OnePoint ℂ),
    Surface.genus {x // ConnectedComponents.mk x = K}) + 0 + 1 =
      0 + Nat.card (ConnectedComponents (OnePoint ℂ)) := by
  have h0 : ∀ K : ConnectedComponents (OnePoint ℂ),
      Surface.genus {x // ConnectedComponents.mk x = K} = 0 := fun K =>
    genus_eq_zero_of_homeomorph (subtypeHomeomorphOfForall fun _ => Subsingleton.elim _ _)
  have h1 : Nat.card (ConnectedComponents (OnePoint ℂ)) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk (∞ : OnePoint ℂ)⟩⟩
  simp only [h0, finsum_zero, h1]

theorem threeMarks_stable (m : Fin 3 → OnePoint ℂ) (f : Fin 0 × Bool → OnePoint ℂ) :
    ∀ x : OnePoint ℂ, Surface.genus (connectedComponent x) ≤ 1 →
      3 - 2 * Surface.genus (connectedComponent x) ≤
        Nat.card {i : Fin 3 // m i ∈ connectedComponent x} +
          Nat.card {p : Fin 0 × Bool // f p ∈ connectedComponent x} := by
  intro x _
  simp only [connectedComponent_sphere, mem_univ]
  have hm : Nat.card {i : Fin 3 // True} = 3 := by simp
  omega

end Canon.Models.RiemannSphereOnePoint
