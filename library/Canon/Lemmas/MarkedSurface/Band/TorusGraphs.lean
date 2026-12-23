/-
Two graphs on the torus that cross one another.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.Moves.TransverseFamily
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop

/-!
# Graphs on the torus that cross

* `MarkedSurface.crossesAt_torusGraph`: the graphs of two functions whose angles are affine with
  different slopes near a common point cross there.
* `MarkedSurface.isCurveDiagram_torusGraph_union`: two graphs that cross at their common points form
  a curve diagram.
-/

open Set Topology

namespace MarkedSurface

variable {c c' : Circle → ℝ}

/-- Two graphs of the torus cross at a common point over `a` if near `a` the two functions are
affine functions `u + v x` and `u' + v' x` of the angle `x`, with different slopes. -/
theorem crossesAt_torusGraph {a : Circle} {u v u' v' : ℝ} (hc : Continuous c) (hc' : Continuous c')
    (ha : |(a : ℂ).arg| < 2) (hv : v ≠ v') (hca : |c a| < 2) (hcc : c a = c' a)
    (h : ∀ᶠ b in 𝓝 a, c b = u + v * (b : ℂ).arg ∧ c' b = u' + v' * (b : ℂ).arg) :
    CrossesAt (torusGraph c) (torusGraph c') (a, Circle.exp (c a)) := by
  obtain ⟨e, hes, -, he⟩ := exists_arcChart
  have hv0 : v - v' ≠ 0 := sub_ne_zero.2 hv
  -- the two heights above the two lines as coordinates of the plane
  let F : ℂ ≃ₜ ℂ :=
    { toFun := fun z => ⟨z.im - u' - v' * z.re, z.im - u - v * z.re⟩
      invFun := fun w => ⟨(w.re - w.im - u + u') / (v - v'),
        w.im + u + v * ((w.re - w.im - u + u') / (v - v'))⟩
      left_inv := fun z => Complex.ext (by simp only; field_simp; ring)
        (by simp only; field_simp; ring)
      right_inv := fun w => Complex.ext (by simp only; field_simp; ring)
        (by simp only; field_simp; ring)
      continuous_toFun := by
        refine (Complex.equivRealProdCLM.symm.continuous.comp (g := Complex.equivRealProdCLM.symm)
          (f := fun z : ℂ => (z.im - u' - v' * z.re, z.im - u - v * z.re)) ?_)
        fun_prop
      continuous_invFun := by
        refine (Complex.equivRealProdCLM.symm.continuous.comp (g := Complex.equivRealProdCLM.symm)
          (f := fun w : ℂ => ((w.re - w.im - u + u') / (v - v'),
            w.im + u + v * ((w.re - w.im - u + u') / (v - v')))) ?_)
        fun_prop }
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 h
  have hlt : ∀ {f : Circle → ℝ}, Continuous f → IsOpen {q : Circle × Circle | |f q.1| < 2} :=
    fun hf => isOpen_lt (continuous_abs.comp (hf.comp continuous_fst)) continuous_const
  have hV : IsOpen ((Prod.fst ⁻¹' U ∩ {q : Circle × Circle | |c q.1| < 2}) ∩
      {q : Circle × Circle | |c' q.1| < 2}) :=
    ((hUo.preimage continuous_fst).inter (hlt hc)).inter (hlt hc')
  have hpi := Real.pi_gt_three
  have harg : ∀ {x : ℝ}, |x| < 2 → (Circle.exp x : ℂ).arg = x := fun hx =>
    Circle.arg_exp (by linarith [(abs_lt.1 hx).1]) (by linarith [(abs_lt.1 hx).2])
  have hgraph : ∀ {f : Circle → ℝ} {q : Circle × Circle}, |f q.1| < 2 →
      (q ∈ torusGraph f ↔ (q.2 : ℂ).arg = f q.1) := fun {f q} hq => by
    refine ⟨fun hqf => ?_, fun hqf => ?_⟩
    · rw [show q.2 = Circle.exp (f q.1) from hqf, harg hq]
    · change q.2 = Circle.exp (f q.1)
      rw [← hqf, Circle.exp_arg]
  refine ⟨(((e.prod e).transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph).transHomeomorph
    F).restrOpen _ hV, ⟨?_, ⟨haU, hca⟩, ?_⟩, ?_, ?_, ?_⟩
  · change a ∈ e.source ∧ Circle.exp (c a) ∈ e.source
    rw [hes]
    refine ⟨ha, ?_⟩
    change |(Circle.exp (c a) : ℂ).arg| < 2
    rwa [harg hca]
  · change |c' a| < 2
    rwa [← hcc]
  · change F (Complex.equivRealProdCLM.symm (e a, e (Circle.exp (c a)))) = 0
    rw [he, he, harg hca, Complex.equivRealProdCLM_symm_apply]
    have h1 := hU a haU
    refine Complex.ext ?_ ?_
    · change (_ : ℂ).im - u' - v' * (_ : ℂ).re = 0
      simp
      linarith
    · change (_ : ℂ).im - u - v * (_ : ℂ).re = 0
      simp
      linarith
  · rw [image_inter_source_eq_iff]
    rintro q ⟨-, ⟨hqU, hqc⟩, -⟩
    rw [hgraph hqc, (hU q.1 hqU).1]
    change _ ↔ (F (Complex.equivRealProdCLM.symm (e q.1, e q.2))).im = 0
    rw [he, he, Complex.equivRealProdCLM_symm_apply]
    change _ ↔ (_ : ℂ).im - u - v * (_ : ℂ).re = 0
    simp
    constructor <;> intro h <;> linarith
  · rw [image_inter_source_eq_iff]
    rintro q ⟨-, ⟨hqU, -⟩, hqc⟩
    rw [hgraph hqc, (hU q.1 hqU).2]
    change _ ↔ (F (Complex.equivRealProdCLM.symm (e q.1, e q.2))).re = 0
    rw [he, he, Complex.equivRealProdCLM_symm_apply]
    change _ ↔ (_ : ℂ).im - u' - v' * (_ : ℂ).re = 0
    simp
    constructor <;> intro h <;> linarith

/-- Two graphs of the torus whose union is a cross at each of their common points form a curve
diagram. -/
theorem isCurveDiagram_torusGraph_union (hc : Continuous c) (hc' : Continuous c')
    (h : ∀ p ∈ torusGraph c ∩ torusGraph c', PlanarAt (torusGraph c ∪ torusGraph c') p cross) :
    IsCurveDiagram (∅ : Set (Circle × Circle)) (torusGraph c ∪ torusGraph c') := by
  refine ⟨((isClosed_torusGraph hc).union (isClosed_torusGraph hc')).isCompact, fun p hp _ => ?_,
    fun p _ hp => absurd hp (notMem_empty p), by simp⟩
  by_cases hp' : p ∈ torusGraph c ∩ torusGraph c'
  · exact Or.inr (h p hp')
  refine Or.inl ?_
  rcases hp with hp | hp
  · refine (planarAt_torusGraph hc hp).congr_of_eventually ?_
    filter_upwards [(isClosed_torusGraph hc').isOpen_compl.mem_nhds fun h1 => hp' ⟨hp, h1⟩]
      with q hq
    exact (or_iff_left hq).symm
  · refine (planarAt_torusGraph hc' hp).congr_of_eventually ?_
    filter_upwards [(isClosed_torusGraph hc).isOpen_compl.mem_nhds fun h1 => hp' ⟨h1, hp⟩] with q hq
    exact (or_iff_right hq).symm

end MarkedSurface
