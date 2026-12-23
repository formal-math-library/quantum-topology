/-
Parametrisations of a solid torus with a collar glued on its boundary.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelParam
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# A solid torus with a collar

In a 3-manifold let a solid torus and a map of a slab `R ≤ r < reach` of `(r, x, y)`-space agree
on the torus `r = R`, the slab map having as fibres the orbits of the periods `(2π/c, 0)`,
`(shear, height)` and leaving the solid torus for `r > R`. By invariance of domain the polar
coordinates of the solid torus and the slab map together are a local homeomorphism.

## Main results

* `Riemannian.isLocalHomeomorphOn_of_injOn_nhds`
* `Hyperbolic.TubeGluing.isLocalHomeomorphOn_param`
* `Hyperbolic.TubeGluing.eq_of_param_eq`
* `Hyperbolic.TubeGluing.isLocalHomeomorphOn_coreParam`
-/

open Set Metric Topology Riemannian
open scoped Real

noncomputable section

/-- A continuous map from an open subset of a euclidean space to a manifold of the same dimension
that is injective near each point is a local homeomorphism there. -/
theorem Riemannian.isLocalHomeomorphOn_of_injOn_nhds {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {W : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) {f : EuclideanSpace ℝ (Fin n) → M} (hf : ContinuousOn f W)
    (hinj : ∀ y ∈ W, ∃ U, IsOpen U ∧ y ∈ U ∧ InjOn f U) : IsLocalHomeomorphOn f W := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro y hy
  obtain ⟨U, hU, hyU, hi⟩ := hinj y hy
  refine ⟨W ∩ U, (hW.inter hU).mem_nhds ⟨hy, hyU⟩, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.mono inter_subset_left).domRestrict (hi.mono inter_subset_right).injective fun O hO => ?_
  rw [domRestrict_eq, image_comp]
  exact Brouwer.isOpen_image_of_injOn_of_charts (E := EuclideanSpace ℝ (Fin n)) rfl
    (fun x => ⟨OpenPartialHomeomorph.refl _, trivial⟩)
    (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source _ x⟩)
    ((hW.inter hU).isOpenMap_subtype_val O hO) (hf.mono (fun z hz => by
      obtain ⟨w, -, rfl⟩ := hz
      exact w.2.1)) (hi.mono fun z hz => by
      obtain ⟨w, -, rfl⟩ := hz
      exact w.2.2)

namespace Hyperbolic

/-- A solid torus in a space and a map of a slab that continues it across its boundary. -/
structure TubeGluing (M : Type*) [TopologicalSpace M] where
  /-- Up to this radius the tube is hyperbolic. -/
  core : ℝ
  /-- The radius of the torus of gluing. -/
  R : ℝ
  /-- The end of the slab. -/
  reach : ℝ
  /-- The angular scale. -/
  c : ℝ
  /-- The shear of the periods. -/
  shear : ℝ
  /-- The period along the core. -/
  height : ℝ
  /-- The solid torus. -/
  inside : closedBall (0 : ℂ) 1 × Circle → M
  /-- The map of the slab. -/
  outside : E3 → M
  core_pos : 0 < core
  core_le : core ≤ R
  lt_reach : R < reach
  c_pos : 0 < c
  height_ne : height ≠ 0
  continuous_inside : Continuous inside
  injective_inside : Function.Injective inside
  continuousOn_outside : ContinuousOn outside {z | R ≤ z 0 ∧ z 0 < reach}
  glue : ∀ z : E3, z 0 = R → inside (Tube.polar R c shear height z) = outside z
  outside_eq : ∀ z z' : E3, R ≤ z 0 → z 0 < reach → R ≤ z' 0 → z' 0 < reach →
    outside z = outside z' → z' 0 = z 0 ∧
      ∃ m n : ℤ, z' 1 = z 1 + m * (2 * π / c) + n * shear ∧ z' 2 = z 2 + n * height
  outside_add : ∀ (m n : ℤ) (z : E3), R ≤ z 0 → z 0 < reach →
    outside (z + !₂[0, m * (2 * π / c) + n * shear, n * height]) = outside z
  outside_notMem : ∀ z : E3, R < z 0 → z 0 < reach → outside z ∉ range inside

namespace TubeGluing

variable {M : Type*} [TopologicalSpace M] (G : TubeGluing M)

/-- The radius of gluing is positive. -/
theorem R_pos : 0 < G.R :=
  G.core_pos.trans_le G.core_le

/-- The parametrisation by `(r, x, y)`: polar coordinates up to `R`, the slab map beyond. -/
def param (z : E3) : M :=
  if z 0 ≤ G.R then G.inside (Tube.polar G.R G.c G.shear G.height z) else G.outside z

/-- The domain of the parametrisation. -/
def dom : Set E3 :=
  {z | 0 < z 0 ∧ z 0 < G.reach}

/-- The parametrisation near the core circle. -/
def coreParam (y : E3) : M :=
  G.inside (Tube.core G.R G.c G.shear G.height
    (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)))

/-- The domain is open. -/
theorem isOpen_dom : IsOpen G.dom :=
  (isOpen_lt continuous_const (coord 0).continuous).inter
    (isOpen_lt (coord 0).continuous continuous_const)

/-- Beyond the radius of gluing the parametrisation is the slab map. -/
theorem param_of_ge {z : E3} (h : G.R ≤ z 0) : G.param z = G.outside z := by
  rcases h.eq_or_lt with h | h
  · rw [param, if_pos h.ge, G.glue z h.symm]
  · rw [param, if_neg h.not_ge]

/-- Up to the radius of gluing the parametrisation is that of the solid torus. -/
theorem param_of_le {z : E3} (h : z 0 ≤ G.R) :
    G.param z = G.inside (Tube.polar G.R G.c G.shear G.height z) :=
  if_pos h

/-- The parametrisation is invariant under the periods. -/
theorem param_add (m n : ℤ) {z : E3} (hz : z 0 < G.reach) :
    G.param (z + !₂[0, m * (2 * π / G.c) + n * G.shear, n * G.height]) = G.param z := by
  have h0 : (z + !₂[0, m * (2 * π / G.c) + n * G.shear, n * G.height]) 0 = z 0 := by simp
  rcases le_or_gt (z 0) G.R with h | h
  · rw [G.param_of_le h, G.param_of_le (h0.trans_le h)]
    congr 1
    have hc := G.c_pos.ne'
    have hh := G.height_ne
    simp only [Tube.polar, h0]
    refine Prod.ext (congrArg (Tube.discPoint _) ?_) ?_
    · rw [Circle.exp_eq_exp]
      refine ⟨m, ?_⟩
      simp
      field_simp
      ring
    · rw [Circle.exp_eq_exp]
      refine ⟨n, ?_⟩
      simp
      field_simp
  · rw [G.param_of_ge (h.le.trans h0.ge), G.param_of_ge h.le, G.outside_add m n z h.le hz]

/-- Two points with the same image differ by a period. -/
theorem eq_of_param_eq {z z' : E3} (hz : z ∈ G.dom) (hz' : z' ∈ G.dom)
    (h : G.param z = G.param z') : z' 0 = z 0 ∧ ∃ m n : ℤ,
      z' 1 = z 1 + m * (2 * π / G.c) + n * G.shear ∧ z' 2 = z 2 + n * G.height := by
  rcases lt_or_ge G.R (z 0) with h1 | h1 <;> rcases lt_or_ge G.R (z' 0) with h2 | h2
  · rw [G.param_of_ge h1.le, G.param_of_ge h2.le] at h
    exact G.outside_eq z z' h1.le hz.2 h2.le hz'.2 h
  · rw [G.param_of_ge h1.le, G.param_of_le h2] at h
    exact absurd ⟨_, h.symm⟩ (G.outside_notMem z h1 hz.2)
  · rw [G.param_of_le h1, G.param_of_ge h2.le] at h
    exact absurd ⟨_, h⟩ (G.outside_notMem z' h2 hz'.2)
  rw [G.param_of_le h1, G.param_of_le h2] at h
  have h' := G.injective_inside h
  have hn := congrArg (fun q : closedBall (0 : ℂ) 1 × Circle => ‖(q.1 : ℂ)‖) h'
  rw [Tube.norm_polar_fst G.R_pos ⟨hz.1.le, h1⟩, Tube.norm_polar_fst G.R_pos ⟨hz'.1.le, h2⟩,
    div_left_inj' G.R_pos.ne'] at hn
  refine ⟨hn.symm, ?_⟩
  have hd := congrArg (fun q : closedBall (0 : ℂ) 1 × Circle => (q.1 : ℂ)) h'
  simp only [Tube.polar, Tube.coe_discPoint, Tube.coe_projIcc_div G.R_pos hz'.1.le h2, hn] at hd
  have hd' := Subtype.ext (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (div_pos hz'.1 G.R_pos).ne') hd)
  obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 hd'
  obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h')
  have hc := G.c_pos.ne'
  have hh := G.height_ne
  have e2 : z' 2 = z 2 + (-q : ℤ) * G.height := by
    field_simp at hq
    push_cast
    linarith
  refine ⟨-p, -q, ?_, e2⟩
  rw [e2] at hp
  field_simp at hp
  push_cast at hp ⊢
  field_simp
  refine mul_left_cancel₀ hh ?_
  linear_combination (-1) * hp

/-- A period that moves a point by less than the least period is zero. -/
theorem injOn_param_nhds {y : E3} : ∃ U, IsOpen U ∧ y ∈ U ∧ InjOn G.param (G.dom ∩ U) := by
  have hw : 0 < 2 * π / G.c := div_pos Real.two_pi_pos G.c_pos
  refine ⟨{z | |z 1 - y 1| < π / G.c / 2 ∧ |z 2 - y 2| < |G.height| / 2}, ?_, ?_, ?_⟩
  · exact (isOpen_lt ((coord 1).continuous.sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((coord 2).continuous.sub continuous_const).abs continuous_const)
  · simpa using ⟨div_pos Real.pi_pos G.c_pos, G.height_ne⟩
  rintro z ⟨hz, hz1, hz2⟩ z' ⟨hz', hz1', hz2'⟩ h
  obtain ⟨h0, m, n, h1, h2⟩ := G.eq_of_param_eq hz hz' h
  have habs : ∀ a b : ℝ, |a| < b → -b < a ∧ a < b := fun a b => abs_lt.1
  have hn : n = 0 := by
    by_contra hne
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h4 : |(n : ℝ) * G.height| < |G.height| := by
      rw [show (n : ℝ) * G.height = (z' 2 - y 2) - (z 2 - y 2) by rw [h2]; ring]
      exact (abs_sub _ _).trans_lt (by linarith)
    rw [abs_mul] at h4
    nlinarith [abs_pos.2 G.height_ne]
  subst hn
  have hm : m = 0 := by
    by_contra hne
    have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h4 : |(m : ℝ) * (2 * π / G.c)| < π / G.c := by
      rw [show (m : ℝ) * (2 * π / G.c) = (z' 1 - y 1) - (z 1 - y 1) by rw [h1]; push_cast; ring]
      exact (abs_sub _ _).trans_lt (by linarith)
    rw [abs_mul, abs_of_pos hw, mul_div_assoc] at h4
    nlinarith [div_pos Real.pi_pos G.c_pos]
  subst hm
  simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
  ext k
  fin_cases k <;> simp [h0, h1, h2]

/-- The parametrisation is continuous. -/
theorem continuousOn_param : ContinuousOn G.param G.dom := by
  have hpolar : Continuous (Tube.polar G.R G.c G.shear G.height) := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_projIcc.comp (by fun_prop)))).mul
        (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))
  refine ContinuousOn.if ?_ ((G.continuous_inside.comp hpolar).continuousOn) ?_
  · rintro z ⟨-, hz⟩
    exact G.glue z (frontier_le_subset_eq (coord 0).continuous continuous_const hz)
  · refine G.continuousOn_outside.mono ?_
    rintro z ⟨hz, hz'⟩
    exact ⟨closure_lt_subset_le (f := fun _ => G.R) (g := fun b : E3 => b 0) continuous_const
      (coord 0).continuous (by simpa only [not_le] using hz'), hz.2⟩

/-- Every point of the solid torus off the core circle is the image of a point of the tube. -/
theorem exists_param_eq_inside {q : closedBall (0 : ℂ) 1 × Circle} (hq : (q.1 : ℂ) ≠ 0) :
    ∃ z : E3, 0 < z 0 ∧ z 0 ≤ G.R ∧ G.param z = G.inside q := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective q.2
  obtain ⟨b, hb⟩ := Circle.exp_surjective
    (⟨(q.1 : ℂ) / ‖(q.1 : ℂ)‖, by simp [Submonoid.unitSphere, hq]⟩ : Circle)
  have hR := G.R_pos
  have hc := G.c_pos.ne'
  have hh := G.height_ne
  have h1 : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
  refine ⟨!₂[G.R * ‖(q.1 : ℂ)‖, b / G.c + G.shear * a / (2 * π), G.height * a / (2 * π)],
    by simpa using mul_pos hR (norm_pos_iff.2 hq), by simpa using mul_le_of_le_one_right hR.le h1,
    ?_⟩
  rw [G.param_of_le (by simpa using mul_le_of_le_one_right hR.le h1)]
  congr 1
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [Tube.polar, Tube.coe_discPoint, Tube.coe_projIcc_div hR]
    · have e1 : G.c * ((!₂[G.R * ‖(q.1 : ℂ)‖, b / G.c + G.shear * a / (2 * π),
          G.height * a / (2 * π)] : E3) 1 - G.shear * (!₂[G.R * ‖(q.1 : ℂ)‖,
            b / G.c + G.shear * a / (2 * π), G.height * a / (2 * π)] : E3) 2 / G.height) = b := by
        simp
        field_simp
        ring
      rw [e1, hb]
      simp
      field_simp
      exact div_self (mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne')
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)))
    · simpa using (mul_pos hR (norm_pos_iff.2 hq)).le
    · simpa using mul_le_of_le_one_right hR.le h1
  · rw [Tube.polar, ← ha]
    simp
    field_simp

variable [ChartedSpace E3 M]

/-- **The parametrisation of the tube with collar is a local homeomorphism.** -/
theorem isLocalHomeomorphOn_param : IsLocalHomeomorphOn G.param G.dom := by
  refine Riemannian.isLocalHomeomorphOn_of_injOn_nhds G.isOpen_dom G.continuousOn_param
    fun y hy => ?_
  obtain ⟨U, hU, hyU, hi⟩ := G.injOn_param_nhds (y := y)
  exact ⟨G.dom ∩ U, G.isOpen_dom.inter hU, ⟨hy, hyU⟩, hi⟩

/-- The parametrisation near the core circle is a local homeomorphism. -/
theorem isLocalHomeomorphOn_coreParam :
    IsLocalHomeomorphOn G.coreParam (PinchedFilling.domCore G.core) := by
  have hloc : IsLocalHomeomorphOn
      (fun y : E3 => Tube.core G.R G.c G.shear G.height
        (Tube.fermiHomeomorph.symm (UpperHalfSpace.horo.symm y)))
      (PinchedFilling.domCore G.core) :=
    (Tube.isLocalHomeomorphOn_core G.R_pos G.c_pos.ne' G.height_ne).comp
      ((UpperHalfSpace.horo.symm.trans
        Tube.fermiHomeomorph.symm).isLocalHomeomorph.isLocalHomeomorphOn)
      fun y hy => lt_of_lt_of_le hy G.core_le
  refine Riemannian.isLocalHomeomorphOn_of_injOn_nhds (PinchedFilling.isOpen_domCore _)
    (G.continuous_inside.comp_continuousOn hloc.continuousOn) fun y hy => ?_
  obtain ⟨e, hye, he⟩ := hloc y hy
  exact ⟨e.source, e.open_source, hye, fun z hz z' hz' h =>
    e.injOn hz hz' (by rw [← he]; exact G.injective_inside h)⟩

end TubeGluing

end Hyperbolic
