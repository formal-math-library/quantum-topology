/-
Simple closed curves of the torus: the curves that bound a disc are the separating ones.
-/
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.TorusLoop
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Separating curves of the torus

For a simple closed curve `C` of the torus `Circle × Circle` the following are equivalent:

* `C` bounds a disc (`Surface.BoundsDisk C`);
* `C` is null-homotopic (`Surface.IsContractibleCurve C`, see `Surface.boundsDisk_torus_iff`);
* the class in `ℤ²` of a parametrisation of `C` is zero
  (`Surface.boundsDisk_range_torus_iff_loopClass_eq_zero`);
* the complement of `C` is not connected
  (`Surface.IsSimpleClosedCurve.boundsDisk_torus_iff_not_isConnected_compl`).

A curve that bounds a disc separates because the open disc is open in the torus, by invariance
of domain, and is not all of the complement, the torus not being a disc.  A curve that does not
bound a disc is the image of the circle `Circle × {1}` under a homeomorphism of the torus, and
the complement of that circle is a product of connected sets.
-/

open Topology Set Metric

namespace Surface

/-- The circle with the point `1` removed is connected. -/
theorem isConnected_circle_ne_one : IsConnected {u : Circle | u ≠ 1} := by
  have hr : {u : Circle | u ≠ 1} = Circle.exp '' Ioo 0 (2 * Real.pi) := by
    ext u
    constructor
    · intro hu
      have h1 := Complex.neg_pi_lt_arg (u : ℂ)
      have h2 := Complex.arg_le_pi (u : ℂ)
      have h3 : Complex.arg (u : ℂ) ≠ 0 := by
        intro h0
        apply hu
        rw [← Circle.exp_arg u, h0, Circle.exp_zero]
      rcases lt_or_gt_of_ne h3 with h | h
      · refine ⟨Complex.arg (u : ℂ) + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
        rw [Circle.periodic_exp, Circle.exp_arg]
      · exact ⟨Complex.arg (u : ℂ), ⟨h, by linarith [Real.pi_pos]⟩, Circle.exp_arg u⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩ h
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
      have hpi := Real.pi_pos
      have hn0 : (0 : ℝ) < n := by nlinarith
      have hn1 : (n : ℝ) < 1 := by nlinarith
      have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
      have hn1' : n < 1 := by exact_mod_cast hn1
      omega
  rw [hr]
  exact (isConnected_Ioo (by positivity)).image _ Circle.exp.continuous.continuousOn

/-- The complement of the circle `Circle × {1}` in the torus is connected. -/
theorem isConnected_compl_torus_meridian :
    IsConnected ({p : Circle × Circle | p.2 = 1}ᶜ) := by
  have h : ({p : Circle × Circle | p.2 = 1}ᶜ) = univ ×ˢ {u : Circle | u ≠ 1} := by
    ext ⟨a, b⟩
    simp
  rw [h]
  exact isConnected_univ.prod isConnected_circle_ne_one

/-- An embedded closed disc in the torus has open interior: the image of the open unit disc is
open. -/
theorem isOpen_image_ball_torus {f : closedBall (0 : ℂ) 1 → Circle × Circle} (hf : Continuous f)
    (hinj : Function.Injective f) : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := by
  refine Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ)
    (F := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) (ι := id) ?_
    continuous_id Function.injective_id
    (fun q => ⟨chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) q,
      mem_chart_source _ q⟩) hf hinj
  simp [Complex.finrank_real_complex]

/-- An embedded closed disc is not the whole torus. -/
theorem range_ne_univ_torus {f : closedBall (0 : ℂ) 1 → Circle × Circle} (hf : IsEmbedding f) :
    range f ≠ univ := by
  intro h
  let e : closedBall (0 : ℂ) 1 ≃ₜ Circle × Circle :=
    hf.toHomeomorph.trans ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ _))
  have h1 : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have h2 : ContractibleSpace (Circle × Circle) := e.symm.contractibleSpace
  exact not_isContractibleCurve_torus_meridian
    isSimpleClosedCurve_torus_meridian.isContractibleCurve

/-- A curve of the torus that bounds a disc separates the torus. -/
theorem BoundsDisk.not_isPreconnected_compl_torus {C : Set (Circle × Circle)}
    (h : BoundsDisk C) : ¬ IsPreconnected Cᶜ := by
  obtain ⟨f, hf, rfl⟩ := h
  intro hpre
  have hU : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) :=
    isOpen_image_ball_torus hf.continuous hf.injective
  have hV : IsOpen (range f)ᶜ := (isCompact_range hf.continuous).isClosed.isOpen_compl
  have hcover : (f '' {z | ‖(z : ℂ)‖ = 1})ᶜ ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∪ (range f)ᶜ := by
    intro y hy
    by_cases hr : y ∈ range f
    · obtain ⟨z, rfl⟩ := hr
      have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have hne : ‖(z : ℂ)‖ ≠ 1 := fun h1 => hy ⟨z, h1, rfl⟩
      exact Or.inl ⟨z, lt_of_le_of_ne hz1 hne, rfl⟩
    · exact Or.inr hr
  have hUne : ((f '' {z | ‖(z : ℂ)‖ = 1})ᶜ ∩ f '' {z | ‖(z : ℂ)‖ < 1}).Nonempty := by
    refine ⟨f ⟨0, by simp⟩, ?_, ⟨⟨0, by simp⟩, by simp, rfl⟩⟩
    rintro ⟨z, hz, hz0⟩
    have := hf.injective hz0
    subst this
    simp at hz
  have hVne : ((f '' {z | ‖(z : ℂ)‖ = 1})ᶜ ∩ (range f)ᶜ).Nonempty := by
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 (range_ne_univ_torus hf)
    exact ⟨y, fun hy' => hy (image_subset_range _ _ hy'), hy⟩
  obtain ⟨y, -, hyU, hyV⟩ := hpre _ _ hU hV hcover hUne hVne
  exact hyV (image_subset_range _ _ hyU)

/-- A simple closed curve of the torus that does not bound a disc does not separate the torus. -/
theorem IsSimpleClosedCurve.isConnected_compl_torus {C : Set (Circle × Circle)}
    (h : IsSimpleClosedCurve C) (hC : ¬ BoundsDisk C) : IsConnected Cᶜ := by
  obtain ⟨e, rfl⟩ := h.exists_homeomorph_image_torus hC
  rw [← e.image_compl]
  exact isConnected_compl_torus_meridian.image _ e.continuous.continuousOn

/-- A simple closed curve of the torus bounds a disc exactly when its complement is not
connected. -/
theorem IsSimpleClosedCurve.boundsDisk_torus_iff_not_isConnected_compl
    {C : Set (Circle × Circle)} (h : IsSimpleClosedCurve C) :
    BoundsDisk C ↔ ¬ IsConnected Cᶜ :=
  ⟨fun hb hc => hb.not_isPreconnected_compl_torus hc.isPreconnected,
    fun hn => by_contra fun hb => hn (h.isConnected_compl_torus hb)⟩

/-- A simple closed curve of the torus is null-homotopic exactly when its complement is not
connected. -/
theorem IsSimpleClosedCurve.isContractibleCurve_torus_iff_not_isConnected_compl
    {C : Set (Circle × Circle)} (h : IsSimpleClosedCurve C) :
    IsContractibleCurve C ↔ ¬ IsConnected Cᶜ :=
  boundsDisk_torus_iff.symm.trans h.boundsDisk_torus_iff_not_isConnected_compl

/-- An embedded circle of the torus is a contractible curve exactly when its class in `ℤ²`, the
pair of the degrees of its two coordinates, is zero. -/
theorem isContractibleCurve_range_torus_iff_loopClass_eq_zero {γ : C(Circle, Circle × Circle)}
    (hγ : IsEmbedding γ) : IsContractibleCurve (range γ) ↔ Torus.loopClass γ = 0 := by
  rw [Torus.loopClass_eq_zero_iff, isContractibleCurve_iff_forall_parametrisation]
  exact ⟨fun h => h.2 γ hγ rfl, fun h => ⟨⟨γ, hγ, rfl⟩, fun γ' hγ' hr =>
    Circle.nullhomotopic_of_range_eq hγ hγ' hr.symm h⟩⟩

/-- An embedded circle of the torus bounds a disc exactly when its class in `ℤ²` is zero. -/
theorem boundsDisk_range_torus_iff_loopClass_eq_zero {γ : C(Circle, Circle × Circle)}
    (hγ : IsEmbedding γ) : BoundsDisk (range γ) ↔ Torus.loopClass γ = 0 :=
  boundsDisk_torus_iff.trans (isContractibleCurve_range_torus_iff_loopClass_eq_zero hγ)

end Surface
