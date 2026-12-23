/-
The classes of essential curves on the torus.
-/
import Canon.Lemmas.Port.Compare.Isotopy
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusCurve
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Lemmas.Topology.CircleDegree
import Canon.Surface.CurveClass
import Canon.Surface.CurveGraph

/-!
# The classes of essential curves on the torus

Every essential simple closed curve on the torus `S¹ × S¹` is isotopic to a curve
`z ↦ (z ^ p, z ^ q)` with coprime exponents, and two such curves have the geometric intersection
number `|p s - q r|`.
-/

namespace Published3

open Set Surface Topology

/-- The class of the curve `z ↦ (z ^ p, z ^ q)` on the torus, for coprime `p` and `q`. -/
noncomputable def torusClass {p q : ℤ} (h : IsCoprime p q) : CurveClass (Circle × Circle) :=
  CurveClass.mk (range fun z : Circle => (z ^ p, z ^ q)) ⟨_, Torus.isEmbedding_slopeMap h, rfl⟩

theorem torusClass_intersection {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s) :
    (torusClass h).intersection (torusClass h') = (p * s - q * r).natAbs :=
  geometricIntersection_torus_slope h h'

/-- The torus has charts in the plane. -/
theorem hasPlaneCharts_torus : Port.HasPlaneCharts (Circle × Circle) := fun x =>
  let e : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℂ :=
    .ofFinrankEq (by simp)
  ⟨(chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) x).trans
    e.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

/-- Every essential simple closed curve on the torus has the class of a coprime pair. -/
theorem exists_torusClass {C : Set (Circle × Circle)} (hC : IsEssentialCurve C) :
    ∃ (p q : ℤ) (h : IsCoprime p q), CurveClass.mk C hC.1 = torusClass h := by
  obtain ⟨γ, hγ, hr⟩ := id hC.1
  obtain ⟨q, p, hqp, hiso⟩ := Port.exists_areAmbientIsotopic_torusCurve (C := C)
    ⟨⟨γ, hγ.continuous⟩, hγ, hr, fun hn => hC.2.1 (IsContractibleCurve.boundsDisk_of_hasPlaneCharts
      hasPlaneCharts_torus ⟨⟨γ, hγ.continuous⟩, hγ, hr, hn⟩)⟩
  exact ⟨p, q, hqp.symm, CurveClass.mk_eq_mk_iff.2
    (IsotopicWithCompactSupport.iff_ambientIsotopic.2 hiso.ambientIsotopic)⟩

/-- The curve of a coprime pair is essential. -/
theorem isEssentialCurve_torus {p q : ℤ} (h : IsCoprime p q) :
    IsEssentialCurve (range fun z : Circle => (z ^ p, z ^ q)) := by
  refine ⟨⟨_, Torus.isEmbedding_slopeMap h, rfl⟩, fun hb => ?_,
    not_isPeripheralLoop_of_compactSpace _⟩
  obtain ⟨γ, hγ, hr, hn⟩ := hb.isContractibleCurve
  let φ : Circle ≃ₜ Circle := (Torus.isEmbedding_slopeMap h).toHomeomorph.trans
    ((Homeomorph.setCongr hr.symm).trans hγ.toHomeomorph.symm)
  have hφ (z : Circle) : γ (φ z) = (z ^ p, z ^ q) :=
    congrArg Subtype.val (hγ.toHomeomorph.apply_symm_apply _)
  have hn' := hn.comp_left (φ : C(Circle, Circle))
  have hp : Circle.degree ⟨fun z : Circle => z ^ p, continuous_zpow p⟩ = 0 := by
    convert! Circle.degree_eq_zero_iff_nullhomotopic.2 (hn'.comp_right .fst) using 3
    ext z
    exact congrArg (fun x : Circle × Circle => (x.1 : ℂ)) (hφ z).symm
  have hq : Circle.degree ⟨fun z : Circle => z ^ q, continuous_zpow q⟩ = 0 := by
    convert! Circle.degree_eq_zero_iff_nullhomotopic.2 (hn'.comp_right .snd) using 3
    ext z
    exact congrArg (fun x : Circle × Circle => (x.2 : ℂ)) (hφ z).symm
  rw [Circle.degree_zpow] at hp hq
  exact not_isCoprime_zero_zero (hp ▸ hq ▸ h)

/-- The meridian of the torus. -/
noncomputable def meridianClass : CurveClass (Circle × Circle) :=
  torusClass (p := 1) (q := 0) isCoprime_one_left

/-- The longitude of the torus. -/
noncomputable def longitudeClass : CurveClass (Circle × Circle) :=
  torusClass (p := 0) (q := 1) isCoprime_one_right

theorem intersection_meridianClass {p q : ℤ} (h : IsCoprime p q) :
    (torusClass h).intersection meridianClass = q.natAbs := by
  simp [meridianClass, torusClass_intersection]

theorem intersection_longitudeClass {p q : ℤ} (h : IsCoprime p q) :
    (torusClass h).intersection longitudeClass = p.natAbs := by
  simp [longitudeClass, torusClass_intersection]

theorem meridianClass_ne_longitudeClass : meridianClass ≠ longitudeClass := fun h => by
  have h1 : meridianClass.intersection meridianClass = (0 : ℤ).natAbs :=
    intersection_meridianClass _
  have h2 : meridianClass.intersection longitudeClass = (1 : ℤ).natAbs :=
    intersection_longitudeClass _
  rw [← h, h1] at h2
  simp at h2

/-- The meridian of the torus is the class of `(1, 0)` and of `(-1, 0)`. -/
theorem torusClass_eq_meridianClass {p : ℤ} (h : IsCoprime p 0) : torusClass h = meridianClass := by
  rcases Int.isUnit_eq_one_or (isCoprime_zero_right.1 h) with rfl | rfl
  · rfl
  · refine CurveClass.mk_eq_mk_iff.2 ?_
    convert! IsotopicWithCompactSupport.refl _ using 1
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨z⁻¹, by simpa using hz⟩, fun ⟨z, hz⟩ => ⟨z⁻¹, by simpa using hz⟩⟩

end Published3
