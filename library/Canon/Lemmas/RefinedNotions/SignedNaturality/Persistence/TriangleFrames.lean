/-
Representatives of triangles in frames of the three tori, at rest near the three corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.FramedReps
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Exists
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Static

/-!
# Framed representatives of triangles

A representative of a class of triangles is framed if its frame is complex linear, on the three
edges is that of the tori, and near the three corners stands still in the frames rotated with the
speeds of the crossings.  It is in the gauge one, and with a potential of these speeds it lies over
the class.

## Main definitions

* `RefinedNotions.IsFramedTriangle`: framed representatives of triangles.

## Main results

* `RefinedNotions.IsFramedTriangle.isTriangleGauge`: they are in the gauge one.
* `RefinedNotions.IsFramedTriangle.isOverTriangle`: a change of the frame that makes a representative
  framed keeps the class.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {r : StripRep d X} {k : ℤ} {R : ℝ}
  {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {N S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The edges of a representative lie in the three subsets. -/
theorem map_mem_of_isEdgePoint (hr : IsOverTriangle r K ψ) {T : Set X} {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (he : IsEdgePoint Tα Tβ Tγ T p) : r.map p ∈ T := by
  obtain ⟨Tδ, w, ι, φ, hι, hev, hβ, hγ⟩ := exists_window hr hp
  have e : r.map p = (reparam r ι).map p := congrArg r.map hev.self_of_nhds.symm
  obtain ⟨h1, h0⟩ := map_edge_mem hι p.2
  obtain ⟨s, t⟩ := p
  rcases he with ⟨e', rfl⟩ | ⟨e', ht, rfl⟩ | ⟨e', ht, rfl⟩ <;> simp only at e' <;> subst e'
  exacts [e ▸ h1, e ▸ hβ ht ▸ h0, e ▸ hγ ht ▸ h0]

/-- The representative `r` with the frames of `F` on the three edges stands still near the three
corners, there in the frames rotated with the speeds of the crossings, the last one with `k` more
turns, and its frame is complex linear. -/
structure IsFramedTriangle (F : FramedTriple (d := d) Tα Tβ Tγ) (r : StripRep d X) (x y v : X)
    (k : ℤ) (R : ℝ) : Prop where
  one_le : 1 ≤ R
  map_smul_I : ∀ p ∈ triangleStrip, ∀ w, r.frame p (Complex.I • w) = Complex.I • r.frame p w
  edge_one : ∀ t w, r.frame (1, t) w = F.ab.frameα (r.map (1, t)) w
  edge_lower : ∀ t < 0, ∀ w, r.frame (0, t) w = F.ab.frameβ (r.map (0, t)) w
  edge_upper : ∀ t, 0 < t → ∀ w, r.frame (0, t) w = F.ac.frameβ (r.map (0, t)) w
  left : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, r.map (s, t) = x ∧
    r.frame (s, t) = (F.ab.frameβ x).restrictScalars ℝ * TR.endRotation (F.ab.angle x) s
  corner : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, r.map (cornerPoint (s, t)) = y ∧
    r.frame (cornerPoint (s, t)) =
      (F.bc.frameβ y).restrictScalars ℝ * TR.endRotation (F.bc.angle y) s
  right : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, r.map (s, t) = v ∧
    r.frame (s, t) =
      (F.ac.frameβ v).restrictScalars ℝ * TR.endRotation (shiftEnd k (F.ac.angle v)) s

/-- It is in the gauge one. -/
theorem IsFramedTriangle.isTriangleGauge (h : IsFramedTriangle F r x y v k R) :
    IsTriangleGauge F r x y v k fun _ => 1 := by
  have key : ∀ (p : ℝ × ℝ) (z : X) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), r.map p = z →
      r.frame p = A → (r.frameInChart z p).comp 1 = A := fun p z A hm hA => by
    change (chartDeriv z (r.map p) * r.frame p) * 1 = A
    rw [hm, chartDeriv_self, one_mul, mul_one, hA]
  refine ⟨contDiffOn_const, fun _ _ => Function.bijective_id, h.map_smul_I, h.edge_one,
    h.edge_lower, h.edge_upper, ?_, ?_, ?_⟩
  · refine ((EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation _)) (-1)).congr (T₀ := R)
      fun p hp ht => ?_).convergesAtEnd
    obtain ⟨e1, e2⟩ := h.left p.1 hp.1 p.2 (by simp at ht; linarith)
    exact key p _ _ e1 e2
  · refine ((EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation _)) (-1)).congr (T₀ := R)
      fun p hp ht => ?_).convergesAtEnd
    obtain ⟨e1, e2⟩ := h.corner p.1 hp.1 p.2 (by simp at ht; linarith)
    exact key _ _ _ e1 e2
  · refine ((EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation _)) 1).congr (T₀ := R)
      fun p hp ht => ?_).convergesAtEnd
    obtain ⟨e1, e2⟩ := h.right p.1 hp.1 p.2 (by simpa using ht)
    exact key p _ _ e1 e2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In a complex linear frame a complex family is `i`. -/
theorem frameStructure_eq_mulI (hK : IsComplexFamily K) {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hinv : r.coframe p * r.frame p = 1)
    (hI : ∀ w, r.frame p (Complex.I • w) = Complex.I • r.frame p w) :
    FarFloer.ContactIndependence.frameStructure r K p = Gauge.mulI d := by
  refine ContinuousLinearMap.ext fun w => ?_
  show r.coframe p (K _ (r.map p) (r.frame p w)) = Complex.I • w
  rw [show K _ (r.map p) (r.frame p w) = r.frame p (Complex.I • w) from
    (hK p hp _ _).trans (hI w).symm]
  exact DFunLike.congr_fun hinv _

/-- **A change of frame and potential** that gives a framed representative keeps the class. -/
theorem IsFramedTriangle.isOverTriangle (h : IsFramedTriangle F (withFrame r N S) x y v k R)
    (hr : IsOverTriangle r K ψ) (hN : ContDiffOn ℝ ∞ N triangleStrip)
    (hu : ∀ p ∈ triangleStrip, IsUnit (N p)) (hS : ContDiffOn ℝ ∞ S triangleStrip)
    (hSs : IsTriangleStaticPotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) R S)
    (hK : IsComplexFamily K') : IsOverTriangle (withFrame r N S) K' ψ := by
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  have hinv : ∀ p ∈ triangleStrip, (withFrame r N S).frame p * (withFrame r N S).coframe p = 1 ∧
      (withFrame r N S).coframe p * (withFrame r N S).frame p = 1 := fun p hp => by
    have h1 : r.frame p * r.coframe p = 1 := (hr.2.1 p hp).1
    have h2 : r.coframe p * r.frame p = 1 := (hr.2.1 p hp).2
    refine ⟨?_, ?_⟩
    · show r.frame p * N p * (Ring.inverse (N p) * r.coframe p) = 1
      rw [mul_assoc, ← mul_assoc (N p), Ring.mul_inverse_cancel _ (hu p hp), one_mul, h1]
    · show Ring.inverse (N p) * r.coframe p * (r.frame p * N p) = 1
      rw [mul_assoc, ← mul_assoc (r.coframe p), h2, one_mul, Ring.inverse_mul_cancel _ (hu p hp)]
  have hunit : ∀ {A B : Set X} (H : FramedTori (d := d) A B), ∀ z ∈ B,
      IsUnit ((H.frameβ z).restrictScalars ℝ) := fun H z hz =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (H.bijective_β z hz)
  refine ⟨hr.1, hinv, ?_, hS, fun t => ⟨?_, fun ht => ?_, fun ht => ?_⟩,
    hasEnd_of_still (R := R) (hunit F.ab x hxI.2) (F.ab.angle x) fun p hp ht => ?_,
    hasEnd_of_still (R := R) (hunit F.ac v hvI.2) (shiftEnd k (F.ac.angle v)) fun p hp ht => ?_,
    hasEnd_of_still (R := R) (hunit F.bc y hyI.2) (F.bc.angle y) fun p hp ht => ?_⟩
  · exact hr.2.2.1.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, N a.1 a.2))
      (contDiffOn_fst.prodMk ((hN.comp contDiffOn_fst fun a ha => ha.1).clm_apply
        contDiffOn_snd)).contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩
  · exact (congrArg (· '' realVectors d) (funext (h.edge_one t))).trans
      (F.ab.image_α _ (map_mem_of_isEdgePoint hr ⟨⟨by simp, mem_univ _⟩, by simp⟩
        (Or.inl ⟨rfl, rfl⟩)))
  · exact (congrArg (· '' realVectors d) (funext (h.edge_lower t ht))).trans
      (F.ab.image_β _ (map_mem_of_isEdgePoint hr (edge_mem_triangleStrip ht.ne).1
        (Or.inr (Or.inl ⟨rfl, ht, rfl⟩))))
  · exact (congrArg (· '' realVectors d) (funext (h.edge_upper t ht))).trans
      (F.ac.image_β _ (map_mem_of_isEdgePoint hr (edge_mem_triangleStrip ht.ne').1
        (Or.inr (Or.inr ⟨rfl, ht, rfl⟩))))
  · have ht' : p.2 ≤ -R := by simp at ht; linarith
    obtain ⟨e1, e2⟩ := h.left p.1 hp.1 p.2 ht'
    exact ⟨e1, e2, (hSs.2 p.1 p.2).1 ht'⟩
  · have ht' : R ≤ p.2 := by simpa using ht
    obtain ⟨e1, e2⟩ := h.right p.1 hp.1 p.2 ht'
    exact ⟨e1, e2, (hSs.2 p.1 p.2).2.1 ht'⟩
  · have ht' : p.2 ≤ -R := by simp at ht; linarith
    obtain ⟨e1, e2⟩ := h.corner p.1 hp.1 p.2 ht'
    have hp' := (cornerPoint_mem hp (show p.2 < 0 by linarith [h.one_le])).1
    refine ⟨e1, e2, ?_⟩
    have e := frameStructure_eq_mulI hK hp' (hinv _ hp').2 (h.map_smul_I _ hp')
    show (FarFloer.ContactIndependence.scaleBy _ _).comp (S (cornerPoint p)) = _
    rw [e]
    exact (hSs.2 p.1 p.2).2.2 hp.1 ht'

end RefinedNotions
