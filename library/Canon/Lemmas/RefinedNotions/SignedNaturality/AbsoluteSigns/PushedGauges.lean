/-
Gauges and orientations of triangles carried by a holomorphic diffeomorphism.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckScaling
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.EdgeChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.TrianglePaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PushedTriangles

/-!
# Orientations of carried triangles

A diffeomorphism with complex linear derivatives carries a framed triple of subsets to another one.
Then a gauge of a representative of a triangle is one of the carried representative, with the same
potential, and the operators, which are the same, have the same orientations.

## Main definitions

* `RefinedNotions.SignedNaturality.CarriesTriple`: a diffeomorphism carries framed triples.

## Main results

* `RefinedNotions.SignedNaturality.isTriangleGauge_pushRep`: gauges are carried.
* `RefinedNotions.SignedNaturality.triangleOrientationSign_pushRep`: the orientations are the same.
-/

open Set HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation SingularInstanton
open FarFloer.Signs FarFloer.Sutured
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections triangleTargets
  triangleForms triangleStrip cornerPoint frameStructure scaleBy)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Tα Tβ Tγ : Set X} {Tα' Tβ' Tγ' : Set X'}

/-- The diffeomorphism `Φ` has complex linear derivatives and carries the framed triple `F` to
`F'`. -/
structure CarriesTriple (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (F : FramedTriple (d := d) Tα Tβ Tγ) (F' : FramedTriple (d := d) Tα' Tβ' Tγ') : Prop where
  smul : ∀ z (c : ℂ) w, diffeoDeriv Φ z (c • w) = c • diffeoDeriv Φ z w
  lower : ∀ z ∈ Tα, ∀ w, diffeoDeriv Φ z (F.ab.frameα z w) = F'.ab.frameα (Φ z) w
  middle : ∀ z ∈ Tβ, ∀ w, diffeoDeriv Φ z (F.ab.frameβ z w) = F'.ab.frameβ (Φ z) w
  upper : ∀ z ∈ Tγ, ∀ w, diffeoDeriv Φ z (F.ac.frameβ z w) = F'.ac.frameβ (Φ z) w
  angle_ab : ∀ z ∈ Tα ∩ Tβ, F'.ab.angle (Φ z) = F.ab.angle z
  angle_bc : ∀ z ∈ Tβ ∩ Tγ, F'.bc.angle (Φ z) = F.bc.angle z
  angle_ac : ∀ z ∈ Tα ∩ Tγ, F'.ac.angle (Φ z) = F.ac.angle z

variable {F : FramedTriple (d := d) Tα Tβ Tγ} {F' : FramedTriple (d := d) Tα' Tβ' Tγ'}
  {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Scaling does not change the gauges. -/
theorem isTriangleGauge_scaledTriangleRep_iff {t : ℝ} :
    IsTriangleGauge F (scaledTriangleRep r K t) x y v k G ↔ IsTriangleGauge F r x y v k G :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- **Gauges are carried.** -/
theorem isTriangleGauge_pushRep (hF : CarriesTriple Φ F F') (hγ : Φ '' Tγ = Tγ')
    (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F r x y v k G) :
    IsTriangleGauge F' (pushRep Φ r) (Φ x) (Φ y) (Φ v) k G := by
  obtain ⟨hx, hy, hv⟩ := mem_inter_of_isOverTriangle hr
  have hfr := isFramedOn_triangle hr
  have he := edge_mem_of_isOverTriangle hr
  obtain ⟨lx, lv, ly⟩ := hG.endLimits_chart hr
  obtain ⟨-, -, -, -, -, hex, hev, hey⟩ := id hr
  have key : ∀ (z : X) (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (A' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
      (R : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), (∀ w, diffeoDeriv Φ z (A w) = A' w) →
      diffeoDeriv Φ z * (A.restrictScalars ℝ * R) = (A'.restrictScalars ℝ).comp R :=
    fun z A A' R h => ContinuousLinearMap.ext fun w => h _
  refine ⟨hG.contDiffOn, hG.bijective, fun p hp w => ?_, fun t w => ?_, fun t ht w => ?_,
    fun t ht w => ?_, ?_, ?_, ?_⟩
  · show diffeoDeriv Φ _ (r.frame p (G p (Complex.I • w))) = Complex.I • diffeoDeriv Φ _ _
    rw [hG.map_smul_I p hp, hF.smul]
    rfl
  · exact (congrArg (diffeoDeriv Φ _) (hG.edge_one t w)).trans (hF.lower _ (he t).1 w)
  · exact (congrArg (diffeoDeriv Φ _) (hG.edge_lower t ht w)).trans
      (hF.middle _ ((he t).2.1 ht) w)
  · exact (congrArg (diffeoDeriv Φ _) (hG.edge_upper t ht w)).trans
      (hF.upper _ ((he t).2.2 ht) w)
  · rw [hF.angle_ab x hx]
    exact ((endLimit_frameInChart_pushRep
      (FloerTheory.RectangleSigns.isFramedOn_endRegion hfr (-1)) hex lx).congr_limit fun s _ =>
        (key x _ _ _ (hF.middle x hx.2)).symm).convergesAtEnd
  · rw [hF.angle_bc y hy, F'.frame_γ _ (hγ ▸ mem_image_of_mem Φ hy.2)]
    rw [F.frame_γ y hy.2] at ly
    exact ((endLimit_frameInChart_pushRep (A := fun q => G (cornerPoint q))
      (isFramedOn_cornerRep hr) hey ly).congr_limit fun s _ =>
        (key y _ _ _ (hF.upper y hy.2)).symm).convergesAtEnd
  · rw [hF.angle_ac v hv]
    exact ((endLimit_frameInChart_pushRep
      (FloerTheory.RectangleSigns.isFramedOn_endRegion hfr 1) hev lv).congr_limit fun s _ =>
        (key v _ _ _ (hF.upper v hv.2)).symm).convergesAtEnd

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The potential of a scaled representative in a gauge. -/
theorem gaugePotential_scaledTriangleRep (r : StripRep d X) (t : ℝ) (p : ℝ × ℝ) :
    gaugePotential (scaledTriangleRep r K t) G p = (Ring.inverse (G p)).comp
      (fderivWithin ℝ G HeegaardFloer.strip p (1, 0) +
        (r.coframe p).comp ((FloerAnalysis.Gauge.mulI d).comp ((r.frame p).comp
          (fderivWithin ℝ G HeegaardFloer.strip p (0, 1)))) +
        ((scaledTriangleRep r K t).potential p).comp (G p)) :=
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The carried frame reads `i` in the same way. -/
theorem coframe_mulI_frame_pushRep (hΦ : ∀ z (c : ℂ) w,
      diffeoDeriv Φ z (c • w) = c • diffeoDeriv Φ z w) (r : StripRep d X) (p : ℝ × ℝ)
    (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ((pushRep Φ r).coframe p).comp ((FloerAnalysis.Gauge.mulI d).comp
        (((pushRep Φ r).frame p).comp L)) =
      (r.coframe p).comp ((FloerAnalysis.Gauge.mulI d).comp ((r.frame p).comp L)) :=
  ContinuousLinearMap.ext fun w => by
    change r.coframe p (diffeoDeriv Φ.symm _ (Complex.I • diffeoDeriv Φ _ (r.frame p (L w)))) =
      r.coframe p (Complex.I • r.frame p (L w))
    rw [← hΦ, diffeoDeriv_symm_diffeoDeriv]

variable {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X'}
  (h : ∀ z, Intertwines Φ (fun _ => K z) fun _ => K' z)
  (hΦ : ∀ z (c : ℂ) w, diffeoDeriv Φ z (c • w) = c • diffeoDeriv Φ z w)
  (hK : IsTamedTriangleFamily Tα Tβ Tγ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
include h hΦ hK ht

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The scaled structures, read in the frames, are the same. -/
theorem frameStructure_scaledFamily_pushRep (r : StripRep d X) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) :
    frameStructure (pushRep Φ r) (scaledFamily t K') p = frameStructure r (scaledFamily t K) p :=
  frameStructure_pushRep_of r fun _ q w => by
    obtain ⟨hu, hu'⟩ := hK.isUnit hp q ht
    exact (scaleToI_comp (T := diffeoDeriv Φ q) ⟨ModuliTransport.mfderiv_injective Φ q,
      ModuliTransport.mfderiv_surjective Φ q⟩ (hΦ q _) (fun w => (h _ 0 q w).symm) hu hu' w).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The potentials of the scaled representatives are the same. -/
theorem potential_scaledTriangleRep_pushRep (r : StripRep d X) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) : (scaledTriangleRep (pushRep Φ r) K' t).potential p =
      (scaledTriangleRep r K t).potential p := by
  change r.potential p + _ • (scaleBy _ (frameStructure (pushRep Φ r) (scaledFamily t K') p) *
    (scaleBy _ (frameStructure (pushRep Φ r) K' p) * r.potential p) - r.potential p) = _
  rw [frameStructure_scaledFamily_pushRep h hΦ hK ht r hp, frameStructure_pushRep h]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The scaled operators are the same. -/
theorem triangleScalingOperator_pushRep (r : StripRep d X) :
    triangleScalingOperator (pushRep Φ r) K' t = triangleScalingOperator r K t := by
  funext ξ p
  simp only [triangleScalingOperator, triangleOperator]
  by_cases hp : p ∈ triangleStrip
  · rw [if_pos hp, if_pos hp, potential_scaledTriangleRep_pushRep h hΦ hK ht r hp]
    change _ • (_ + frameStructure (pushRep Φ r) (scaledFamily t K') p _ + _) = _
    rw [frameStructure_scaledFamily_pushRep h hΦ hK ht r hp]
    rfl
  · rw [if_neg hp, if_neg hp]

omit ht
variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X']
omit hΦ

/-- **The orientations are the same.** -/
theorem triangleOrientationSign_pushRep (hF : CarriesTriple Φ F F') (hα : Φ '' Tα = Tα')
    (hβ : Φ '' Tβ = Tβ') (hγ : Φ '' Tγ = Tγ') (hr : IsOverTriangle r K ψ)
    (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K') (hloc : F.ExtendsLocally)
    (hloc' : F'.ExtendsLocally) {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : IsTriangleModelSigns sgn) (b : StripBorder d) :
    triangleOrientationSign sgn F' (Φ x) (Φ y) (Φ v) K' (pushRep Φ r) b =
      triangleOrientationSign sgn F x y v K r b := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have hr0 := hK.isOverTriangle_scaled hr m0
  have hr' := isOverTriangle_pushRep h hα hβ hγ rfl rfl rfl hr
  have hI := isComplexFamily_scaledFamily_zero K
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hloc hr0 hI
  have hline := isTriangleFredholmFamily_scalingOperator hK hr hloc
  obtain ⟨f, hf⟩ := hline.exists_framing m0
  obtain ⟨σ, hσ⟩ := hline.exists_transportSign f b
  have hG' : IsTriangleGauge F' (scaledTriangleRep (pushRep Φ r) K' 0) (Φ x) (Φ y) (Φ v) k G :=
    isTriangleGauge_scaledTriangleRep_iff.2 (isTriangleGauge_pushRep hF hγ hr
      (isTriangleGauge_scaledTriangleRep_iff.1 hG))
  obtain ⟨hx, hy, hv⟩ := mem_inter_of_isOverTriangle hr
  obtain ⟨gx, gy, gv⟩ := isGeneric_corners (F := F) hr0 k
  rw [triangleOrientationSign_eq hr0 hline hsgn hG hf hσ,
    triangleOrientationSign_eq (hK'.isOverTriangle_scaled hr' m0)
      (isTriangleFredholmFamily_scalingOperator hK' hr' hloc') hsgn hG'
      (triangleScalingOperator_pushRep h hF.smul hK m0 r ▸ hf)
      (transportSign_congr (fun t ht ξ _ =>
        (congrFun (triangleScalingOperator_pushRep h hF.smul hK ht r) ξ).symm) hσ)]
  rw [triangleGaugeSign, triangleGaugeSign, hF.angle_ab x hx, hF.angle_bc y hy, hF.angle_ac v hv]
  refine congrArg _ ((hsgn _ _ _ gx gy gv).congr gx gy gv (hG.isTrianglePotential hr0 hI)
    (fun p hp => ?_) (hG.isTriangleFraming hr0 hI hf))
  rw [gaugePotential_scaledTriangleRep, gaugePotential_scaledTriangleRep,
    potential_scaledTriangleRep_pushRep h hF.smul hK m0 r hp, coframe_mulI_frame_pushRep hF.smul]

end RefinedNotions.SignedNaturality

end
