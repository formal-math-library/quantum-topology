/-
Representatives of triangles carried by a diffeomorphism of the target.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Turn
import Canon.Lemmas.FloerApplications.Sutured.RepPushforwardOperations
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.OverTriangle

/-!
# Representatives of triangles under a diffeomorphism

A diffeomorphism `Φ` that carries three subsets to three subsets and a family `K` over the triangle
to `K'` carries the representatives over a class of triangles to those over the image class.  The
structures read in the frames, and so the operators, are the same functions.

## Main results

* `RefinedNotions.SignedNaturality.triangleOperator_pushRep`: the operators are equal.
* `RefinedNotions.SignedNaturality.hasEnd_pushRep`: ends.
* `RefinedNotions.SignedNaturality.isOverTriangle_pushRep`: the image class.
* `RefinedNotions.SignedNaturality.isOverTriangle_pushRep_iff`: the converse.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.Signs FarFloer.Sutured
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep triangleOperator scaleBy
  IsOverTriangle IsContinuousTriangleFamily HasUniformStructure)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X'}

/-- The structures read in the frames are equal at a point where they correspond. -/
theorem frameStructure_pushRep_of (r : StripRep d X) {p : ℝ × ℝ}
    (h : Intertwines Φ (fun _ => K (stripPoint p)) fun _ => K' (stripPoint p)) :
    FarFloer.ContactIndependence.frameStructure (pushRep Φ r) K' p =
      FarFloer.ContactIndependence.frameStructure r K p := by
  refine ContinuousLinearMap.ext fun w => ?_
  show r.coframe p (diffeoDeriv Φ.symm (Φ (r.map p)) (K' (stripPoint p) (Φ (r.map p))
    (diffeoDeriv Φ (r.map p) (r.frame p w)))) = _
  have h1 := h 0 (r.map p) (r.frame p w)
  unfold diffeoDeriv
  erw [← h1]
  erw [diffeoDeriv_symm_diffeoDeriv Φ (r.map p)]
  rfl

/-- **The structures read in the frames are equal.** -/
theorem frameStructure_pushRep (h : ∀ z, Intertwines Φ (fun _ => K z) fun _ => K' z)
    (r : StripRep d X) (p : ℝ × ℝ) :
    FarFloer.ContactIndependence.frameStructure (pushRep Φ r) K' p =
      FarFloer.ContactIndependence.frameStructure r K p :=
  frameStructure_pushRep_of r (h _)

/-- **The operators are equal.** -/
theorem triangleOperator_pushRep (h : ∀ z, Intertwines Φ (fun _ => K z) fun _ => K' z)
    (r : StripRep d X) : triangleOperator (pushRep Φ r) K' = triangleOperator r K := by
  funext ξ p
  simp only [triangleOperator, frameStructure_pushRep h]
  rfl

/-- Carrying commutes with the coordinates of the middle corner. -/
theorem cornerRep_pushRep (h : ∀ z, Intertwines Φ (fun _ => K z) fun _ => K' z)
    (r : StripRep d X) : cornerRep (pushRep Φ r) K' = pushRep Φ (cornerRep r K) :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun q => by
    show (scaleBy _ (FarFloer.ContactIndependence.frameStructure (pushRep Φ r) K'
      (cornerPoint q))).comp _ = _
    rw [frameStructure_pushRep h]
    rfl)))

/-- The point of the chart at `z` is in the domain of the diffeomorphism read in charts. -/
theorem extChartAt_mem_chartMapDomain (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X') (z : X) :
    extChartAt 𝓘(ℝ, Fin d → ℂ) z z ∈ chartMapDomain (E := Fin d → ℂ) Φ z (Φ z) := by
  refine ⟨(extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source (mem_extChartAt_source z), ?_⟩
  show Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) ∈
    (chartAt (Fin d → ℂ) (Φ z)).source
  rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv (mem_extChartAt_source z)]
  exact mem_chart_source _ _

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']

/-- The carried map and frame, read in the chart at the image of `z`, are those read in the chart
at `z`, moved by the diffeomorphism. -/
theorem pushRep_in_chart {r : StripRep d X} {z : X} {p : ℝ × ℝ}
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hD : extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p) ∈ chartMapDomain (E := Fin d → ℂ) Φ z (Φ z)) :
    (pushRep Φ r).map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z)).source ∧
      extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) ((pushRep Φ r).map p) =
        chartMap (E := Fin d → ℂ) Φ z (Φ z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) ∧
      (pushRep Φ r).frameInChart (Φ z) p =
        fderiv ℝ (chartMap (E := Fin d → ℂ) Φ z (Φ z)) (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) *
          r.frameInChart z p := by
  have hs : Φ (r.map p) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z)).source := by
    have h1 : Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))) ∈
      (chartAt (Fin d → ℂ) (Φ z)).source := hD.2
    rwa [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv hz,
      ← extChartAt_source 𝓘(ℝ, Fin d → ℂ)] at h1
  refine ⟨hs, ?_, ContinuousLinearMap.ext fun v =>
    (fderiv_chartMap_extChartAt Φ.contMDiff hz hs _).symm⟩
  show _ = extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z)
    (Φ ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))))
  rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv hz]
  rfl

/-- Late at an end at `z` the map lies in the domain of the diffeomorphism read in charts, and there
this map and its derivative have limits. -/
theorem exists_endLimit_chartMap {r : StripRep d X} {z : X} {σ : ℤˣ} {N : ℝ}
    (hr : IsFramedOn r (endRegion σ N)) (h : r.HasEnd z σ) :
    EndLimit (fun p => chartMap (E := Fin d → ℂ) Φ z (Φ z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)))
        (fun _ => chartMap (E := Fin d → ℂ) Φ z (Φ z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) σ ∧
      EndLimit (fun p => fderiv ℝ (chartMap (E := Fin d → ℂ) Φ z (Φ z))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)))
        (fun _ => fderiv ℝ (chartMap (E := Fin d → ℂ) Φ z (Φ z))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) σ ∧
      ∃ R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
          extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p) ∈ chartMapDomain (E := Fin d → ℂ) Φ z (Φ z) := by
  obtain ⟨-, -, -, -, ⟨R, hR⟩, hm, -, -⟩ := h
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  set G := chartMap (E := Fin d → ℂ) Φ z (Φ z)
  set D := chartMapDomain (E := Fin d → ℂ) Φ z (Φ z)
  have hcD : e z ∈ D := extChartAt_mem_chartMapDomain Φ z
  have hDo : IsOpen D := isOpen_chartMapDomain Φ.continuous z (Φ z)
  have hGc : ContDiffOn ℝ ∞ G D := contDiffOn_chartMap Φ.contMDiff z (Φ z)
  have hmem : ∀ p ∈ endRegion σ (max N R), p ∈ endRegion σ N ∧ r.map p ∈ e.source := fun p hp => by
    have h : max N R < ((σ : ℤ) : ℝ) * p.2 := hp.2
    simp only [max_lt_iff] at h
    exact ⟨⟨hp.1, h.1⟩, hR p hp.1 h.2.le⟩
  have hm' : EndLimit (fun p => e (r.map p)) (fun _ => e z) σ :=
    endLimit_of_convergesAtEnd (R := max N R) (fun p hp =>
      (FloerTheory.RectangleSigns.contDiffWithinAt_chart_map_of_isFramedOn hr (hmem p hp).1
        (hmem p hp).2).mono fun q hq => (hmem q hq).1) contDiffOn_const hm
  have hV : IsOpen ((univ : Set ℝ) ×ˢ D) := isOpen_univ.prod hDo
  refine ⟨hm'.comp (Φ := fun a => G a.2) hV
    (hGc.comp contDiff_snd.contDiffOn fun a ha => ha.2.2) fun s _ => ⟨mem_univ _, hcD⟩,
    hm'.comp (Φ := fun a => fderiv ℝ G a.2) hV
      ((hGc.fderiv_of_isOpen hDo (m := ∞) le_rfl).comp contDiff_snd.contDiffOn
        fun a ha => ha.2.2) fun s _ => ⟨mem_univ _, hcD⟩, ?_⟩
  obtain ⟨ρ, hρ, hρD⟩ := Metric.mem_nhds_iff.1 (hDo.mem_nhds hcD)
  obtain ⟨R₁, hR₁⟩ := exists_norm_sub_le_of_convergesAtEnd hm (half_pos hρ)
  exact ⟨max R R₁, fun p hp hpR => ⟨hR p hp ((le_max_left _ _).trans hpR),
    hρD (mem_ball_iff_norm.2 ((hR₁ p hp ((le_max_right _ _).trans hpR)).trans_lt
      (half_lt_self hρ)))⟩⟩

/-- **Limits of frames.**  The carried frame followed by a field has at an end the limit of the
frame followed by the field, moved by the derivative. -/
theorem endLimit_frameInChart_pushRep {r : StripRep d X} {z : X} {σ : ℤˣ} {N : ℝ}
    (hr : IsFramedOn r (endRegion σ N)) (h : r.HasEnd z σ)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : EndLimit (fun p => r.frameInChart z p * A p) L σ) :
    EndLimit (fun p => (pushRep Φ r).frameInChart (Φ z) p * A p)
      (fun s => diffeoDeriv Φ z * L s) σ := by
  obtain ⟨-, hD, R, hR⟩ := exists_endLimit_chartMap (Φ := Φ) hr h
  refine ((hD.mul hA).congr (T₀ := R) fun p hp hpR => ?_).congr_limit fun s _ => ?_
  · rw [(pushRep_in_chart (hR p hp hpR).1 (hR p hp hpR).2).2.2, mul_assoc]
  · exact congrArg (· * L s) (ContinuousLinearMap.ext fun v =>
      (fderiv_chartMap_self Φ.contMDiff z v).symm)

/-- **Ends.**  A representative that is framed at an end and has its end at `z` is carried to one
with its end at the image of `z`. -/
theorem hasEnd_pushRep {r : StripRep d X} {z : X} {σ : ℤˣ} {N : ℝ}
    (hr : IsFramedOn r (endRegion σ N)) (h : r.HasEnd z σ) : (pushRep Φ r).HasEnd (Φ z) σ := by
  obtain ⟨hG, hDG, R', hR'⟩ := exists_endLimit_chartMap (Φ := Φ) hr h
  obtain ⟨l, l', hll, hl, ⟨R, hR⟩, hm, hf, hp⟩ := id h
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  set G := chartMap (E := Fin d → ℂ) Φ z (Φ z)
  have hf' : EndLimit (r.frameInChart z) l σ :=
    endLimit_of_convergesAtEnd (R := max N R) (fun p hp => by
      have h : max N R < ((σ : ℤ) : ℝ) * p.2 := hp.2
      simp only [max_lt_iff] at h
      exact (contDiffWithinAt_frameInChart hr ⟨hp.1, h.1⟩ (hR p hp.1 h.2.le)).1.mono
        fun q hq => ⟨hq.1, (le_max_left N R).trans_lt hq.2⟩) hl hf
  have hA : ∀ v, fderiv ℝ G (e z) v = diffeoDeriv Φ z v := fun v =>
    fderiv_chartMap_self Φ.contMDiff z v
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (fun t => fderiv ℝ G (e z) * l t) (Icc 0 1) s =
      fderiv ℝ G (e z) * derivWithin l (Icc 0 1) s := fun s hs => by
    have := (((hl s hs).differentiableWithinAt (by simp)).hasDerivWithinAt).const_mul
      (fderiv ℝ G (e z))
    exact this.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  refine ⟨fun s => fderiv ℝ G (e z) * l s, fun s => (l' s).comp (diffeoDeriv Φ.symm (Φ z)),
    fun s hs => ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩,
    contDiffOn_const.mul hl, ⟨R', fun p hp hpR => (pushRep_in_chart (hR' p hp hpR).1
      (hR' p hp hpR).2).1⟩, ?_, ?_, ?_⟩
  · show fderiv ℝ G (e z) (l s (l' s (diffeoDeriv Φ.symm (Φ z) v))) = v
    rw [show ∀ u, l s (l' s u) = u from DFunLike.congr_fun (hll s hs).1, hA]
    exact diffeoDeriv_diffeoDeriv_symm Φ z v
  · show l' s (diffeoDeriv Φ.symm (Φ z) (fderiv ℝ G (e z) (l s v))) = v
    rw [hA, diffeoDeriv_symm_diffeoDeriv]
    exact DFunLike.congr_fun (hll s hs).2 v
  · have h := (hG.congr (T₀ := R') fun p hp hpR =>
      (pushRep_in_chart (hR' p hp hpR).1 (hR' p hp hpR).2).2.1).convergesAtEnd
    rwa [show G (e z) = extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ z) by
      show extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ z) (Φ (e.symm (e z))) = _
      rw [e.left_inv (mem_extChartAt_source z)]] at h
  · exact ((hDG.mul hf').congr (T₀ := R') fun p hp hpR =>
      (pushRep_in_chart (hR' p hp hpR).1 (hR' p hp hpR).2).2.2).convergesAtEnd
  · refine convergesAtEnd_congr_limit hp fun s hs => ContinuousLinearMap.ext fun v => ?_
    show l' s (diffeoDeriv Φ.symm (Φ z)
      (derivWithin (fun t => fderiv ℝ G (e z) * l t) (Icc 0 1) s v)) = _
    rw [hder s hs]
    show l' s (diffeoDeriv Φ.symm (Φ z) (fderiv ℝ G (e z) (derivWithin l (Icc 0 1) s v))) = _
    rw [hA, diffeoDeriv_symm_diffeoDeriv]
    rfl

section Classes

variable {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] {A B C : Set Y}
  {A' B' C' : Set Y'} {x y v : Y} {x' y' v' : Y'}

/-- The image of a Whitney triangle is one. -/
theorem isWhitneyTriangle_comp (f : C(Y, Y')) (hA : MapsTo f A A') (hB : MapsTo f B B')
    (hC : MapsTo f C C') (hx : f x = x') (hy : f y = y') (hv : f v = v')
    {u : C(Metric.closedBall (0 : ℂ) 1, Y)} (hu : IsWhitneyTriangle A B C x y v u) :
    IsWhitneyTriangle A' B' C' x' y' v' (f.comp u) := by
  subst hx hy hv
  obtain ⟨hx, hy, hv, ha, hb, hc⟩ := hu
  exact ⟨fun z h => congrArg f (hx z h), fun z h => congrArg f (hy z h),
    fun z h => congrArg f (hv z h), fun z h h' => hA (ha z h h'),
    fun z h h' h'' => hB (hb z h h' h''), fun z h h' h'' => hC (hc z h h' h'')⟩

/-- The images of homotopic Whitney triangles are homotopic. -/
theorem homotopicWith_comp_triangle (f : C(Y, Y')) (hA : MapsTo f A A') (hB : MapsTo f B B')
    (hC : MapsTo f C C') (hx : f x = x') (hy : f y = y') (hv : f v = v')
    {u w : C(Metric.closedBall (0 : ℂ) 1, Y)}
    (h : ContinuousMap.HomotopicWith u w (IsWhitneyTriangle A B C x y v)) :
    ContinuousMap.HomotopicWith (f.comp u) (f.comp w)
      (IsWhitneyTriangle A' B' C' x' y' v') := by
  obtain ⟨H⟩ := h
  exact ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl f).comp H.toHomotopy
           prop' := fun t => isWhitneyTriangle_comp f hA hB hC hx hy hv (H.prop t) }⟩

/-- A homeomorphism that carries three subsets and three points to others gives a bijection of the
classes of triangles: the class of a triangle goes to the class of its image. -/
def triangleImage (e : Y ≃ₜ Y') (hA : e '' A = A') (hB : e '' B = B') (hC : e '' C = C')
    (hx : e x = x') (hy : e y = y') (hv : e v = v') :
    TriangleClass A B C x y v ≃ TriangleClass A' B' C' x' y' v' where
  toFun := Quot.map (fun u => ⟨(e : C(Y, Y')).comp u.1, isWhitneyTriangle_comp _
      (mapsTo_iff_image_subset.2 hA.le) (mapsTo_iff_image_subset.2 hB.le)
      (mapsTo_iff_image_subset.2 hC.le) hx hy hv u.2⟩)
    fun _ _ h => homotopicWith_comp_triangle _ (mapsTo_iff_image_subset.2 hA.le)
      (mapsTo_iff_image_subset.2 hB.le) (mapsTo_iff_image_subset.2 hC.le) hx hy hv h
  invFun := Quot.map (fun u => ⟨(e.symm : C(Y', Y)).comp u.1, isWhitneyTriangle_comp _
      (mapsTo_symm e hA) (mapsTo_symm e hB) (mapsTo_symm e hC) (e.symm_apply_eq.2 hx.symm)
      (e.symm_apply_eq.2 hy.symm) (e.symm_apply_eq.2 hv.symm) u.2⟩)
    fun _ _ h => homotopicWith_comp_triangle _ (mapsTo_symm e hA) (mapsTo_symm e hB)
      (mapsTo_symm e hC) (e.symm_apply_eq.2 hx.symm) (e.symm_apply_eq.2 hy.symm)
      (e.symm_apply_eq.2 hv.symm) h
  left_inv := by
    rintro ⟨u⟩
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => e.symm_apply_apply _))
  right_inv := by
    rintro ⟨u⟩
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => e.apply_symm_apply _))

end Classes

variable {Tα Tβ Tγ : Set X} {Tα' Tβ' Tγ' : Set X'} {x y v : X} {x' y' v' : X'}
  (h : ∀ z, Intertwines Φ (fun _ => K z) fun _ => K' z)
  (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (hγ : Φ '' Tγ = Tγ') (hx : Φ x = x') (hy : Φ y = y')
  (hv : Φ v = v') {ψ : TriangleClass Tα Tβ Tγ x y v} {r : StripRep d X}
include h

/-- **The carried representative lies over the image class.** -/
theorem isOverTriangle_pushRep (hr : IsOverTriangle r K ψ) :
    IsOverTriangle (pushRep Φ r) K' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) := by
  subst hx hy hv
  have hfr := isFramedOn_triangle hr
  have hfc := isFramedOn_cornerRep hr
  obtain ⟨⟨u, hu, rfl, hmap⟩, hinv, hsm, hpot, hedge, hex, hev, hey⟩ := hr
  refine ⟨⟨_, isWhitneyTriangle_comp (Φ.toHomeomorph : C(X, X')) (mapsTo_iff_image_subset.2 hα.le)
      (mapsTo_iff_image_subset.2 hβ.le) (mapsTo_iff_image_subset.2 hγ.le) rfl rfl rfl hu, rfl,
      fun p hp => ?_⟩, fun p hp => ⟨ContinuousLinearMap.ext fun w => ?_,
      ContinuousLinearMap.ext fun w => ?_⟩,
    (Φ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn hsm, hpot, fun t => ?_,
    hasEnd_pushRep (FloerTheory.RectangleSigns.isFramedOn_endRegion hfr (-1)) hex,
    hasEnd_pushRep (FloerTheory.RectangleSigns.isFramedOn_endRegion hfr 1) hev, ?_⟩
  · show Φ (r.map p) = _
    rw [hmap p hp, MaslovTransport.diskExtension_comp]
    rfl
  · show diffeoDeriv Φ _ (r.frame p (r.coframe p (diffeoDeriv Φ.symm _ w))) = w
    rw [show ∀ u, r.frame p (r.coframe p u) = u from DFunLike.congr_fun (hinv p hp).1]
    exact diffeoDeriv_diffeoDeriv_symm Φ _ w
  · show r.coframe p (diffeoDeriv Φ.symm _ (diffeoDeriv Φ _ (r.frame p w))) = w
    rw [diffeoDeriv_symm_diffeoDeriv]
    exact DFunLike.congr_fun (hinv p hp).2 w
  · have key : ∀ {p : ℝ × ℝ} {T : Set X} {T' : Set X'}, Φ '' T = T' →
        r.frame p '' realVectors d = tangentVectors T (r.map p) →
        (pushRep Φ r).frame p '' realVectors d = tangentVectors T' ((pushRep Φ r).map p) :=
      fun {p T T'} hT hp => by
        show (fun w => diffeoDeriv Φ (r.map p) (r.frame p w)) '' realVectors d = _
        rw [← Set.image_image (g := diffeoDeriv Φ (r.map p)) (f := r.frame p), hp,
          image_tangentVectors hT]
        rfl
    exact ⟨key hα (hedge t).1, fun ht => key hβ ((hedge t).2.1 ht),
      fun ht => key hγ ((hedge t).2.2 ht)⟩
  · rw [cornerRep_pushRep h]
    exact hasEnd_pushRep hfc hey

/-- **Only the representatives over a class are carried over its image.** -/
theorem isOverTriangle_pushRep_iff :
    IsOverTriangle (pushRep Φ r) K' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) ↔
      IsOverTriangle r K ψ := by
  refine ⟨fun hr => ?_, isOverTriangle_pushRep h hα hβ hγ hx hy hv⟩
  have hs {T : Set X} {T' : Set X'} (hT : Φ '' T = T') : Φ.symm '' T' = T := by
    simp [← hT, image_image]
  have hp {z : X} {z' : X'} (hz : Φ z = z') : Φ.symm z' = z := by simp [← hz]
  have key := isOverTriangle_pushRep (fun z => (h z).symm) (hs hα) (hs hβ) (hs hγ) (hp hx) (hp hy)
    (hp hv) hr
  rw [show pushRep Φ.symm (pushRep Φ r) = r from pushRep_pushRep_symm (Φ := Φ.symm) r] at key
  exact (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv).symm_apply_apply ψ ▸ key

end RefinedNotions.SignedNaturality
