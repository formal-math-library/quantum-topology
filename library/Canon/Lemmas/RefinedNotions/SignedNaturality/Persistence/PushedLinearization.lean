/-
The linearised equation at a holomorphic triangle, carried by a diffeomorphism of the target.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Class
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Canon.Lemmas.HeegaardFloer.Conjugation.ChartDerivatives
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PushedTriangles

/-!
# Linearised equations of triangles under a diffeomorphism

A representative along a holomorphic triangle whose operator is the linearised equation is carried
to one along the image triangle with this property: in charts the second derivatives of the
diffeomorphism cancel by the equation of the triangle.

## Main results

* `RefinedNotions.SignedNaturality.isTriangleLinearization_pushRep`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
open HeegaardFloer.Conjugation
open FloerAnalysis hiding triangleStrip
open FarFloer.Signs FarFloer.Sutured
open FarFloer.ContactIndependence (triangleStrip triangleOperator triangleSections
  IsOverTriangle IsTriangleLinearization triangleWeight)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X'}
  {Tα Tβ Tγ : Set X} {Tα' Tβ' Tγ' : Set X'} {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {r : StripRep d X} {u : C(closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The members of a tamed family are almost complex structures at the points inside. -/
theorem sq_of_mem_ball (hK : IsTamedTriangleFamily Tα Tβ Tγ K) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q) : K z q (K z q w) = -w := by
  have hn := mem_ball_zero_iff.1 hz
  have h1 : z ≠ -Complex.I := by rintro rfl; simp at hn
  have h2 : z ≠ Complex.I := by rintro rfl; simp at hn
  have hm := stripMap_stripInv_of_ne hn.le h1 h2
  have hp : ((stripInv z).re, (stripInv z).im) ∈ triangleStrip :=
    ⟨⟨re_stripInv_mem hn.le h1 h2, mem_univ _⟩, fun h0 => hn.ne (by
      have h0' : stripInv z = 0 := Complex.ext (congrArg Prod.fst h0) (congrArg Prod.snd h0)
      rw [← hm, h0', stripMap_zero_eq, norm_neg, norm_one])⟩
  have := hK.sq _ hp q w
  rwa [Orientation.stripPoint_eq_stripMap, Complex.re_add_im, hm] at this

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The equation in a chart** at a point inside the triangle. -/
theorem fderiv_chart_triangle (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p)) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p (1, 0) +
      (show Fin d → ℂ from K (stripPoint p) (r.map p)
        (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p (0, 1))) = 0 := by
  obtain ⟨-, -, hsm, heq⟩ := hu
  have hform : ∀ᶠ q in 𝓝 p, r.map q = cornerForm 1 (diskExtension u) q := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
    rw [hmap q (FarFloer.ContactIndependence.mem_triangleStrip_of_mem_interior hq), cornerForm,
      discChart, one_mul, Orientation.stripPoint_eq_stripMap]
  have hflat := mfderiv_cornerForm_equation (r := 1) norm_one (fun z hz => sq_of_mem_ball hK hz)
    hsm heq (p := p) hp.1
  have hz : discChart 1 (p.1 + p.2 * Complex.I) = stripPoint p := by
    rw [Orientation.stripPoint_eq_stripMap, discChart, one_mul]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (cornerForm 1 (diskExtension u)) p :=
    ((hsm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_discChart_lt norm_one
      (by rw [re_coord]; exact hp.1))))).comp p (contDiffAt_discChart_coord
        (Ioo_subset_Icc_self hp.1)).contMDiffAt).mdifferentiableAt (by simp)
  have hm : cornerForm 1 (diskExtension u) p = r.map p := hform.self_of_nhds.symm
  have hder : GLUB.flatDeriv (cornerForm 1 (diskExtension u)) p =
      fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p := by
    rw [GLUB.flatDeriv, hd.mfderiv]
    simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, id, hm]
    exact Filter.EventuallyEq.fderiv_eq (hform.mono fun q hq => by simp [hq])
  have key : ∀ (a : X) (_ : a = r.map p) (w : Fin d → ℂ),
      GLUB.flatPath (fun _ => K (stripPoint p)) 0 a w = K (stripPoint p) (r.map p) w := by
    rintro a rfl w
    rfl
  rw [← hder, ← key _ hm]
  rw [hz] at hflat
  exact hflat

/-- **The linearised equation is carried to the linearised equation.** -/
theorem isTriangleLinearization_pushRep (h : ∀ z, Intertwines Φ (fun _ => K z) fun _ => K' z)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) (hr : IsOverTriangle r K ψ)
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension u (stripPoint p))
    (hl : IsTriangleLinearization r K) : IsTriangleLinearization (pushRep Φ r) K' := by
  intro ξ hξ p hp
  have hps := FarFloer.ContactIndependence.mem_triangleStrip_of_mem_interior hp
  have hS : triangleStrip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    fun q hq => FarFloer.ContactIndependence.mem_triangleStrip_of_mem_interior hq
  set m := r.map p with hm
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) m
  set G := chartMap (E := Fin d → ℂ) Φ m (Φ m)
  set D := chartMapDomain (E := Fin d → ℂ) Φ m (Φ m)
  set c := e m with hc
  have hcD : c ∈ D := extChartAt_mem_chartMapDomain Φ m
  have hDo : IsOpen D := isOpen_chartMapDomain Φ.continuous m (Φ m)
  have hGc : ContDiffAt ℝ ∞ G c :=
    (contDiffOn_chartMap Φ.contMDiff m (Φ m)).contDiffAt (hDo.mem_nhds hcD)
  set D2 := fderiv ℝ (fderiv ℝ G) c
  have hsym : ∀ a b, D2 a b = D2 b a := fun a b =>
    ContDiffAt.isSymmSndFDerivAt hGc (by simp; exact WithTop.coe_le_coe.2 le_top) a b
  have hDG : HasFDerivAt (fderiv ℝ G) D2 c :=
    ((hGc.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt
  have hDc : ∀ v, fderiv ℝ G c v = diffeoDeriv Φ m v := fun v =>
    fderiv_chartMap_self Φ.contMDiff m v
  have hGval : G c = extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) (Φ m) := by
    simp only [G, chartMap, Function.comp_apply, c, e,
      (extChartAt 𝓘(ℝ, Fin d → ℂ) m).left_inv (mem_extChartAt_source m)]
  -- the coordinates of the map and of the section near `p`
  set U : ℝ × ℝ → Fin d → ℂ := fun q => e (r.map q)
  set η : ℝ × ℝ → Fin d → ℂ := fun q => r.frameInChart m q (ξ q)
  obtain ⟨hF, hsrc⟩ := FarFloer.ContactIndependence.contDiffAt_frameInChart_triangle hr hp
    (mem_extChartAt_source m)
  have hU : HasFDerivAt U (fderiv ℝ U p) p :=
    (((FloerTheory.RectangleSigns.contDiffWithinAt_chart_map_of_isFramedOn (isFramedOn_triangle hr)
      hps (mem_extChartAt_source m)).contDiffAt hS).differentiableAt (by simp)).hasFDerivAt
  have hη : HasFDerivAt η (fderiv ℝ η p) p :=
    ((hF.clm_apply (hξ.1.2.1.contDiffAt hS)).differentiableAt (by simp)).hasFDerivAt
  have hηp : η p = r.frame p (ξ p) := by
    show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) m) m
      (r.frame p (ξ p)) = _
    rw [mfderiv_extChartAt_self]
    rfl
  have hnear : ∀ᶠ q in 𝓝 p, r.map q ∈ e.source ∧ U q ∈ D :=
    hsrc.and (hU.continuousAt.preimage_mem_nhds (hDo.mem_nhds hcD))
  -- the derivatives at `p` of the coordinates of the carried representative
  have hη' : HasFDerivAt (fun q => (pushRep Φ r).frameInChart (Φ m) q (ξ q))
      ((fderiv ℝ G c).comp (fderiv ℝ η p) + (D2.comp (fderiv ℝ U p)).flip (η p)) p := by
    refine ((HasFDerivAt.comp p (show HasFDerivAt (fderiv ℝ G) D2 (U p) from hDG)
      hU).clm_apply hη).congr_of_eventuallyEq (hnear.mono fun q hq => ?_)
    exact DFunLike.congr_fun (pushRep_in_chart hq.1 hq.2).2.2 (ξ q)
  have hu' : HasFDerivAt (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) ((pushRep Φ r).map q))
      ((fderiv ℝ G c).comp (fderiv ℝ U p)) p :=
    (HasFDerivAt.comp p (show HasFDerivAt G (fderiv ℝ G c) (U p) from
      (hGc.differentiableAt (by simp)).hasFDerivAt) hU).congr_of_eventuallyEq
        (hnear.mono fun q hq => (pushRep_in_chart hq.1 hq.2).2.1)
  -- the relation of the two structures in the charts, differentiated
  set A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun z =>
    familyInChart 𝓘(ℝ, Fin d → ℂ) K m (stripPoint p, z)
  set A' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun z =>
    familyInChart 𝓘(ℝ, Fin d → ℂ) K' (Φ m) (stripPoint p, z)
  have hAe : ∀ z, A z = coefficients (fun _ => K (stripPoint p)) m (0, z) := fun z =>
    congrFun (pathInChart_eq_coefficients (fun _ => K (stripPoint p)) m) (0, z)
  have hAe' : ∀ z, A' z = coefficients (fun _ => K' (stripPoint p)) (Φ m) (0, z) := fun z =>
    congrFun (pathInChart_eq_coefficients (fun _ => K' (stripPoint p)) (Φ m)) (0, z)
  have hrel : ∀ᶠ z in 𝓝 c, ∀ v, A' (G z) (fderiv ℝ G z v) = fderiv ℝ G z (A z v) := by
    filter_upwards [hDo.mem_nhds hcD] with z hz v
    rw [hAe, hAe']
    exact (coefficients_intertwine (h (stripPoint p)) hz (0 : ℝ) v).symm
  have hdA : DifferentiableAt ℝ A c := by
    rw [funext hAe]
    exact (((hK.contDiffOn m).comp (f := fun z => (p, z))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hps, hz⟩).contDiffAt
        ((isOpen_extChartAt_target m).mem_nhds hcD.1)).differentiableAt (by simp)
  have hdA' : DifferentiableAt ℝ A' (G c) := by
    rw [funext hAe', hGval]
    exact (((hK'.contDiffOn (Φ m)).comp (f := fun z => (p, z))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hps, hz⟩).contDiffAt
        ((isOpen_extChartAt_target (Φ m)).mem_nhds
          (mem_extChartAt_target (Φ m)))).differentiableAt (by simp)
  have hrelD := fderiv_relation (A := fun z => -A z) hGc hdA.neg hdA'
    (hrel.mono fun z hz v => by rw [hz, neg_apply, map_neg, neg_neg]) (η p) (fderiv ℝ U p (0, 1))
  -- the values of the coefficients at the centres
  have hAc : ∀ v, A c v = K (stripPoint p) m v := fun v => by
    rw [hAe]
    exact coefficients_self (fun _ => K (stripPoint p)) m 0 v
  have hAc' : ∀ v, A' (G c) v = K' (stripPoint p) (Φ m) v := fun v => by
    rw [hAe', hGval]
    exact coefficients_self (fun _ => K' (stripPoint p)) (Φ m) 0 v
  have hequ : fderiv ℝ U p (1, 0) + A c (fderiv ℝ U p (0, 1)) = 0 := by
    rw [hAc]
    exact fderiv_chart_triangle hK hu hmap hp
  have hrelc : ∀ v, A' (G c) (fderiv ℝ G c v) = fderiv ℝ G c (A c v) := hrel.self_of_nhds
  have hS' : D2 (η p) (A c (fderiv ℝ U p (0, 1))) = -D2 (η p) (fderiv ℝ U p (1, 0)) := by
    rw [← map_neg]
    exact congrArg (D2 (η p)) (eq_neg_of_add_eq_zero_right hequ)
  have hl' : r.frame p (triangleOperator r K ξ p) = triangleWeight p • (fderiv ℝ η p (1, 0) +
      A c (fderiv ℝ η p (0, 1)) + fderiv ℝ A c (η p) (fderiv ℝ U p (0, 1))) := by
    rw [hAc, hηp]
    exact hl ξ hξ p hp
  rw [triangleOperator_pushRep h]
  show diffeoDeriv Φ m (r.frame p (triangleOperator r K ξ p)) = triangleWeight p •
    (fderiv ℝ (fun q => (pushRep Φ r).frameInChart (Φ m) q (ξ q)) p (1, 0) +
      (show Fin d → ℂ from K' (stripPoint p) (Φ m)
        (fderiv ℝ (fun q => (pushRep Φ r).frameInChart (Φ m) q (ξ q)) p (0, 1))) +
      fderiv ℝ A' (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) (Φ m)) (diffeoDeriv Φ m (r.frame p (ξ p)))
        (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) ((pushRep Φ r).map q)) p (0, 1)))
  rw [← hAc', hη'.fderiv, hu'.fderiv, ← hGval, ← hηp, ← hDc, ← hDc, hl']
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [hrelD]
  have hA1 : fderiv ℝ (fun z => -A z) c = -fderiv ℝ A c := fderiv_fun_neg
  rw [hA1, map_smul]
  simp only [_root_.neg_apply, map_neg, map_add, hrelc, sub_neg_eq_add]
  congr 1
  rw [hsym (fderiv ℝ U p (1, 0)), hsym (fderiv ℝ U p (0, 1)), show fderiv ℝ (fderiv ℝ G) c = D2
    from rfl, hS']
  abel

end RefinedNotions.SignedNaturality
