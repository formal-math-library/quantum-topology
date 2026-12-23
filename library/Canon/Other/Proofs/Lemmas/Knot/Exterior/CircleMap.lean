import Canon.Other.Proofs.Lemmas.Knot.Exterior.Abelianization
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Mathlib.Topology.TietzeExtension

/-!
# The meridian angle of a knot complement

The exterior of a Seifert framed tube about a knot maps to the circle so that on the boundary
torus the map is the meridian coordinate.

## Main results

* `Canon.IsOrientationPreservingTube.exists_meridianAngle`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace Canon

/-- An open subset of the source of a chart to a normed space has simply connected open
neighbourhoods of its points. -/
theorem exists_simplyConnected_nhds_of_chart {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : OpenPartialHomeomorph X E) {U : Set X}
    (hU : IsOpen U) (x : U) (hx : (x : X) ∈ e.source) :
    ∃ V : Set U, IsOpen V ∧ x ∈ V ∧ SimplyConnectedSpace V := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_image_of_subset_source
    (e.open_source.inter hU) inter_subset_left) _ (mem_image_of_mem e ⟨hx, x.2⟩)
  set W := e.source ∩ U ∩ e ⁻¹' Metric.ball (e x) r
  have hWe : e '' W = Metric.ball (e x) r := by
    refine subset_antisymm (image_subset_iff.2 fun y hy => hy.2) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hball hy
    exact ⟨z, ⟨hz, hy⟩, rfl⟩
  have hWo : IsOpen W :=
    (e.continuousOn.mono inter_subset_left).isOpen_inter_preimage (e.open_source.inter hU)
      Metric.isOpen_ball
  refine ⟨Subtype.val ⁻¹' W, hWo.preimage continuous_subtype_val,
    ⟨⟨hx, x.2⟩, Metric.mem_ball_self hr⟩, ?_⟩
  have := (convex_ball (e x) r).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
  let φ : ↥(Subtype.val ⁻¹' W : Set U) ≃ₜ W :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1.2⟩, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := (φ.trans (e.homeomorphOfImageSubsetSource (fun y hy => hy.1.1) hWe)).contractibleSpace
  infer_instance

/-- A map of the torus to the circle that has a real lift on the first circle and winds once
round the second is the second coordinate turned by a real function. -/
theorem exists_eq_snd_mul_exp (f : C(Torus, Circle)) {l : C(Circle, ℝ)}
    (hl : ∀ z, Circle.exp (l z) = f (z, 1)) {L : C(ℝ, ℝ)}
    (hL : ∀ t, Circle.exp (L t) = f (1, Circle.exp t)) (hL' : L (2 * π) = L 0 + 2 * π) :
    ∃ u : C(Torus, ℝ), ∀ t, f t = t.2 * Circle.exp (u t) := by
  let g : C(Torus, Circle) := ⟨fun t => f t * t.2⁻¹, by fun_prop⟩
  let P : C(ℝ × ℝ, Torus) := ⟨fun v => (Circle.exp v.1, Circle.exp v.2), by fun_prop⟩
  obtain ⟨G, ⟨hG0, hG'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (g.comp P) 0 (L 0) (by simp [g, P, hL])
  have hG : ∀ v, Circle.exp (G v) = g (P v) := fun v => congrFun hG' v
  have hG00 : G (0, 0) = L 0 := hG0
  have hP0 : P (0 : ℝ × ℝ) = 1 := by simp [P, Prod.one_eq_mk]
  have hconst : ∀ c : ℝ × ℝ, P c = 1 → ∀ v, G (v + c) - G v = G c - G 0 := fun c hc v => by
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun v => G (v + c))
      (g₂ := fun v => G v + (G c - G 0)) (by fun_prop) (by fun_prop) (funext fun w => by
        have hexp : Circle.exp (G c - G 0) = 1 := by
          rw [Circle.exp_sub, hG, hG, hP0, hc, div_self']
        have hP : P (w + c) = P w := by
          have hc' : Circle.exp c.1 = 1 ∧ Circle.exp c.2 = 1 := by
            simpa [P, Prod.ext_iff] using hc
          simp [P, Circle.exp_add, hc'.1, hc'.2]
        simp only [Function.comp_apply, Circle.exp_add, hG, hP, hexp, mul_one]) 0 (by simp)
    have := congrFun h v
    linarith
  have hlong : ∀ v, G (v + (2 * π, 0)) = G v := fun v => by
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => G (s, 0))
      (g₂ := fun s => l (Circle.exp s) + (L 0 - l 1)) (by fun_prop) (by fun_prop)
      (funext fun s => by
        have h1 : Circle.exp (l 1) = Circle.exp (L 0) := by rw [hl, hL, Circle.exp_zero]
        simp only [Function.comp_apply, hG, Circle.exp_add, Circle.exp_sub, h1, div_self',
          mul_one, hl]
        simp [g, P]) 0 (by simp [hG00])
    have hc := hconst (2 * π, 0) (by simp [P, Prod.one_eq_mk]) v
    have e1 : G (2 * π, 0) = G 0 := by
      rw [show G (2 * π, 0) = _ from congrFun h (2 * π), show G 0 = _ from congrFun h 0]
      simp
    linarith
  have hmer : ∀ v, G (v + (0, 2 * π)) = G v := fun v => by
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s => G (0, s))
      (g₂ := fun s => L s - s) (by fun_prop) (by fun_prop)
      (funext fun s => by
        simp only [Function.comp_apply, hG, Circle.exp_sub, hL]
        simp [g, P, div_eq_mul_inv]) 0 (by simp [hG00])
    have hc := hconst (0, 2 * π) (by simp [P, Prod.one_eq_mk]) v
    have e1 : G (0, 2 * π) = G 0 := by
      rw [show G (0, 2 * π) = _ from congrFun h (2 * π), show G 0 = _ from congrFun h 0]
      linarith
    linarith
  -- the lift descends to the torus
  have hper : ∀ v w, P v = P w → G v = G w := fun v w h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 h).1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 h).2
    have h1 : ∀ y, Function.Periodic (fun x => G (x, y)) (2 * π) := fun y x => by
      simpa using hlong (x, y)
    have h2 : ∀ x, Function.Periodic (fun y => G (x, y)) (2 * π) := fun x y => by
      simpa using hmer (x, y)
    rw [show v = (w.1 + m * (2 * π), w.2 + n * (2 * π)) from Prod.ext hm hn,
      show G (w.1 + m * (2 * π), w.2 + n * (2 * π)) = G (w.1, w.2 + n * (2 * π)) from
        (h1 _).int_mul m w.1, show G (w.1, w.2 + n * (2 * π)) = G (w.1, w.2) from
        (h2 _).int_mul n w.2]
  have hsurj : Function.Surjective P := fun ⟨z, w⟩ =>
    ⟨(Complex.arg z, Complex.arg w), by simp [P, Circle.exp_arg]⟩
  have hquot : IsOpenQuotientMap P := by
    have : IsOpenQuotientMap Circle.exp := ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
    exact this.prodMap this
  choose s hs' using hsurj
  refine ⟨⟨fun t => G (s t), hquot.continuous_comp_iff.1
    (G.continuous.congr fun v => (hper _ _ (hs' (P v))).symm)⟩, fun t => ?_⟩
  show f t = t.2 * Circle.exp (G (s t))
  rw [hG, hs' t]
  simp [g]

variable {τ : SolidTorus → SphereThree} (K : Knot)

/-- The exterior of a Seifert framed tube about a knot has a map to the circle that is the meridian
coordinate on the boundary torus. -/
theorem IsOrientationPreservingTube.exists_meridianAngle (hτ : IsOrientationPreservingTube τ)
    (hs : IsSeifertFramed τ) (hK : tubeCore τ = K.1.sphereImage) :
    ∃ ψ : C(knotExterior τ, Circle), ∀ t : Torus, ψ (hτ.isTube.exteriorTorusMap t) = t.2 := by
  have hopen : IsOpen (tubeCore τ)ᶜ := ((isCompact_range (hτ.isTube.isEmbedding.continuous.comp
    (by unfold SolidTorus.core; fun_prop))).isClosed).isOpen_compl
  have : PathConnectedSpace ↥(tubeCore τ)ᶜ := hK ▸ K.1.pathConnectedSpace_compl_sphereImage
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have := hopen.locallyPathConnectedSpace
  have := hopen.locallyCompactSpace
  -- the abelianised group is generated by the meridian
  obtain ⟨a, ha⟩ := K.exists_exteriorAbelianization hτ hK
  obtain ⟨e, he⟩ := Knot.exists_exteriorGroupEquiv hτ
  let φ : AbelianizedFundamentalGroup ↥(tubeCore τ)ᶜ (hτ.isTube.torusToCompl (1, 1)) →+ ℤ :=
    (e.symm.abelianizationCongr.trans a).toMonoidHom.toAdditiveLeft
  have hφ : φ (abelianizedClass hτ.isTube.meridianClass) = 1 := by
    show (a (e.symm.abelianizationCongr (Abelianization.of hτ.isTube.meridianClass))).toAdd = 1
    rw [abelianizationCongr_of, ← he, e.symm_apply_apply, ha, toAdd_ofAdd]
  obtain ⟨f, a₀, ha₀, hf⟩ := CircleMaps.exists_circleMap
    (fun z => exists_simplyConnected_nhds_of_chart (chartAt (EuclideanSpace ℝ (Fin 3)) z.1) hopen z
      (mem_chart_source _ _)) _ φ
  -- on the boundary torus it is the meridian coordinate up to a real lift
  obtain ⟨hτ', hnull⟩ := hs
  obtain ⟨l, hl⟩ := exists_lift_of_isNullHomologousCurve hnull f
  obtain ⟨L, ⟨hL0, hL'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ((f.comp hτ.isTube.meridianLoop).comp Circle.exp) 0 a₀
    (by simp [IsTube.meridianLoop, ha₀])
  have hL : ∀ t, Circle.exp (L t) = f (hτ.isTube.torusToCompl (1, Circle.exp t)) := fun t =>
    congrFun hL' t
  have hturn : L (2 * π) = L 0 + 2 * π := by
    have hq := circleTurns_abelianizedClass f (hτ.isTube.torusToCompl (1, 1)) a₀ ha₀
      (circlePath.map hτ.isTube.meridianLoop.continuous) ⟨fun t => L (2 * π * t), by fun_prop⟩
      (by simp [hL0]) fun t => by
        show Circle.exp (L (2 * π * t)) = f (hτ.isTube.meridianLoop (circlePath t))
        rw [hL]
        rfl
    have hval := hf (abelianizedClass hτ.isTube.meridianClass)
    rw [hφ, Int.cast_one, mul_one] at hval
    have h1 : L (2 * π * (1 : unitInterval)) - a₀ = 2 * π := hq.symm.trans hval
    rw [Set.Icc.coe_one, mul_one] at h1
    rw [hL0]
    linarith
  obtain ⟨u, hu⟩ := exists_eq_snd_mul_exp (f.comp hτ.isTube.torusToCompl) hl hL hturn
  -- the real lift extends to the exterior
  have : CompactSpace (knotExterior τ) :=
    isCompact_iff_compactSpace.1 hτ.isTube.isClosed_knotExterior.isCompact
  have hemb : IsClosedEmbedding hτ.isTube.exteriorTorusMap :=
    hτ.isTube.exteriorTorusMap.continuous.isClosedEmbedding fun p q h =>
      SolidTorus.boundaryMap_injective (hτ.isTube.isEmbedding.injective (congrArg Subtype.val h))
  obtain ⟨U, hU⟩ := ContinuousMap.exists_extension' hemb u
  refine ⟨⟨fun x => f (knotExteriorToCompl τ x) * (Circle.exp (U x))⁻¹, by fun_prop⟩, fun t => ?_⟩
  show f (knotExteriorToCompl τ _) * (Circle.exp (U (hτ.isTube.exteriorTorusMap t)))⁻¹ = t.2
  rw [show knotExteriorToCompl τ (hτ.isTube.exteriorTorusMap t) = hτ.isTube.torusToCompl t from rfl,
    show U (hτ.isTube.exteriorTorusMap t) = u t from congrFun hU t,
    show f (hτ.isTube.torusToCompl t) = _ from hu t, mul_assoc, mul_inv_cancel, mul_one]

end Canon

end
