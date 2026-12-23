/-
Forms of a piece read in collar coordinates, given off the seam by integrals over it.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLegFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarLeg
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FaceStrata

/-!
# Forms in collar coordinates

A form of a piece, cut off in collar coordinates, is a form in a seam point and a height.  When off
the seam it is an integral over the seam of a polar leg and a smooth form, it is smooth at positive
heights, grows of every positive order, and on tangential vectors so does its height derivative
and it has a limit at height zero.

## Main definitions

* `QuantisationTheory.BVBFV.collarTangent`: vectors in collar coordinates as vectors of the piece.
* `QuantisationTheory.BVBFV.collarForm`: the cut-off form in a seam point and a height.

## Main results

* `QuantisationTheory.BVBFV.IsPolarLeg.collarForm_seam`: its regularity and its limit.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm wedgeForm PolarisedManifold)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Generic

variable {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A map into alternating forms on a finite dimensional space is smooth when its values are. -/
theorem contDiffOn_forms_of_apply [FiniteDimensional ℝ V] {q : ℕ} {s : Set Y}
    {F : Y → V [⋀^Fin q]→L[ℝ] ℝ} (h : ∀ v, ContDiffOn ℝ ∞ (fun y => F y v) s) :
    ContDiffOn ℝ ∞ F s := by
  let b := finBasis ℝ V
  let val : (V [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (Fin q → Fin (finrank ℝ V)) → ℝ :=
    ContinuousLinearMap.pi fun l => ContinuousAlternatingMap.apply ℝ V ℝ fun i => b (l i)
  have hinj : Injective val := fun M N hMN =>
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
      (ContinuousMultilinearMap.toMultilinearMap_injective
        (Basis.ext_multilinear (fun _ => b) fun l => congrFun hMN l))
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun l => h _ : ContDiffOn ℝ ∞ (fun y => val (F y)) s)).congr fun y _ => ?_
  exact (DFunLike.congr_fun hL (F y)).symm

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set X}

/-- Growth does not depend on linear coordinates of the parameters. -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.HasOrder.comp_parameter (e : Y ≃L[ℝ] X) :
    ∀ {r : ℕ} {k : ι → ℝ} {Φ : X × (ι → ℝ) → W}, HasOrder U r k Φ →
      HasOrder (e ⁻¹' U) r k (Φ ∘ e.prodCongr (ContinuousLinearEquiv.refl ℝ (ι → ℝ)))
  | 0, k, Φ, h => hasOrder_zero.2 fun y hy b => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h (e y) hy b
    exact ⟨C, (e.continuous.tendsto y).eventually hC⟩
  | r + 1, k, Φ, h => by
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    refine hasOrder_succ.2 ⟨h0.comp_parameter e, fun v => ?_, fun j => ?_⟩
    · convert (h1 (e v)).comp_parameter e using 2
      simp [ContinuousLinearEquiv.comp_right_fderiv]
    · convert (h2 j).comp_parameter e using 2
      simp [ContinuousLinearEquiv.comp_right_fderiv]

end Generic

variable {n q : ℕ} {Q : PolarisedManifold n}

/-- The point of a height over a seam vector, as a linear map. -/
def collarPointMap : SeamVector n × (Unit → ℝ) →L[ℝ] PointVector n :=
  ((ContinuousLinearMap.proj ()).comp
      (ContinuousLinearMap.snd ℝ (SeamVector n) (Unit → ℝ))).smulRight normalVector +
    seamInclusion.comp (ContinuousLinearMap.fst ℝ (SeamVector n) (Unit → ℝ))

/-- It is the polar point. -/
@[simp] theorem collarPointMap_apply (z : SeamVector n × (Unit → ℝ)) :
    collarPointMap z = polarPoint (z.2 ()) z.1 :=
  rfl

/-- Vectors at collar coordinates `u` as vectors of the piece. -/
def collarTangent (x₀ : Q.M) (Φ : PointVector n → PointVector n) (u : PointVector n) :
    PointVector n →L[ℝ] PointVector n :=
  (tangentCoordChange (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u))
    ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u))).comp (fderiv ℝ Φ u)

/-- A form of the piece, cut off by `κ`, read on a seam vector and a height. -/
def collarForm (κ : PointVector n → ℝ) (x₀ : Q.M) (Φ : PointVector n → PointVector n)
    (χ : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (z : SeamVector n × (Unit → ℝ)) :
    (SeamVector n × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ :=
  κ (collarPointMap z) •
    (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from
      χ ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (collarPointMap z)))).compContinuousLinearMap
      ((collarTangent x₀ Φ (collarPointMap z)).comp collarPointMap)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {oS : Manifold.Orientation (𝓡 n) S}
  {x₀ : Q.M} {Φ : PointVector n → PointVector n}
  {χ : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
  {s₀ : S} {W : Set (SeamVector n)} {T : Set (PointVector n)}
  {L : S → PointVector n × SeamVector n → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
  {B : S → SeamVector n → SeamVector n [⋀^Fin q]→L[ℝ] ℝ}
  {F : PointVector n → S → List (HomForm (PointVector n × SeamVector n))}
  {κ : PointVector n → ℝ}

/-- **The form at the seam**: smooth at positive heights, of every positive order, and on
tangential vectors with height derivative of every positive order and with a limit. -/
theorem IsPolarLeg.collarForm_seam (hL : IsPolarLeg s₀ id W T L A)
    (hB : ∀ c, ContDiffOn ℝ ∞ (B c) (extChartAt (𝓡 n) c).target)
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T)
    (hF : ∀ u ∈ T, 0 < u 0 → ∀ c, ∀ z ∈ (extChartAt (𝓡 n) c).target,
      seamReading q (F u) c z = wedgeForm (q + n)
        [(⟨n, L c (u, z)⟩ : HomForm (PointVector n × SeamVector n)),
          ⟨q, (B c z).compContinuousLinearMap
            (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))⟩])
    (hfib : ∀ u ∈ T, 0 < u 0 →
      (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from
        χ ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u))).compContinuousLinearMap
        (collarTangent x₀ Φ u) = seamFibre oS q (F u)) :
    ContDiffOn ℝ ∞ (collarForm κ x₀ Φ χ) (univ ×ˢ univ.pi fun _ => Ioi 0) ∧
      (∀ {δ : ℝ} {r : ℕ}, 0 < δ → ∀ v,
        HasOrder univ r (fun _ => δ) fun z => collarForm κ x₀ Φ χ z v) ∧
      ∀ v : Fin q → SeamVector n,
        (∀ {δ : ℝ} {r : ℕ}, 0 < δ → HasOrder univ r (fun _ => δ)
          (heightDeriv fun z => collarForm κ x₀ Φ χ z fun i => (v i, 0))) ∧
        ∀ a, Tendsto (fun s => collarForm κ x₀ Φ χ (a, fun _ => s) fun i => (v i, 0)) (𝓝[>] 0)
          (𝓝 (κ (seamInclusion a) * (seamParameterSign oS s₀ id a * ((-1) ^ (n * q) *
            ((∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
                A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
                  fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) *
              B s₀ a v))))) := by
  set Z := Fin 0 → ℝ
  set e := (ContinuousLinearEquiv.prodUnique ℝ (SeamVector n) Z).symm
  set R := e.prodCongr (ContinuousLinearEquiv.refl ℝ (Unit → ℝ))
  set F' : PointVector n → Z → S → List (HomForm (PointVector n × SeamVector n)) := fun u _ => F u
  set B' : S → Z × SeamVector n → (PointVector n × SeamVector n) [⋀^Fin q]→L[ℝ] ℝ := fun c p =>
    (B c p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))
  have hB' : ∀ c, ContDiffOn ℝ ∞ (B' c) ((univ : Set Z) ×ˢ (extChartAt (𝓡 n) c).target) :=
    fun c => (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))).contDiff.comp_contDiffOn
        ((hB c).comp contDiffOn_snd fun p hp => hp.2)
  have hF' : ∀ u ∈ T, 0 < u 0 → ∀ w ∈ (univ : Set Z), ∀ c, ∀ z ∈ (extChartAt (𝓡 n) c).target,
      seamReading q (F' u w) c z = wedgeForm (q + n)
        [(⟨n, (L c (u, z)).compContinuousLinearMap
            ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap
              (ContinuousLinearMap.id ℝ (SeamVector n)))⟩ :
          HomForm (PointVector n × SeamVector n)), ⟨q, B' c (w, z)⟩] := by
    intro u hu hu0 w _ c z hz
    rw [show (L c (u, z)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ (PointVector n)).prodMap
          (ContinuousLinearMap.id ℝ (SeamVector n))) = L c (u, z) from
      ContinuousAlternatingMap.ext fun _ => rfl]
    exact hF u hu hu0 c z hz
  have hpos : IsOpen ((univ : Set (SeamVector n)) ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
    isOpen_univ.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hpre : e ⁻¹' ((univ : Set (SeamVector n)) ×ˢ (univ : Set Z)) = univ := by simp
  have hmaps : MapsTo R ((univ : Set (SeamVector n)) ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ))
      (((univ : Set (SeamVector n)) ×ˢ (univ : Set Z)) ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
    fun z hz => ⟨⟨mem_univ _, mem_univ _⟩, hz.2⟩
  have heq : ∀ v, EqOn (legFibre oS κ F' (fun i => collarPointMap (v i)) ∘ R)
      (fun z => collarForm κ x₀ Φ χ z v)
      ((univ : Set (SeamVector n)) ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) := by
    intro v z hz
    show κ (polarPoint (z.2 ()) z.1) * seamFibre oS q (F (polarPoint (z.2 ()) z.1))
      (fun i => collarPointMap (v i)) = _
    simp only [collarForm, collarPointMap_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    by_cases hT : polarPoint (z.2 ()) z.1 ∈ tsupport κ
    · rw [← hfib _ (hκT hT) (by rw [polarPoint_zero]; exact hz.2 () (mem_univ _))]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hT]
  refine ⟨contDiffOn_forms_of_apply fun v =>
    ((hL.contDiffOn_legFibre isOpen_univ hB' hκ hκc hκT hF' _).comp R.contDiff.contDiffOn
      hmaps).congr fun z hz => (heq v hz).symm, fun {δ r} hδ v => ?_, fun v => ?_⟩
  · have h := (hL.hasOrder_legFibre (oS := oS) isOpen_univ hB' hκ hκc hκT hF' (δ := δ) (r := r) hδ
      (fun i => collarPointMap (v i))).comp_parameter e
    rw [hpre] at h
    exact h.congr isOpen_univ (heq v)
  have hv : ∀ i, ContinuousLinearMap.id ℝ (PointVector n)
      (collarPointMap ((v i, 0) : SeamVector n × (Unit → ℝ))) 0 = 0 := fun i => by simp
  refine ⟨fun {δ r} hδ => ?_, fun a => ?_⟩
  · have h := (hL.hasOrder_heightDeriv_legFibre (oS := oS) isOpen_univ hB' hκ hκc hκT hF' (δ := δ)
      (r := r) hδ hv).comp_parameter e
    rw [hpre] at h
    refine h.congr isOpen_univ fun z hz => ?_
    show heightDeriv _ (R z) = heightDeriv _ z
    have hev : legFibre oS κ F' (fun i => collarPointMap ((v i, 0) : SeamVector n × (Unit → ℝ))) ∘ R
        =ᶠ[𝓝 z] fun z => collarForm κ x₀ Φ χ z fun i => (v i, 0) :=
      eventually_of_mem (hpos.mem_nhds hz) (heq fun i => (v i, 0))
    rw [heightDeriv, heightDeriv, ← hev.fderiv_eq, R.comp_right_fderiv]
    simp [R]
  · have h := hL.tendsto_legFibre (oS := oS) isOpen_univ hB' hκ hκc hκT hF' hv a
      (mem_univ (default : Z))
    have hvB : ∀ (b : SeamVector n), (B' s₀ (default, b) fun i =>
        (collarPointMap ((v i, 0) : SeamVector n × (Unit → ℝ)),
          fderiv ℝ id a (horizontal (collarPointMap ((v i, 0) : SeamVector n × (Unit → ℝ)))))) =
        B s₀ b v := fun b => by
      simp [B', comp_def]
    simp only [ContinuousLinearMap.id_apply, id_eq, hvB] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact heq _ (show (a, fun _ : Unit => s) ∈ (univ : Set (SeamVector n)) ×ˢ
      univ.pi fun _ : Unit => Ioi (0 : ℝ) from ⟨mem_univ _, fun _ _ => hs⟩)

end QuantisationTheory.BVBFV

end
