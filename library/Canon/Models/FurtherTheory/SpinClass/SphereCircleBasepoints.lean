/-
The classes of the crossings of the diagram of `S² × S¹` for two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.FloerAnalysis.SpinClass.BallChangeExists
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldIndependence
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.TorusType
import Canon.Models.FurtherTheory.SpinClass.FingerGradientCompatible
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible
import Canon.Models.FloerAnalysis.SphereCircleFingerData

/-!
# The classes of a crossing for two basepoints

Every crossing has exactly one class for each basepoint off the circles. Moving the basepoint from
outside the bigons into the bigon where their difference is `-1` raises the pairing of the first
Chern class with that difference by two: the Euler measure of the surface is zero and a crossing has
point measure one in it.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 2.19 and Proposition 7.5.

## Main results

* `FurtherTheory.SpinClassSign.existsUnique_class`: one class for each crossing and basepoint.
* `FurtherTheory.SpinClassSign.exists_pairings`: the two pairings differ by two.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer FloerAnalysis Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)
open SphereCircleFinger (lowerCircle upperCircle bigonPoint outerPoint bigons)

noncomputable section

namespace FurtherTheory.SpinClassSign

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **One class for each crossing and basepoint.** -/
theorem existsUnique_class {z : Space} (hz : z ∈ SphereCircleFinger.offCircles)
    {x : Fin 1 → Space} (hα : x 0 ∈ range (lowerCircle 0)) (hβ : x 0 ∈ range (upperCircle 0)) :
    ∃! s, IsGeneratorSpinClass lower upper lowerCircle upperCircle z x s := by
  have hH := (SphereCircleFinger.isPointedHeegaardDiagram hz).isHeegaardSplitting.union_eq_univ
  have hxα : ∀ k, x k ∈ range (lowerCircle ((Equiv.refl (Fin 1)) k)) := fun k => by
    rw [Fin.fin_one_eq_zero k]; exact hα
  have hxβ : ∀ k, x k ∈ range (upperCircle ((Equiv.refl (Fin 1)) k)) := fun k => by
    rw [Fin.fin_one_eq_zero k]; exact hβ
  have hzα : ∀ i, z ∉ range (lowerCircle i) := fun i h =>
    hz.2 (Or.inl (Manifold3.mem_circleSet.2 ⟨i, h⟩))
  have hzβ : ∀ j, z ∉ range (upperCircle j) := fun j h =>
    hz.2 (Or.inr (Manifold3.mem_circleSet.2 ⟨j, h⟩))
  obtain ⟨v, hv, hball⟩ := SpinClass.exists_isBallChange FingerGradient.isCompatibleField hH
    (Equiv.refl _) (Equiv.refl _) hxα hxβ hz.1 hzα hzβ
  have hs : IsGeneratorSpinClass lower upper lowerCircle upperCircle z x
      (Manifold.VectorFieldClass.mk v hv) :=
    SpinBalls.isGeneratorSpinClass_iff.2
      ⟨_, FingerGradient.isCompatibleField, v, hv, hball, rfl⟩
  exact ⟨_, hs, fun t ht => SpinClass.isGeneratorSpinClass_unique
    SphereCircleModel.isLocalFrameOn_frame hH
    (fun _ => continuous_equator.comp (continuous_const.prodMk continuous_id))
    (fun _ => continuous_equator.comp (f := fun u : Circle => (Circle.exp (u : ℂ).im, u))
      (by fun_prop)) (Equiv.refl _) (Equiv.refl _) hxα hxβ hz.1 hzα hzβ ht hs⟩

/-- A dual map of a domain is one of the domain raised by an integer. -/
theorem hasChernPairing_add_int {φ ψ : Space → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) Space}
    {k : ℤ} (n : ℤ)
    (hψ : ∀ y ∈ (lower ∩ upper) \ (Manifold3.circleSet lowerCircle ∪
      Manifold3.circleSet upperCircle), ψ y = φ y + n)
    (h : HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle φ s k) :
    HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle ψ s k := by
  obtain ⟨e, he, u, hu, θ, ho, hm, hus, hθ, hθ1, ⟨F₁, F₂, f₁, f₂, d₁, d₂, c₁, c₂, l₁, l₂, lj⟩,
    hk⟩ := h
  exact ⟨e, he, u, hu, θ, ho, hm, hus, hθ, hθ1, ⟨F₁, F₂, fun y => f₁ y + n, f₂, d₁, d₂,
    c₁.add continuousOn_const, c₂, fun y hy => by
      rw [l₁ y hy, mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (n : ℝ),
        Circle.exp_int_mul_two_pi, mul_one],
    l₂, fun y hy => by rw [hψ y hy, Int.cast_add, ← lj y hy]; ring⟩, hk⟩

/-- **The basepoint and the first Chern class.**  The classes of a crossing for the basepoint in
the bigon and for the one outside pair with the difference of the bigons to integers that differ
by two. -/
theorem exists_pairings {x : Fin 1 → Space} (hα : x 0 ∈ range (lowerCircle 0))
    (hβ : x 0 ∈ range (upperCircle 0)) {s t : Manifold.VectorFieldClass (𝓡 3) Space}
    (hs : IsGeneratorSpinClass lower upper lowerCircle upperCircle bigonPoint x s)
    (ht : IsGeneratorSpinClass lower upper lowerCircle upperCircle outerPoint x t) :
    ∃ k l : ℤ, HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle
        bigons s k ∧
      HasChernPairing SphereCircleModel.orientation lower upper lowerCircle upperCircle bigons t l ∧
      k = l + 2 := by
  classical
  have hι := SphereCircleFinger.isSurfaceComplexStructure
  set ι := SphereCircleFinger.inclusion
  set a := SphereCircleFinger.lowerCurve
  set b := SphereCircleFinger.upperCurve
  have e1 : (fun i => ι ∘ a i) = lowerCircle :=
    funext SphereCircleFinger.inclusion_comp_lowerCurve
  have e2 : (fun i => ι ∘ b i) = upperCircle :=
    funext SphereCircleFinger.inclusion_comp_upperCurve
  have hD := SphereCircleFinger.isComplexHeegaardDiagram
    SphereCircleFinger.inclusion_torusBasepoint_mem
  have hDb := SphereCircleFinger.isComplexHeegaardDiagram
    SphereCircleFinger.inclusion_bigonBasepoint_mem
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses hD (a := a) (b := b) fun _ _ => ⟨rfl, rfl⟩
  have hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ) := fun i =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) (hD.lower_isSmoothEmbedding i)).1
  have hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ) := fun i =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) (hD.upper_isSmoothEmbedding i)).1
  -- the tuple on the surface
  obtain ⟨u, hu⟩ := hα
  obtain ⟨v, hv⟩ := hβ
  set q := a 0 u
  have hq : ι q = x 0 := (congrFun (SphereCircleFinger.inclusion_comp_lowerCurve 0) u).trans hu
  have hqb : b 0 v = q := hι.isEmbedding.injective
    (((congrFun (SphereCircleFinger.inclusion_comp_upperCurve 0) v).trans hv).trans hq.symm)
  let y : Fin (1 + 1 - 1) → AngleTorus := fun _ => q
  have hy : ι ∘ y = x := funext fun k => hq.trans (congrArg x (Fin.fin_one_eq_zero k)).symm
  have hya : ∀ k, y k ∈ range (a k) := fun k => ⟨u, rfl⟩
  have hyb : ∀ k, y k ∈ range (b ((Equiv.refl (Fin (1 + 1 - 1))) k)) := fun k => ⟨v, hqb⟩
  -- the periodic domain and its translate on the surface
  have hper : ∀ (n : ℤ) (z : AngleTorus), n + bigons (ι z) = 0 →
      Manifold3.IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) {z}
        fun p => n + bigons (ι p) := fun n z hz => by
    have h := SphereCircleFinger.isPeriodicDomain_add_mul n 1 (z := ι z) (by rw [one_mul]; exact hz)
    simp only [one_mul] at h
    show Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet b) {z}
      ((fun p => n + bigons p) ∘ ι)
    refine Manifold3.IsPeriodicDomain.comp hι.isEmbedding ?_
    rw [image_univ, hι.range_eq, image_singleton]
    rw [← e1, ← e2, Manifold3.circleSet_comp, Manifold3.circleSet_comp] at h
    exact h
  have hPo := hper 0 SphereCircleFinger.torusBasepoint (by
    rw [show ι SphereCircleFinger.torusBasepoint = outerPoint from
      SphereCircleFinger.inclusion_torusBasepoint, SphereCircleFinger.bigons_outerPoint.2]
    rfl)
  have hPb := hper 1 SphereCircleFinger.bigonBasepoint (by
    rw [show ι SphereCircleFinger.bigonBasepoint = bigonPoint from
      SphereCircleFinger.inclusion_bigonBasepoint, SphereCircleFinger.bigons_bigonPoint.2]
    rfl)
  have ho : ∀ q, ((SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      SphereCircleModel.orientation.toFun q := fun _ => rfl
  rw [← e1, ← e2, ← hy, ← SphereCircleFinger.inclusion_bigonBasepoint] at hs
  rw [← e1, ← e2, ← hy, ← SphereCircleFinger.inclusion_torusBasepoint] at ht
  obtain ⟨w, hw, f, hf, hball, hfs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hs
  obtain ⟨w', hw', f', hf', hball', hft⟩ := SpinBalls.isGeneratorSpinClass_iff.1 ht
  obtain ⟨k, hk, hke⟩ := SpinPairing.exists_hasChernPairing_tuple (n := 1) hDb.isPointed
    SphereCircleModel.isLocalFrameOn_frame ho hι.contMDiff hι.isEmbedding hι.injective_mfderiv
    hι.range_eq ha hb hab hsa hsb hw (Equiv.refl _) hya hyb hf hball hPb
  obtain ⟨l, hl, hle⟩ := SpinPairing.exists_hasChernPairing_tuple (n := 1) hD.isPointed
    SphereCircleModel.isLocalFrameOn_frame ho hι.contMDiff hι.isEmbedding hι.injective_mfderiv
    hι.range_eq ha hb hab hsa hsb hw' (Equiv.refl _) hya hyb hf' hball' hPo
  rw [hfs, e1, e2] at hk
  rw [hft, e1, e2] at hl
  have hext : ∀ (n : ℤ), ∀ p ∈ (lower ∩ upper) \ (Manifold3.circleSet lowerCircle ∪
      Manifold3.circleSet upperCircle),
      bigons p = extend ι (fun p => n + bigons (ι p)) 0 p + -n := fun n p hp => by
    obtain ⟨r, rfl⟩ := hι.range_eq.ge hp.1
    rw [hι.isEmbedding.injective.extend_apply]
    ring
  refine ⟨k, l, hasChernPairing_add_int (-1) (hext 1) hk,
    hasChernPairing_add_int (-0) (hext 0) hl, ?_⟩
  -- the Euler measure of the surface is zero
  have hsp := hD.isPointed.isHeegaardSplitting
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType AngleTorus 1 0 0 := Surface.isOfType_of_homeomorph_standard
    ((hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)).trans eS)
  have : ConnectedSpace AngleTorus := hS.connectedSpace
  have hreg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ r ∈ R,
      0 + bigons (ι r) = regionValue (fun p => 0 + bigons (ι p)) R := by
    rintro R ⟨p, hp, rfl⟩ r hr
    have hne : (connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p).Nonempty := ⟨r, hr⟩
    have hset : offCurves (range ∘ a) (range ∘ b) =
        univ \ ((⋃ k, range (a k)) ∪ ⋃ k, range (b k)) := by
      simp [offCurves, curveUnion, compl_eq_univ_sdiff]
    rw [regionValue, dif_pos hne]
    have hsome := hne.some_mem
    rw [hset] at hp hr
    have hsome' : hne.some ∈ connectedComponentIn
        (univ \ ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))) p := hset ▸ hsome
    exact (hPo.1 p hp r hr).trans (hPo.1 p hp _ hsome').symm
  have hχ : AlgebraicTopology.eulerCharacteristic AngleTorus = 0 := by
    rw [hS.eulerCharacteristic_eq_of_punctured]
    norm_num
  have he := eulerMeasure_add_const ha hb hab hsa hsb hreg 1
  rw [hχ] at he
  have hcross : ∀ j, IsCrossing (range ∘ a) (range ∘ b) (y j) := fun j => by
    let C : Cells.CurvePair AngleTorus (1 + 1 - 1) :=
      ⟨fun c => if c then b else a, fun c => by cases c <;> assumption, hab⟩
    have h1 : y j ∈ C.union false := mem_iUnion_of_mem j (hya j)
    have h2 : y j ∈ C.union true := mem_iUnion_of_mem j (hyb j)
    exact (Cells.CurvePair.isCrossing_iff C).2 ⟨h1, h2⟩
  have hn : ∑ j, pointMeasureAt (range ∘ a) (range ∘ b) (fun p => 1 + bigons (ι p)) (y j) =
      ∑ j, pointMeasureAt (range ∘ a) (range ∘ b) (fun p => 0 + bigons (ι p)) (y j) + 1 := by
    have h := fun j => pointMeasureAt_add_const (a := range ∘ a) (b := range ∘ b)
      (fun p => 0 + bigons (ι p)) 1 (hcross j)
    simp only [zero_add, add_comm _ (1 : ℤ)] at h ⊢
    simp [h, Finset.sum_add_distrib]
  have hP : (fun p => 1 + bigons (ι p)) = fun p => (0 + bigons (ι p)) + 1 :=
    funext fun p => by ring
  rw [hn, hP, he] at hke
  have h2 : (k : ℚ) = ((l + 2 : ℤ) : ℚ) := by
    push_cast at hke hle ⊢
    linear_combination hke - hle
  exact Int.cast_inj.1 h2

end FurtherTheory.SpinClassSign

end
