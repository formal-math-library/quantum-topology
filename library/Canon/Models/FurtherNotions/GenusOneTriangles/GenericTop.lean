/-
The discs between a circle of the Clifford torus and its finger for a generic path.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator.Sanity
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Count
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTopGenerator
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.HeegaardFloer.Conjugation.TriangleCount
import Canon.Models.FloerAnalysis.SineBigonDiagram

/-!
# The generic top generator of the finger moves

The two bigons between a circle and its finger are counted oddly for a generic path, so together
they count zero.  So the crossing next to them is the only top generator.  This is carried from the
meridian and the sine wave over it by a quarter turn of the torus, and to the finger of the meridian
by the exchange of the angles.

## Main results

* `FurtherNotions.GenusOneTriangles.holdsForGenericPath_isTopGenerator_finger`: the longitude and its
  finger.
* `FurtherNotions.GenusOneTriangles.holdsForGenericPath_isTopGenerator_finger'`: the finger of the
  meridian and the meridian.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerTheory.FingerTriangle FloerTheory.SphereCircleVertex
open FloerAnalysis.CliffordFinger TorusSphereMaps HeegaardFloer.ModuliTransport
open FloerAnalysis.SineBigon (wave)

noncomputable section

namespace FurtherNotions.GenusOneTriangles

/-- The meridian and the sine wave with the basepoint `(π, π)`, outside their bigons. -/
abbrev outerDiagram : PointedDiagram where
  __ := SineBigon.diagram
  w := fun _ => antipode
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun _ h => by
    rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [notMem_of_snd_eq rfl k (Or.inl hk), notMem_of_snd_eq rfl k (Or.inr hk)]
  lower_component := fun _ hp => ⟨0, TorusCircles.mem_compl_meridian (p := antipode)
    (fun h => notMem_of_snd_eq (q := antipode) rfl 0 (Or.inl (SineBigon.mem_range_flat.2 h)))
    fun h => hp (TorusCircles.mem_meridian.2 h), fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun _ hp => ⟨0, SineBigon.mem_compl_wave
    (fun h => notMem_of_snd_eq (q := antipode) rfl 0 (Or.inr h))
    fun h => hp (mem_iUnion.2 ⟨0, h⟩), fun _ _ => Subsingleton.elim _ _⟩

/-- **Without differential**: for a generic path the counts of discs between the meridian and the
sine wave vanish. -/
theorem holdsForGenericPath_levelCount_eq_zero (A : AnalyticData outerDiagram) :
    A.HoldsForGenericPath fun J => ∀ x y,
      x ∈ torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ wave 1) →
      y ∈ torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ wave 1) → ∀ n : ℤ,
        levelCount SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1) antipode J
          x y n = 0 := by
  obtain ⟨hu, hl, φ, hφ, hcount⟩ := exists_two_classes rfl rfl
  let u : outerDiagram.Generator := ⟨SineBigon.upperGen.1, hu⟩
  let l : outerDiagram.Generator := ⟨SineBigon.lowerGen.1, hl⟩
  have hflat : ∀ f : AngleTorus → ℤ, Cells.HasNoFlatDomainsBelow outerDiagram f := by
    intro f x y ψ g μ hg _ hpos _ hμ hμ0
    refine ((index_one_or_trivial rfl rfl x.2 y.2 hg hpos).resolve_left
      fun hi => ?_).imp_right fun h => Subtype.ext h
    have h := hμ.trans (outerDiagram.maslovIndex_eq_measures x y hi hg).symm
    have : μ = 1 := by exact_mod_cast h
    omega
  have hO : ∀ k, A.HoldsForGenericPath fun J =>
      Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ TorusSlopes.flat))
        (torus (range ∘ wave 1)) u.1 l.1 (φ k)).ncard := fun k => by
    obtain ⟨hμ, f, M, hf, huniq, hnn, h0, hM₁, hM₀⟩ := hφ k
    obtain ⟨G, hG, hGd, hGP⟩ := FurtherTheory.FloerCount.holdsForGenericPath_odd_of_bigonModel A
      (x := u) (y := l) hf huniq hnn (fun _ => h0) hμ (hflat f) M hM₁ hM₀
    exact ⟨G, hG, hGd, fun J hJ => (hGP J hJ).2⟩
  obtain ⟨G, hG, hGd, hGP⟩ := A.holdsForGenericPath_forall hO
  refine ⟨G, hG, hGd, fun J hJ x y hx hy n =>
    hcount J.1 (fun ψ hψ => ?_) (hGP J hJ) x y hx hy n⟩
  obtain ⟨g, hg⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    outerDiagram
  obtain ⟨O, v, hv, -⟩ := hψ
  obtain ⟨f, hf, hf0, -⟩ := (hg A J.1 J.2.1 u l ψ).1 v hv
  exact ⟨f, hf, hf0⟩

/-- A continuous map that is `z ↦ c z` in the charts is holomorphic. -/
theorem contMDiff_of_chart {F : AngleTorus → AngleTorus} {c : ℂ} (hF : Continuous F)
    (h : ∀ p, ∀ w ∈ (AngleTorus.chart p).target,
      AngleTorus.chart (F p) (F ((AngleTorus.chart p).symm w)) = c * w) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ F := fun p => by
  rw [contMDiffAt_iff]
  refine ⟨hF.continuousAt, ?_⟩
  have he : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p F =ᶠ[nhds (extChartAt 𝓘(ℂ) p p)] fun w => c * w :=
    Filter.eventually_of_mem ((AngleTorus.chart p).open_target.mem_nhds
      ((AngleTorus.chart p).map_source (mem_chart_source ℂ p))) fun w hw => h p w hw
  exact ((contDiff_const.mul contDiff_id).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

/-- The quarter turn `(x, y) ↦ (y + π, π / 2 - x)` of the torus. -/
def quarterTurn : AngleTorus ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus where
  toEquiv := (shiftedSwap.trans heightFlip).toEquiv
  contMDiff_toFun := contMDiff_of_chart (c := -Complex.I) (shiftedSwap.trans heightFlip).continuous
    fun p w hw => by
      obtain ⟨h1, h2⟩ := TorusSymmetries.mem_Ioo_of_mem_target hw
      rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
      change ((AngleTorus.angleChart (Circle.exp π * p.2)
            (Circle.exp π * (p.2 * Circle.exp w.im)) : ℝ) : ℂ) +
        ((AngleTorus.angleChart (Circle.exp (π / 2) * p.1⁻¹)
          (Circle.exp (π / 2) * (p.1 * Circle.exp w.re)⁻¹) : ℝ) : ℂ) * Complex.I = _
      rw [← mul_assoc, AngleTorus.angleChart_mul_exp _ h2.1 h2.2, mul_inv, ← Circle.exp_neg,
        ← mul_assoc, AngleTorus.angleChart_mul_exp _ (by linarith [h1.2]) (by linarith [h1.1])]
      apply Complex.ext <;> simp
  contMDiff_invFun := contMDiff_of_chart (c := Complex.I)
    (shiftedSwap.trans heightFlip).symm.continuous fun p w hw => by
      obtain ⟨h1, h2⟩ := TorusSymmetries.mem_Ioo_of_mem_target hw
      rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
      change ((AngleTorus.angleChart (Circle.exp (π / 2) * p.2⁻¹)
          (Circle.exp (π / 2) * (p.2 * Circle.exp w.im)⁻¹) : ℝ) : ℂ) +
        ((AngleTorus.angleChart ((Circle.exp π)⁻¹ * p.1)
            ((Circle.exp π)⁻¹ * (p.1 * Circle.exp w.re)) : ℝ) : ℂ) * Complex.I = _
      rw [← mul_assoc, AngleTorus.angleChart_mul_exp _ h1.1 h1.2, mul_inv, ← Circle.exp_neg,
        ← mul_assoc, AngleTorus.angleChart_mul_exp _ (by linarith [h2.2]) (by linarith [h2.1])]
      apply Complex.ext <;> simp

/-- The quarter turn carries the meridian to the longitude, the wave to the finger and the
basepoint to the basepoint. -/
theorem quarterTurn_image (k : Fin 1) :
    range (upperCircle k) = quarterTurn '' range (TorusSlopes.flat k) ∧
      range (finger k) = quarterTurn '' range (wave 1 k) :=
  ⟨(image_flat_wave k).1.symm.trans (image_image _ _ _),
    (image_flat_wave k).2.symm.trans (image_image _ _ _)⟩

/-- The basepoints correspond. -/
theorem quarterTurn_antipode : quarterTurn antipode = point := by
  refine Prod.ext ?_ ?_
  · show Circle.exp π * Circle.exp π = 1
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  · show Circle.exp (π / 2) * (Circle.exp π)⁻¹ = Circle.exp (-(π / 2))
    rw [← Circle.exp_neg, ← Circle.exp_add]
    congr 1
    ring

/-- Marked points meet every region of the image curves when their preimages do. -/
theorem meetsEveryRegion_image (h : AngleTorus ≃ₜ AngleTorus) {a b a' b' : Fin 1 → Set AngleTorus}
    {B : Set AngleTorus} (hU : (⋃ k, a' k ∪ b' k) = h '' ⋃ k, a k ∪ b k)
    (hB : MeetsEveryRegion a b B) : MeetsEveryRegion a' b' (h '' B) := fun x hx => by
  obtain ⟨y, rfl⟩ := h.surjective x
  obtain ⟨q, hq, hqy⟩ := hB y fun hy => hx (hU ▸ mem_image_of_mem h hy)
  refine ⟨h q, mem_image_of_mem h hq, ?_⟩
  rw [hU, ← image_compl_eq h.bijective,
    ← BordismB.image_connectedComponentIn_of_isEmbedding h.isEmbedding rfl]
  exact mem_image_of_mem h hqy

/-- Where no disc is counted there is no differential. -/
theorem nonPositiveDifferential_eq_zero {a b : Fin 1 → Set AngleTorus} {z : AngleTorus}
    {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    (hJ : ∀ x y, x ∈ torus a ∩ torus b → y ∈ torus a ∩ torus b → ∀ n : ℤ,
      levelCount SymmetricProductSpace.mk a b z J x y n = 0) :
    nonPositiveDifferential a b z J = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
  simp [hJ _ _ p.1.2 (Subtype.prop _)]

/-- Counts that vanish between the meridian and the wave vanish between the images for the image of
the path. -/
theorem levelCount_finger_eq_zero
    {J J' : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    (hJJ : Intertwines (realDiffeomorph (Transport.symMap quarterTurn)) J J')
    (hJ : ∀ x y, x ∈ torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ wave 1) →
      y ∈ torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ wave 1) → ∀ n : ℤ,
        levelCount SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1) antipode J
          x y n = 0)
    {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger))
    (hy : y ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger)) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ upperCircle) (range ∘ finger) point J' x y n =
      0 := by
  have ha : ∀ k, (range ∘ upperCircle) k =
      quarterTurn '' (range ∘ TorusSlopes.flat) (Equiv.refl _ k) := fun k => (quarterTurn_image k).1
  have hb : ∀ k, (range ∘ finger) k = quarterTurn '' (range ∘ wave 1) (Equiv.refl _ k) :=
    fun k => (quarterTurn_image k).2
  set e := Transport.generatorMap ha hb
  obtain ⟨x, rfl⟩ : ∃ x', (e x').1 = x := ⟨e.symm ⟨x, hx⟩, by rw [e.apply_symm_apply]⟩
  obtain ⟨y, rfl⟩ : ∃ y', (e y').1 = y := ⟨e.symm ⟨y, hy⟩, by rw [e.apply_symm_apply]⟩
  refine Eq.trans ?_ (hJ x.1 y.1 x.2 y.2 n)
  rw [← quarterTurn_antipode, levelCount, levelCount]
  refine if_congr Iff.rfl rfl ?_
  have hmatch := Transport.matchesDisks_classMap ha hb hJJ
  exact ComplexTransport.diskCount_eq_of_matchesDisks hmatch x y fun φ =>
    and_congr (forall_congr' fun μ => imp_congr ((hmatch x y φ).1 μ) Iff.rfl)
      (forall_congr' fun k => iff_congr
        (Transport.isClassMultiplicity_classMap_iff ha hb antipode φ k) Iff.rfl)

/-- **Without differential**: for a generic path the counts of discs between the longitude and its
finger vanish. -/
theorem holdsForGenericPath_finger {B : Set AngleTorus}
    {V : Set (SymmetricProductSpace AngleTorus 1)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ∃ F, IsNearlySymmetric (range ∘ upperCircle) (range ∘ finger) B V g F)
    (hB : MeetsEveryRegion (range ∘ upperCircle) (range ∘ finger) B) (hz : point ∈ B)
    (hV : Disjoint (closure V) (torus (range ∘ upperCircle) ∪ torus (range ∘ finger))) :
    HoldsForGenericPath h fun J => ∀ x y,
      x ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger) →
      y ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger) → ∀ n : ℤ,
        levelCount SymmetricProductSpace.mk (range ∘ upperCircle) (range ∘ finger) point J
          x y n = 0 := by
  have ha : ∀ k, (range ∘ upperCircle) k =
      quarterTurn '' (range ∘ TorusSlopes.flat) (Equiv.refl _ k) := fun k => (quarterTurn_image k).1
  have hb : ∀ k, (range ∘ finger) k = quarterTurn '' (range ∘ wave 1) (Equiv.refl _ k) :=
    fun k => (quarterTurn_image k).2
  have ha' := Transport.eq_symm_image ha
  have hb' := Transport.eq_symm_image hb
  obtain ⟨g₀, hg₀⟩ := Transport.exists_isImageMetric quarterTurn.symm g
  have hU : (⋃ k, (range ∘ TorusSlopes.flat) k ∪ (range ∘ wave 1) k) =
      quarterTurn.symm '' ⋃ k, (range ∘ upperCircle) k ∪ (range ∘ finger) k := by
    rw [image_iUnion]
    exact iUnion_congr fun k => (congrArg₂ (· ∪ ·) (ha' k) (hb' k)).trans (image_union _ _ _).symm
  let A : AnalyticData outerDiagram :=
    { marked := quarterTurn.symm '' B
      nearDiagonal := Transport.symMap quarterTurn.symm '' V
      metric := g₀
      isData := (Transport.exists_isNearlySymmetric_symMap ha' hb' rfl rfl hg₀ h).elim
        fun _ h => h.1
      meetsEveryRegion := meetsEveryRegion_image quarterTurn.symm.toHomeomorph hU hB
      disjoint_closure := by
        rw [show closure (Transport.symMap quarterTurn.symm '' V) =
          Transport.symMap quarterTurn.symm '' closure V from
            ((Transport.symMap (d := 1) quarterTurn.symm).toHomeomorph.image_closure _).symm,
          Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ (hxT | hxT)
        · exact Set.disjoint_left.1 hV hx (Or.inl ((Transport.symMap
            quarterTurn.symm).symm_apply_apply x ▸ Transport.mapsTo_symMap_symm ha' hxT))
        · exact Set.disjoint_left.1 hV hx (Or.inr ((Transport.symMap
            quarterTurn.symm).symm_apply_apply x ▸ Transport.mapsTo_symMap_symm hb' hxT))
      w_mem := fun _ => ⟨point, hz, by
        rw [← quarterTurn_antipode]; exact quarterTurn.symm_apply_apply antipode⟩ }
  refine Transport.holdsForGenericPath_symMap ha hb ?_ ?_ hg₀.symm A.exists_isNearlySymmetric h
    (fun J J' hJJ hP => ?_) (holdsForGenericPath_levelCount_eq_zero A)
  · exact ((image_image _ _ _).trans ((image_congr fun x _ =>
      quarterTurn.apply_symm_apply x).trans (image_id' B))).symm
  · exact ((image_image _ _ _).trans ((image_congr fun x _ =>
      (Transport.symMap quarterTurn).apply_symm_apply x).trans (image_id' V))).symm
  exact fun x y hx hy n => levelCount_finger_eq_zero hJJ hP hx hy n

/-- **One top generator**: where no disc is counted, the crossing next to the bigons is the only top
generator. -/
theorem isTopGenerator_finger_iff
    {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    (hJ : ∀ x y, x ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger) →
      y ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger) → ∀ n : ℤ,
        levelCount SymmetricProductSpace.mk (range ∘ upperCircle) (range ∘ finger) point J
          x y n = 0)
    (h : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger))
    (θ : ↥(torus (range ∘ upperCircle) ∩ torus (range ∘ finger)) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2) :
    IsTopGenerator (range ∘ upperCircle) (range ∘ finger) point J θ ↔
      θ = Finsupp.single (⟨thetaCorner, h⟩, ⟨0, Set.self_mem_Iic⟩) 1 := by
  have h₀ := isTopGenerator_finger h
  have hd₀ : nonPositiveDifferential (range ∘ upperCircle) (range ∘ finger) point
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) = 0 :=
    nonPositiveDifferential_eq_zero fun x y hx hy n => levelCount_finger_eq_zero
    (intertwines_smul_I (Transport.symMap quarterTurn)) (fun x y hx hy n => by
      refine Eq.trans ?_ (SineBigon.levelCount_eq_zero ⟨x, hx⟩ ⟨y, hy⟩ n)
      unfold levelCount
      exact if_congr Iff.rfl rfl (congrArg (diskCount _ _ _ _ x y) (funext fun φ =>
        propext (and_congr Iff.rfl (forall_congr' fun k =>
          iff_congr (hasClassMultiplicity_antipode_iff φ k) Iff.rfl))))) hx hy n
  have hJ' : IsTopGenerator (range ∘ upperCircle) (range ∘ finger) point J
      (Finsupp.single (⟨thetaCorner, h⟩, ⟨0, Set.self_mem_Iic⟩) 1) := by
    unfold IsTopGenerator at h₀ ⊢
    rw [nonPositiveDifferential_eq_zero hJ]
    rwa [hd₀] at h₀
  refine ⟨fun hθ => ?_, fun hθ => hθ ▸ hJ'⟩
  have := TopGeneratorSanity.sub_mem_range_of_isTopGenerator hJ' hθ
  rwa [nonPositiveDifferential_eq_zero hJ, LinearMap.range_zero, Submodule.mem_bot,
    sub_eq_zero] at this

/-- **The generic top generator of the longitude and its finger** is the crossing next to the
bigons. -/
theorem holdsForGenericPath_isTopGenerator_finger {B : Set AngleTorus}
    {V : Set (SymmetricProductSpace AngleTorus 1)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ∃ F, IsNearlySymmetric (range ∘ upperCircle) (range ∘ finger) B V g F)
    (hB : MeetsEveryRegion (range ∘ upperCircle) (range ∘ finger) B) (hz : point ∈ B)
    (hV : Disjoint (closure V) (torus (range ∘ upperCircle) ∪ torus (range ∘ finger)))
    (hθ : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger)) :
    HoldsForGenericPath h fun J => ∀ θ,
      IsTopGenerator (range ∘ upperCircle) (range ∘ finger) point J θ ↔
        θ = Finsupp.single (⟨thetaCorner, hθ⟩, ⟨0, Set.self_mem_Iic⟩) 1 :=
  let ⟨G, hG, hGd, hGP⟩ := holdsForGenericPath_finger h hB hz hV
  ⟨G, hG, hGd, fun J hJ => isTopGenerator_finger_iff (hGP J hJ) hθ⟩

/-- The exchange of the angles carries the finger of the meridian and the meridian to the longitude
and its finger. -/
theorem isConjugateCurves_swap_symm :
    IsConjugateCurves swap.toHomeomorph.symm (range ∘ finger') (range ∘ lowerCircle)
      (range ∘ upperCircle) (range ∘ finger) :=
  IsConjugateCurves.symm ⟨isAntiBiholomorphic_swap,
    ⟨Equiv.refl _, fun k => range_comp swap (finger k)⟩,
    ⟨Equiv.refl _, fun k => (congrArg range (funext fun _ => rfl :
      lowerCircle k = swap ∘ upperCircle k)).trans (range_comp _ _)⟩,
    fun k => (isCompact_range (isCurveFamily_upper.continuous k)).isClosed,
    fun k => (isCompact_range (isCurveFamily_finger.continuous k)).isClosed,
    isCurveFamily_upper.disjoint, isCurveFamily_finger.disjoint⟩

/-- **The generic top generator of the finger of the meridian and the meridian** is the crossing
next to the bigons. -/
theorem holdsForGenericPath_isTopGenerator_finger' {B : Set AngleTorus}
    {V : Set (SymmetricProductSpace AngleTorus 1)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ∃ F, IsNearlySymmetric (range ∘ finger') (range ∘ lowerCircle) B V g F)
    (hB : MeetsEveryRegion (range ∘ finger') (range ∘ lowerCircle) B) (hz : swap point ∈ B)
    (hV : Disjoint (closure V) (torus (range ∘ finger') ∪ torus (range ∘ lowerCircle)))
    (hθ : lowerThetaCorner ∈ torus (range ∘ finger') ∩ torus (range ∘ lowerCircle)) :
    HoldsForGenericPath h fun J => ∀ θ,
      IsTopGenerator (range ∘ finger') (range ∘ lowerCircle) (swap point) J θ ↔
        θ = Finsupp.single (⟨lowerThetaCorner, hθ⟩, ⟨0, Set.self_mem_Iic⟩) 1 := by
  have H := isConjugateCurves_swap_symm
  obtain ⟨g₀, hg₀⟩ := Transport.exists_metric_map (surfaceDiffeomorph H.anti) g
  have H' : IsConjugateTriple swap.toHomeomorph.symm (range ∘ finger') (range ∘ lowerCircle) B V g
      (range ∘ upperCircle) (range ∘ finger) (swap.toHomeomorph.symm '' B)
      (symHomeomorph swap.toHomeomorph.symm 1 '' V) g₀ :=
    { anti := H.anti
      union_eq := by
        obtain ⟨σ, hσ⟩ := H.lower
        obtain ⟨ρ, hρ⟩ := H.upper
        rw [image_iUnion]
        refine iUnion_congr fun k => ?_
        rw [hσ, hρ, Subsingleton.elim (α := Fin 1) (σ k) k, Subsingleton.elim (α := Fin 1) (ρ k) k,
          image_union, union_comm]
      torus_eq := by
        rw [image_union, H.image_upper, H.image_lower, union_comm]
      marked_eq := rfl
      nearDiagonal_eq := rfl
      metric_eq := hg₀ }
  have e₀ : ∃ F, IsNearlySymmetric (range ∘ upperCircle) (range ∘ finger)
      (swap.toHomeomorph.symm '' B) (symHomeomorph swap.toHomeomorph.symm 1 '' V) g₀ F :=
    h.elim fun F hF => ⟨_, H'.isNearlySymmetric_conjField hF⟩
  refine H'.symm.holdsForGenericPath (e₀ := e₀) (e₁ := h) (fun J hJ hc θ => ?_)
    (holdsForGenericPath_finger e₀ ?_ ?_ ?_)
  · have hint : IntertwinesConjugate (symDiffeomorph H'.symm.anti 1) J
        (conjPath H'.symm.anti J) := fun r _ q w => by
      have h1 := conjPath_symDeriv H'.symm.anti J (1 - r) q w
      rw [sub_sub_cancel] at h1
      exact (neg_neg _).symm.trans (congrArg Neg.neg h1).symm
    have hJ' := isAlmostComplexPath_conjPath H'.symm.anti hJ.1
    have hθ₀ : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger) :=
      (H.symm.symHomeomorph_mem_iff thetaCorner).2 ((symHomeomorph_single _).symm ▸ hθ)
    have htop := isTopGenerator_conj H.symm point hJ.1 hJ' hint
      ((isTopGenerator_finger_iff hc hθ₀ _).2 rfl)
    rw [IsConjugateCurves.chainMap, Finsupp.domLCongr_single, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, show H.symm.generatorEquiv ⟨thetaCorner, hθ₀⟩ =
        ⟨lowerThetaCorner, hθ⟩ from Subtype.ext (symHomeomorph_single _)] at htop
    refine ⟨fun hθ' => ?_, fun hθ' => hθ' ▸ htop⟩
    have hd : nonPositiveDifferential (range ∘ finger') (range ∘ lowerCircle) (swap point)
        (conjPath H'.symm.anti J) = 0 := LinearMap.ext fun v => by
      obtain ⟨w, rfl⟩ := (H.symm.chainMap (Set.Iic (0 : ℤ))).surjective v
      refine (nonPositiveDifferential_conj H.symm point hJ.1 hJ' hint w).symm.trans ?_
      rw [nonPositiveDifferential_eq_zero hc, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    have hsub : θ - Finsupp.single (⟨lowerThetaCorner, hθ⟩, ⟨0, Set.self_mem_Iic⟩) 1 ∈
        LinearMap.range (nonPositiveDifferential (range ∘ finger') (range ∘ lowerCircle)
          (swap point) (conjPath H'.symm.anti J)) :=
      TopGeneratorSanity.sub_mem_range_of_isTopGenerator htop hθ'
    rwa [hd, LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at hsub
  · exact meetsEveryRegion_image _ H'.union_eq hB
  · exact ⟨swap point, hz, swap.symm_apply_apply point⟩
  · rw [H'.torus_eq, ← (symHomeomorph swap.toHomeomorph.symm 1).image_closure]
    exact disjoint_image_of_injective (symHomeomorph swap.toHomeomorph.symm 1).injective hV

end FurtherNotions.GenusOneTriangles

end
