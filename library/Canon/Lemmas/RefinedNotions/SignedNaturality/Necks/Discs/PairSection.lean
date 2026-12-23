/-
One factor of a product that is mapped to a manifold, as a crossed section.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledFrames
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.SectionSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.PairEnds

/-!
# Pairs with a fixed point

Let a local diffeomorphism map pairs of a point of a manifold and a point of a complex curve to a
second manifold, and carry the products of structures with the complex structure of the curve to
those of the second manifold.  The pairs with one fixed point of the curve are a crossed section,
when the frames of tori correspond there, and the coordinate of the curve is a normal coordinate.

## Main definitions

* `RefinedNotions.SignedNecks.pairPart`, `RefinedNotions.SignedNecks.pairSection`,
  `RefinedNotions.SignedNecks.pairNormal`: the section and its normal vectors.
* `RefinedNotions.SignedNecks.IsPairFrame`: the frames correspond.

## Main results

* `RefinedNotions.SignedNecks.IsPairFrame.isCrossedSection`: the crossed section.
* `RefinedNotions.SignedNecks.exists_isNormalCoordinateOn`: the normal coordinate.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs FarFloer.Sutured SeidelSmith
open Supplements.ContactIndependence (withAngle scalarBlock_turned)

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d : ℕ} {X S Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace S] [ChartedSpace (Fin 1 → ℂ) S] [TopologicalSpace Y]
  [ChartedSpace (Fin (d + 1) → ℂ) Y]

variable (G : OpenPartialHomeomorph (X × S) Y) (q : S) (η : ℂ)

/-- The points that are in a pair with `q` in the domain. -/
def pairPart : Opens X :=
  ⟨{x | (x, q) ∈ G.source}, G.open_source.preimage (by fun_prop)⟩

/-- The pairs with `q`. -/
def pairSection : C(pairPart G q, Y) :=
  ⟨fun z => G (z, q), G.continuousOn.comp_continuous (by fun_prop) fun z => z.2⟩

/-- The velocities of the pairs with `q` when `q` moves along the multiples of `η`. -/
def pairNormal (z : pairPart G q) : (Fin 1 → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  (pairDeriv (d := d) G (z, q)).comp
    ((ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin 1 → ℂ)).comp (scalarBlock η))

variable {G q η}

section Smooth

variable (hG : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ G
  G.source)
include hG

/-- The derivative of the section. -/
theorem mfderiv_pairSection (z : pairPart G q) (v : Fin d → ℂ) :
    (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (pairSection G q) z v) =
      pairDeriv (n := 1) G (z, q) (v, 0) := by
  have h1 := ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) z).mdifferentiableAt
    (by simp)).hasMFDerivAt
  rw [mfderiv_opens_val] at h1
  have h2 := ((hG.contMDiffAt (G.open_source.mem_nhds z.2)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h3 := (HasMFDerivAt.comp z h2 (h1.prodMk (hasMFDerivAt_const q z))).mfderiv
  exact DFunLike.congr_fun h3 v

/-- The frame of the section. -/
theorem crossedFrame_pairSection (z : pairPart G q) :
    crossedFrame (lastSplitting d) (pairSection G q) (pairNormal G q η) z =
      splitMap (lastSplitting d) (pairDeriv G (z, q)) 1 (scalarBlock η) := by
  refine ContinuousLinearMap.ext fun w => ?_
  refine (congrArg (· + pairNormal G q η z ((lastSplitting d).snd w))
    (mfderiv_pairSection hG z ((lastSplitting d).fst w))).trans ?_
  rw [splitMap_apply, pairNormal, ContinuousLinearMap.comp_apply, ← map_add]
  congr 1
  exact Prod.ext (add_zero _) (zero_add _)

/-- The frame of the section after a block map. -/
theorem crossedFrame_pairSection_mul (z : pairPart G q) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (R : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :
    crossedFrame (lastSplitting d) (pairSection G q) (pairNormal G q η) z *
        blockMap (lastSplitting d) A R =
      splitMap (lastSplitting d) (pairDeriv G (z, q)) A (scalarBlock η * R) := by
  rw [crossedFrame_pairSection hG, ContinuousLinearMap.mul_def, splitMap_comp_blockMap]
  rfl

/-- The section is smooth. -/
theorem contMDiff_pairSection :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (pairSection G q) := fun z =>
  ContMDiffAt.comp (f := fun z : pairPart G q => ((z : X), q)) z
    (hG.contMDiffAt (G.open_source.mem_nhds z.2))
    ((contMDiff_subtype_val z).prodMk contMDiffAt_const)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ S]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y]

/-- The normal vectors are smooth. -/
theorem contMDiff_pairNormal :
    ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
      fun a : pairPart G q × (Fin 1 → ℂ) => (⟨pairSection G q a.1, pairNormal G q η a.1 a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) Y) := by
  have hu : UniqueMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) G.source :=
    G.open_source.uniqueMDiffOn
  have h2 := hG.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu
  have h3 : ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      fun p : pairPart G q × (Fin 1 → ℂ) => (⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (M := X))).comp
      (contMDiff_subtype_val.comp contMDiff_fst)
  have h4 : ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      fun p : pairPart G q × (Fin 1 → ℂ) =>
        (⟨q, scalarBlock η p.2⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) S) := fun p =>
    Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_const, ((scalarBlock η).contDiff.contMDiff).comp
      contMDiff_snd p |>.congr_of_eventuallyEq (.of_forall fun _ =>
        TangentBundle.trivializationAt_snd_of_proj_eq _ _ rfl)⟩
  have h5 := contMDiff_equivTangentBundleProd_symm.comp (h3.prodMk h4)
  refine (h2.comp_contMDiff h5 fun p => p.1.2).congr fun p => ?_
  have h6 := mfderivWithin_eq_mfderiv (hu _ p.1.2)
    ((hG.contMDiffAt (G.open_source.mem_nhds p.1.2)).mdifferentiableAt (by simp))
  exact (Bundle.TotalSpace.mk_inj (F := Fin (d + 1) → ℂ)).2
    (DFunLike.congr_fun h6.symm ((0, scalarBlock η p.2) : (Fin d → ℂ) × (Fin 1 → ℂ)))

end Smooth

section Frame

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] {Tα Tβ : Set X}
  {Tα' Tβ' : Set Y} {F : FramedTori (d := d) Tα Tβ} {F' : FramedTori (d := d + 1) Tα' Tβ'} {ϑ : ℝ}

/-- The pairs of a common point of the first two tori and `q` are common points of the others, and
the frames there are those of the first tori and the vectors of the curve at `q`: the number `η` for
the second torus and `η` turned by the angle `ϑ` for the first. -/
structure IsPairFrame (G : OpenPartialHomeomorph (X × S) Y) (q : S) (ϑ : ℝ) (η : ℂ)
    (F : FramedTori (d := d) Tα Tβ) (F' : FramedTori (d := d + 1) Tα' Tβ') : Prop where
  ne_zero : η ≠ 0
  isGeneric : IsGeneric fun _ : Fin 1 => ϑ
  mem_fst : ∀ x ∈ Tα, (x, q) ∈ G.source → G (x, q) ∈ Tα'
  mem_snd : ∀ x ∈ Tβ, (x, q) ∈ G.source → G (x, q) ∈ Tβ'
  angle : ∀ x ∈ Tα ∩ Tβ, (x, q) ∈ G.source → F'.angle (G (x, q)) = withAngle ϑ (F.angle x)
  frameα : ∀ x ∈ Tα, (x, q) ∈ G.source → (F'.frameα (G (x, q))).restrictScalars ℝ =
    splitMap (lastSplitting d) (pairDeriv G (x, q)) ((F.frameα x).restrictScalars ℝ)
      (scalarBlock (Complex.exp (ϑ * Complex.I) * η))
  frameβ : ∀ x ∈ Tβ, (x, q) ∈ G.source → (F'.frameβ (G (x, q))).restrictScalars ℝ =
    splitMap (lastSplitting d) (pairDeriv G (x, q)) ((F.frameβ x).restrictScalars ℝ) (scalarBlock η)

namespace IsPairFrame

variable (h : IsPairFrame G q ϑ η F F')
  (hG : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ G G.source)
include h hG

/-- The frames of the section. -/
theorem isSectionFrame : IsSectionFrame ϑ (pairSection G q) (pairNormal G q η) F F' where
  angle z hz := h.angle z hz z.2
  frameα z hz := by
    rw [crossedFrame_pairSection_mul hG, show scalarBlock η * TR.endRotation (fun _ => ϑ) 1 =
      scalarBlock (Complex.exp (ϑ * Complex.I) * η) from
        ContinuousLinearMap.ext fun w => scalarBlock_turned η w]
    exact h.frameα z hz z.2
  frameβ z hz := by
    rw [crossedFrame_pairSection_mul hG, mul_one]
    exact h.frameβ z hz z.2

/-- **The pairs with a fixed point are a crossed section.** -/
theorem isCrossedSection [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ S]
    (hG' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) ∞ G.symm
      G.target) {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {K' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (x, q) ∈ G.source → ∀ (v : Fin d → ℂ) (b : Fin 1 → ℂ),
      Scaling.modelMap (K' s (G (x, q))) (pairDeriv G (x, q) (v, b)) =
        pairDeriv G (x, q) (Scaling.modelMap (K s x) v, Complex.I • b)) :
    IsCrossedSection (lastSplitting d) (fun _ => ϑ) (pairSection G q) (pairNormal G q η)
      (restrictPath (pairPart G q) K) K' (((↑) : pairPart G q → X) ⁻¹' Tα)
      (((↑) : pairPart G q → X) ⁻¹' Tβ) Tα' Tβ' := by
  have hF := h.isSectionFrame hG
  have himg : ∀ (z : pairPart G q) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (R : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (B : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)),
      B = crossedFrame (lastSplitting d) (pairSection G q) (pairNormal G q η) z *
        blockMap (lastSplitting d) A R → B '' realVectors (d + 1) =
          crossedFrame (lastSplitting d) (pairSection G q) (pairNormal G q η) z ''
            {u | (lastSplitting d).fst u ∈ A '' realVectors d ∧
              (lastSplitting d).snd u ∈ R '' realVectors 1} := fun z A R B hB => by
    rw [hB, ← image_blockMap, ← image_comp]
    rfl
  refine ⟨contMDiff_pairSection hG, contMDiff_pairNormal hG, fun z => ?_, h.isGeneric,
    fun z hz => h.mem_fst z hz z.2, fun z hz => h.mem_snd z hz z.2, fun s hs z v => ?_,
    fun s hs z w => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : Function.Bijective (pairDeriv (m := d + 1) (d := d) (n := 1) G ((z : X), q)) :=
      ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn G hG hG' z.2
        ).mfderivToContinuousLinearEquiv (by simp)).bijective
    have h2 : Function.Bijective fun w : Fin (d + 1) → ℂ =>
        ((lastSplitting d).fst w, scalarBlock η ((lastSplitting d).snd w)) := by
      refine ⟨fun w w' hw => ?_, fun a => ⟨(lastSplitting d).inl a.1 +
        (lastSplitting d).inr (η⁻¹ • a.2), ?_⟩⟩
      · obtain ⟨h3, h4⟩ : (lastSplitting d).fst w = (lastSplitting d).fst w' ∧
            η • (lastSplitting d).snd w = η • (lastSplitting d).snd w' := Prod.ext_iff.1 hw
        rw [← (lastSplitting d).inl_add_inr w, h3, smul_right_injective _ h.ne_zero h4,
          (lastSplitting d).inl_add_inr]
      · simp [smul_smul, h.ne_zero]
    rw [crossedFrame_pairSection hG, ContinuousLinearMap.isUnit_iff_bijective]
    exact h1.comp h2
  · have h1 := hK s hs z z.2 v 0
    rw [smul_zero] at h1
    exact (mfderiv_pairSection hG z _).trans (h1.symm.trans
      (congrArg (Scaling.modelMap (K' s (G (z, q)))) (mfderiv_pairSection hG z v)).symm)
  · have h1 := hK s hs z z.2 0 (scalarBlock η w)
    rw [map_zero] at h1
    refine Eq.trans (congrArg (fun b => pairDeriv G ((z : X), q) (0, b)) ?_) h1.symm
    exact smul_comm η Complex.I w
  · rw [tangentVectors_preimage_val, ← F.image_α z hz]
    exact (F'.image_α _ (h.mem_fst z hz z.2)).symm.trans
      (himg z ((F.frameα z).restrictScalars ℝ) _ _ (hF.frameα z hz))
  · rw [tangentVectors_preimage_val, ← F.image_β z hz]
    have h1 := himg z ((F.frameβ z).restrictScalars ℝ) _ _ (hF.frameβ z hz)
    rw [show (⇑(1 : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ) '' realVectors 1) = realVectors 1 from
      image_id _] at h1
    exact (F'.image_β _ (h.mem_snd z hz z.2)).symm.trans h1

end IsPairFrame

end Frame

/-- **The coordinate of the curve** is a normal coordinate, when its vectors are multiplied by `i`
under the structures of the second manifold. -/
theorem exists_isNormalCoordinateOn [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω S]
    [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ S] (hη : η ≠ 0)
    (hG : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ G G.source)
    (hG' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) ∞ G.symm
      G.target) {K : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ G.source, ∀ (v : Fin d → ℂ) (b : Fin 1 → ℂ), ∃ v' : Fin d → ℂ,
      Scaling.modelMap (K s (G p)) (pairDeriv G p (v, b)) = pairDeriv G p (v', Complex.I • b)) :
    ∃ f V, IsNormalCoordinateOn K (pairSection G q) (pairNormal G q η) f V := by
  set e := extChartAt 𝓘(ℝ, Fin 1 → ℂ) q with he
  have heq : q ∈ e.source := mem_extChartAt_source q
  set V : Set Y := G.target ∩ G.symm ⁻¹' (Prod.snd ⁻¹' e.source) with hV
  set f : Y → Fin 1 → ℂ := fun y => η⁻¹ • (e (G.symm y).2 - e q) with hf
  have hVo : IsOpen V := G.symm.isOpen_inter_preimage
    ((isOpen_extChartAt_source q).preimage continuous_snd)
  have hfV : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ f V := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (fun y => e (G.symm y).2) V :=
      (contMDiffOn_extChartAt (x := q)).comp (contMDiff_snd.comp_contMDiffOn
        (hG'.mono inter_subset_left)) fun y hy => by
          rw [← extChartAt_source 𝓘(ℝ, Fin 1 → ℂ)]
          exact hy.2
    have h2 : ContDiff ℝ ∞ fun w : Fin 1 → ℂ => η⁻¹ • (w - e q) := by fun_prop
    exact h2.contMDiff.comp_contMDiffOn h1
  have hmem : ∀ p ∈ G.source, p.2 ∈ e.source → G p ∈ V := fun p hp hpe => ⟨G.map_source hp, by
    rw [mem_preimage, mem_preimage, G.left_inv hp]
    exact hpe⟩
  -- the derivative of the coordinate along the map
  have hder : ∀ p ∈ G.source, p.2 ∈ e.source → ∀ (v : Fin d → ℂ) (b : Fin 1 → ℂ),
      derivAt f (G p) (pairDeriv (m := d + 1) G p (v, b)) = η⁻¹ • chartDeriv (d := 1) q p.2 b :=
    fun p hp hpe v b => by
    have h1 := ((hfV.contMDiffAt (hVo.mem_nhds (hmem p hp hpe))).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h2 := ((hG.contMDiffAt (G.open_source.mem_nhds hp)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h3 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin 1 → ℂ)) (x := q) (y := p.2) (by
      rwa [← extChartAt_source 𝓘(ℝ, Fin 1 → ℂ)])).hasMFDerivAt.comp p
        (hasMFDerivAt_snd (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin 1 → ℂ)) p)
    have h4 : HasFDerivAt (fun w : Fin 1 → ℂ => η⁻¹ • (w - e q)) (scalarBlock η⁻¹) (e p.2) :=
      (scalarBlock η⁻¹).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const (e q))
    have h5 := h4.hasMFDerivAt.comp p h3
    have h6 : f ∘ G =ᶠ[𝓝 p] (fun w : Fin 1 → ℂ => η⁻¹ • (w - e q)) ∘ e ∘ Prod.snd := by
      filter_upwards [G.open_source.mem_nhds hp] with a ha
      show η⁻¹ • (e (G.symm (G a)).2 - e q) = _
      rw [G.left_inv ha]
      rfl
    exact DFunLike.congr_fun ((h1.comp p h2).mfderiv.symm.trans (h6.mfderiv_eq.trans h5.mfderiv))
      ((v, b) : (Fin d → ℂ) × (Fin 1 → ℂ))
  refine ⟨f, V, hVo, fun z => hmem _ z.2 heq, hfV, fun y hy => ⟨derivAt f y,
    ((hfV.contMDiffAt (hVo.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt,
      fun s hs v => ?_⟩, fun z => ?_, fun z w => ?_⟩
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ G.source, G p = y := ⟨G.symm y, G.map_target hy.1, G.right_inv hy.1⟩
    have hpe : p.2 ∈ e.source := by
      have h1 := hy.2
      rwa [mem_preimage, mem_preimage, G.left_inv hp] at h1
    obtain ⟨⟨a, b⟩, rfl⟩ := ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn G hG hG' hp
      ).mfderivToContinuousLinearEquiv (by simp)).surjective v
    obtain ⟨a', ha'⟩ := hK s hs p hp a b
    refine (congrArg (derivAt f (G p)) ha').trans ((hder p hp hpe a' _).trans (Eq.trans ?_
      (congrArg (Complex.I • ·) (hder p hp hpe a b)).symm))
    rw [chartDeriv_smul_I hpe]
    exact smul_comm _ _ _
  · show η⁻¹ • (e (G.symm (G (z, q))).2 - e q) = 0
    rw [G.left_inv z.2, sub_self, smul_zero]
  · refine (hder _ z.2 heq 0 (scalarBlock η w)).trans ?_
    rw [chartDeriv_self]
    exact inv_smul_smul₀ hη w

end RefinedNotions.SignedNecks

end
