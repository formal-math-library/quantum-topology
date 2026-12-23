/-
Representatives of pairs of triangles in the product of two chart families.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SplitTurning
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.ProductTriangle

/-!
# Pairs of triangles in a product of chart families

A local diffeomorphism `F` of a product carries the product of two chart families along triangles to
one along the image.  For structures that are the product of a family with the complex structure the
coefficients of the equation are blocks, and so are the frame and the potential of its
linearisation.  So the representatives of the two triangles and of the image are a split triangle.

## Main definitions

* `RefinedNotions.SignedNecks.IsProductAlong`: structures that are products.

## Main results

* `RefinedNotions.SignedNecks.isSplitTriangle_productChart`: the split triangle.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer SingularInstanton FarFloer.Signs
open FloerAnalysis (EndomorphismFamily TriangleClass IsTriangleChart trianglePoint trianglePoint_mem
  puncturedTriangle)
open FloerAnalysis.GLUB (chartA chartB fibreDeriv)
open FloerTheory.BorderedUniqueness (productChart productChart_coefficients leftVec rightVec
  leftCLM rightCLM parts_mem_ball)
open FarFloer.ContactIndependence (triangleStrip)

noncomputable section

namespace RefinedNotions.SignedNecks

/-- The structures `K'` on the target of `F` are the products of the structures `K` with the complex
structure at the points of `O`. -/
def IsProductAlong {d : ℕ} {X X₂ Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [TopologicalSpace X₂] [ChartedSpace (Fin 1 → ℂ) X₂] [TopologicalSpace Y]
    [ChartedSpace (Fin (d + 1) → ℂ) Y] (F : X × X₂ → Y)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (K' : EndomorphismFamily 𝓘(ℝ, Fin (d + 1) → ℂ) Y)
    (O : Set (ℂ × X × X₂)) : Prop :=
  ∀ z ∈ puncturedTriangle, ∀ q, (z, q) ∈ O → ∀ (v : Fin d → ℂ) (w : Fin 1 → ℂ),
    K' z (F q) (pairDeriv F q (v, w)) = pairDeriv F q (K z q.1 v, Complex.I • w)

/-- The last part of a vector. -/
theorem rightVec_eq_snd {d : ℕ} (z : Fin (d + 1) → ℂ) : rightVec z = (lastSplitting d).snd z :=
  funext fun k => congrArg z (Fin.ext (by simp [Subsingleton.elim k 0]))

variable {d : ℕ} {X X₂ Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X₂] [ChartedSpace (Fin 1 → ℂ) X₂] [TopologicalSpace Y]
  [ChartedSpace (Fin (d + 1) → ℂ) Y] {F : OpenPartialHomeomorph (X × X₂) Y}
  (hF : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ F F.source)
  (hF' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) ∞ F.symm
    F.target)
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K₂ : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X₂}
  {K' : EndomorphismFamily 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {TαA TβA TγA : Set X} {TαB TβB TγB : Set X₂} {Tα Tβ Tγ : Set Y} {x y v : X} {x₂ y₂ v₂ : X₂}
  {x' y' v' : Y}
  {ΦA : (ℝ × ℝ) × (Fin d → ℂ) → X} {ΨA : (ℝ × ℝ) × X → Fin d → ℂ}
  {VA : Set ((ℝ × ℝ) × (Fin d → ℂ))} {WA : Set ((ℝ × ℝ) × X)} {RA ρ : ℝ}
  {ΦB : (ℝ × ℝ) × (Fin 1 → ℂ) → X₂} {ΨB : (ℝ × ℝ) × X₂ → Fin 1 → ℂ}
  {VB : Set ((ℝ × ℝ) × (Fin 1 → ℂ))} {WB : Set ((ℝ × ℝ) × X₂)} {RB : ℝ}
  {Ψ : (ℝ × ℝ) × Y → Fin (d + 1) → ℂ} {V : Set ((ℝ × ℝ) × (Fin (d + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × Y)} {R : ℝ}
  (hA : IsTriangleChart TαA TβA TγA x y v ΦA ΨA VA WA ρ RA)
  (hB : IsTriangleChart TαB TβB TγB x₂ y₂ v₂ ΦB ΨB VB WB ρ RB)
  (hC : IsTriangleChart Tα Tβ Tγ x' y' v' (productChart F ΦA ΦB) Ψ V W ρ R)
  (hI : IsComplexFamily K₂)
  {O : Set (ℂ × X × X₂)} (hO : ∀ q ∈ O, q.2 ∈ F.source) (hJ : IsProductAlong F K K' O)
  (hmem : ∀ q ∈ FloerAnalysis.triangleStrip, ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
    ∀ w' ∈ ball (0 : Fin 1 → ℂ) ρ, (trianglePoint q, ΦA (q, w), ΦB (q, w')) ∈ O)

include hF hF' hA hB hC hI hO hJ hmem

/-- The coefficients of the equation are blocks. -/
theorem productChart_eq_blockMap {p : ℝ × ℝ} (hp : p ∈ triangleStrip) {w : Fin (d + 1) → ℂ}
    (hw : w ∈ ball (0 : Fin (d + 1) → ℂ) ρ) :
    chartA (productChart F ΦA ΦB) (fun _ => K' (stripPoint p)) (p, w) =
        blockMap (lastSplitting d)
          (chartA ΦA (fun _ => K (stripPoint p)) (p, (lastSplitting d).fst w))
          (chartA ΦB (fun _ => K₂ (stripPoint p)) (p, (lastSplitting d).snd w)) ∧
      chartB (productChart F ΦA ΦB) (fun _ => K' (stripPoint p)) (p, w) =
        (lastSplitting d).inl
            (chartB ΦA (fun _ => K (stripPoint p)) (p, (lastSplitting d).fst w)) +
          (lastSplitting d).inr
            (chartB ΦB (fun _ => K₂ (stripPoint p)) (p, (lastSplitting d).snd w)) := by
  have hp' := trianglePoint_mem (show p ∈ FloerAnalysis.triangleStrip from hp)
  have e : stripPoint p = trianglePoint p := FloerAnalysis.Orientation.stripPoint_eq_stripMap p
  obtain ⟨hl, hr⟩ := parts_mem_ball hA.radius_pos hw
  have hVA := hA.subset_source (mk_mem_prod (show p ∈ FloerAnalysis.triangleStrip from hp) hl)
  have hVB := hB.subset_source (mk_mem_prod (show p ∈ FloerAnalysis.triangleStrip from hp) hr)
  have hO' := hmem p hp _ hl _ hr
  obtain ⟨e₁, e₂, e₃⟩ := productChart_coefficients hF hF'
    (hA.contMDiffOn.contMDiffAt (hA.isOpen_source.mem_nhds hVA))
    (hB.contMDiffOn.contMDiffAt (hB.isOpen_source.mem_nhds hVB)) (hO _ hO')
    (hA.isInvertible _ hVA) (hB.isInvertible _ hVB)
    (hC.isInvertible _ (hC.subset_source (mk_mem_prod hp hw)))
    (J := fun _ => K' (trianglePoint p)) (KA := fun _ => K (trianglePoint p))
    (K := FloerAnalysis.Gauge.mulI 1) (hJ _ hp' _ hO')
  have hK₂ : chartA ΦB (fun _ => K₂ (stripPoint p)) (p, rightVec w) =
        chartA ΦB (fun _ _ => FloerAnalysis.Gauge.mulI 1) (p, rightVec w) ∧
      chartB ΦB (fun _ => K₂ (stripPoint p)) (p, rightVec w) =
        chartB ΦB (fun _ _ => FloerAnalysis.Gauge.mulI 1) (p, rightVec w) := by
    have h : FloerAnalysis.GLUB.flatPath (fun _ => K₂ (stripPoint p)) p.1 (ΦB (p, rightVec w)) =
        FloerAnalysis.Gauge.mulI 1 := ContinuousLinearMap.ext (hI p hp _)
    simp only [chartA, chartB, h]
    exact ⟨rfl, rfl⟩
  rw [e, ← rightVec_eq_snd, ← e, hK₂.1, hK₂.2, e]
  refine ⟨ContinuousLinearMap.ext fun u => ?_, ?_⟩
  · rw [← (lastSplitting d).inl_add_inr (chartA (productChart F ΦA ΦB) _ (p, w) u),
      ← rightVec_eq_snd, (e₁ u).2]
    exact congrArg₂ (fun a b => (lastSplitting d).inl a + (lastSplitting d).inr b) (e₁ u).1
      (congrArg _ (rightVec_eq_snd u))
  · rw [← (lastSplitting d).inl_add_inr (chartB (productChart F ΦA ΦB) _ (p, w)),
      ← rightVec_eq_snd, e₃]
    exact congrArg (fun a => (lastSplitting d).inl a + _) e₂

variable {f : ℝ × ℝ → Fin (d + 1) → ℂ} {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
  (hf : f p ∈ ball (0 : Fin (d + 1) → ℂ) ρ)
include hp hf

/-- **The potentials are blocks.** -/
theorem potential_productChart (hfs : ContDiffOn ℝ ∞ f triangleStrip)
    (hdA : DifferentiableAt ℝ (fun w => chartA ΦA (fun _ => K (stripPoint p)) (p, w))
      ((lastSplitting d).fst (f p)))
    (hdA' : DifferentiableAt ℝ (fun w => chartB ΦA (fun _ => K (stripPoint p)) (p, w))
      ((lastSplitting d).fst (f p)))
    (hdB : DifferentiableAt ℝ (fun w => chartA ΦB (fun _ => K₂ (stripPoint p)) (p, w))
      ((lastSplitting d).snd (f p)))
    (hdB' : DifferentiableAt ℝ (fun w => chartB ΦB (fun _ => K₂ (stripPoint p)) (p, w))
      ((lastSplitting d).snd (f p))) :
    (triangleRep (productChart F ΦA ΦB) K' f).potential p = blockMap (lastSplitting d)
      ((triangleRep ΦA K fun q => (lastSplitting d).fst (f q)).potential p)
      ((triangleRep ΦB K₂ fun q => (lastSplitting d).snd (f q)).potential p) := by
  set e := lastSplitting d
  have hev := fun w (hw : w ∈ ball (0 : Fin (d + 1) → ℂ) ρ) =>
    productChart_eq_blockMap hF hF' hA hB hC hI hO hJ hmem hp hw
  have hn := isOpen_ball.mem_nhds hf
  have dA := (hdA.hasFDerivAt.comp (f p) e.fst.hasFDerivAt)
  have dB := (hdB.hasFDerivAt.comp (f p) e.snd.hasFDerivAt)
  have dA' := (hdA'.hasFDerivAt.comp (f p) e.fst.hasFDerivAt)
  have dB' := (hdB'.hasFDerivAt.comp (f p) e.snd.hasFDerivAt)
  have h₁ := (((hasFDerivAt_const e.inl (f p)).clm_comp (dA.clm_comp
    (hasFDerivAt_const e.fst (f p)))).add ((hasFDerivAt_const e.inr (f p)).clm_comp (dB.clm_comp
      (hasFDerivAt_const e.snd (f p))))).congr_of_eventuallyEq
        (f₁ := fun w => chartA (productChart F ΦA ΦB) (fun _ => K' (stripPoint p)) (p, w))
        (by filter_upwards [hn] with w hw using (hev w hw).1)
  have h₂ := ((e.inl.hasFDerivAt.comp (f p) dA').add (e.inr.hasFDerivAt.comp (f p)
    dB')).congr_of_eventuallyEq
        (f₁ := fun w => chartB (productChart F ΦA ΦB) (fun _ => K' (stripPoint p)) (p, w))
        (by filter_upwards [hn] with w hw using (hev w hw).2)
  rw [potential_triangleRep, potential_triangleRep, potential_triangleRep]
  simp only [FloerAnalysis.Transverse.chartPotential]
  rw [h₁.fderiv, h₂.fderiv]
  have ht : ∀ {n : ℕ} (L : (Fin (d + 1) → ℂ) →L[ℝ] (Fin n → ℂ)),
      fderivWithin ℝ (fun q => L (f q)) strip p (0, 1) = L (fderivWithin ℝ f strip p (0, 1)) :=
    fun L => DFunLike.congr_fun ((L.hasFDerivAt.comp_hasFDerivWithinAt p
      (differentiableWithinAt_strip hfs hp).hasFDerivWithinAt).fderivWithin
        (FloerAnalysis.Orientation.uniqueDiffOn_strip p hp.1)) _
  ext w : 1
  simp only [ht]
  simp [blockMap]
  abel

omit hA hB hC hI hO hJ hmem hp hf in
/-- The frames of the product of two chart families. -/
theorem fibreDeriv_productChart {w : Fin (d + 1) → ℂ}
    (hAw : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ΦA (p, leftVec w))
    (hBw : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin 1 → ℂ)) 𝓘(ℝ, Fin 1 → ℂ) ΦB (p, rightVec w))
    (hw : (ΦA (p, leftVec w), ΦB (p, rightVec w)) ∈ F.source) :
    fibreDeriv (productChart F ΦA ΦB) (p, w) = splitMap (lastSplitting d)
      (pairDeriv F (ΦA (p, leftVec w), ΦB (p, rightVec w))) (fibreDeriv ΦA (p, leftVec w))
        (fibreDeriv ΦB (p, rightVec w)) := by
  have hd : F.MDifferentiable ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) :=
    ⟨hF.mdifferentiableOn (by simp), hF'.mdifferentiableOn (by simp)⟩
  set Λ₁ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ)).prod
    ((leftCLM d 1).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ)))
  set Λ₂ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ)).prod
    ((rightCLM d 1).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ)))
  have h1 := HasMFDerivAt.comp (f := Λ₁) (p, w) hAw.hasMFDerivAt Λ₁.hasFDerivAt.hasMFDerivAt
  have h2 := HasMFDerivAt.comp (f := Λ₂) (p, w) hBw.hasMFDerivAt Λ₂.hasFDerivAt.hasMFDerivAt
  have hg := (hd.mdifferentiableAt hw).hasMFDerivAt
  ext u : 1
  refine (ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp (p, w) hg (h1.prodMk h2)).mfderiv
    (0, u)).trans ?_
  rw [splitMap_apply, ← rightVec_eq_snd]
  rfl

omit hF hF' hA hB hC hI hO hJ hmem hp hf in
/-- The coefficients of a family in a chart family are smooth along the fibre. -/
theorem differentiableAt_chart {n : ℕ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin n → ℂ) Z]
    {Φ : (ℝ × ℝ) × (Fin n → ℂ) → Z} {J : EndomorphismFamily 𝓘(ℝ, Fin n → ℂ) Z} {r r₁ : ℝ}
    (h : FloerAnalysis.Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) r r₁
      (FloerAnalysis.triangleLead Φ fun _ => J) (FloerAnalysis.triangleZero Φ fun _ => J))
    (hp : p ∈ triangleStrip) {w : Fin n → ℂ} (hw : w ∈ ball (0 : Fin n → ℂ) r) :
    DifferentiableAt ℝ (fun w => chartA Φ (fun _ => J (stripPoint p)) (p, w)) w ∧
      DifferentiableAt ℝ (fun w => chartB Φ (fun _ => J (stripPoint p)) (p, w)) w := by
  have e : stripPoint p = trianglePoint p := FloerAnalysis.Orientation.stripPoint_eq_stripMap p
  have hp' : p ∈ FloerAnalysis.Punctured.puncturedStrip ({0} : Finset ℝ) := by
    rw [FloerAnalysis.puncturedStrip_zero]
    exact hp
  have hi : ContDiff ℝ ∞ fun w : Fin n → ℂ => (p, (0 : EuclideanSpace ℝ (Fin 0)), w) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hm : MapsTo (fun w : Fin n → ℂ => (p, (0 : EuclideanSpace ℝ (Fin 0)), w))
      (ball 0 r) (FloerAnalysis.Punctured.puncturedStrip ({0} : Finset ℝ) ×ˢ univ ×ˢ ball 0 r) :=
    fun w hw => ⟨hp', mem_univ _, hw⟩
  have hn := isOpen_ball.mem_nhds hw
  rw [e]
  exact ⟨((h.contDiffOn_lead.comp hi.contDiffOn hm).contDiffAt hn).differentiableAt (by simp),
    ((h.contDiffOn_zero.comp hi.contDiffOn hm).contDiffAt hn).differentiableAt (by simp)⟩

omit hp hf in
/-- **Pairs of triangles in the product of two chart families** are split. -/
theorem isSplitTriangle_productChart {r₁ r₂ : ℝ}
    (hcA : FloerAnalysis.Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ r₁
      (FloerAnalysis.triangleLead ΦA fun _ => K) (FloerAnalysis.triangleZero ΦA fun _ => K))
    (hcB : FloerAnalysis.Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ r₂
      (FloerAnalysis.triangleLead ΦB fun _ => K₂) (FloerAnalysis.triangleZero ΦB fun _ => K₂))
    (hfs : ContDiffOn ℝ ∞ f triangleStrip)
    (hf : ∀ p ∈ triangleStrip, f p ∈ ball (0 : Fin (d + 1) → ℂ) ρ)
    (hor : ∀ p ∈ triangleStrip, IsComplexAt d (d + 1) F
        (ΦA (p, (lastSplitting d).fst (f p)), ΦB (p, (lastSplitting d).snd (f p))) ∨
      FloerAnalysis.Scaling.modelMap (K (stripPoint p) (ΦA (p, (lastSplitting d).fst (f p)))) =
        FloerAnalysis.Scaling.mulI (Fin d → ℂ))
    (hedge : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → IsComplexAt d (d + 1) F
      (ΦA (p, (lastSplitting d).fst (f p)), ΦB (p, (lastSplitting d).snd (f p))))
    (hends : ∃ T : ℝ, ∀ q ∈ strip, (T ≤ |q.2| → IsComplexAt d (d + 1) F
        (ΦA (q, (lastSplitting d).fst (f q)), ΦB (q, (lastSplitting d).snd (f q)))) ∧
      (q.2 ≤ -T → IsComplexAt d (d + 1) F
        (ΦA (FarFloer.ContactIndependence.cornerPoint q,
          (lastSplitting d).fst (f (FarFloer.ContactIndependence.cornerPoint q))),
        ΦB (FarFloer.ContactIndependence.cornerPoint q,
          (lastSplitting d).snd (f (FarFloer.ContactIndependence.cornerPoint q)))))) :
    IsSplitTriangle (lastSplitting d) F (triangleRep ΦA K fun q => (lastSplitting d).fst (f q)) K
      (triangleRep ΦB K₂ fun q => (lastSplitting d).snd (f q))
      (triangleRep (productChart F ΦA ΦB) K' f) K' where
  map p hp := by
    show F (ΦA (p, leftVec (f p)), ΦB (p, rightVec (f p))) = _
    rw [rightVec_eq_snd]
    rfl
  frame p hp := by
    obtain ⟨hl, hr⟩ := parts_mem_ball hA.radius_pos (hf p hp)
    have hVA := hA.subset_source (mk_mem_prod (show p ∈ FloerAnalysis.triangleStrip from hp) hl)
    have hVB := hB.subset_source (mk_mem_prod (show p ∈ FloerAnalysis.triangleStrip from hp) hr)
    refine (fibreDeriv_productChart hF hF'
      ((hA.contMDiffOn.contMDiffAt (hA.isOpen_source.mem_nhds hVA)).mdifferentiableAt (by simp))
      ((hB.contMDiffOn.contMDiffAt (hB.isOpen_source.mem_nhds hVB)).mdifferentiableAt (by simp))
      (hO _ (hmem p hp _ hl _ hr))).trans ?_
    rw [rightVec_eq_snd]
    rfl
  potential p hp := by
    obtain ⟨hl, hr⟩ := parts_mem_ball hA.radius_pos (hf p hp)
    have h₁ := differentiableAt_chart hcA hp hl
    have h₂ := differentiableAt_chart hcB hp (rightVec_eq_snd (f p) ▸ hr)
    exact potential_productChart hF hF' hA hB hC hI hO hJ hmem hp (hf p hp) hfs h₁.1 h₁.2 h₂.1 h₂.2
  structure_eq p hp v w := by
    obtain ⟨hl, hr⟩ := parts_mem_ball hA.radius_pos (hf p hp)
    have h := hJ _ (trianglePoint_mem hp) _ (hmem p hp _ hl _ hr) v w
    rw [rightVec_eq_snd] at h
    have hm : (triangleRep (productChart F ΦA ΦB) K' f).map p =
        F (ΦA (p, leftVec (f p)), ΦB (p, (lastSplitting d).snd (f p))) := by
      rw [← rightVec_eq_snd]
      rfl
    rw [show stripPoint p = trianglePoint p from
      FloerAnalysis.Orientation.stripPoint_eq_stripMap p, hm]
    exact h
  complex_or := hor
  edge := hedge
  ends := hends

end RefinedNotions.SignedNecks

end
