/-
The triangles in the quadruple of a handleslide, counted exactly.
-/
import Canon.Lemmas.FloerApplications.Signs.Translate.Proofs.Counts
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideQuadrupleModels

/-!
# The triangles of a handleslide

In the quadruple of a handleslide the product of the small triangles at the tops is the only rigid
triangle there, near the complex structure, and the product of the small triangles from a generator
to its translate is the only one between them.

## Main results

* `RefinedNotions.SignedNaturality.exists_ncard_slideTop`: one triangle at the tops.
* `RefinedNotions.SignedNaturality.eventually_ncard_slideSmall`: one triangle to each translate.
-/

open Set Metric Function Filter Topology Complex HeegaardFloer HeegaardFloer.ClassMaslov
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy FloerAnalysis.MultiAnalyticData Manifold3
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **One triangle at a product of small triangles** whose sides turn like straight ones. -/
theorem eventually_ncard_edgeTurns {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hadm : D.IsAdmissible)
    {K A A' : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ} {Ψ : Fin D.d → ℂ → D.Surface}
    {φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (hR : ∀ k, IsTriangleRegion (K k) (A k) (A' k) (Φ k) (Ψ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hK : ∀ k, K k ⊆ (φ k).source)
    (he : ∀ k, ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ), IsEdgeTurns (φ k) (Ψ k)
      (D.curve i k) (D.curve j k) (D.curve l k) σa σb σc La Lb Lc)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {D₀ : Set D.Surface}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ z, u₀ z = SymmetricProductSpace.mk fun k => Ψ k z) (hw : range D.w ⊆ D₀)
    (hoff : ∀ q ∈ D₀, ∀ k, q ∉ range (D.curve i k) ∧ q ∉ range (D.curve j k) ∧
      q ∉ range (D.curve l k))
    (hreg₁ : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) D₀)
    (hreg₂ : MeetsEveryRegion (range ∘ D.curve j) (range ∘ D.curve l) D₀)
    (hreg₃ : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve l) D₀)
    (huniq : {w | ∃ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) c} = {u₀})
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (F n))
    (hF : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))) :
    ∀ᶠ n in atTop, {u | ∃ c : D.TriClass x y v,
      (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨hfred, hindexF⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl
    hil 1
  obtain ⟨-, -, h₀, -⟩ := huniq.superset rfl
  choose σa σb σc La Lb Lc he using he
  have hsrc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ (φ k).source := fun k z hz =>
    hK k ((hR k).inv_mapsTo hz)
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (φ k).symm (φ k (Ψ k z)) = Ψ k z :=
    fun k z hz => (φ k).left_inv (hsrc k z hz)
  have hex : ∀ k (t : ℝ), Ψ k (exp (t * I)) = (φ k).symm (φ k (Ψ k (exp (t * I)))) := fun k t =>
    (hback k _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)).symm
  have himg : ∀ k, ((φ k).symm ∘ fun z => φ k (Ψ k z)) '' closedBall 0 1 ⊆ K k := fun k =>
    image_subset_iff.2 fun z hz =>
      Eq.subst (motive := fun q => q ∈ K k) (hback k z hz).symm ((hR k).inv_mapsTo hz)
  exact FarFloer.Signs.eventually_ncard_immersedTriangle Δ hij hjl hil hp hp' hfred hindexF h₀ hw
    hoff huniq hJ hlim hfam hF (w := fun k z => φ k (Ψ k z))
    (fun k => isImmersedChart_of_mem_maximalAtlas (hφ k))
    (fun k => (φ k).continuousOn.comp (hR k).inv_continuousOn (hsrc k))
    (fun k z hz => (φ k).map_source (hsrc k z hz))
    (fun k k' hkk => (hdisj hkk).mono (himg k) (himg k'))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm)))
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hij hreg₁ x)
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hjl hreg₂ y)
    (Δ.hasPositiveDiscsAt_of_meetsEveryRegion hil hreg₃ v)
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hw x y v) 1 1 1
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => ((he k).param_a t ht).trans (hex k t))
    (fun t ht k => ((he k).param_c t ht).trans (hex k t))
    (fun t ht k => ((he k).param_b t ht).trans (hex k t)) (fun k => (he k).cont_a)
    (fun k => (he k).cont_c) (fun k => (he k).cont_b) (fun t ht k => (he k).turn_a t ht)
    (fun t ht k => (he k).turn_c t ht) (fun t ht k => (he k).turn_b t ht) (mx := 0) (my := 0)
    (mv := 0) (fun k => by simpa using (he k).vertex_x) (fun k => by simpa using (he k).vertex_y)
    (fun k => by simpa using (he k).vertex_v) fun k => by simp

section Slide

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideBase D K}
  {a : Fin D.d → Circle → D.Surface} {η : ℝ}
  {hc : ∀ i, IsDiagramFamily D (B.families a η i)}
  {hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)}
  {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
    range (B.families a η i m) ∩ range (B.families a η j m') ∩
      range (B.families a η l m'') = ∅}
  {Q : Set D.Surface}

/-- **One triangle at the tops of a slide**, near the complex structure. -/
theorem exists_ncard_slideTop (hw : range D.w ⊆ K) (hη : η ∈ Ioc 0 (1 / 16))
    (hadm : (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible)
    (ht : HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q)
    (hQ : Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c))) (hQs : Disjoint Q B.skeleton) :
    ∃ (θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2)
      (θ' : (familiesQuadruple D (B.families a η) hc hx h3).Generator 2 3)
      (θ'' : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3)
      (top : Fin D.d → D.Surface), B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top ∧
      θ''.1 = SymmetricProductSpace.mk (topPoint B.band 0 (0, η)) ∧
      ∃ ψ₀ : TriangleClass (torus (range ∘ B.families a η 1)) (torus (range ∘ B.families a η 2))
          (torus (range ∘ B.families a η 3)) θ.1 θ'.1 θ''.1,
        IsWFreeTriangle D.w ψ₀ ∧
        IsTriangleIndex (range ∘ B.families a η 1) (range ∘ B.families a η 2)
          (range ∘ B.families a η 3) ψ₀ 0 ∧
        (∀ p ∈ K, IsTriangleMultiplicity p ψ₀ 0) ∧
        ∀ Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3),
          ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
            ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
              (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
              ∀ P, HoldsForGenericTriangleFamily (range ∘ B.coreCurve) (range ∘ B.slidFamily)
                  (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
                ∃ L, P L ∧ (rigidTriangles (range ∘ B.coreCurve) (range ∘ B.slidFamily)
                  (range ∘ B.translateCurve η) D.w L θ.1 θ'.1 θ''.1).ncard = 1 := by
  obtain ⟨θ, θ', θ'', X, hθ'', ⟨top, htop, hθ⟩, hXc, hXK, hX, -, hreg₁, hreg₂, hreg₃, ψ₀,
    u₀, hwfree, hindex, hmult, huniq, R, E, Φ, Ψ, φ, hR, hdisj, -, hu⟩ :=
    B.exists_topTriangle hw hη hc hx h3
  refine ⟨θ, θ', θ'', top, htop, hθ, hθ'', ψ₀, hwfree, hindex,
    fun q hq => hmult q fun h => disjoint_left.1 hXK h hq, fun Δ => ?_⟩
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have hwn := (familiesQuadruple D (B.families a η) hc hx h3).w_notMem
  refine exists_nhds_forall_generic (hJ₀ 1 2).1 (hJ₀ 2 3).1 fun J hJ hlim L hL hLlim => ?_
  have key := eventually_ncard_edgeTurns Δ (i := 1) (j := 2) (l := 3) (by decide) (by decide)
    (by decide) hadm (fun k => (hR k).region) hdisj (fun k => (hR k).mem_maximalAtlas)
    (fun k => (hR k).subset_source) (fun k => (hR k).edges) (x := θ) (y := θ') (v := θ'')
    (D₀ := Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ) hu
    (range_subset_iff.2 fun m => ⟨hX.notMem_of_mem (hw (mem_range_self m)), fun hm =>
      let ⟨i, hi⟩ := mem_iUnion.1 hm; hwn m i hi⟩)
    (fun q hq k => ⟨fun e => hq.2 (mem_iUnion₂.2 ⟨1, k, e⟩),
      fun e => hq.2 (mem_iUnion₂.2 ⟨2, k, e⟩), fun e => hq.2 (mem_iUnion₂.2 ⟨3, k, e⟩)⟩)
    hreg₁ hreg₂ hreg₃ huniq hJ hlim hL hLlim
  exact key.mono fun n hn => by rwa [hX.rigidTriangles_eq hXc hη hw ht hQ hQs Δ hmult (hL n)]

/-- **One triangle to each translate in the quadruple of a slide**, near the complex structure. -/
theorem eventually_ncard_slideSmall (B : SlideBase D K) (hw : range D.w ⊆ K)
    (ha : IsDiagramFamily D a) (hab : CurveFamily.Crosses a B.coreCurve)
    (hzeros : ∀ k θ, Real.cos θ = 0 → B.band k (θ, 0) ∉ circleSet a)
    (hadm : IsAdmissibleDiagram univ a B.coreCurve (range D.w))
    {E : Set D.Surface} (hE : E.Finite) (hEK : E ⊆ K) (hEa : ∀ p ∈ E, p ∉ circleSet a) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∀ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅)
        (Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3))
        (θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3),
        θ.1 = SymmetricProductSpace.mk (topPoint B.band 0 (0, η)) →
        (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible →
      ∃ (e : (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 1 ≃
          (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 3),
        HasTranslateTriangles a B.coreCurve (B.translateCurve η) (range D.w) E θ.1 e ∧
        ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
          ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
            ∀ P, HoldsForGenericTriangleFamily (range ∘ a) (range ∘ B.coreCurve)
                (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
              ∃ L, P L ∧ ∀ x, (rigidTriangles (range ∘ a) (range ∘ B.coreCurve)
                (range ∘ B.translateCurve η) D.w L x.1 θ.1 (e x).1).ncard = 1 := by
  have hbands := B.isBandFamily
  have hcore : CurveFamily.IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding
      (fun i => (hbands.isCircleSystem_waveGraph (v := 0) (by simp))
        |>.isSmoothEmbedding_circleDescent i)
      fun i j hij => by
        show Disjoint (range (bandCurve B.band 0 i)) (range (bandCurve B.band 0 j))
        rw [hbands.range_bandCurve, hbands.range_bandCurve]
        exact (hbands.isCircleSystem_waveGraph (by simp)).disjoint hij
  have hexp : ∀ (v : ℝ × ℝ) i s, bandCurve B.band v i (Circle.exp s) = B.band i (s, wave v s) :=
    fun v i s => Manifold.circleDescent_exp
      (fun t => by simp only [waveGraph, periodic_wave v t, (hbands.isBand i).periodic]) s
  filter_upwards [B.eventually_exists_translateRegions hw ha hab hzeros hadm hE hEK hEa,
    eventually_meetsEveryRegion hbands.isBand hbands.eq_of_apply_eq
      (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint) hcore hab
      (fun i s => by simpa [SlideBase.coreCurve, wave] using hexp 0 i s) (-(π / 2))]
    with η ⟨hη, h⟩ hmeet
  refine ⟨hη, fun hc hx h3 Δ θ hθ hN => ?_⟩
  obtain ⟨e, htr, hpoly⟩ := h hc hx h3 θ hθ
  choose τ R F Φ Ψ φ hP using hpoly
  have hη1 : |η| < 1 := by rw [abs_of_pos hη.1]; linarith [hη.2]
  let N := familiesQuadruple D (B.families a η) hc hx h3
  have hclosed : ∀ x, IsClosed (⋃ k, R x k) := fun x => isClosed_iUnion_of_finite fun k =>
    (((hP x).1 k).1.region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      ((hP x).1 k).1.region.inv_continuousOn).isClosed
  have hdense : ∀ x, (⋃ k, R x k)ᶜ ⊆ closure (B.outsideRegions a η (R x)) := fun x =>
    N.dense_compl_curves.open_subset_closure_inter (hclosed x).isOpen_compl
  have hwD := fun x => B.range_w_subset_outsideRegions (hc := hc) (hx := hx) (h3 := h3) hw (hP x)
  have hoff : ∀ x, ∀ p ∈ B.outsideRegions a η (R x),
      p ∉ circleSet a ∪ circleSet B.coreCurve ∪ circleSet (B.translateCurve η) :=
    fun x p hp => B.notMem_circles_of_mem_outsideRegions hp
  have hDR : ∀ x, ∀ p ∈ B.outsideRegions a η (R x), ∀ k, p ∉ R x k := fun x p hp k hk =>
    hp.1 (mem_iUnion.2 ⟨k, hk⟩)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp'
    (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide) 1
  refine ⟨e, htr, FarFloer.Signs.exists_nhds_forall_ncard_translate Δ htr
    (fun x => B.outsideRegions a η (R x)) hwD hoff (fun x => ?_) fun x J hJ hlim L hL hLlim => ?_⟩
  · obtain ⟨u, -, -, -, -, huniq⟩ := exists_translateTriangle (N.isCurveFamily_curve 0)
      (N.isCurveFamily_curve 1) (N.isCurveFamily_curve 3) (τ x) (fun k => ((hP x).1 k).1)
      (hP x).disjoint (fun k p hp => (hP x).mem_own hη1 hp) (hP x).2.1 (hP x).2.2.1 (hP x).2.2.2
      (hdense x) (hoff x) (hDR x)
    obtain ⟨ψ, hψ, hu⟩ := huniq.ge (mem_singleton u)
    exact ⟨ψ, u, hψ, hu⟩
  · obtain ⟨r₁, r₂, r₃⟩ := hmeet (B.translateCurve η)
      (fun i s => by
        rw [SlideBase.translateCurve, hexp, sub_neg_eq_add, Real.sin_add_pi_div_two]
        simp [wave])
      (τ x) (R x) (fun k => ((hP x).1 k).2) (fun k => ⟨_, _, _, ((hP x).1 k).1.region⟩) _ (hdense x)
    exact FarFloer.Signs.eventually_ncard_translateTriangle Δ hp hp' hfred hindex (τ x) (R x) (F x)
      (Φ x) (Ψ x) (φ x) x θ (e x) _ (fun k => ((hP x).1 k).1) (hP x).disjoint
      (fun k p hp => (hP x).mem_own hη1 hp) (hP x).2.1 (hP x).2.2.1 (hP x).2.2.2 (hwD x) (hdense x)
      (hoff x) (hDR x) hN r₁ r₂ r₃ J hJ hlim L hL hLlim

end Slide

end RefinedNotions.SignedNaturality
