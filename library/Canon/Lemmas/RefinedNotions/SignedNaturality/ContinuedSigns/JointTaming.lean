/-
Nearly symmetric families over the triangle are tamed together, also for nearby surfaces.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedNearby
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Continuation
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.MixedFamily

/-!
# Families that are tamed together

Off the diagonal the form of a metric on the surface tames every nearly symmetric family, and tori
are isotropic for it.  So two such families are tamed together as soon as they are so on the open
set where they come from complex structures: for one surface both are the complex structure there,
and for a nearby surface the two are tamed by the form of a metric.

## Main results

* `RefinedNotions.areTamedTogether_of_metric`: the criterion.
* `RefinedNotions.eventually_areTamedTogether`: families for nearby surfaces.
* `RefinedNotions.eventually_forall_isTamedTriangleFamily`: each of them is tamed.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerAnalysis.Orientation (IsTamingForm IsTamedBy exists_productForm isotropic_torus)
open FloerAnalysis.Scaling (modelMap)
open HeegaardFloer.ModuliTransport
open FloerAnalysis.Transport (symMap symMap_mk)
open FurtherTheory.FloerNaturality

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N} {R : ℝ}

/-- **Families that tame the form of the metric** off the open set of the data are tamed together
when they are so on it. -/
theorem areTamedTogether_of_metric
    {K : Bool → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : ∀ b, IsSmoothTriangleFamily (K b))
    {L : Bool → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hends : ∀ b, IsPathsInEnds R (L b) (K b))
    (hsq : ∀ b, ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), K b z q (K b z q w) = -w)
    (hoff : ∀ b, ∀ z ∈ puncturedTriangle, ∀ p : Fin D.d → D.Surface,
      SymmetricProductSpace.mk p ∉ Δ.nearDiagonal → ∀ v w : Fin D.d → ℂ, v ≠ 0 →
        mkDeriv p w = K b z (SymmetricProductSpace.mk p) (mkDeriv p v) →
          0 < ∑ k, Δ.metric.inner (p k) (Complex.I * v k) (w k))
    (hon : ∀ q ∈ Δ.nearDiagonal, ∃ β : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ,
      IsTamingForm β ∧ ∀ b, ∀ z ∈ puncturedTriangle, ∀ w : Fin D.d → ℂ, w ≠ 0 →
        0 < β w (modelMap (K b z q) w)) :
    AreTamedTogether (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (K false) (K true) := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  refine ⟨hK false, hK true, ⟨R, L false, L true, hends false, hends true⟩, fun q => ?_⟩
  have key : ∀ {β : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ}, IsTamingForm β →
      (∀ b, ∀ z ∈ puncturedTriangle, ∀ w : Fin D.d → ℂ, w ≠ 0 → 0 < β w (modelMap (K b z q) w)) →
      ∀ z ∈ puncturedTriangle, IsTamedBy β (modelMap (K false z q)) ∧
        IsTamedBy β (modelMap (K true z q)) := fun hβ hpos z hz =>
    ⟨⟨hβ, ContinuousLinearMap.ext (hsq false z hz q), hpos false z hz⟩,
      ⟨hβ, ContinuousLinearMap.ext (hsq true z hz q), hpos true z hz⟩⟩
  by_cases hq : q ∈ Δ.nearDiagonal
  · obtain ⟨β, hβ, hpos⟩ := hon q hq
    have hoffq : ∀ k, q ∉ torus (range ∘ D.curve k) := fun k =>
      disjoint_left.1 (Δ.disjoint_closure k) (subset_closure hq)
    refine ⟨β, key hβ hpos, fun T hT hqT => ?_⟩
    rcases hT with rfl | rfl | rfl
    exacts [absurd hqT (hoffq i), absurd hqT (hoffq j), absurd hqT (hoffq l)]
  · obtain ⟨β, hβ, -, hform⟩ := exists_productForm hdiag hg
      (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag Δ.metric) hq
    refine ⟨β, key hβ fun b z hz w hw => ?_, fun T hT hqT u hu w hw => ?_⟩
    · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective q
      have hinj : Injective p := by_contra fun hn => hq (hdiag ⟨p, hn, rfl⟩)
      obtain ⟨v₀, rfl⟩ := (bijective_mkDeriv hinj).2 w
      obtain ⟨w₀, hw₀⟩ := (bijective_mkDeriv hinj).2
        (modelMap (K b z (SymmetricProductSpace.mk p)) (mkDeriv p v₀))
      rw [← hw₀]
      refine lt_of_lt_of_eq ?_ ((hform p rfl v₀ w₀).symm.trans
        (by rw [mkDeriv_eq_quotientDeriv, mkDeriv_eq_quotientDeriv]))
      exact hoff b z hz p hq v₀ w₀ (fun h0 => hw (by rw [h0, map_zero])) hw₀
    · have hiso : ∀ k, q ∈ torus (range ∘ D.curve k) →
          u ∈ tangentVectors (torus (range ∘ D.curve k)) q →
          w ∈ tangentVectors (torus (range ∘ D.curve k)) q → β u w = 0 := fun k hqk hu hw =>
        isotropic_torus hg (D.isCurveFamily_curve k) (fun m =>
          (D.curve_isSmoothEmbedding k m).contMDiff.comp contMDiff_circleExp) hqk hform hu hw
      rcases hT with rfl | rfl | rfl
      exacts [hiso i hqT hu hw, hiso j hqT hu hw, hiso l hqT hu hw]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W)
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} (hσ : ∀ x, h a₀ x = σ x)
include hF hσ

/-- **The complex structures of nearby surfaces**, carried back, are tamed at every point by a form
that tames `i`. -/
theorem eventually_exists_tamingForm :
    ∀ᶠ a in 𝓝 a₀, ∀ q : SymmetricProductSpace D.Surface D.d,
      ∃ β : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ, IsTamingForm β ∧ ∀ v ≠ 0,
        0 < β v (modelMap (pullbackPath (Φ a) (complexStructurePath
          (SymmetricProductSpace (T a) D.d)) 0 q) v) := by
  have hΦ : Φ a₀ = realDiffeomorph (symMap (d := D.d) σ) := Diffeomorph.ext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    rw [hF.apply_base, realDiffeomorph_apply, symMap_mk]
    exact congrArg SymmetricProductSpace.mk (funext fun k => hσ (p k))
  have h₀ : pullbackPath (Φ a₀) (complexStructurePath (SymmetricProductSpace (T a₀) D.d)) =
      complexStructurePath (SymmetricProductSpace D.Surface D.d) := by
    rw [hΦ]
    exact (eq_pullbackPath (intertwines_smul_I (symMap σ))).symm
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  filter_upwards [eventually_pullback_pos_mixed hF h₀ G] with a hmix q
  let B : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) →L[ℝ] ℝ := G.inner q
  obtain ⟨γ, hγ, hskew, hinv, hpos⟩ := exists_alternatingForm B (Gauge.mulI D.d)
    (fun v w => G.symm q v w) (fun v hv => G.pos q v hv) fun v => by
      show Complex.I • Complex.I • v = -v
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  exact ⟨γ, ⟨hskew, hinv, hpos⟩, fun v hv => lt_of_lt_of_eq (hmix q v hv) (hγ v _).symm⟩

/-- **Families for nearby surfaces** are tamed together with those for the surface of the data. -/
theorem eventually_areTamedTogether :
    ∀ᶠ a in 𝓝 a₀, ∀ (J₀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d))
      (K₀ K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      IsTriangleFamilyThrough (Φ a₀) Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀ →
      IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) R K →
        AreTamedTogether (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) K₀ K := by
  filter_upwards [eventually_exists_tamingForm hF hσ] with a ha J₀ J K₀ K hK₀ hK
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem₀ := hK₀.isNearlySymmetricThrough
  have hmem := hK.isNearlySymmetricThrough
  refine areTamedTogether_of_metric (Δ := Δ) (K := fun b => cond b K K₀) (fun b => ?_)
    (L := fun b => cond b J J₀) (R := R) (fun b z hz => ?_) (fun b z hz => ?_) (fun b z hz => ?_)
    fun q hq => ?_
  · cases b
    exacts [hK₀.contMDiffOn, hK.contMDiffOn]
  · cases b
    exacts [⟨hK₀.incoming z hz, hK₀.corner z hz, hK₀.outgoing z hz⟩,
      ⟨hK.incoming z hz, hK.corner z hz, hK.outgoing z hz⟩]
  · cases b
    exacts [(hmem₀ z hz).isAlmostComplexPath.1 0 h0, (hmem z hz).isAlmostComplexPath.1 0 h0]
  · cases b
    exacts [(hmem₀ z hz).tames 0 h0, (hmem z hz).tames 0 h0]
  · obtain ⟨γ, hγ, hpos⟩ := ha q
    refine ⟨γ, hγ, fun b z hz v hv => ?_⟩
    cases b
    · rw [show modelMap (cond false K K₀ z q) v = Complex.I • v from
        (isNearlySymmetricPathFor_of_base hF hσ (hmem₀ z hz)).2.1 0 h0 q hq v]
      exact hγ.pos v hv
    · rw [show cond true K K₀ z q = _ from (hmem z hz).eq_pullback 0 h0 q hq]
      exact hpos v hv

/-- **Every family for a nearby surface**, carried back, is tamed. -/
theorem eventually_forall_isTamedTriangleFamily (i j l : Fin N) :
    ∀ᶠ a in 𝓝 a₀, ∀ (R : ℝ) (J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d))
      (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) R K →
        IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) K := by
  filter_upwards [eventually_exists_tamingForm hF hσ] with a ha R J K hK
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem := hK.isNearlySymmetricThrough
  have := (areTamedTogether_of_metric (Δ := Δ) (i := i) (j := j) (l := l) (K := fun _ => K)
    (fun _ => hK.contMDiffOn) (L := fun _ => J) (R := R)
    (fun _ z hz => ⟨hK.incoming z hz, hK.corner z hz, hK.outgoing z hz⟩)
    (fun _ z hz => (hmem z hz).isAlmostComplexPath.1 0 h0) (fun _ z hz => (hmem z hz).tames 0 h0)
    fun q hq => (ha q).imp fun γ hγ => ⟨hγ.1, fun _ z hz v hv => by
      rw [(hmem z hz).eq_pullback 0 h0 q hq]
      exact hγ.2 v hv⟩).isTamedTriangleFamily 1
  rwa [mixedFamily_of_one_le le_rfl] at this

end RefinedNotions
