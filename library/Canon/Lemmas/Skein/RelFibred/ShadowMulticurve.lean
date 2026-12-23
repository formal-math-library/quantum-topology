/-
The shadow of a relative band germ without crossings is a smooth relative multicurve.
-/
import Canon.Lemmas.Skein.RelFibred.ShadowArc
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam
import Canon.Surface.SmoothRelMulticurve

/-!
# The shadow of a link without crossings

Let `p : W → F` be smoothly fibred over a surface with a section `s`, and let the framed points
be in standard position.  If the centre lines of a relative band germ have regular shadows
without crossings, then the shadows of the closed centre lines are smooth simple closed curves
in the interior of the surface, the shadows of the centre lines of the rectangles are smooth
properly embedded arcs, and all of them are pairwise disjoint.  So, when no closed shadow bounds
a smooth disc, the shadow is a smooth relative multicurve (`Surface.IsSmoothRelMulticurve`)
whose end points are the points of the surface under the centres of the framed points.  This is
the multicurve which names the basis element that a relative framed link without crossings is a
unit multiple of.

## Main results

* `Skein.RelFibred.IsRelBandGerm.isSmoothSimpleClosedCurve_shadow`: the shadow of a closed
  centre line is a smooth simple closed curve.
* `Skein.RelFibred.IsRelBandGerm.isSmoothRelMulticurve_shadow`: the shadow of a relative band
  germ without crossings is a smooth relative multicurve.
* `Skein.RelFibred.IsGenericParam.isSmoothRelMulticurve_shadow`: the same for a good
  parametrisation of a relative framed link whose set of centre lines has a shadow without
  crossings.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### Closed curves -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A curve on the surface which is differentiable at a parameter and, read in smooth plane
coordinates, has nonzero velocity there has an injective differential at this parameter. -/
theorem _root_.Skein.SurfaceDiagram.IsSmoothChart.injective_mfderiv_of_deriv_ne_zero
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {γ : ℝ → F} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) (ht : γ t ∈ e.source)
    (hd : deriv (fun s => e (γ s)) t ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) := by
  have he' : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (γ t) :=
    ((he.1 (γ t) ht).contMDiffAt (e.open_source.mem_nhds ht)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (e ∘ γ) t =
      (mfderiv (𝓡∂ 2) (𝓡 2) e (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) :=
    mfderiv_comp t he' hγ
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (e ∘ γ) t (1 : ℝ) = deriv (fun s => e (γ s)) t := by
    rw [mfderiv_eq_fderiv]
    rfl
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) ≠ 0 := by
    intro h0
    apply hd
    rw [← h1, hcomp]
    exact (congrArg (mfderiv (𝓡∂ 2) (𝓡 2) e (γ t)) h0).trans (map_zero _)
  have h3 : ∀ w : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t w =
      w • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) := fun w => by
    have h4 := (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t).map_smul w (1 : ℝ)
    rw [← h4]
    congr 1
    exact (mul_one w).symm
  intro u v huv
  rw [h3 u, h3 v] at huv
  exact smul_left_injective ℝ h2 huv

/-- **The shadow of a closed centre line is a smooth simple closed curve.**  If the centre lines
of a relative band germ have regular shadows without crossings, the shadow of each closed centre
line is a smooth simple closed curve in the interior of the surface. -/
theorem IsRelBandGerm.isSmoothSimpleClosedCurve_shadow [T2Space F]
    (hba : IsRelBandGerm I s χ δ b a) (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hsimple : ∀ x y, ∀ σ ∈ window (relPer n m) x, ∀ σ' ∈ window (relPer n m) y,
      p (relGerm b a x (σ, 0)) = p (relGerm b a y (σ', 0)) → SameParam (relPer n m) x y σ σ')
    (i : Fin n) :
    Surface.IsSmoothSimpleClosedCurve (range fun σ => p (b i (σ, 0))) := by
  have hw : ∀ σ : ℝ, σ ∈ window (relPer n m) (Fin.castAdd m i) := fun σ => by
    rw [window_eq_univ (relPer_castAdd i)]
    exact mem_univ σ
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun σ : ℝ => p (b i (σ, 0)) :=
    hps.contMDiff_proj.comp ((hba.isBandGerm.1 i).comp
      (contDiff_id.prodMk contDiff_const).contMDiff)
  refine ⟨fun σ => p (b i (σ, 0)), hγ, fun t => congrArg p (hba.isBandGerm.2.1 i t 0),
    fun t => ?_, fun t t' h => ?_,
    fun t => hps.isInteriorPoint_proj (hba.isBandGerm.2.2.2.2 i t), rfl⟩
  · -- the velocity read in the base chart of a fibre chart does not vanish
    obtain ⟨e, ψ, h, hs⟩ := hp.1 _ (hba.isBandGerm.2.2.2.2 i t)
    have h1 := hreg.1 e ψ h (Fin.castAdd m i) t (hw t) (mem_univ _) (by simpa using hs)
    simp only [relGerm_castAdd] at h1
    exact (hp.2 e ψ h).injective_mfderiv_of_deriv_ne_zero
      ((hγ t).mdifferentiableAt (by simp)) hs h1
  · obtain ⟨-, h1 | ⟨-, k, hk⟩⟩ := hsimple (Fin.castAdd m i) (Fin.castAdd m i) t (hw t) t'
      (hw t') (by simpa using h)
    · exact ⟨0, by simp [h1]⟩
    · exact ⟨k, hk⟩

/-! ### The multicurve -/

/-- **The shadow of a relative band germ without crossings is a smooth relative multicurve.**
Let the centre lines of a relative band germ with ends in standard position have regular
shadows without crossings, and let no shadow of a closed centre line bound a smooth disc.  Then
the shadows of the centre lines form a smooth relative multicurve of the surface, whose end
points are the points under the centres of the framed points. -/
theorem IsRelBandGerm.isSmoothRelMulticurve_shadow [T2Space F]
    (hba : IsRelBandGerm I s χ δ b a) (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hsimple : ∀ x y, ∀ σ ∈ window (relPer n m) x, ∀ σ' ∈ window (relPer n m) y,
      p (relGerm b a x (σ, 0)) = p (relGerm b a y (σ', 0)) → SameParam (relPer n m) x y σ σ')
    (hdisc : ∀ i, ¬ Surface.BoundsSmoothDisk (range fun σ => p (b i (σ, 0)))) :
    Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0}
      {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y} := by
  have hwb : ∀ (i : Fin n) (σ : ℝ), σ ∈ window (relPer n m) (Fin.castAdd m i) := fun i σ => by
    rw [window_eq_univ (relPer_castAdd i)]
    exact mem_univ σ
  have hwa : ∀ j : Fin m, window (relPer n m) (Fin.natAdd n j) = Icc 0 1 := fun j =>
    window_eq_Icc (relPer_natAdd j)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨n, m, fun i => range fun σ => p (b i (σ, 0)), fun j σ => p (a j (σ, 0)),
    fun i => ⟨hba.isSmoothSimpleClosedCurve_shadow hp hps hreg hsimple i, hdisc i⟩,
    fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the arcs are smooth proper arcs, and embedded
    obtain ⟨h1, h2, h3, h4⟩ := hba.shadow_arc hp hps hst hreg j
    refine ⟨h1, h2, fun σ hσ σ' hσ' h => ?_, h3, h4⟩
    obtain ⟨-, h5 | ⟨h5, -⟩⟩ := hsimple (Fin.natAdd n j) (Fin.natAdd n j) σ
      (by rw [hwa]; exact hσ) σ' (by rw [hwa]; exact hσ') (by simpa using h)
    · exact h5.symm
    · simp at h5
  · -- two closed curves are disjoint
    intro i i' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨σ, rfl⟩ ⟨σ', hσ'⟩
    have h1 := (hsimple (Fin.castAdd m i') (Fin.castAdd m i) σ' (hwb i' σ') σ (hwb i σ)
      (by simpa using hσ')).1
    exact hne (Fin.castAdd_injective n m h1).symm
  · -- two arcs are disjoint
    intro j j' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨σ, hσ, rfl⟩ ⟨σ', hσ', h⟩
    have h1 := (hsimple (Fin.natAdd n j') (Fin.natAdd n j) σ' (by rw [hwa]; exact hσ') σ
      (by rw [hwa]; exact hσ) (by simpa using h)).1
    exact hne (Fin.natAdd_injective m n h1).symm
  · -- a closed curve and an arc are disjoint
    intro i j
    rw [Set.disjoint_left]
    rintro y ⟨σ, rfl⟩ ⟨σ', hσ', h⟩
    have h1 := (hsimple (Fin.natAdd n j) (Fin.castAdd m i) σ' (by rw [hwa]; exact hσ') σ
      (hwb i σ) (by simpa using h)).1
    have h2 := congrArg (relPer n m) h1
    simp at h2
  · -- the shadow is the union of the curves
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨x, σ, hσ, rfl⟩
      induction x using Fin.addCases with
      | left i => exact Or.inl ⟨i, σ, by simp⟩
      | right j => exact Or.inr ⟨j, σ, by rwa [hwa] at hσ, by simp⟩
    · rintro (⟨i, σ, rfl⟩ | ⟨j, σ, hσ, rfl⟩)
      · exact ⟨Fin.castAdd m i, σ, hwb i σ, by simp⟩
      · exact ⟨Fin.natAdd n j, σ, by rw [hwa]; exact hσ, by simp⟩
  · -- the ends of the arcs are the points under the centres of the framed points
    have hδ : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hba.isCollared.1.le⟩
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨i, hx⟩
      have hξ : ξ i 0 = collarBand s (χ i) (0, 0) := hst.apply_eq i 0 h0
      obtain ⟨j, hj | hj⟩ := hba.surjective i
      · exact ⟨j, Or.inl (by rw [hj, ← hξ, ← hx, hps.proj_section])⟩
      · exact ⟨j, Or.inr (by rw [hj, ← hξ, ← hx, hps.proj_section])⟩
    · rintro ⟨j, hx⟩
      obtain ⟨i, i', hcol⟩ := hba.isCollared.2.2 j
      obtain ⟨e0, e1⟩ := hcol 0 hδ 0 h0
      rw [neg_zero] at e0
      rw [sub_zero] at e1
      rcases hx with rfl | rfl
      · refine ⟨i, ?_⟩
        rw [hst.apply_eq i 0 h0, e0]
        exact congrArg s (hps.proj_section _)
      · refine ⟨i', ?_⟩
        rw [hst.apply_eq i' 0 h0, e1]
        exact congrArg s (hps.proj_section _)

/-! ### Good parametrisations without crossings -/

omit [IsManifold I ∞ W] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- If the projection is injective on the set of the centre lines of a relative band germ, two
parameters with the same shadow name the same point. -/
theorem IsRelBandGerm.sameParam_of_injOn (hba : IsRelBandGerm I s χ δ b a)
    (hinj : InjOn p (relCoreSet b a)) {x y : Fin (n + m)} {σ σ' : ℝ}
    (hσ : σ ∈ window (relPer n m) x) (hσ' : σ' ∈ window (relPer n m) y)
    (h : p (relGerm b a x (σ, 0)) = p (relGerm b a y (σ', 0))) :
    SameParam (relPer n m) x y σ σ' :=
  hba.sameParam hσ hσ' (hinj (mem_relCoreSet_iff.2 ⟨x, σ, hσ, rfl⟩)
    (mem_relCoreSet_iff.2 ⟨y, σ', hσ', rfl⟩) h)

/-- **The shadow of a link without crossings is a smooth relative multicurve.**  Let `(b, a)` be
a good parametrisation of a relative framed link over the surface, with framed points in
standard position, such that the shadow of the set of its centre lines has no crossing, and let
no shadow of a closed centre line bound a smooth disc.  Then the shadow of the set of the centre
lines is a smooth relative multicurve of the surface, whose end points are the points under the
centres of the framed points. -/
theorem IsGenericParam.isSmoothRelMulticurve_shadow [T2Space W] [T2Space F]
    (hg : IsGenericParam o p s ξ χ δ b a) (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hcr : shadowCrossings p (relCoreSet b a) = ∅)
    (hdisc : ∀ i, ¬ Surface.BoundsSmoothDisk (range fun σ => p (b i (σ, 0)))) :
    Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} (p '' relCoreSet b a) := by
  have hba : IsRelBandGerm I s χ δ b a := hg.isRelBandGerm hst
  have hset : p '' relCoreSet b a =
      {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, σ, hσ, rfl⟩ := mem_relCoreSet_iff.1 hz
      exact ⟨x, σ, hσ, rfl⟩
    · rintro ⟨x, σ, hσ, rfl⟩
      exact ⟨_, mem_relCoreSet_iff.2 ⟨x, σ, hσ, rfl⟩, rfl⟩
  rw [hset]
  exact hba.isSmoothRelMulticurve_shadow hp hps hst hg.isRegularOverOn
    (fun x y σ hσ σ' hσ' h =>
      hba.sameParam_of_injOn (shadowCrossings_eq_empty_iff.1 hcr) hσ hσ' h) hdisc

end Skein.RelFibred
