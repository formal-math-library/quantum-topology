/-
The absolute signs of discs under diffeomorphisms of symmetric products.
-/
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FurtherTheory.FloerNaturality.InducedDiffeo
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns

/-!
# Absolute signs of discs that are carried

A diffeomorphism carries the symmetric product of one surface to that of another with the tori of
two families of circles.  Where the absolute orientations agree at one representative of a class for
the complex structure of the second surface, each disc of this class has the sign of its image, for
all paths of the data of the second surface.

## Main results

* `RefinedNotions.SignedNaturality.diskSign_discOrientation_pullbackPath`: the signs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.Orientation FarFloer.Signs FarFloer.Sutured

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {D : PointedDiagram} (A : AnalyticData D) {a b : Fin D.d → Circle → S} (ha : IsSmoothFamily a)
  (hb : IsSmoothFamily b) (hab : Crosses a b) (hl : IsSmoothFamily D.lower)
  (hu : IsSmoothFamily D.upper) (hlu : Crosses D.lower D.upper)
  {Φ : SymmetricProductSpace S D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace D.Surface D.d}
  (hα : Φ '' torus (range ∘ a) = torus (range ∘ D.lower))
  (hβ : Φ '' torus (range ∘ b) = torus (range ∘ D.upper))
  (ht : ∀ K, A.IsPath K → IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) (pullbackPath Φ K))
  {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {x' y' : D.Generator} (hx : Φ x = x'.1)
  (hy : Φ y = y'.1)
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S D.d) y}
include ht

/-- **The signs of the images of discs.**  Let the paths of the data, carried back, be tamed.  Where
the absolute orientations agree at one representative of the class for the complex structure, each
disc of the class has the sign of its image. -/
theorem diskSign_discOrientation_pullbackPath {q : StripRep D.d (SymmetricProductSpace S D.d)}
    {β : StripBorder D.d} (hq : q.IsOver φ)
    (hβq : β.IsFraming (q.operator (pullbackPath Φ (complexPath D.d _))) (stripSections D.d)
      (stripTargets D.d) (stripForms D.d))
    (h : (discOrientation hl hu hlu).sign (x := x') (y := y') (classImage hα hβ hx hy φ)
        (complexPath D.d _) (pushRep Φ q) β =
      (discOrientation ha hb hab).sign φ (pullbackPath Φ (complexPath D.d _)) q β)
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hK : A.IsPath K)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S D.d)) :
    (discOrientation hl hu hlu).diskSign (x := x') (y := y') K (classImage hα hβ hx hy φ)
        (compEquiv Φ '' O) =
      (discOrientation ha hb hab).diskSign (pullbackPath Φ K) φ O := by
  obtain rfl : x' = intersectionImage hα hβ x := Subtype.ext hx.symm
  obtain rfl : y' = intersectionImage hα hβ y := Subtype.ext hy.symm
  have hinv (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
      pullbackPath Φ.symm (pullbackPath Φ K) = K :=
    FurtherTheory.FloerNaturality.transport_pullbackPath K
  have hi (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace S D.d)) :
      Intertwines Φ J (pullbackPath Φ.symm J) := (intertwines_pullbackPath Φ.symm J).symm
  -- the paths of the data, carried back
  let 𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace S D.d)) :=
    pullbackPath Φ '' {K | A.IsPath K}
  have h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J := by
    rintro _ ⟨K, hK, rfl⟩
    exact ht K hK
  have hP : MapsTo (pullbackPath Φ.symm) 𝒥 {K | IsTamedPath (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) K} := by
    rintro _ ⟨K, hK, rfl⟩
    rw [hinv]
    exact isTamedPath_of_isPath hK
  have hc : ContinuousOn (pullbackPath Φ.symm) 𝒥 := fun J hJ =>
    (tendsto_pullbackPath Φ.symm (h𝒥 J hJ).1).mono_left (nhdsWithin_mono _ fun J hJ => (h𝒥 J hJ).1)
  have hjoin : ∀ J₀ ∈ 𝒥, ∀ J₁ ∈ 𝒥, ∃ J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace S D.d),
      (∀ τ ∈ Icc (0 : ℝ) 1, J τ ∈ 𝒥) ∧ ContinuousOn J (Icc 0 1) ∧ J 0 = J₀ ∧ J 1 = J₁ := by
    rintro _ ⟨K₀, h₀, rfl⟩ _ ⟨K₁, h₁, rfl⟩
    obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
    let L (τ : ℝ) : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
      K (2 * τ - 1)
    have hL : ContinuousOn L (Icc 0 1) := (continuousOn_smoothFamily isOpen_univ hKs).comp
      (f := fun τ : ℝ => 2 * τ - 1) (by fun_prop) (mapsTo_univ _ _)
    exact ⟨fun τ => pullbackPath Φ (L τ), fun τ _ => mem_image_of_mem _ (hK _), fun τ hτ =>
      (tendsto_pullbackPath Φ (hK _).1).comp (tendsto_nhdsWithin_iff.2 ⟨hL τ hτ,
        Filter.Eventually.of_forall fun _ => (hK _).1⟩), congrArg _ (hK0 _ (by norm_num)),
      congrArg _ (hK1 _ (by norm_num))⟩
  let o := restrictPaths (discOrientation ha hb hab) h𝒥
  let o' := pullbackOrientation hα hβ hP hc (fun J _ => hi J) (discOrientation hl hu hlu)
  have hJ₀ : pullbackPath Φ (complexPath D.d _) ∈ 𝒥 :=
    mem_image_of_mem _ A.toNearlySymmetricData.isPath_complexStructurePath
  obtain ⟨ε, hε⟩ := exists_hasSignRatio
    (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2)
    (hasTransports_of_tamed (extendsLocally_discFrames ha hb hab) h𝒥) (fun J hJ => (h𝒥 J hJ).1)
    hjoin o o' φ
  have hsign : o'.sign φ (pullbackPath Φ (complexPath D.d _)) q β =
      o.sign φ (pullbackPath Φ (complexPath D.d _)) q β :=
    (congrArg (fun J => (discOrientation hl hu hlu).sign (x := intersectionImage hα hβ x)
      (y := intersectionImage hα hβ y) (classImage hα hβ rfl rfl φ) J (pushRep Φ q) β)
        (hinv _)).trans h
  have h1 : IsRatioAt o o' φ (pullbackPath Φ (complexPath D.d _)) q 1 :=
    isRatioAt_of_framing hJ₀ hq hβq (by rw [hsign, Units.val_one, one_mul])
  obtain rfl := (hε _ q hJ₀ hq).unique h1 hJ₀ hq hβq
  have hJ : pullbackPath Φ K ∈ 𝒥 := mem_image_of_mem _ hK
  have h2 : o'.diskSign (pullbackPath Φ K) φ O =
      (discOrientation ha hb hab).diskSign (pullbackPath Φ K) φ O :=
    diskSign_eq_of_sign_eq (o := discOrientation ha hb hab) (o' := o') (ht K hK) hJ
      (fun r β hr hβ => (hε _ r hJ hr β hβ).trans (one_mul _)) O
  have h3 (n : ℤ) := hasDiskSign_pullback_iff (φ := φ) (O := O) (ε := n) hα hβ hP hc
    (fun J _ => hi J) (discOrientation hl hu hlu) hJ
  simp only [hinv] at h3
  classical
  exact (if_congr (h3 1).symm rfl (if_congr (h3 (-1)).symm rfl rfl)).trans h2

end RefinedNotions.SignedNaturality
