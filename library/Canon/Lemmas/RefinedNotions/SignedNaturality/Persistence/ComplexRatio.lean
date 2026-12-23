/-
The ratio of two orientations of triangles is decided by the complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ReframeFamily
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FramedTriple
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.Supplements.TriangleRatio.OneFamily

/-!
# Two orientations that agree at the complex structure

A family over the triangle for the data of a triple is joined to the complex structure by its
scalings, which are families for these data too, and any representative moves along.  So two
orientations of the determinant lines over one class of triangles have at all families for the data
the ratio that they have at the complex structure.

## Main results

* `RefinedNotions.SignedNaturality.isTriangleFamily_scaledFamily`: the scalings are families.
* `RefinedNotions.SignedNaturality.isRatioAt_of_complex`: the ratio.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients Supplements.TriangleRatio
open FloerAnalysis hiding triangleStrip
open FarFloer.Signs (IsTamedTriangleFamily scalingPath scaledFamily)
open FarFloer.ContactIndependence (IsOverTriangle IsContinuousTriangleFamily triangleOperator
  triangleSections triangleStrip HasUniformStructure)

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A continuous family of representatives may be run through at another speed. -/
theorem _root_.FarFloer.ContactIndependence.IsContinuousTriangleFamily.comp {d : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {r : ℝ → StripRep d X} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x y v : X}
    (h : IsContinuousTriangleFamily r K x y v) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1))
    (hm : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    IsContinuousTriangleFamily (fun τ => r (φ τ)) (fun τ => K (φ τ)) x y v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (φ a.1, a.2))
      ((hφ.comp continuousOn_fst fun a ha => ha.1).prodMk continuousOn_snd)
      fun a ha => ⟨hm ha.1, ha.2⟩,
    h2.comp (f := fun a : ℝ × ℝ × ℝ => (φ a.1, a.2))
      ((hφ.comp continuousOn_fst fun a ha => ha.1).prodMk continuousOn_snd)
      fun a ha => ⟨hm ha.1, ha.2⟩, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_,
    fun ε hε => ?_, fun ε hε => ?_⟩
  exacts [(h3 ε hε).imp fun R hR τ hτ => hR _ (hm hτ), (h4 ε hε).imp fun R hR τ hτ => hR _ (hm hτ),
    (h5 ε hε).imp fun R hR τ hτ => hR _ (hm hτ), (h6 ε hε).imp fun R hR τ hτ => hR _ (hm hτ),
    (h7 ε hε).imp fun R hR τ hτ => hR _ (hm hτ), (h8 ε hε).imp fun R hR τ hτ => hR _ (hm hτ)]

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}
  {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T K)
include hK

/-- **The scalings in charts** are smooth in the amount of scaling and in the point. -/
theorem contDiffOn_coefficients_scaledFamily {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf01 : ∀ t, f t ∈ Icc (0 : ℝ) 1) (x₀ : SymmetricProductSpace D.Surface D.d) :
    ContDiffOn ℝ ∞ (fun b : ℝ × ℂ × (Fin D.d → ℂ) =>
        coefficients (fun _ => scaledFamily (f b.1) K b.2.1) x₀ ((0 : ℝ), b.2.2))
      (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  have hval := fun (b : ℝ × ℂ × (Fin D.d → ℂ)) (hb : b ∈ (univ : Set ℝ) ×ˢ
      (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) =>
    have hu := Stab.isUnit_scaling hdiag hg (hK.2.1 b.2.1 hb.2.1).1.2 (s := 0) ⟨le_rfl, zero_le_one⟩
      (hf01 b.1) ((extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).symm b.2.2)
    Scaling.coefficients_scaledPath (J := fun _ => K b.2.1) (ρ := fun _ _ => f b.1) x₀ (s := 0)
      hb.2.2 hu.1 hu.2
  intro b hb
  exact (ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => Scaling.scaleToI w.1 w.2)
    (f := fun b : ℝ × ℂ × (Fin D.d → ℂ) =>
      (f b.1, coefficients (fun _ => K b.2.1) x₀ ((0 : ℝ), b.2.2))) b
    (Scaling.contDiffAt_scaleToI (hval b hb).1 (hval b hb).2.1)
    ((hf.comp contDiff_fst).contDiffAt.contDiffWithinAt.prodMk
      ((contDiffOn_coefficients_family hK.1 x₀).comp contDiff_snd.contDiffOn
        (fun b hb => hb.2) b hb))).congr (fun b hb => (hval b hb).2.2) (hval b hb).2.2

/-- **The scalings of a family** for the data are families for the data, with the scaled paths at
the vertices. -/
theorem isTriangleFamily_scaledFamily {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (Scaling.scaledPath (fun _ _ => t) (P 0))
      (Scaling.scaledPath (fun _ _ => t) (P 1)) (Scaling.scaledPath (fun _ _ => t) (P 2)) T
      (scaledFamily t K) := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨-, -, h2, h3, h4⟩ := id hK
  refine ⟨Scaling.contMDiffOn_of_coefficients_param (J := scaledFamily t K) fun x₀ => ?_,
    fun z hz => ?_, fun z hz hm => ?_, fun z hz hm => ?_, fun z hz hm => ?_⟩
  · exact (contDiffOn_coefficients_scaledFamily Δ hK (f := fun _ => t) contDiff_const (fun _ => ht)
      x₀).comp (f := fun q : ℂ × (Fin D.d → ℂ) => ((0 : ℝ), q))
        (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨mem_univ _, hq⟩
  · obtain ⟨⟨hd₁, hp⟩, hd₂, -⟩ := hK.2.1 z hz
    have := Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hp (ρ := fun _ _ => t)
      contMDiffOn_const fun _ _ _ => ht
    exact ⟨⟨hd₁, this⟩, hd₂, this⟩
  exacts [funext fun q => congrArg (fun A => Scaling.scaleToI t (Scaling.modelMap A))
      (congrFun (h2 z hz hm) q),
    funext fun q => congrArg (fun A => Scaling.scaleToI t (Scaling.modelMap A))
      (congrFun (h3 z hz hm) q),
    funext fun q => congrArg (fun A => Scaling.scaleToI t (Scaling.modelMap A))
      (congrFun (h4 z hz hm) q)]

/-- Scaled by one the family is the family itself, off the vertices. -/
theorem scaledFamily_one_eq {z : ℂ} (hz : z ∈ puncturedTriangle) : scaledFamily 1 K z = K z := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  have hp := (hK.2.1 z hz).1.2
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  exact funext fun q => Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => hp.1.1 0 m0 q v)
    (Stab.isUnit_scaling hdiag hg hp m0 m0 q).1

/-- The path of scalings is a path of families for the data. -/
theorem exists_isTriangleFamily_scalingPath
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Q k)) ∧
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (Q 0) (Q 1) (Q 2) T (scalingPath K t) := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  unfold scalingPath
  split_ifs
  · exact ⟨P, hP, hK⟩
  · exact ⟨fun k => Scaling.scaledPath (fun _ _ => t) (P k), fun k =>
      Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg (hP k) contMDiffOn_const
        fun _ _ _ => ht, isTriangleFamily_scaledFamily Δ hK ht⟩

/-- **The ratio at the complex structure** is the ratio at every family for the data. -/
theorem isRatioAt_of_complex (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {sgn sgn' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      StripRep D.d (SymmetricProductSpace D.Surface D.d) → StripBorder D.d → ℤ}
    (ho : IsClassOrientation 𝒦 ψ sgn) (ho' : IsClassOrientation 𝒦 ψ sgn')
    (h𝒦 : ∀ K ∈ 𝒦, IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, scalingPath K t ∈ 𝒦) {ε : ℤˣ}
    {r₀ r : StripRep D.d (SymmetricProductSpace D.Surface D.d)}
    (hr₀ : IsOverTriangle r₀ (scaledFamily 0 K) ψ) (h₀ : IsRatioAt sgn sgn' (scaledFamily 0 K) r₀ ε)
    (hr : IsOverTriangle r K ψ) : IsRatioAt sgn sgn' K r ε := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsm : ∀ m c, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve m c (Circle.exp θ) :=
    fun m c => (D.curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  obtain ⟨F, hF⟩ := FarFloer.Signs.exists_framedTriple (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) (hsm i) (hsm j) (hsm l)
    (FarFloer.Signs.torus_inter_inter_eq_empty D.d_pos (D.no_triple_point i j l hij hjl hil))
  have hK₁ := h𝒦 K (FarFloer.Signs.scalingPath_one K ▸ hmem 1 m1)
  -- the family at the complex structure
  obtain ⟨Q, hQ, hK₀⟩ := exists_isTriangleFamily_scalingPath Δ hK hP m0
  rw [FarFloer.Signs.scalingPath_zero] at hK₀
  -- the representatives along the scalings
  have hid : ∀ {ξ : ℝ × ℝ → Fin D.d → ℂ}, (∀ p ∉ triangleStrip, ξ p = 0) → r.reframe r 0 ξ = ξ :=
    fun {ξ} hξ => funext fun p => by
      rw [FarFloer.Signs.reframe_zero_eq, FarFloer.Signs.frameChange_zero_eq]
      by_cases hp : p ∈ triangleStrip
      · exact DFunLike.congr_fun (hr.2.1 p hp).2 (ξ p)
      · simp [hξ p hp]
  have hop : ∀ ξ ∈ triangleSections D.d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      triangleOperator r K (r.reframe r 0 ξ) p = r.reframe r 0 (triangleOperator r K ξ) p :=
    fun ξ hξ p _ => by
      rw [hid hξ.1.1, hid (ξ := triangleOperator r K ξ) fun p hp => if_neg hp]
  have hs01 : ∀ t : ℝ, t.smoothTransition ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hfam := (FarFloer.Signs.isContinuousTriangleFamily_movedTriangleRep hK₁ hr hr
    (fun _ _ => rfl) hop).comp (φ := Real.smoothTransition)
      Real.smoothTransition.continuous.continuousOn fun t _ => hs01 t
  have hcont : ContinuousOn (fun t : ℝ => scalingPath K t.smoothTransition) (Icc 0 1) := by
    refine (continuousOn_familyTopology isOpen_univ fun x₀ => ?_).mono (subset_univ _)
    refine (contDiffOn_coefficients_scaledFamily Δ hK Real.smoothTransition.contDiff hs01
      x₀).congr fun b hb => ?_
    unfold scalingPath
    split
    · next h => rw [h, scaledFamily_one_eq Δ hK hb.2.1]
    · rfl
  have key := isRatioAt_iff_of_family ho ho' hF h𝒦 (ε := ε) (fun t _ => ⟨hmem _ (hs01 t),
    FarFloer.Signs.isOverTriangle_movedTriangleRep_path hK₁ hr hr (fun _ _ => rfl) hop (hs01 t)⟩)
    hcont hfam
  have e₀ := FarFloer.Signs.isOverTriangle_movedTriangleRep_path hK₁ hr hr (fun _ _ => rfl) hop m0
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, FarFloer.Signs.scalingPath_one,
    FarFloer.Signs.scalingPath_zero, FarFloer.Signs.movedTriangleRep_one] at key e₀
  refine key.1 (IsRatioAt.of_isOverTriangle Δ hij hjl hil (hQ 0) (hQ 1) (hQ 2) ho ho' hF h𝒦 ?_ hK₀
    h₀ hr₀ e₀)
  exact FarFloer.Signs.scalingPath_zero K ▸ hmem 0 m0

end RefinedNotions.SignedNaturality
