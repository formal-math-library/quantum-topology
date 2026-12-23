/-
The propagators of the pieces at a point and a seam point, as germs less smooth forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermReading
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.SideCoordinates

/-!
# The kernels of the sides

Near a seam point let a form on a piece be a multiple of the charge less its reflection in the
first point, pulled back to the piece, less another form.  In coordinates of the side it is then at
a point and a seam point a multiple of the image germ less the kernel of that other form; the side
at negative height changes the sign.  If the form vanishes on pairs of distinct seam points, so
does the other form in the coordinates, on vectors along the seam.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.legKernel_reflectedGerm`
* `QuantisationTheory.BVBFV.CrossPropagator.reflectedGerm_vanishes`
* `QuantisationTheory.BVBFV.CrossPropagator.exists_sideRest`: the two near a seam point.
-/

open Metric Set Filter Function AngularForm
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold)
open QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation (IsSeamFrame)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ} {Q P : PolarisedManifold (n + 1)}

section Reflect

variable {g : Coord N → ℝ} {U : Set (Coord (n + 2))} {G : Coord (n + 2) → Coord N} {ν : Coord N}

/-- The germ kernel changes sign under the reflection of the difference. -/
theorem germKernel_reflectPair (c : ℝ) (p : SeamPair (n + 1)) :
    (germKernel g U c G ν (reflectPair p)).compContinuousLinearMap reflectPair =
      -germKernel g U c G ν p := by
  have h : ∀ v : SeamPair (n + 1), reflectPair (reflectPair v) = v := fun v =>
    Prod.ext rfl (mirror_mirror v.2)
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [germKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply, Function.comp_def, h]
  ring

/-- A linear map fixing the seam commutes with the ends. -/
theorem seamEnds_prodMap {m : ℕ} {L : Coord (m + 1) →L[ℝ] Coord (m + 1)}
    (hL : ∀ a, L (seamInclusion a) = seamInclusion a) (v : SeamPair m) :
    seamEnds ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prodMap L v) =
      ((seamEnds v).1, L (seamEnds v).2) := by
  simp [seamEnds, hL]

end Reflect

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {t : P.M → ℝ}
  {ν : Coord N} {W : Set P.M} (hfr : IsSeamFrame A es t ν W)
  (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs : ∀ x, A.s x = 0) {y₀ : P.M}
  {ψ : Coord (n + 2) → Coord (n + 2)} {U : Set (Coord (n + 2))} (hU : IsOpen U)
  (hψ : ContDiffOn ℝ ∞ ψ U) (hinj : ∀ x ∈ U, Injective (fderiv ℝ ψ x))
  (hψt : MapsTo ψ U (interior (extChartAt (𝓡∂ (n + 2)) y₀).target))
  (hψW : MapsTo ((extChartAt (𝓡∂ (n + 2)) y₀).symm ∘ ψ) U W)
  (hℓ : ∀ x ∈ U, t ((extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ x)) = heightForm (n + 1) x)
  {G : Coord (n + 2) → Coord N}
  (hEq : EqOn G (es ∘ (extChartAt (𝓡∂ (n + 2)) y₀).symm ∘ ψ) U)
  {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector (n + 1)) S] {s₀ : S}
  {f : Q.M → P.M} {j : S → Q.M} {L : Coord (n + 2) →L[ℝ] Coord (n + 2)} {x₀ : Q.M}
  {Φ : Coord (n + 2) → Coord (n + 2)} {a₀ : SeamVector (n + 1)} {ρ : ℝ}
  (h : IsSideCoordinates f j s₀ y₀ ψ L x₀ Φ a₀ ρ)
  (hf : ContMDiff (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) ∞ f) {r : P.M → P.M}
  (hr : ContMDiffOn (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) ∞ r W) {B : Set (Coord (n + 2))}
  (hBU : B ⊆ U)
  (hmir : ∀ u ∈ B, mirror u ∈ B ∧
    MDifferentiableAt (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) r ((extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ u)) ∧
    IsLinearReading r y₀ ψ y₀ ψ mirror B u)
  {η γ : Q.PairForm (n + 1)} {σ : ℝ}

include h hf hψ hψt hU hBU hmir in
/-- **The form in the coordinates**: the charge at the two images less it at the reflected first
one, less the other form. -/
theorem chartReading_reflectedGerm {a b : Coord (n + 2)}
    (ha : a ∈ ball (seamInclusion a₀) ρ) (ha0 : 0 ≤ a 0)
    (hb : b ∈ ball (seamInclusion a₀) ρ) (hb0 : 0 ≤ b 0) (hLa : L a ∈ B) (hLb : L b ∈ B)
    (hη : η ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ a), (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ b)) =
      σ • Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (Prod.map f f) (meanPullback A A.e A.e -
          Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
            (Prod.map r id) (meanPullback A A.e A.e))
          ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ a), (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ b)) -
        γ ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ a), (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ b)))
    (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2)) :
    chartReading x₀ Φ η (a, b) v =
      σ * (chartReading y₀ ψ (meanPullback A A.e A.e) (L a, L b)
          (fun i => (L (v i).1, L (v i).2)) -
        chartReading y₀ ψ (meanPullback A A.e A.e) (mirror (L a), L b)
          (fun i => (mirror (L (v i).1), L (v i).2))) - chartReading x₀ Φ γ (a, b) v := by
  set I := 𝓡∂ (n + 2)
  set M := meanPullback A A.e A.e
  have hmd : ∀ x, MDifferentiableAt I I f x := fun x => hf.mdifferentiableAt (by simp)
  have e1 := chartReading_pullback (M - Manifold.pullback (I.prod I) (I.prod I) (Prod.map r id) M)
    (h.isLinearReading a ⟨ha, ha0⟩) (h.isLinearReading b ⟨hb, hb0⟩) (hmd _) (hmd _)
  have hid : IsLinearReading (id : P.M → P.M) y₀ ψ y₀ ψ (ContinuousLinearMap.id ℝ _) U (L b) :=
    { mem := hBU hLb
      uniqueDiff := hU.uniqueDiffWithinAt (hBU hLb)
      differentiableAt := (hψ.contDiffAt (hU.mem_nhds (hBU hLb))).differentiableAt (by simp)
      differentiableAt_image := (hψ.contDiffAt (hU.mem_nhds (hBU hLb))).differentiableAt (by simp)
      eq_on := fun z hz =>
        ⟨interior_subset (hψt hz), interior_subset (hψt hz), rfl⟩ }
  have e2 := chartReading_pullback M (hmir _ hLa).2.2 hid (hmir _ hLa).2.1 mdifferentiableAt_id
  have lin : ∀ (X : P.PairForm (n + 1)) y w, chartReading y₀ ψ (M - X) y w =
      chartReading y₀ ψ M y w - chartReading y₀ ψ X y w := fun X y w => rfl
  have e3 : chartReading x₀ Φ η (a, b) v =
      σ * chartReading x₀ Φ (Manifold.pullback (I.prod I) (I.prod I) (Prod.map f f)
        (M - Manifold.pullback (I.prod I) (I.prod I) (Prod.map r id) M)) (a, b) v -
        chartReading x₀ Φ γ (a, b) v := by
    simp only [chartReading, hη]
    rfl
  rw [e3, e1]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, lin]
  exact congrArg (fun z => σ * (chartReading y₀ ψ M (L a, L b)
    (fun i => (L (v i).1, L (v i).2)) - z) - chartReading x₀ Φ γ (a, b) v)
    (DFunLike.congr_fun e2 fun i => (L (v i).1, L (v i).2))

variable (hF : IsSeamChart G ν (heightForm (n + 1)) U) {S₀ : ℝ}
  (hsep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
    rangeProj (imageDeriv G ν b) (seamImage G ν a - seamImage G ν b) ≠ 0)
  (hS : ∀ u ∈ B, straightSign A y₀ ψ u = S₀) (hL : ∀ a, L (seamInclusion a) = seamInclusion a)

include hfr heW hs hU hψ hinj hψt hψW hℓ hEq h hf hBU hmir hsep hS hL in
/-- **The kernel of a side is a multiple of the image germ less a kernel.** -/
theorem legKernel_reflectedGerm {p : SeamPair (n + 1)}
    (hp₁ : (seamEnds p).1 ∈ ball (seamInclusion a₀) ρ)
    (hp₂ : (seamEnds p).2 ∈ ball (seamInclusion a₀) ρ) (hp0 : 0 ≤ p.2 0)
    (h₁B : (seamEnds p).1 ∈ B) (h₂B : L (seamEnds p).2 ∈ B)
    (hne : L (seamEnds p).2 ≠ (seamEnds p).1 ∧ mirror (L (seamEnds p).2) ≠ (seamEnds p).1)
    (hη : η ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ (seamEnds p).2),
        (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ (seamEnds p).1)) =
      σ • Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (Prod.map f f) (meanPullback A A.e A.e -
          Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
            (Prod.map r id) (meanPullback A A.e A.e))
          ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ (seamEnds p).2),
            (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ (seamEnds p).1)) -
        γ ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ (seamEnds p).2),
          (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ (seamEnds p).1))) :
    legKernel (chartReading x₀ Φ η) p =
      (σ * ((-1) ^ n * 2⁻¹)) • (germKernel A.g U S₀ G ν
          ((ContinuousLinearMap.id ℝ _).prodMap L p)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ _).prodMap L) - legKernel (chartReading x₀ Φ γ) p := by
  set q := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).prodMap L p
  set M := meanPullback A A.e A.e
  have hq : seamEnds q = ((seamEnds p).1, L (seamEnds p).2) := seamEnds_prodMap hL p
  have hRq : seamEnds (reflectPair q) = ((seamEnds p).1, mirror (L (seamEnds p).2)) := by
    rw [reflectPair, seamEnds_prodMap (fun a => mirror_eq_self (seamInclusion_zero a)), hq]
  have hL₁ : L (seamEnds p).1 = (seamEnds p).1 := by
    simp [seamEnds, hL]
  have hpair : ∀ s, (seamEnds s).1 ∈ B → (seamEnds s).2 ∈ B → (seamEnds s).2 ≠ (seamEnds s).1 →
      legKernel (chartReading y₀ ψ M) s = ((-1) ^ n * 2⁻¹ : ℝ) • germPair A.g U S₀ G ν s :=
    fun s h1 h2 h3 => legKernel_meanPullback hfr heW hs hU hψ hinj hψt hψW hℓ hEq (hBU h1) (hBU h2)
      (hsep _ h1 _ h2 h3.symm) (hsep _ h2 _ h1 h3) (hS _ h1) (hS _ h2)
  have k1 := hpair q (by rw [hq]; exact h₁B) (by rw [hq]; exact h₂B) (by rw [hq]; exact hne.1)
  have k2 := hpair (reflectPair q) (by rw [hRq]; exact h₁B)
    (by rw [hRq]; exact (hmir _ h₂B).1) (by rw [hRq]; exact hne.2)
  refine ContinuousAlternatingMap.ext fun v => ?_
  set w : Fin (n + 1) → SeamPair (n + 1) := fun i =>
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).prodMap L (v i)
  have a1 := DFunLike.congr_fun k1 w
  have a2 := DFunLike.congr_fun k2 fun i => reflectPair (w i)
  have hw : ∀ i, seamEnds (w i) = ((seamEnds (v i)).1, L (seamEnds (v i)).2) := fun i =>
    seamEnds_prodMap hL _
  have hRw : ∀ i, seamEnds (reflectPair (w i)) =
      ((seamEnds (v i)).1, mirror (L (seamEnds (v i)).2)) := fun i => by
    rw [reflectPair, seamEnds_prodMap (fun a => mirror_eq_self (seamInclusion_zero a)), hw]
  have hL₁v : ∀ i, L (seamEnds (v i)).1 = (seamEnds (v i)).1 := fun i => by simp [seamEnds, hL]
  simp only [legKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    hq, hRq, hw, hRw, Prod.swap_prod_mk] at a1 a2
  simp only [legKernel, germKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [show (seamEnds p).swap = ((seamEnds p).2, (seamEnds p).1) from rfl,
    chartReading_reflectedGerm hU hψ hψt h hf hBU hmir hp₂
      (by simpa [seamEnds] using hp0) hp₁ (by simp [seamEnds]) h₂B (by rwa [hL₁]) hη,
    hL₁]
  simp only [hL₁v]
  rw [a1, a2]
  ring

include hU hψ hψt h hf hBU hmir hL in
/-- **On two seam points and vectors along the seam the other form vanishes** with the form. -/
theorem reflectedGerm_vanishes {a b : Coord (n + 2)} (ha : a ∈ ball (seamInclusion a₀) ρ)
    (hb : b ∈ ball (seamInclusion a₀) ρ) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haB : a ∈ B) (hbB : b ∈ B)
    (hη : η ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ a), (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ b)) =
      σ • Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (Prod.map f f) (meanPullback A A.e A.e -
          Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
            (Prod.map r id) (meanPullback A A.e A.e))
          ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ a), (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ b)) -
        γ ((extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ a), (extChartAt (𝓡∂ (n + 2)) x₀).symm (Φ b)))
    (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2))
    (hv : ∀ i, (v i).1 0 = 0 ∧ (v i).2 0 = 0) (h0 : chartReading x₀ Φ η (a, b) v = 0) :
    chartReading x₀ Φ γ (a, b) v = 0 := by
  have hfix : ∀ z : Coord (n + 2), z 0 = 0 → L z = z ∧ mirror z = z := fun z hz => by
    refine ⟨?_, mirror_eq_self hz⟩
    have hz' := eq_height_add_horizontal z
    rw [hz, zero_smul, zero_add] at hz'
    rw [hz', hL]
  rw [chartReading_reflectedGerm hU hψ hψt h hf hBU hmir ha ha0.ge hb hb0.ge
    (by rwa [(hfix a ha0).1]) (by rwa [(hfix b hb0).1]) hη] at h0
  simp only [fun i => (hfix _ (hv i).1).1, fun i => (hfix _ (hv i).2).1,
    fun i => (hfix _ (hv i).1).2, (hfix a ha0).1, (hfix b hb0).1, (hfix a ha0).2, sub_self,
    mul_zero, zero_sub, neg_eq_zero] at h0
  exact h0

variable [IsManifold (𝓡 (n + 1)) ∞ S]

omit hfr heW hs in
/-- A form vanishing on pairs of distinct seam points vanishes there in the coordinates. -/
theorem chartReading_seamPair_eq_zero
    (h : IsSideCoordinates f j s₀ y₀ ψ L x₀ Φ a₀ ρ)
    (hj : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 2)) ∞ j)
    (hη₀ : ∀ s s', s ≠ s' → Manifold.pullback ((𝓡 (n + 1)).prod (𝓡 (n + 1)))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Prod.map j j : S × S → Q.M × Q.M) η (s, s') = 0)
    {a b : Coord (n + 2)} (ha : a ∈ ball (seamInclusion a₀) ρ)
    (hb : b ∈ ball (seamInclusion a₀) ρ) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hab : a ≠ b)
    (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2)) (hv : ∀ i, (v i).1 0 = 0 ∧ (v i).2 0 = 0) :
    chartReading x₀ Φ η (a, b) v = 0 := by
  set e₀ := extChartAt (𝓡 (n + 1)) s₀
  have hz : ∀ z : Coord (n + 2), z 0 = 0 → seamInclusion (horizontal z) = z := fun z hz => by
    have h' := eq_height_add_horizontal z
    rw [hz, zero_smul, zero_add] at h'
    exact h'.symm
  have hmem : ∀ {z : Coord (n + 2)}, z ∈ ball (seamInclusion a₀) ρ → z 0 = 0 →
      horizontal z ∈ ball a₀ ρ := fun {z} hz' hz0 => by
    rw [mem_ball, dist_eq_norm, ← norm_seamInclusion, map_sub, hz z hz0, ← dist_eq_norm]
    exact hz'
  have hne : e₀.symm (horizontal a) ≠ e₀.symm (horizontal b) := fun he => hab <| by
    rw [← hz a ha0, ← hz b hb0,
      e₀.symm.injOn (h.param_mem _ (hmem ha ha0)) (h.param_mem _ (hmem hb hb0)) he]
  have hpull := Manifold.pullback_apply
    (I := (𝓡 (n + 1)).prod (𝓡 (n + 1))) (I' := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
    (Prod.map j j : S × S → Q.M × Q.M) η (e₀.symm (horizontal a), e₀.symm (horizontal b))
    fun i => (tangentCoordChange (𝓡 (n + 1)) s₀ (e₀.symm (horizontal a))
        (e₀.symm (horizontal a)) (horizontal (v i).1),
      tangentCoordChange (𝓡 (n + 1)) s₀ (e₀.symm (horizontal b))
        (e₀.symm (horizontal b)) (horizontal (v i).2))
  rw [hη₀ _ _ hne, mfderiv_prodMap (hj.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp))] at hpull
  refine Eq.trans ?_ hpull.symm
  have hTa := fun w => h.collarTangent_seamInclusion hj (hmem ha ha0) w
  have hTb := fun w => h.collarTangent_seamInclusion hj (hmem hb hb0) w
  rw [hz a ha0] at hTa
  rw [hz b hb0] at hTb
  simp only [chartReading]
  exact congrArg₂ (fun (q : Q.M × Q.M) (w : Fin (n + 1) → Coord (n + 2) × Coord (n + 2)) =>
    (show (Coord (n + 2) × Coord (n + 2)) [⋀^Fin (n + 1)]→L[ℝ] ℝ from η q) w)
    (Prod.ext (h.seam a ha ha0) (h.seam b hb hb0))
    (funext fun i => Prod.ext
      (show collarTangent x₀ Φ a (v i).1 = _ by
        rw [← hz _ (hv i).1, hTa, horizontal_seamInclusion]
        rfl)
      (show collarTangent x₀ Φ b (v i).2 = _ by
        rw [← hz _ (hv i).2, hTb, horizontal_seamInclusion]
        rfl))

include hfr heW hs hU hψ hinj hψt hψW hℓ hEq h hf hBU hmir hsep hS hL in
/-- **Near a seam point** the form is a multiple of the germ less a smooth kernel vanishing on the
seam. -/
theorem exists_sideRest (hj : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 2)) ∞ j)
    (hB : B ∈ 𝓝 (seamInclusion a₀)) (hLi : Injective L)
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) γ)
    (hη₀ : ∀ s s', s ≠ s' → Manifold.pullback ((𝓡 (n + 1)).prod (𝓡 (n + 1)))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Prod.map j j : S × S → Q.M × Q.M) η (s, s') = 0)
    (hη : ∀ᶠ q in 𝓝 (j ((extChartAt (𝓡 (n + 1)) s₀).symm a₀),
      j ((extChartAt (𝓡 (n + 1)) s₀).symm a₀)),
      η q = σ • Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Prod.map f f) (meanPullback A A.e A.e -
          Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
            (Prod.map r id) (meanPullback A A.e A.e)) q - γ q) :
    ∃ ε, 0 < ε ∧ ε < ρ ∧
      ContDiffOn ℝ ∞ (chartReading x₀ Φ γ)
        ((closedBall (seamInclusion a₀) ε ∩ {z | 0 ≤ z 0}) ×ˢ
          (closedBall (seamInclusion a₀) ε ∩ {z | 0 ≤ z 0})) ∧
      (∀ a ∈ closedBall (seamInclusion a₀) ε, ∀ b ∈ closedBall (seamInclusion a₀) ε,
        a 0 = 0 → b 0 = 0 → ∀ v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2),
          (∀ i, (v i).1 0 = 0 ∧ (v i).2 0 = 0) → chartReading x₀ Φ γ (a, b) v = 0) ∧
      ∀ p : SeamPair (n + 1), (seamEnds p).1 ∈ closedBall (seamInclusion a₀) ε →
        (seamEnds p).2 ∈ closedBall (seamInclusion a₀) ε → 0 ≤ p.2 0 → p.2 ≠ 0 →
        legKernel (chartReading x₀ Φ η) p =
          (σ * ((-1) ^ n * 2⁻¹)) • (germKernel A.g U S₀ G ν
              ((ContinuousLinearMap.id ℝ _).prodMap L p)).compContinuousLinearMap
            ((ContinuousLinearMap.id ℝ _).prodMap L) - legKernel (chartReading x₀ Φ γ) p := by
  set I := 𝓡∂ (n + 2)
  set e := extChartAt I x₀
  set w := seamInclusion a₀
  set H : Set (Coord (n + 2)) := ball w ρ ∩ {z | 0 ≤ z 0}
  set φ : Coord (n + 2) → Q.M := fun u => e.symm (Φ u)
  have hwH : w ∈ H := ⟨mem_ball_self h.pos, (seamInclusion_zero a₀).ge⟩
  have hΦt : MapsTo Φ H e.target := fun u hu => ((h.isLinearReading u hu).eq_on u hu).1
  have hφ : ContinuousOn φ H := (continuousOn_extChartAt_symm x₀).comp
    (h.contDiffOn.continuousOn.mono inter_subset_left) hΦt
  have hφw : φ w = j ((extChartAt (𝓡 (n + 1)) s₀).symm a₀) := by
    have h' := h.seam w hwH.1 (seamInclusion_zero a₀)
    rwa [horizontal_seamInclusion] at h'
  have hgood : ∀ᶠ y in 𝓝[H ×ˢ H] (w, w), η (φ y.1, φ y.2) =
      σ • Manifold.pullback (I.prod I) (I.prod I) (Prod.map f f) (meanPullback A A.e A.e -
        Manifold.pullback (I.prod I) (I.prod I) (Prod.map r id) (meanPullback A A.e A.e))
        (φ y.1, φ y.2) - γ (φ y.1, φ y.2) := by
    have hc := ((hφ.comp continuousOn_fst fun y (hy : y ∈ H ×ˢ H) => hy.1).prodMk
      (hφ.comp continuousOn_snd fun y (hy : y ∈ H ×ˢ H) => hy.2)) (w, w) ⟨hwH, hwH⟩
    rw [← hφw] at hη
    exact hc.tendsto.eventually hη
  have hBL : ∀ᶠ u in 𝓝 w, u ∈ B ∧ L u ∈ B := by
    refine Filter.Eventually.and hB ?_
    have h' := L.continuous.continuousAt (x := w)
    exact h'.preimage_mem_nhds (by rwa [show L w = w from hL a₀])
  obtain ⟨δ, hδ, hδe⟩ := Metric.mem_nhdsWithin_iff.1 hgood
  obtain ⟨δ', hδ', hδB⟩ := Metric.eventually_nhds_iff_ball.1 hBL
  set ε₁ := min ρ (min δ δ')
  have hε₁ : 0 < ε₁ := lt_min h.pos (lt_min hδ hδ')
  have hgerm : ∀ a b : Coord (n + 2), a ∈ ball w ε₁ → 0 ≤ a 0 → b ∈ ball w ε₁ → 0 ≤ b 0 →
      η (φ a, φ b) = σ • Manifold.pullback (I.prod I) (I.prod I) (Prod.map f f)
        (meanPullback A A.e A.e - Manifold.pullback (I.prod I) (I.prod I) (Prod.map r id)
          (meanPullback A A.e A.e)) (φ a, φ b) - γ (φ a, φ b) := fun a b ha ha0 hb hb0 => by
    have hd : ε₁ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have hr' : ε₁ ≤ ρ := min_le_left _ _
    have hab : (a, b) ∈ ball (w, w) δ := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt ((mem_ball.1 ha).trans_le hd) ((mem_ball.1 hb).trans_le hd)
    exact hδe ⟨hab, ⟨ball_subset_ball hr' ha, ha0⟩, ball_subset_ball hr' hb, hb0⟩
  have hsub : ∀ u ∈ ball w ε₁, u ∈ ball w ρ ∧ u ∈ B ∧ L u ∈ B := fun u hu =>
    ⟨ball_subset_ball (min_le_left _ _) hu,
      hδB u (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu)⟩
  have hsmooth : ContDiffOn ℝ ∞ (chartReading x₀ Φ γ) (H ×ˢ H) :=
    contDiffOn_chartReading hγ isOpen_ball h.contDiffOn inter_subset_left hΦt
  have hoff : ∀ a ∈ ball w ε₁, ∀ b ∈ ball w ε₁, a 0 = 0 → b 0 = 0 → a ≠ b →
      ∀ v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2),
        (∀ i, (v i).1 0 = 0 ∧ (v i).2 0 = 0) → chartReading x₀ Φ γ (a, b) v = 0 :=
    fun a ha b hb ha0 hb0 hab v hv =>
      reflectedGerm_vanishes hU hψ hψt h hf hBU hmir hL (hsub a ha).1 (hsub b hb).1 ha0 hb0
        (hsub a ha).2.1 (hsub b hb).2.1 (hgerm a b ha ha0.ge hb hb0.ge) v hv
        (chartReading_seamPair_eq_zero h hj hη₀ (hsub a ha).1 (hsub b hb).1 ha0 hb0 hab v hv)
  refine ⟨ε₁ / 2, half_pos hε₁, lt_of_lt_of_le (half_lt_self hε₁) (min_le_left _ _),
    hsmooth.mono (prod_mono (inter_subset_inter_left _
      ((closedBall_subset_ball (half_lt_self hε₁)).trans (ball_subset_ball (min_le_left _ _))))
      (inter_subset_inter_left _ ((closedBall_subset_ball (half_lt_self hε₁)).trans
        (ball_subset_ball (min_le_left _ _))))),
    fun a ha b hb ha0 hb0 v hv => ?_, fun p h1 h2 h0 hp => ?_⟩
  · have hb1 := closedBall_subset_ball (half_lt_self hε₁) hb
    have ha1 := closedBall_subset_ball (half_lt_self hε₁) ha
    by_cases hab : a = b
    swap
    · exact hoff a ha1 b hb1 ha0 hb0 hab v hv
    -- on the diagonal by continuity along the seam
    set d : Coord (n + 2) := seamInclusion (EuclideanSpace.single (0 : Fin (n + 1)) 1)
    have hd : d ≠ 0 := fun h' => by
      have h'' := congrArg horizontal h'
      rw [horizontal_seamInclusion, map_zero] at h''
      simpa using congrArg (fun x : SeamVector (n + 1) => x 0) h''
    have hd0 : d 0 = 0 := seamInclusion_zero _
    have htend : Tendsto (fun τ : ℝ => (a, b + τ • d)) (𝓝[≠] 0) (𝓝 (a, b)) := by
      have hc : Continuous fun τ : ℝ => (a, b + τ • d) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ τ : ℝ in 𝓝[≠] 0, b + τ • d ∈ ball w ε₁ ∧ τ ≠ 0 := by
      have hc : Continuous fun τ : ℝ => b + τ • d := by fun_prop
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (t := ball w ε₁) (by simpa using isOpen_ball.mem_nhds hb1)), self_mem_nhdsWithin]
        with τ h1 h2
      exact ⟨h1, h2⟩
    have hz : ∀ᶠ τ : ℝ in 𝓝[≠] 0, chartReading x₀ Φ γ (a, b + τ • d) v = 0 := by
      filter_upwards [hev] with τ hτ
      refine hoff a ha1 _ hτ.1 ha0 (by simp [hb0, hd0]) (fun h' => hτ.2 ?_) v hv
      rw [hab] at h'
      exact (smul_eq_zero.1 (left_eq_add.1 h')).resolve_right hd
    have hmem : (a, b) ∈ H ×ˢ H := ⟨⟨(hsub a ha1).1, ha0.ge⟩, ⟨(hsub b hb1).1, hb0.ge⟩⟩
    have hlim : Tendsto (fun τ : ℝ => chartReading x₀ Φ γ (a, b + τ • d) v) (𝓝[≠] 0)
        (𝓝 (chartReading x₀ Φ γ (a, b) v)) :=
      (ContinuousAlternatingMap.apply ℝ (Coord (n + 2) × Coord (n + 2)) ℝ v).continuous.tendsto _
        |>.comp ((hsmooth.continuousOn _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htend, by
          filter_upwards [hev] with τ hτ
          exact ⟨hmem.1, (hsub _ hτ.1).1, by simp [hb0, hd0]⟩⟩))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hz.mono fun τ hτ => hτ.symm))
  · have h1' := closedBall_subset_ball (half_lt_self hε₁) h1
    have h2' := closedBall_subset_ball (half_lt_self hε₁) h2
    have hne : (seamEnds p).2 ≠ (seamEnds p).1 := fun h' => hp <| by
      simpa [seamEnds] using h'
    refine legKernel_reflectedGerm hfr heW hs hU hψ hinj hψt hψW hℓ hEq h hf hBU hmir hsep hS hL
      (hsub _ h1').1 (hsub _ h2').1 h0 (hsub _ h1').2.1 (hsub _ h2').2.2 ⟨fun h' => hne ?_,
        fun h' => hne ?_⟩ (hgerm _ _ h2' (by simpa [seamEnds] using h0) h1' (by simp [seamEnds]))
    · refine hLi (h'.trans ?_)
      simp [seamEnds, hL]
    · refine hLi ?_
      rw [show L (seamEnds p).1 = (seamEnds p).1 by simp [seamEnds, hL],
        ← mirror_mirror (L (seamEnds p).2), h']
      exact mirror_eq_self (by simp [seamEnds])

end QuantisationTheory.BVBFV.CrossPropagator

end
