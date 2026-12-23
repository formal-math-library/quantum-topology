/-
The squashed reading of the differential of the rest.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.AbsoluteReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandSquashed
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerCharts
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.LeafBounds
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.StrataProduct

/-!
# The squashed reading of the differential of the rest

Near every pair of seam points, equal or not, the differential of the rest is read by the two feet
in charts and the coordinates of the leaves at them, and by the two squashed heights: the kernel
as a combination of products of the readings of the leaves, one height for each, the smooth forms
as a smooth form of the heights and their absolute values.  Each summand is regular along the
strata, of less than half the orders.

## Main results

* `heightWedge_compContinuousLinearMap_apply`, `IsSeamCollar.pullback_leaf_eq`
* `IsSeamCollar.absolutePullback_sub_fst`, `IsSeamCollar.exists_signFamily_reading`
* `IsSeamCollar.chartReading_leafKernel_eq`
* `IsSeamCollar.exists_hasSquashedReading_restDifferential`
-/

open Set Filter Function Manifold Module
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.ClusterLimit
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- The product in two heights, pulled back, is the product of the factors pulled back. -/
theorem heightWedge_compContinuousLinearMap_apply {X Y₁ Y₂ Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂]
    [NormedSpace ℝ Y₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p q m : ℕ} (h : p + q = m)
    (π₁ : X →L[ℝ] Y₁) (π₂ : X →L[ℝ] Y₂)
    (F₁ : Y₁ × (Unit → ℝ) → (Y₁ × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)
    (F₂ : Y₂ × (Unit → ℝ) → (Y₂ × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ) (x : X × (Fin 2 → ℝ))
    (L : Z →L[ℝ] X × (Fin 2 → ℝ)) (v : Fin m → Z) :
    (heightWedge h π₁ π₂ F₁ F₂ x).compContinuousLinearMap L v =
      wedgeAt ((linearPullback (restrictMap π₁ fun _ : Unit => (0 : Fin 2)) F₁
          x).compContinuousLinearMap L)
        ((linearPullback (restrictMap π₂ fun _ : Unit => (1 : Fin 2)) F₂
          x).compContinuousLinearMap L) (v ∘ Fin.cast h) := by
  subst h
  rw [WedgeAlgebra.wedgeAt_compContinuousLinearMap]
  rfl

section Leaf

variable {n q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [CompactSpace S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {seam : S → M} {V : Set M} {B : S × ℝ → M}
  {p : M → S} {t : M → ℝ} {δ : ℝ}

omit [IsManifold (𝓡 n) ∞ S] [CompactSpace S] in
/-- **A leaf at moving foot and height** is the pull-back of its reading by any map to more
coordinates and heights which projects to them. -/
theorem IsSeamCollar.pullback_leaf_eq (h : IsSeamCollar (k := n) seam V B p t δ) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : (x : M) → TangentSpace (𝓡∂ (n + 1)) x
      [⋀^Fin q]→L[ℝ] ℝ} {φ : S → Y} {O : Set S} {d : ℝ}
    {F : Y × (Unit → ℝ) → (Y × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ} (hO : IsOpen O)
    (hφ : ContMDiffOn (𝓡 n) 𝓘(ℝ, Y) ∞ φ O)
    (hread : ∀ y ∈ V ∩ p ⁻¹' O, |t y| < d → R y = Manifold.pullback (𝓡∂ (n + 1))
      𝓘(ℝ, Y × (Unit → ℝ)) (fun y => (φ (p y), fun _ : Unit => t y)) F y)
    {Z G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {feet : Z → S} {σ : Z → ℝ} {g : Z → G} {L : G →L[ℝ] Y × (Unit → ℝ)}
    {z : Z} (hfeet : MDifferentiableAt 𝓘(ℝ, Z) (𝓡 n) feet z) (hσ : DifferentiableAt ℝ σ z)
    (hg : DifferentiableAt ℝ g z) (hfO : feet z ∈ O) (hσd : |σ z| < d) (hσδ : |σ z| < δ)
    (hL : (fun y => L (g y)) =ᶠ[𝓝 z] fun y => (φ (feet y), fun _ : Unit => σ y)) :
    (show Z [⋀^Fin q]→L[ℝ] ℝ from
      Manifold.pullback 𝓘(ℝ, Z) (𝓡∂ (n + 1)) (fun y => B (feet y, σ y)) R z) =
      (linearPullback L F (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
  set b : Z → M := fun y => B (feet y, σ y)
  have hmem : σ z ∈ Ioo (-δ) δ := abs_lt.1 hσδ
  obtain ⟨hbV, hbp, hbt⟩ := h.param_mem (feet z, σ z) ⟨trivial, hmem⟩
  have hbd : MDifferentiableAt 𝓘(ℝ, Z) (𝓡∂ (n + 1)) b z :=
    ((h.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨trivial, hmem⟩)).mdifferentiableAt (by simp)).comp z (hfeet.prodMk hσ.mdifferentiableAt)
  have hcoord : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, Y × (Unit → ℝ))
      (fun y => (φ (p y), fun _ : Unit => t y)) (b z) :=
    MDifferentiableAt.prodMk_space
      (((hφ.contMDiffAt (hO.mem_nhds (show p (b z) ∈ O by rwa [hbp]))).comp (b z)
          (h.contMDiffOn_retraction.contMDiffAt (h.isOpen.mem_nhds hbV))).mdifferentiableAt
            (by simp))
      ((contMDiffAt_pi_space.2 fun _ => h.contMDiff_height (b z)).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
  have hev : (fun y => (φ (p (b y)), fun _ : Unit => t (b y))) =ᶠ[𝓝 z] fun y => L (g y) := by
    filter_upwards [hσ.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hmem), hL] with y hy hy'
    obtain ⟨-, h1, h2⟩ := h.param_mem (feet y, σ y) ⟨trivial, hy⟩
    rw [hy']
    exact Prod.ext (congrArg φ h1) (funext fun _ => h2)
  refine ((Manifold.pullback_apply_congr (I := 𝓘(ℝ, Z)) (f := b) (hread (b z)
      ⟨hbV, show p (b z) ∈ O by rwa [hbp]⟩ (by rw [hbt]; exact hσd))).trans
      (pullback_pullback_at (g := b) (h := fun y => (φ (p y), fun _ : Unit => t y))
        hcoord hbd F)).trans ?_
  refine (Manifold.pullback_eq_of_eventuallyEq F hev).trans
    (ContinuousAlternatingMap.ext fun v => ?_)
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_eq_fderiv, fderiv_fun_comp z L.differentiableAt hg, L.fderiv]
  rfl

end Leaf

variable {n : ℕ} {P : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] [CompactSpace S]
  {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ} {δ : ℝ}
  {ι : Type*} [Fintype ι] {deg : ι → ℕ} (hdeg : ∀ r, deg r ≤ n + 1)
  {χ : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ}
  {χ' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ}
  (hχ : ∀ r, IsHalfRegularLeaf V p t (χ r)) (hχ' : ∀ r, IsHalfRegularLeaf V p t (χ' r))
  (h : IsSeamCollar (k := n) seam V B p t δ)
  {T : P.PairForm (n + 1)}
  {G : (x : (P.M × P.M) × (ℝ × ℝ)) → TangentSpace
    (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ}

omit [IsManifold (𝓡 n) ∞ S] [CompactSpace S] in
include h in
/-- A form at the absolute heights with a form of pairs taken away. -/
theorem IsSeamCollar.absolutePullback_sub_fst
    (G : (x : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x
      [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (T : P.PairForm (n + 1)) :
    absolutePullback t
        (G - Manifold.pullback (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Prod.fst T) =
      absolutePullback t G - T := by
  funext y
  set T' := Manifold.pullback (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.fst : (P.M × P.M) × (ℝ × ℝ) → P.M × P.M) T
  have hfst : absolutePullback t T' y = T y := by
    rw [absolutePullback_eq_signedPullback h.contMDiff_height _ y
      (SignType.sign (t y.1), SignType.sign (t y.2)) rfl rfl]
    refine (pullback_pullback_at (h := Prod.fst)
      (contMDiffAt_fst.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
      (((contMDiff_id.prodMk ((contMDiff_const.mul
        (h.contMDiff_height.comp contMDiff_fst)).prodMk_space (contMDiff_const.mul
          (h.contMDiff_height.comp contMDiff_snd)))) y).mdifferentiableAt
            (show (∞ : WithTop ℕ∞) ≠ 0 by simp)) T).trans ?_
    exact Manifold.pullback_id_at T y
  rw [show absolutePullback t (G - T') y = absolutePullback t G y - absolutePullback t T' y from
    ContinuousAlternatingMap.ext fun v => rfl, hfst]
  rfl

omit [CompactSpace S] in
include h in
/-- **A smooth form at the absolute heights** is read near the feet by any coordinates over them
and the squashed heights, as a smooth form of the heights and their absolute values. -/
theorem IsSeamCollar.exists_signFamily_reading
    {K : (x : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x
      [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    {Ω : Set ((P.M × P.M) × (ℝ × ℝ))} (hΩ : IsOpen Ω)
    (hmem : ∀ s s', ((seam s, seam s'), ((0 : ℝ), (0 : ℝ))) ∈ Ω)
    (hKs : Manifold.IsSmoothFormOn (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) Ω K)
    (s s' : S)
    {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) s).target ×ˢ (extChartAt (𝓡 n) s').target) :
    ∃ u : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)), IsOpen u ∧ x ∈ u ∧
      u ⊆ (extChartAt (𝓡 n) s).target ×ˢ (extChartAt (𝓡 n) s').target ∧ ∃ η > (0 : ℝ),
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
        (π₀ : X →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) {U₀ : Set X},
        IsOpen U₀ → MapsTo π₀ U₀ u →
        ∃ J : X × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →
            (X × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) [⋀^Fin (n + 1)]→L[ℝ] ℝ,
          ContDiffOn ℝ ∞ J (U₀ ×ˢ univ) ∧
          ∀ (g : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ) →
              X × (Fin 2 → ℝ)) (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
            (hh : ℝ × ℝ × ℝ), y ∈ u → hh ∈ heightDomain δ → |signedSquash hh.2.2 hh.1| < η →
            |signedSquash hh.2.2 hh.2.1| < η → (g (y, hh)).1 ∈ U₀ →
            DifferentiableAt ℝ g (y, hh) →
            (∀ z, π₀ (g z).1 = z.1 ∧ (g z).2 = squashedPair z.2) →
            chartReading s s' (Manifold.pullback (cornerModel n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
              (collarPoint B) (absolutePullback t K)) (y, hh) =
              (signFamily J (g (y, hh))).compContinuousLinearMap (fderiv ℝ g (y, hh)) := by
  set e := extChartAt (𝓡 n) s
  set e' := extChartAt (𝓡 n) s'
  set Ψ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ((ℝ × ℝ) × (ℝ × ℝ)) →
      (P.M × P.M) × (ℝ × ℝ) := fun z => (collarChart B s s' (z.1, z.2.1), z.2.2)
  set D₀ : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    (fun z => (z.1, z.2.1)) ⁻¹' collarChartDomain s s' δ
  have hD₀ : IsOpen D₀ := (isOpen_collarChartDomain s s' δ).preimage (by fun_prop)
  have hΨ : ∀ z ∈ D₀, ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      ((ℝ × ℝ) × (ℝ × ℝ))) (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) ∞ Ψ z := fun z hz =>
    ((h.contMDiffAt_collarChart hz).comp z (f := fun z => (z.1, z.2.1))
      (contDiffAt_fst.prodMk contDiffAt_snd.fst).contMDiffAt).prodMk
        contDiffAt_snd.snd.contMDiffAt
  have hx₀ : (x, ((0, 0), (0, 0))) ∈ D₀ ∩ Ψ ⁻¹' Ω := by
    refine ⟨⟨hx, ⟨neg_neg_of_pos h.pos, h.pos⟩, neg_neg_of_pos h.pos, h.pos⟩, ?_⟩
    show (collarChart B s s' (x, ((0 : ℝ), (0 : ℝ))), ((0 : ℝ), (0 : ℝ))) ∈ Ω
    rw [collarChart, h.param_zero, h.param_zero]
    exact hmem _ _
  obtain ⟨u, v, hu, hxu, hv, hv0, huv⟩ := mem_nhds_prod_iff'.1
    ((ContinuousOn.isOpen_inter_preimage (fun z hz => (hΨ z hz).continuousAt.continuousWithinAt)
      hD₀ hΩ).mem_nhds hx₀)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv _ hv0
  obtain ⟨β, hβ, hβη, hβid⟩ := exists_heightCut hη
  refine ⟨u ∩ (e.target ×ˢ e'.target), hu.inter ((isOpen_extChartAt_target s).prod
    (isOpen_extChartAt_target s')), ⟨hxu, hx⟩, inter_subset_right, η / 4, by linarith,
    fun {X} _ _ _ π₀ {U₀} hU₀ hπ => ?_⟩
  set Φ : X × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (P.M × P.M) × (ℝ × ℝ) :=
    fun z => Ψ (π₀ z.1, ((β (z.2.1 0), β (z.2.1 1)), (β (z.2.2 0), β (z.2.2 1))))
  have hΦD : ∀ z ∈ U₀ ×ˢ (univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))),
      (π₀ z.1, ((β (z.2.1 0), β (z.2.1 1)), (β (z.2.2 0), β (z.2.2 1)))) ∈ D₀ ∩ Ψ ⁻¹' Ω :=
    fun z hz => huv ⟨(hπ hz.1).1, hball (by
      rw [Metric.mem_ball, show (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) = 0 from rfl,
        dist_zero_right]
      exact max_lt (max_lt (hβη _) (hβη _)) (max_lt (hβη _) (hβη _)))⟩
  have hΦ : ∀ z ∈ U₀ ×ˢ (univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))),
      ContMDiffAt 𝓘(ℝ, X × ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
        (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) ∞ Φ z := by
    intro z hz
    refine (hΨ _ (hΦD z hz).1).comp z (f := fun z : X ×
      ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
        (π₀ z.1, ((β (z.2.1 0), β (z.2.1 1)), (β (z.2.2 0), β (z.2.2 1))))) ?_
    exact (contMDiffAt_iff_contDiffAt.2 (by fun_prop))
  have hW : IsOpen (U₀ ×ˢ (univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)))) := hU₀.prod isOpen_univ
  set J : X × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →
      (X × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    fun z => Manifold.pullback 𝓘(ℝ, X × ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) Φ K z
  have hJ : ContDiffOn ℝ ∞ J (U₀ ×ˢ univ) := contDiffOn_of_isSmoothFormOn
    (hKs.pullback hW hΦ fun z hz => (hΦD z hz).2)
  refine ⟨J, hJ, ?_⟩
  set E := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ)
  intro g y hh hy hhD hσ₁ hσ₂ hgU hgd hcoord
  have hc₁ : ∀ z, π₀ (g z).1 = z.1 := fun z => (hcoord z).1
  have hc₂ : ∀ z, (g z).2 = squashedPair z.2 := fun z => (hcoord z).2
  set pc : E → (S × S) × (ℝ × ℝ × ℝ) := Prod.map (Prod.map e.symm e'.symm) id
  have hsymm : ∀ {c : S} {y : EuclideanSpace ℝ (Fin n)}, y ∈ (extChartAt (𝓡 n) c).target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (extChartAt (𝓡 n) c).symm y :=
    fun {c y} hy => (contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hy)
  have hpc : MDifferentiableAt 𝓘(ℝ, E) (cornerModel n) pc (y, hh) :=
    ((((hsymm hy.2.1).comp (y, hh) (f := fun z : E => z.1.1)
      contDiffAt_fst.fst.contMDiffAt).prodMk ((hsymm hy.2.2).comp (y, hh)
      (f := fun z : E => z.1.2) contDiffAt_fst.snd.contMDiffAt)).prodMk
        contDiffAt_snd.contMDiffAt).mdifferentiableAt (by simp)
  have hcold := (h.contMDiffAt_collarPoint (z := pc (y, hh)) hhD).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hsq : ∀ f : E →L[ℝ] ℝ, ContinuousAt (fun z : E => signedSquash z.2.2.2 (f z)) (y, hh) :=
    fun f => ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod
        isOpen_univ).mem_nhds (show (hh.2.2, f (y, hh)) ∈ Ioi (0 : ℝ) ×ˢ univ from
          ⟨hhD.2.2.1, trivial⟩))).continuousAt).comp (f := fun z : E => (z.2.2.2, f z))
      (x := (y, hh)) (continuousAt_snd.snd.snd.prodMk f.continuous.continuousAt)
  set σ₁ : E → ℝ := fun z => signedSquash z.2.2.2 z.2.1
  set σ₂ : E → ℝ := fun z => signedSquash z.2.2.2 z.2.2.1
  set c₁ : ℝ := (SignType.sign (σ₁ (y, hh)) : ℝ)
  set c₂ : ℝ := (SignType.sign (σ₂ (y, hh)) : ℝ)
  obtain ⟨⟨-, -, ht₁⟩, -, -, ht₂⟩ := h.collarPoint_coordinates (z := pc (y, hh)) hhD
  set Λ := (signLift fun i => (SignType.sign ((g (y, hh)).2 i) : ℝ) :
    X × (Fin 2 → ℝ) →L[ℝ]
      X × ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
  have hΛ : Λ (g (y, hh)) ∈ U₀ ×ˢ (univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :=
    ⟨hgU, mem_univ _⟩
  have hsg : MDifferentiableAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ))
      (fun z : P.M × P.M => (z, (c₁ * t z.1, c₂ * t z.2))) (collarPoint B (pc (y, hh))) :=
    ((contMDiff_id.prodMk ((contMDiff_const.mul
      (h.contMDiff_height.comp contMDiff_fst)).prodMk_space (contMDiff_const.mul
        (h.contMDiff_height.comp contMDiff_snd)))) _).mdifferentiableAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  refine ((pullback_pullback_at (g := pc) (h := collarPoint B) hcold hpc
    (absolutePullback t K)).trans ((Manifold.pullback_apply_congr (I := 𝓘(ℝ, E))
      (f := fun z => collarPoint B (pc z)) (x := (y, hh))
      (absolutePullback_eq_signedPullback h.contMDiff_height K _ (c₁, c₂)
        (by rw [ht₁]; rfl) (by rw [ht₂]; rfl))).trans
    (pullback_pullback_at (g := fun z => collarPoint B (pc z))
      (h := fun z : P.M × P.M => (z, (c₁ * t z.1, c₂ * t z.2))) hsg (hcold.comp _ hpc)
      K))).trans ?_
  refine Eq.trans ?_ (ContinuousAlternatingMap.ext fun w =>
    (?_ : Manifold.pullback 𝓘(ℝ, E) (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ))
      (fun z => Φ (Λ (g z))) K (y, hh) w = _))
  swap
  · have := DFunLike.congr_fun (pullback_pullback_at (h := Φ) (g := fun z => Λ (g z))
      ((hΦ _ hΛ).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
      (Λ.differentiableAt.comp _ hgd).mdifferentiableAt K) w
    rw [← this]
    refine (Manifold.pullback_apply _ _ _ _).trans ?_
    rw [mfderiv_eq_fderiv, fderiv_fun_comp _ Λ.differentiableAt hgd, Λ.fderiv]
    rfl
  refine Manifold.pullback_eq_of_eventuallyEq K ?_
  have hsmall : ∀ (σ : E → ℝ), ContinuousAt σ (y, hh) → |σ (y, hh)| < η / 4 →
      ∀ c : SignType, ∀ᶠ z in 𝓝 (y, hh), β (σ z) = σ z ∧
        β ((c : ℝ) * σ z) = (c : ℝ) * σ z := fun σ hσc hσs c =>
    (hσc.abs.eventually (gt_mem_nhds hσs)).mono fun z hz => ⟨hβid _ hz, hβid _ (by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans_lt hz
      rcases SignType.trichotomy c with e | e | e <;> simp [e])⟩
  filter_upwards [hsmall σ₁ (hsq ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ _ _))) hσ₁ (SignType.sign (σ₁ (y, hh))),
    hsmall σ₂ (hsq (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.snd ℝ _ _)))
      hσ₂ (SignType.sign (σ₂ (y, hh))),
    continuousAt_snd.eventually_mem ((isOpen_heightDomain δ).mem_nhds hhD)] with z k₁ k₂ kD
  obtain ⟨⟨-, -, e₁⟩, -, -, e₂⟩ := h.collarPoint_coordinates (z := pc z) kD
  simp only [Φ, Ψ, Λ, signLift_apply, hc₁, hc₂, squashedPair, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, e₁, e₂]
  refine Prod.ext ?_ (Prod.ext k₁.2.symm k₂.2.symm)
  rw [show β (signedSquash z.2.2.2 z.2.1) = σ₁ z from k₁.1,
    show β (signedSquash z.2.2.2 z.2.2.1) = σ₂ z from k₂.1]
  rfl

omit [CompactSpace S] in
include h in
/-- **The kernel is read** by any coordinates over those of the leaves and by the squashed
heights, as the combination of the products of the readings. -/
theorem IsSeamCollar.chartReading_leafKernel_eq {s s' : S}
    {y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) s).target ×ˢ (extChartAt (𝓡 n) s').target) {hh : ℝ × ℝ × ℝ}
    (hhD : hh ∈ heightDomain δ) {Y Y' : ι → Type*} [∀ r, NormedAddCommGroup (Y r)]
    [∀ r, NormedSpace ℝ (Y r)] [∀ r, NormedAddCommGroup (Y' r)] [∀ r, NormedSpace ℝ (Y' r)]
    {φ : (r : ι) → S → Y r} {φ' : (r : ι) → S → Y' r} {O O' : ι → Set S} {δ₁ δ₁' : ι → ℝ}
    {F : (r : ι) → Y r × (Unit → ℝ) → (Y r × (Unit → ℝ)) [⋀^Fin (deg r)]→L[ℝ] ℝ}
    {F' : (r : ι) → Y' r × (Unit → ℝ) → (Y' r × (Unit → ℝ)) [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ}
    (hO : ∀ r, IsOpen (O r)) (hO' : ∀ r, IsOpen (O' r))
    (hφ : ∀ r, ContMDiffOn (𝓡 n) 𝓘(ℝ, Y r) ∞ (φ r) (O r))
    (hφ' : ∀ r, ContMDiffOn (𝓡 n) 𝓘(ℝ, Y' r) ∞ (φ' r) (O' r))
    (hread : ∀ r, ∀ z ∈ V ∩ p ⁻¹' O r, |t z| < δ₁ r → χ r z = Manifold.pullback (𝓡∂ (n + 1))
      𝓘(ℝ, Y r × (Unit → ℝ)) (fun z => (φ r (p z), fun _ : Unit => t z)) (F r) z)
    (hread' : ∀ r, ∀ z ∈ V ∩ p ⁻¹' O' r, |t z| < δ₁' r → χ' r z =
      Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, Y' r × (Unit → ℝ))
        (fun z => (φ' r (p z), fun _ : Unit => t z)) (F' r) z)
    (hfoot : ∀ r, (extChartAt (𝓡 n) s).symm y.1 ∈ O r ∧ (extChartAt (𝓡 n) s').symm y.2 ∈ O' r)
    (hσ : ∀ r, |signedSquash hh.2.2 hh.1| < δ₁ r ∧ |signedSquash hh.2.2 hh.2.1| < δ₁' r)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {π₁ : (r : ι) → X →L[ℝ] Y r}
    {π₂ : (r : ι) → X →L[ℝ] Y' r}
    {g : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ) → X × (Fin 2 → ℝ)}
    (hgd : DifferentiableAt ℝ g (y, hh))
    (hg : ∀ z r, π₁ r (g z).1 = φ r ((extChartAt (𝓡 n) s).symm z.1.1) ∧
      π₂ r (g z).1 = φ' r ((extChartAt (𝓡 n) s').symm z.1.2) ∧ (g z).2 = squashedPair z.2)
    (ξ : Fin (n + 1) → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ)) :
    chartReading s s' (Manifold.pullback (cornerModel n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (collarPoint B) (leafKernel deg hdeg χ χ')) (y, hh) ξ =
      ∑ r, (-1) ^ (n + (n + 1) * deg r) *
        (heightWedge (Nat.add_sub_cancel' (hdeg r)) (π₁ r) (π₂ r) (F r) (F' r)
          (g (y, hh))).compContinuousLinearMap (fderiv ℝ g (y, hh)) ξ := by
  set e := extChartAt (𝓡 n) s
  set e' := extChartAt (𝓡 n) s'
  refine (h.chartReading_leafKernel_apply hdeg χ χ' hy.1 hy.2 hhD ξ).trans
    (Finset.sum_congr rfl fun r _ => congrArg _ ?_)
  have hsq : ∀ f : CornerCoordinates n →L[ℝ] ℝ,
      DifferentiableAt ℝ (fun z : CornerCoordinates n => signedSquash z.2.2.2 (f z))
      (y, hh) := fun f => ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod
        isOpen_univ).mem_nhds (show (hh.2.2, f (y, hh)) ∈ Ioi (0 : ℝ) ×ˢ univ from
          ⟨hhD.2.2.1, trivial⟩))).differentiableAt (by simp)).comp (y, hh)
      (f := fun z : CornerCoordinates n => (z.2.2.2, f z))
      (differentiableAt_snd.snd.snd.prodMk f.differentiableAt)
  have hδ : |signedSquash hh.2.2 hh.1| < δ ∧ |signedSquash hh.2.2 hh.2.1| < δ :=
    ⟨abs_signedSquash_lt hhD.2.2.1 (by linarith [hhD.2.2.2]) hhD.1,
      abs_signedSquash_lt hhD.2.2.1 (by linarith [hhD.2.2.2]) hhD.2.1⟩
  have hfeet : ∀ {c : S} (f : CornerCoordinates n →L[ℝ] EuclideanSpace ℝ (Fin n)),
      f (y, hh) ∈ (extChartAt (𝓡 n) c).target →
      MDifferentiableAt 𝓘(ℝ, CornerCoordinates n) (𝓡 n)
        (fun z : CornerCoordinates n => (extChartAt (𝓡 n) c).symm (f z)) (y, hh) :=
    fun {c} f hf => (((contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hf)).mdifferentiableAt (by simp)).comp _
        f.differentiableAt.mdifferentiableAt
  rw [h.pullback_leaf_eq (L := restrictMap (π₁ r) fun _ : Unit => (0 : Fin 2))
      (feet := fun z : CornerCoordinates n => e.symm z.1.1)
      (σ := fun z : CornerCoordinates n => signedSquash z.2.2.2 z.2.1) (hO r) (hφ r) (hread r)
      (hfeet ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) hy.1)
      (hsq ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _)))
      hgd (hfoot r).1 (hσ r).1 hδ.1
      (Eventually.of_forall fun z => by simp [(hg z r).1, (hg z r).2.2, squashedPair]),
    h.pullback_leaf_eq (L := restrictMap (π₂ r) fun _ : Unit => (1 : Fin 2))
      (feet := fun z : CornerCoordinates n => e'.symm z.1.2)
      (σ := fun z : CornerCoordinates n => signedSquash z.2.2.2 z.2.2.1) (hO' r) (hφ' r) (hread' r)
      (hfeet ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) hy.2)
      (hsq (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        (ContinuousLinearMap.snd ℝ _ _)))
      hgd (hfoot r).2 (hσ r).2 hδ.2
      (Eventually.of_forall fun z => by simp [(hg z r).2.1, (hg z r).2.2, squashedPair])]
  exact (heightWedge_compContinuousLinearMap_apply _ _ _ _ _ _ _ _).symm

omit [CompactSpace S] in
include h hχ hχ' in
/-- **The differential of the rest is a squashed reading** near every pair of seam points, the
diagonal included. -/
theorem IsSeamCollar.exists_hasSquashedReading_restDifferential
    (hT : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) T)
    {Ω : Set ((P.M × P.M) × (ℝ × ℝ))}
    (hΩ : IsOpen Ω) (hmem : ∀ s s', ((seam s, seam s'), ((0 : ℝ), (0 : ℝ))) ∈ Ω)
    (hG : Manifold.IsSmoothFormOn (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ)) Ω G)
    (s s' : S) {x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) s).target ×ˢ (extChartAt (𝓡 n) s').target) :
    ∃ O ∈ 𝓝 x, IsCompact O ∧ O ⊆ (extChartAt (𝓡 n) s).target ×ˢ (extChartAt (𝓡 n) s').target ∧
      ∃ r > (0 : ℝ), HasSquashedReading O r (chartReading s s'
        (Manifold.pullback (cornerModel n)
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (collarPoint B)
          (restDifferential t (leafKernel deg hdeg χ χ') T G))) := by
  classical
  set e := extChartAt (𝓡 n) s
  set e' := extChartAt (𝓡 n) s'
  -- the smooth forms as one form at the absolute heights
  set K := G - Manifold.pullback (((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).prod 𝓘(ℝ, ℝ × ℝ))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Prod.fst T with hK
  have habs : restDifferential t (leafKernel deg hdeg χ χ') T G =
      leafKernel deg hdeg χ χ' + absolutePullback t K := by
    rw [hK, h.absolutePullback_sub_fst]
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, restDifferential]
    abel
  rw [habs]
  obtain ⟨u, hu, hxu, hut, η, hη, hsmooth⟩ := h.exists_signFamily_reading hΩ hmem
    (hG.sub ((hT.isSmoothFormOn univ).pullback hΩ (fun z _ => contMDiffAt_fst)
      fun z _ => mem_univ _)) s s' hx
  -- the leaves at the two feet
  choose d φ O U δ₁ F hO hsO hδ₁ hφ hmap hF hord hread using fun r => hχ r (e.symm x.1)
  choose d' φ' O' U' δ₁' F' hO' hsO' hδ₁' hφ' hmap' hF' hord' hread' using
    fun r => hχ' r (e'.symm x.2)
  -- a neighbourhood of the feet and a bound on the heights
  set P₀ := u ∩ (e.target ×ˢ e'.target) ∩ Prod.fst ⁻¹' (e.target ∩ ⋂ r, e.target ∩ e.symm ⁻¹' O r) ∩
    Prod.snd ⁻¹' (e'.target ∩ ⋂ r, e'.target ∩ e'.symm ⁻¹' O' r)
  have hP₀ : IsOpen P₀ := by
    refine (((hu.inter ((isOpen_extChartAt_target s).prod (isOpen_extChartAt_target s'))).inter
      (IsOpen.preimage continuous_fst ((isOpen_extChartAt_target s).inter
        (isOpen_iInter_of_finite fun r => (continuousOn_extChartAt_symm s).isOpen_inter_preimage
          (isOpen_extChartAt_target s) (hO r)))))).inter
      (IsOpen.preimage continuous_snd ((isOpen_extChartAt_target s').inter
        (isOpen_iInter_of_finite fun r => (continuousOn_extChartAt_symm s').isOpen_inter_preimage
          (isOpen_extChartAt_target s') (hO' r))))
  have hxP : x ∈ P₀ := ⟨⟨⟨hxu, hx⟩, hx.1, mem_iInter.2 fun r => ⟨hx.1, hsO r⟩⟩,
    hx.2, mem_iInter.2 fun r => ⟨hx.2, hsO' r⟩⟩
  have hfoot : ∀ y ∈ P₀, ∀ r, e.symm y.1 ∈ O r ∧ e'.symm y.2 ∈ O' r := fun y hy r =>
    ⟨(mem_iInter.1 hy.1.2.2 r).2, (mem_iInter.1 hy.2.2 r).2⟩
  obtain ⟨Oc, hOc, hxOc, hOcP⟩ := exists_compact_subset hP₀ hxP
  obtain ⟨ε, hε, hεη, hεδ, hεr⟩ : ∃ ε > (0 : ℝ), ε ≤ η ∧ ε ≤ δ ∧
      ∀ r, ε ≤ δ₁ r ∧ ε ≤ δ₁' r :=
    ⟨Finset.univ.fold min (min η δ) fun r => min (δ₁ r) (δ₁' r),
      (Finset.lt_fold_min _).2 ⟨lt_min hη h.pos,
        fun r _ => lt_min (hδ₁ r) (hδ₁' r)⟩,
      ((Finset.fold_min_le _).2 (Or.inl le_rfl)).trans (min_le_left _ _),
      ((Finset.fold_min_le _).2 (Or.inl le_rfl)).trans (min_le_right _ _),
      fun r => le_min_iff.1 ((Finset.fold_min_le _).2 (Or.inr ⟨r, Finset.mem_univ r, le_rfl⟩))⟩
  -- the coordinates
  set X₀ := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
    (((r : ι) → EuclideanSpace ℝ (Fin (d r))) × ((r : ι) → EuclideanSpace ℝ (Fin (d' r))))
  set N := finrank ℝ X₀
  set eX : X₀ ≃L[ℝ] EuclideanSpace ℝ (Fin N) := toEuclidean
  set π₀ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp eX.symm.toContinuousLinearMap with hπ₀
  set π₁ : (r : ι) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (d r)) := fun r =>
    ((ContinuousLinearMap.proj r).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))).comp eX.symm.toContinuousLinearMap with hπ₁
  set π₂ : (r : ι) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (d' r)) := fun r =>
    ((ContinuousLinearMap.proj r).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))).comp eX.symm.toContinuousLinearMap with hπ₂
  set ψ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ) →
      EuclideanSpace ℝ (Fin N) := fun y =>
    eX (y.1, (fun r => φ r (e.symm y.1.1), fun r => φ' r (e'.symm y.1.2))) with hψ
  set U₀ := π₀ ⁻¹' P₀ ∩ (⋂ r, π₁ r ⁻¹' U r) ∩ ⋂ r, π₂ r ⁻¹' U' r
  have hU₀ : IsOpen U₀ := ((hP₀.preimage π₀.continuous).inter (isOpen_iInter_of_finite fun r =>
    (hF r).isOpen.preimage (π₁ r).continuous)).inter (isOpen_iInter_of_finite fun r =>
    (hF' r).isOpen.preimage (π₂ r).continuous)
  -- the smooth form of the heights and their absolute values
  obtain ⟨J, hJ, hJread⟩ := hsmooth π₀ hU₀ fun y hy => hy.1.1.1.1.1
  -- the form along the strata
  set b := finBasis ℝ (EuclideanSpace ℝ (Fin N))
  set A : Option ι → EuclideanSpace ℝ (Fin N) × (Fin 2 → ℝ) →
      (EuclideanSpace ℝ (Fin N) × (Fin 2 → ℝ)) [⋀^Fin (n + 1)]→L[ℝ] ℝ := fun o =>
    o.elim (signFamily J) fun r =>
      heightWedge (Nat.add_sub_cancel' (hdeg r)) (π₁ r) (π₂ r) (F r) (F' r)
  set a : Option ι → ℝ := fun o => o.elim 1 fun r => (-1) ^ (n + (n + 1) * deg r)
  have hπm : ∀ r, MapsTo (π₁ r) U₀ (U r) ∧ MapsTo (π₂ r) U₀ (U' r) := fun r =>
    ⟨fun y hy => mem_iInter.1 hy.1.2 r, fun y hy => mem_iInter.1 hy.2 r⟩
  have hA : ∀ o, IsStrataRegular b U₀ (A o) ∧ HasPartOrders b U₀ (1 / 2) 0 (A o) := by
    rintro (_ | r)
    · have hs := isSharp_signFamily (b := b) hU₀ hJ
      refine ⟨hs.isStrataRegular one_pos, fun T c w => ?_⟩
      obtain ⟨k, hk, hk'⟩ := hs.exists_halfOrder (by norm_num) T c w
      exact ⟨k, fun i => by linarith [hk i], hk'⟩
    · refine ⟨IsStrataRegular.heightWedge _ (hπm r).1 (hπm r).2 (hF r) (hF' r) hU₀,
        HasPartOrders.heightWedge _ (hπm r).1 (hπm r).2 (hF r) (hF' r) (by norm_num) hU₀ ?_ ?_⟩
      · intro T c w
        obtain ⟨k, hk, hk'⟩ := hord r T c w
        exact ⟨k, fun i => by linarith [hk i], hk'⟩
      · intro T c w
        obtain ⟨k, hk, hk'⟩ := hord' r T c w
        exact ⟨k, fun i => by linarith [hk i], hk'⟩
  -- the coordinates are smooth
  have hsymm : ∀ {c : S} {y : EuclideanSpace ℝ (Fin n)}, y ∈ (extChartAt (𝓡 n) c).target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (extChartAt (𝓡 n) c).symm y :=
    fun {c y} hy => (contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hy)
  have hψs : ContDiffOn ℝ ∞ ψ (P₀ ×ˢ univ) := fun y hy =>
    (eX.contDiff.contDiffAt.comp y (contDiffAt_fst.prodMk ((contDiffAt_pi.2 fun r =>
      (contMDiffAt_iff_contDiffAt.1 (((hφ r).contMDiffAt ((hO r).mem_nhds
        (hfoot y.1 hy.1 r).1)).comp y.1.1 (hsymm hy.1.1.1.2.1))).comp y
          contDiffAt_fst.fst).prodMk (contDiffAt_pi.2 fun r =>
      (contMDiffAt_iff_contDiffAt.1 (((hφ' r).contMDiffAt ((hO' r).mem_nhds
        (hfoot y.1 hy.1 r).2)).comp y.1.2 (hsymm hy.1.1.1.2.2))).comp y
          contDiffAt_fst.snd)))).contDiffWithinAt
  have hψU : MapsTo ψ (P₀ ×ˢ univ) U₀ := fun y hy => by
    refine ⟨⟨?_, mem_iInter.2 fun r => ?_⟩, mem_iInter.2 fun r => ?_⟩
    · simpa [hπ₀, hψ] using hy.1
    · simpa [hπ₁, hψ] using hmap r (hfoot y.1 hy.1 r).1
    · simpa [hπ₂, hψ] using hmap' r (hfoot y.1 hy.1 r).2
  refine ⟨Oc, mem_interior_iff_mem_nhds.1 hxOc, hOc, fun y hy => (hOcP hy).1.1.2,
    ε / 10, by positivity, N, P₀ ×ˢ univ, ψ, U₀, fun z => ∑ o, a o • A o z,
    hP₀.prod isOpen_univ, prod_mono hOcP (subset_univ _), hψs, hψU,
    IsStrataRegular.sum_smul hU₀ fun o _ => (hA o).1, fun T c w => ?_, ?_⟩
  · obtain ⟨k, hk, hk'⟩ := HasPartOrders.sum_smul (a := a) (s := Finset.univ) hU₀
      (fun o _ => (hA o).1) (fun o _ => (hA o).2) T c w
    exact ⟨k, fun i => by linarith [hk i], hk'⟩
  set E := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × (ℝ × ℝ × ℝ)
  intro y hy hh h1 h2 h3 ξ
  have hyP := hOcP hy
  have hwδ : ∀ {c : ℝ}, ε ≤ c → 8 * hh.2.2 < c ∧ |hh.1| < c ∧ |hh.2.1| < c := fun {c} hc =>
    ⟨by linarith [h3.1, h3.2], by linarith, by linarith⟩
  have hσ : ∀ {c : ℝ}, ε ≤ c →
      |signedSquash hh.2.2 hh.1| < c ∧ |signedSquash hh.2.2 hh.2.1| < c := fun {c} hc =>
    ⟨abs_signedSquash_lt h3.1 (hwδ hc).1 (hwδ hc).2.1,
      abs_signedSquash_lt h3.1 (hwδ hc).1 (hwδ hc).2.2⟩
  have hhD : hh ∈ heightDomain δ :=
    ⟨(hwδ hεδ).2.1, (hwδ hεδ).2.2, h3.1, by linarith [(hwδ hεδ).1]⟩
  set g : E → EuclideanSpace ℝ (Fin N) × (Fin 2 → ℝ) := fun y =>
    (ψ (y.1, (y.2.1, y.2.2.1)), squashedPair y.2) with hg
  have hgd : HasFDerivAt g (((fderiv ℝ ψ (y, (hh.1, hh.2.1))).comp
      ((ContinuousLinearMap.fst ℝ _ (ℝ × ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).comp
          (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ))))).prod
      ((fderiv ℝ squashedPair hh).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))) (y, hh) :=
    (HasFDerivAt.comp (g := ψ) (f := fun z : E => (z.1, (z.2.1, z.2.2.1))) (y, hh)
      ((hψs.contDiffAt ((hP₀.prod isOpen_univ).mem_nhds ⟨hyP, mem_univ _⟩)).differentiableAt
        (by simp)).hasFDerivAt
      ((ContinuousLinearMap.fst ℝ _ (ℝ × ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (ℝ × ℝ × ℝ)))).hasFDerivAt
      ).prodMk
      (HasFDerivAt.comp (g := squashedPair) (f := Prod.snd) (y, hh)
        ((contDiffAt_squashedPair h3.1).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd)
  -- the kernel and the smooth forms
  set C := leafKernel deg hdeg χ χ'
  have hsplit : chartReading s s'
      (Manifold.pullback (cornerModel n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (collarPoint B) (C + absolutePullback t K)) (y, hh) ξ =
      chartReading s s' (Manifold.pullback (cornerModel n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (collarPoint B) C) (y, hh) ξ +
      chartReading s s' (Manifold.pullback (cornerModel n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (collarPoint B) (absolutePullback t K)) (y, hh) ξ := rfl
  have habs' := hJread g y hh hyP.1.1.1 hhD (hσ hεη).1 (hσ hεη).2 (hψU ⟨hyP, mem_univ _⟩)
    hgd.differentiableAt fun z => ⟨by simp [hg, hπ₀, hψ], rfl⟩
  rw [hsplit, habs', h.chartReading_leafKernel_eq hdeg hyP.1.1.2 hhD hO hO' hφ hφ' hread hread'
    (hfoot y hyP) (fun r => ⟨(hσ (hεr r).1).1, (hσ (hεr r).2).2⟩) hgd.differentiableAt
    (π₁ := π₁) (π₂ := π₂) (fun z r => ⟨by simp [hg, hπ₁, hψ, e], by simp [hg, hπ₂, hψ, e'], rfl⟩) ξ]
  refine Eq.trans (b := ((∑ o, a o • A o (g (y, hh))).compContinuousLinearMap
    (fderiv ℝ g (y, hh))) ξ) ?_ ?_
  · rw [Fintype.sum_option, add_comm]
    simp [a, A]
  · rw [hgd.fderiv]
    rfl

end QuantisationTheory.BVBFV.SeamRegularisation

end
