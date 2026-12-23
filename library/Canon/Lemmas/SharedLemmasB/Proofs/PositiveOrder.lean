/-
The positive order of the ends of a stated tangle in its two forms.
-/
import Canon.Bridge.Proofs.Export.Skein.BoundaryOrder
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.Skein.CornerOrder

/-!
# Positive order along the boundary edges

On a compact oriented surface with marked points, one boundary point comes before another in the
sense of `Canon.MarkedSurface.BoundaryPrecedes` when a path in the boundary, along the induced
orientation and off the marked points, leads to the other. In the sense of
`Skein.BoundaryPrecedes` it does when an oriented chart at the boundary shows both in this order.
If every boundary circle carries a marked point, the two agree: with a collar of the boundary a
path becomes the boundary line of a map of the half-plane, which is a chart for one of the two
orientations, and for the wrong one the order would be cyclic.

So the two notions of positive order of a stated tangle agree: a diagram is positively ordered
exactly if its vertical lift is.

## Main results

* `SharedLemmasB.PositiveOrder.boundaryPrecedes_iff`: the two orders of boundary points.
* `SharedLemmasB.PositiveOrder.isPositivelyOrdered_iff_of_isDiagramLift`: the two positive orders of
  stated tangles.
-/

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace SharedLemmasB.PositiveOrder

/-- The model plane of a surface. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- A vector that a map sends to zero is sent to zero by every map after it. -/
theorem mfderiv_comp_apply_eq_zero {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
    [ChartedSpace H'' M''] {g : M' → M''} {f : M → M'} {x : M}
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x)
    {v : TangentSpace I x} (hv : mfderiv I I' f x v = 0) : mfderiv I I'' (g ∘ f) x v = 0 := by
  rw [mfderiv_comp x hg hf]
  exact (congrArg (mfderiv I' I'' g (f x)) hv).trans (map_zero _)

section HalfPlane

variable {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- A smooth injective curve without stops in the boundary of a compact surface is the boundary
line of a smooth injective map of the half-plane with injective differentials, which sends exactly
the boundary line to the boundary and avoids any finite set off the curve. -/
theorem exists_halfPlane_map {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hb : ∀ u, γ u ∈ (𝓡∂ 2).boundary F) (hi : Injective γ)
    (hd : ∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ u (1 : ℝ) ≠ 0) {A : Set F} (hA : A.Finite)
    (hγA : ∀ u, γ u ∉ A) :
    ∃ ψ : EuclideanHalfSpace 2 → F, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) ∧ Injective ψ ∧
      (∀ x, ψ x ∈ (𝓡∂ 2).boundary F ↔ x.1 0 = 0) ∧ (∀ x, ψ x ∉ A) ∧
        ∀ x, x.1 0 = 0 → ψ x = γ (x.1 1) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary F) :=
    BoundaryChart.boundaryChartedSpace 2 F
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary F) := BoundaryChart.isManifold_boundary 2 F
  obtain ⟨c, hcl, hci, hc0, hcint, -⟩ := exists_collar_boundary (F := F)
  -- a height below which the collar avoids `A`
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q, 0 < halfLineCoord q.1 → halfLineCoord q.1 < δ →
      c q ∉ A := by
    have : Nonempty (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F) := ⟨(halfLineMk 0, ⟨γ 0, hb 0⟩)⟩
    let g : F → ℝ := fun a => halfLineCoord (invFun c a).1
    have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ A, 0 < g a → δ < g a := by
      refine (Filter.eventually_all_finite hA).2 fun a _ => ?_
      by_cases ha : 0 < g a
      · filter_upwards [Ioo_mem_nhdsGT ha] with δ h _ using h.2
      · exact Filter.Eventually.of_forall fun _ h => absurd h ha
    obtain ⟨δ, hδ, h0⟩ := (h.and self_mem_nhdsWithin).exists
    refine ⟨δ, h0, fun q hq hq' hqA => ?_⟩
    have e : invFun c (c q) = q := leftInverse_invFun hci q
    have := hδ _ hqA (by simpa only [g, e] using hq)
    simp only [g, e] at this
    exact this.not_gt hq'
  let k := SmoothReparam.shrink δ
  have hk0 : ∀ x : EuclideanHalfSpace 2, 0 ≤ k (x.1 0) := fun x =>
    SmoothReparam.shrink_nonneg hδ x.2
  let φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 1 × (𝓡∂ 2).boundary F := fun x =>
    (halfLineMk (k (x.1 0)), ⟨γ (x.1 1), hb _⟩)
  have hco : ∀ i : Fin 2, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 => x.1 i :=
    fun i => (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contMDiff.comp (𝓡∂ 2).contMDiff
  have hφ : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ φ := by
    refine (contMDiff_halfLineMk_comp
      ((SmoothReparam.contDiff_shrink δ).contMDiff.comp (hco 0)) hk0).prodMk fun x => ?_
    exact (contMDiffWithinAt_boundary_iff (m := 1)
      (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 F)).2 ((hγ.comp (hco 1)) x)
  have hφd : ∀ x, Injective (mfderiv (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) φ x) := by
    intro x
    have hφx : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) φ x :=
      (hφ x).mdifferentiableAt (by simp)
    have hcoord : ∀ i : Fin 2, HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (fun y : EuclideanHalfSpace 2 => y.1 i) x (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) := fun i =>
      ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasMFDerivAt).comp x (𝓡∂ 2).hasMFDerivAt
    have key : ∀ v : E2, mfderiv (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) φ x v = 0 → v = 0 := by
      intro v hv
      have h0 : v 0 = 0 := by
        have h1 := ((((SmoothReparam.contDiff_shrink δ).differentiable (by simp)
          (x.1 0)).hasDerivAt.hasFDerivAt.hasMFDerivAt).comp x (hcoord 0)).mfderiv
        have h2 := mfderiv_comp_apply_eq_zero ((contMDiff_halfLineCoord.comp
          contMDiff_fst).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)) hφx hv
        rw [show (halfLineCoord ∘ Prod.fst) ∘ φ = k ∘ fun y : EuclideanHalfSpace 2 => y.1 0 from
          funext fun y => halfLineCoord_mk_of_nonneg (hk0 y), h1] at h2
        exact (mul_eq_zero.1 (show v 0 * deriv k (x.1 0) = 0 from h2)).resolve_right
          (SmoothReparam.deriv_shrink_pos hδ _).ne'
      have h1 : v 1 = 0 := by
        have h1 := (((hγ.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
          (x := x.1 1)).comp x (hcoord 1)).mfderiv
        have h2 := mfderiv_comp_apply_eq_zero (((BoundaryChart.contMDiff_subtypeVal (n := 2) _
          (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 F)).comp
            contMDiff_snd).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)) hφx hv
        rw [show (Subtype.val ∘ Prod.snd) ∘ φ = γ ∘ fun y : EuclideanHalfSpace 2 => y.1 1 from rfl,
          h1] at h2
        obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E2, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (x.1 1) = L := ⟨_, rfl⟩
        have h3 : L (v 1) = 0 := hL ▸ h2
        have h4 : v 1 • L 1 = 0 := by rw [← L.map_smul, smul_eq_mul, mul_one, h3]
        exact (smul_eq_zero.1 h4).resolve_right (hL ▸ hd _)
      ext i
      fin_cases i
      exacts [h0, h1]
    exact (injective_iff_map_eq_zero _).2 key
  have hpos : ∀ x : EuclideanHalfSpace 2, x.1 0 ≠ 0 → 0 < k (x.1 0) := fun x hx =>
    (SmoothReparam.shrink_zero hδ).symm.trans_lt
      (SmoothReparam.strictMono_shrink hδ (x.2.lt_of_ne' hx))
  have hfst : ∀ x, halfLineCoord (φ x).1 = k (x.1 0) := fun x => halfLineCoord_mk_of_nonneg (hk0 x)
  have hline : ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 → c (φ x) = γ (x.1 1) := fun x hx => by
    have e : φ x = (halfLineMk 0, ⟨γ (x.1 1), hb _⟩) := by
      simp only [φ, k, hx, SmoothReparam.shrink_zero hδ]
    rw [e, hc0]
  refine ⟨c ∘ φ, hcl.contMDiff.comp hφ, fun x => ?_, hci.comp fun x y h => ?_, fun x => ?_,
    fun x => ?_, hline⟩
  · rw [mfderiv_comp x (hcl.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      ((hφ x).mdifferentiableAt (by simp))]
    exact ((hcl (φ x)).mfderivToContinuousLinearEquiv (by simp)).injective.comp (hφd x)
  · have h1 := congrArg (fun q => halfLineCoord q.1) h
    simp only [hfst] at h1
    have h2 := hi (congrArg (fun q => (q.2 : F)) h)
    exact Subtype.ext (by
      ext i
      fin_cases i
      exacts [(SmoothReparam.strictMono_shrink hδ).injective h1, h2])
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0
      exact (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hcint (φ x).1 (φ x).2 ((hpos x h0).trans_eq (hfst x).symm))) h
    · rw [comp_apply, hline x h]
      exact hb _
  · by_cases h : x.1 0 = 0
    · rw [comp_apply, hline x h]
      exact hγA _
    · exact hδA _ ((hpos x h).trans_eq (hfst x).symm)
        ((hfst x).trans_lt (SmoothReparam.shrink_lt hδ _))

end HalfPlane

section Dichotomy

open Skein.HalfPlaneBoundary

variable {U : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanHalfSpace 2) U]
  [IsManifold (𝓡∂ 2) ∞ U]

/-- A smooth injective map from the half-plane to an oriented surface that has injective
differentials and sends exactly the boundary line to the boundary shows that one of the points
over `(0, 1)` and `(0, -1)` comes before the other. -/
theorem boundaryPrecedes_or_of_map (o : Manifold.Orientation (𝓡∂ 2) U)
    {ψ : EuclideanHalfSpace 2 → U} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) (hi : Injective ψ)
    (hb : ∀ x, ψ x ∈ (𝓡∂ 2).boundary U ↔ x.1 0 = 0) :
    Skein.BoundaryPrecedes o (ψ (bpt 1)) (ψ (bpt (-1))) ∨
      Skein.BoundaryPrecedes o (ψ (bpt (-1))) (ψ (bpt 1)) := by
  have : IsManifold (𝓡∂ 2) 1 U := .of_le (n := ∞) (by simp)
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x) := fun x =>
    ⟨hd x, LinearMap.injective_iff_surjective (K := ℝ) (V := E2).1 (hd x)⟩
  have hD : ∀ u : ℝ, |u| ≤ 3 → bpt u ∈ Skein.standardHalfDisc := fun u hu i => by
    fin_cases i
    · simp [bpt_val_zero]
    · simpa [bpt_val_one] using hu
  have H : ∀ o' : Manifold.Orientation (𝓡∂ 2) U,
      Skein.halfPlaneOrientation.PreservesAt o' ψ (bpt 0) →
        Skein.BoundaryPrecedes o' (ψ (bpt 1)) (ψ (bpt (-1))) := fun o' h =>
    ⟨ψ, ⟨hψ, fun x => h.of_isPreconnected isPreconnected_univ
      (fun y _ => (hψ y).of_le (by simp)) (fun y _ => hbij y) (mem_univ _) (mem_univ x),
      hi.injOn, hb⟩, bpt 1, hD _ (by norm_num), bpt (-1), hD _ (by norm_num), bpt_val_zero _,
      bpt_val_zero _, by rw [bpt_val_one, bpt_val_one]; norm_num, rfl, rfl⟩
  rcases Orientation.preservesAt_or_neg Skein.halfPlaneOrientation o (hbij (bpt 0)) with h | h
  · exact Or.inl (H o h)
  · have h' := Skein.boundaryPrecedes_neg (H (-o) h)
    rw [Orientation.neg_neg] at h'
    exact Or.inr h'

end Dichotomy

section Marked

open Skein.HalfPlaneBoundary

variable {S : Canon.MarkedSurface}

/-- A vector along the induced orientation of the boundary is not zero. -/
theorem ne_zero_of_isPositiveBoundaryVector {x : S.carrier} {v : E2}
    (h : Canon.MarkedSurface.IsPositiveBoundaryVector x v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨-, -, f, hf, hfo, hfv⟩ := h
  refine hfv.ne' (f.map_coord_zero (Fin.cast finrank_euclideanSpace_fin.symm 0) ?_)
  rfl

/-- Of two boundary points joined by a path along the boundary one comes before the other in the
charts of either orientation. -/
theorem boundaryPrecedes_or_of_path (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) (o : Manifold.Orientation (𝓡∂ 2) S.punctured)
    {x y : S.punctured} (h : S.BoundaryPrecedes x y) :
    Skein.BoundaryPrecedes o x y ∨ Skein.BoundaryPrecedes o y x := by
  obtain ⟨γ₀, s, t, hγ₀, hs, hst, ht, hx, hy, hpos⟩ := h
  have hpi := Real.pi_pos
  have hinj : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1, p < q → γ₀ p ≠ γ₀ q :=
    fun p hp q hq hpq e => Canon.MarkedSurface.not_boundaryPrecedes_self (hM _ (hpos p hp).2.1)
      ⟨γ₀, p, q, hγ₀, hp.1, hpq, hq.2, rfl, e.symm, hpos⟩
  -- a parametrisation of the curve by the line
  have hsurj : ∀ p ∈ Ioo (0 : ℝ) 1, ∃ a, 1 / 2 + Real.arctan a / Real.pi = p := fun p hp =>
    ⟨Real.tan (Real.pi * (p - 1 / 2)), by
      rw [Real.arctan_tan (by nlinarith [hp.1]) (by nlinarith [hp.2])]
      field_simp
      ring⟩
  obtain ⟨a, ha⟩ := hsurj s ⟨hs, hst.trans ht⟩
  obtain ⟨b, hb⟩ := hsurj t ⟨hs.trans hst, ht⟩
  have hab : a < b := by
    rw [← ha, ← hb, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hpi] at hst
    exact Real.arctan_strictMono.lt_iff_lt.1 hst
  let τ : ℝ → ℝ := fun u => 1 / 2 + Real.arctan ((a + b) / 2 - (b - a) / 2 * u) / Real.pi
  have hτ : ContDiff ℝ ∞ τ := by
    have := Real.contDiff_arctan (n := ∞)
    fun_prop
  have hτm : ∀ u, τ u ∈ Ioo (0 : ℝ) 1 := fun u => by
    have h1 := Real.neg_pi_div_two_lt_arctan ((a + b) / 2 - (b - a) / 2 * u)
    have h2 := Real.arctan_lt_pi_div_two ((a + b) / 2 - (b - a) / 2 * u)
    have h3 : -(1 / 2) < Real.arctan ((a + b) / 2 - (b - a) / 2 * u) / Real.pi := by
      rw [lt_div_iff₀ hpi]
      linarith
    have h4 : Real.arctan ((a + b) / 2 - (b - a) / 2 * u) / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith
    exact ⟨by simp only [τ]; linarith, by simp only [τ]; linarith⟩
  have hτd : ∀ u, HasDerivAt τ (1 / (1 + ((a + b) / 2 - (b - a) / 2 * u) ^ 2) *
      (-((b - a) / 2 * 1)) / Real.pi) u := fun u =>
    ((((hasDerivAt_id u).const_mul ((b - a) / 2)).const_sub ((a + b) / 2)).arctan.div_const
      Real.pi).const_add (1 / 2)
  have hτi : Injective τ := fun u v h => by
    have h1 : Real.arctan ((a + b) / 2 - (b - a) / 2 * u) =
        Real.arctan ((a + b) / 2 - (b - a) / 2 * v) := by
      simpa [τ, hpi.ne'] using h
    have h2 := Real.arctan_injective h1
    have h3 : (b - a) * (u - v) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (sub_pos.2 hab).ne')
  have hγd : ∀ u, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ₀ (τ u) := fun u =>
    (hγ₀.contMDiffAt (Ioo_mem_nhds (hτm u).1 (hτm u).2)).mdifferentiableAt (by simp)
  obtain ⟨ψ, hψ, hψd, hψi, hψb, hψA, hψl⟩ := exists_halfPlane_map (γ := γ₀ ∘ τ)
    (fun u => (hγ₀.contMDiffAt (Ioo_mem_nhds (hτm u).1 (hτm u).2)).comp u hτ.contMDiff.contMDiffAt)
    (fun u => (hpos _ (hτm u)).2.1) (fun u v e => by
      by_contra huv
      rcases lt_or_gt_of_ne (hτi.ne huv) with h | h
      exacts [hinj _ (hτm u) _ (hτm v) h e, hinj _ (hτm v) _ (hτm u) h e.symm])
    (fun u => by
      obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E2, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ₀ (τ u) = L := ⟨_, rfl⟩
      have h0 : L 1 ≠ 0 := ne_zero_of_isPositiveBoundaryVector (hL ▸ (hpos _ (hτm u)).2)
      have h1 := ((hγd u).hasMFDerivAt.comp u (hτd u).hasFDerivAt.hasMFDerivAt).mfderiv
      rw [h1, hL]
      have h2 : ∀ d : ℝ, d ≠ 0 → L ((1 : ℝ) • d) ≠ 0 := fun d hd => by
        rw [one_smul, show d = d • (1 : ℝ) by simp, L.map_smul]
        exact smul_ne_zero hd h0
      exact h2 _ (div_ne_zero (mul_ne_zero (by positivity) (by linarith)) hpi.ne'))
    (A := S.marked) S.marked.finite_toSet (fun u => (hpos _ (hτm u)).1)
  let ψ' : EuclideanHalfSpace 2 → S.punctured := fun z => ⟨ψ z, hψA z⟩
  have hψ' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ' := contMDiff_opens_iff.2 hψ
  have h1 : ψ' (bpt 1) = x := Subtype.ext ((hψl _ (bpt_val_zero _)).trans (by
    rw [bpt_val_one, ← hx, ← ha]
    simp only [comp_apply, τ]
    congr 4
    ring))
  have h2 : ψ' (bpt (-1)) = y := Subtype.ext ((hψl _ (bpt_val_zero _)).trans (by
    rw [bpt_val_one, ← hy, ← hb]
    simp only [comp_apply, τ]
    congr 4
    ring))
  rw [← h1, ← h2]
  refine boundaryPrecedes_or_of_map o hψ' (fun z => ?_) (fun z w e => hψi (congrArg Subtype.val e))
    fun z => ?_
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    exact (injective_iff_map_eq_zero _).1 (hψd z) v (mfderiv_comp_apply_eq_zero
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hψ'.mdifferentiableAt (by simp)) hv)
  · exact ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val (x := ψ' z)).trans (hψb z)

/-- If every boundary circle carries a marked point, a path along the boundary leads from `x` to
`y` exactly if an oriented chart at the boundary shows `x` before `y`. -/
theorem boundaryPrecedes_iff (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (ho : o.Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val)
    {x y : S.punctured} : S.BoundaryPrecedes x y ↔ Skein.BoundaryPrecedes o x y := by
  have H : ∀ {x y : S.punctured}, Skein.BoundaryPrecedes o x y → S.BoundaryPrecedes x y := by
    rintro x y ⟨ψ, hψ, v, -, w, -, hv, hw, hlt, rfl, rfl⟩
    have hψ' : Skein.IsOrientedHalfDisc (Manifold.Orientation.ofOther S.orientation)
        (fun z => (ψ z : S.carrier)) :=
      ⟨contMDiff_subtype_val.comp hψ.1, Manifold.Orientation.Preserves.comp ho hψ.2.1
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
        (hψ.1.mdifferentiable (n := ∞) (by simp)), Subtype.val_injective.comp_injOn hψ.2.2.1,
        fun z => ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val (x := ψ z)).symm.trans
          (hψ.2.2.2 z)⟩
    rw [eq_bpt hv, eq_bpt hw]
    exact Export.boundaryPrecedes_of_isOrientedHalfDisc hψ' (fun u => (ψ _).2) hlt
  refine ⟨fun h => (boundaryPrecedes_or_of_path hM o h).resolve_right fun h' => ?_, H⟩
  obtain ⟨γ, s, t, -, hs, hst, ht, hx, -, hpos⟩ := id h
  exact Canon.MarkedSurface.not_boundaryPrecedes_symm
    (hM _ (hx ▸ (hpos s ⟨hs, hst.trans ht⟩).2.1)) h (H h')

/-- **The two notions of positive order agree**: on a surface with a marked point on every
boundary circle a stated tangle is positively ordered exactly if its vertical lift is. -/
theorem isPositivelyOrdered_iff_of_isDiagramLift (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (ho : o.Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val)
    {α : Canon.Skein.StatedTangle S.punctured} {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (hT : Export.IsDiagramLift α T) :
    α.IsPositivelyOrdered ↔ Skein.StatedTangle.IsPositivelyOrdered o T := by
  refine ⟨fun h => Export.isPositivelyOrdered_of_isDiagramLift hM o ho h hT, fun h p q hpq => ?_⟩
  obtain ⟨ρ, hρ, hα, rfl⟩ := hT
  have hmem : ∀ e : α.End, ((α.endPoint e).proj.1, (α.endPoint e).height) ∈
      (Skein.StatedTangle.ofParam hα fun j b => α.state (j, b)).1.1 := fun e =>
    Or.inr (mem_iUnion.2 ⟨e.1, (Canon.Skein.endTime e.2, 0),
      ⟨by cases e.2 <;> simp [Canon.Skein.endTime], by simp⟩,
      Prod.ext rfl ((congrArg (_ + ·) (mul_zero ρ)).trans (add_zero _))⟩)
  exact h _ (hmem p) _ (hmem q) ((boundaryPrecedes_iff hM ho).1 hpq)

end Marked

end SharedLemmasB.PositiveOrder

end
