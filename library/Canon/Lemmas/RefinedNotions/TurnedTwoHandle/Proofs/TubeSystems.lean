/-
Complete systems of circles on the sides below the tube of a knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.OtherSide
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CoreDiagram
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FrameBands
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.EmbeddingImage
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SurgeredSides
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TubeTunnels
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.DualFilling
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.OfficialBodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries

/-!
# Systems of circles below a tube

A side of a based three-manifold which leaves the closed tube of a knot above it is, up to a
diffeomorphism, the exterior of the tube with tunnels. So the circles around the tunnels and a
meridian of the tube bound discs above the side, and the circles around the tunnels and a parallel
do so after surgery on the knot.

## Main results

* `RefinedNotions.isTransverse_parallel_meridian`: a parallel and a meridian on a surface.
* `RefinedNotions.isOfType_and_exists_upperCircles`: the circles of a filling on an embedded surface.
* `RefinedNotions.isCompleteSystem_compl`: complete systems of discs above a side.
* `RefinedNotions.exists_isExchangeSystem_of_isBelow`: the systems for both manifolds.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace RefinedNotions

open Canon FurtherTheory.FloerNaturality FloerAnalysis FloerAnalysis.Diag FloerAnalysis.Surgery
open GaugeAnalysis.KnotExterior Manifold3 Manifold3.TunnelFilling FurtherProofs.ContactClass
open FurtherProofs.FloerNaturality
open FurtherProofs.OpenBook (levelFn_eq_of_norm_eq)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The velocity of a curve of a surface in a tube, read in the coordinates of the tube. -/
theorem mfderiv_velocity_eq {F : BasedSurface} {κ : F → Y} (hκ : ContMDiff (𝓡 2) (𝓡 3) ∞ κ)
    {b : SimpleClosedCurve (𝓡 2) F} {c : ℝ → ℝ × ℂ} (hb : ∀ s, κ (b s) = T 0 (c s)) {s : ℝ}
    {v : ℝ × ℂ} (hc : HasDerivAt c v s) :
    mfderiv (𝓡 2) (𝓡 3) κ (b s) (b.velocity s) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (c s) v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (κ ∘ b.toFun) s _ :=
    ((hκ.mdifferentiableAt (by simp)).hasMFDerivAt (x := b s)).comp s
      (b.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (T 0 ∘ c) s _ :=
    (((T.contMDiff_self 0).mdifferentiableAt (by simp)).hasMFDerivAt (x := c s)).comp s
      hc.hasFDerivAt.hasMFDerivAt
  have h3 : κ ∘ b.toFun = T 0 ∘ c := funext hb
  refine (DFunLike.congr_fun (hasMFDerivAt_unique h1 (h3 ▸ h2)) (1 : ℝ)).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (c s) ((1 : ℝ) • v) = _
  rw [one_smul]

/-- Two vectors of the plane which a linear map takes to the images of independent vectors. -/
private theorem span_eq_top_of_map_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] W} {D : V →ₗ[ℝ] W} {x y : V}
    {u v : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![x, y]) (hD : Injective D)
    (hu : L u = D x) (hv : L v = D y) : Submodule.span ℝ {u, v} = ⊤ := by
  have h1 : LinearIndependent ℝ ![u, v] := LinearIndependent.pair_iff.2 fun s t hst =>
    LinearIndependent.pair_iff.1 h s t (hD (by
      rw [map_add, map_smul, map_smul, ← hu, ← hv, map_zero, ← map_smul, ← map_smul, ← map_add, hst,
        map_zero]))
  have h2 := h1.span_eq_top_of_card_eq_finrank (by simp)
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty] at h2

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- On a surface through a torus about a knot a parallel and a meridian cross once,
transversally. -/
theorem isTransverse_parallel_meridian {F : BasedSurface} {κ : F → Y}
    (hκ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ κ) {a θ : ℝ} {b b' : SimpleClosedCurve (𝓡 2) F}
    (hb : ∀ s, κ (b s) = T 0 (2 * π * s - θ, (Circle.exp θ : ℂ)))
    (hb' : ∀ s, κ (b' s) = T 0 (a, (Circle.exp (2 * π * s) : ℂ))) :
    b.IsTransverse b' ∧ ∃ x, b.range ∩ b'.range = {x} := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have h1 : κ (b ((a + θ) / (2 * π))) = T 0 (a, (Circle.exp θ : ℂ)) := by
    rw [hb, mul_div_cancel₀ _ hπ, add_sub_cancel_right]
  have h2 : κ (b' (θ / (2 * π))) = T 0 (a, (Circle.exp θ : ℂ)) := by
    rw [hb', mul_div_cancel₀ _ hπ]
  have hx : b ((a + θ) / (2 * π)) = b' (θ / (2 * π)) :=
    hκ.isEmbedding.injective (h1.trans h2.symm)
  have hab : b.range ∩ b'.range = {b' (θ / (2 * π))} := by
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, hx⟩, ⟨_, rfl⟩⟩)
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    refine hκ.isEmbedding.injective ?_
    have h3 : κ (b' t) = κ (b s) := congrArg κ ht
    rw [h2, ← h3, hb', T.disc_eq_of_apply_eq ((hb' t).symm.trans (h3.trans (hb s)))]
  refine ⟨Surface.Transversality.isTransverse_of_inter_eq_singleton hab hx rfl ?_, _, hab⟩
  have hv := mfderiv_velocity_eq hκ.contMDiff hb (s := (a + θ) / (2 * π))
    ((((hasDerivAt_id _).const_mul (2 * π)).sub_const θ).prodMk (hasDerivAt_const _ _))
  obtain ⟨v, hv0, hv1⟩ : ∃ v : ℂ, v ≠ 0 ∧
      HasDerivAt (fun s : ℝ => (Circle.exp (2 * π * s) : ℂ)) v (θ / (2 * π)) := by
    refine ⟨_, ?_, ((((hasDerivAt_id _).const_mul (2 * π)).ofReal_comp.mul_const
      Complex.I).cexp).congr_of_eventuallyEq (.of_forall fun s => Circle.coe_exp _)⟩
    simp [Real.pi_ne_zero]
  have hv' := mfderiv_velocity_eq hκ.contMDiff hb' ((hasDerivAt_const _ a).prodMk hv1)
  rw [hx, mul_div_cancel₀ _ hπ, add_sub_cancel_right] at hv
  rw [mul_div_cancel₀ _ hπ] at hv'
  have hl : LinearIndependent ℝ ![((2 * π * 1, 0) : ℝ × ℂ), (0, v)] :=
    LinearIndependent.pair_iff.2 fun s t h => by simpa [Real.pi_ne_zero, hv0] using h
  exact span_eq_top_of_map_eq hl (T.mfderiv_self_bijective 0 (a, (Circle.exp θ : ℂ))).1 hv hv'

/-- **The upper circles on an embedded surface**, which has genus one more than the number of
tunnels. -/
theorem isOfType_and_exists_upperCircles {oY : Manifold.Orientation (𝓡 3) Y}
    (hT : T.PreservesOrientation oY) {t : ℕ} {φ : Fin t → E3 → Y}
    (hφ : IsTunnelCharts T.closedTube φ) (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    {F : BasedSurface} {κ : F → Y} (hκ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ κ)
    (hr : range κ = frontier (tunnelBody T φ)) :
    Surface.IsOfType F (t + 1) 0 0 ∧ ∀ {c : Fin t → ℝ}, (∀ i, |c i| < 1) → ∀ {p q r s : ℤ},
      s * p - q * r = 1 → ∀ {x : ℝ}, Disjoint (range (slopeLoop T p q r s fun _ => x))
        (⋃ i, φ i '' closedFeet) → ∃ b : Fin (t + 1) → Circle → F,
          (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b j)) ∧
          (∀ j u, κ (b j u) = upperCircle T φ c p q r s (fun _ => x) j u) ∧
          (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
          IsConnected (⋃ j, range (b j))ᶜ := by
  obtain ⟨S, _, _, _, _, _, _, oS, C, h⟩ := exists_surfaceCollar oY hφ hH
  have hlev : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (level C) := by
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (contMDiff_level h.isLocalDiffeomorph) (fun x y e => congrArg Prod.fst (h.injective e))
      fun x a b hab => ?_
    erw [show level C = C ∘ fun y : S => (y, (0 : ℝ)) from rfl,
      mfderiv_comp x (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)] at hab
    have h1 := ((h.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective hab
    erw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id,
      mfderiv_const] at h1
    exact congrArg Prod.fst h1
  obtain ⟨δ, hδ⟩ := hlev.exists_diffeomorph_of_range_eq hκ (h.range_level.trans hr.symm)
  refine ⟨(h.isOfType hT hφ hH).of_homeomorph δ.toHomeomorph,
    fun {c} hc {p q r s} hdet {x} hx => ?_⟩
  obtain ⟨b, hb, hbC, hd, hconn⟩ := exists_upperCircles h hφ hc hdet contMDiff_const hx
  refine ⟨fun j => δ ∘ b j, fun j => (hb j).diffeomorph_comp δ, fun j u => (hδ _).trans (hbC j u),
    fun i j hij => ?_, ?_⟩
  · simp only [range_comp]
    exact (disjoint_image_iff δ.injective).2 (hd hij)
  · simp only [range_comp, ← image_iUnion]
    rw [← image_compl_eq (f := ⇑δ) δ.bijective]
    exact hconn.image _ δ.continuous.continuousOn

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A straight circle of a slope off a closed set can be moved off a point too. -/
theorem exists_disjoint_slopeLoop {p q r s : ℤ} (hdet : s * p - q * r = 1) {Z : Set Y}
    (hZ : IsClosed Z) {x₀ : ℝ} (h : Disjoint (range (slopeLoop T p q r s fun _ => x₀)) Z) (w : Y) :
    ∃ x : ℝ, Disjoint (range (slopeLoop T p q r s fun _ => x)) Z ∧
      w ∉ range (slopeLoop T p q r s fun _ => x) := by
  by_cases hw : w ∈ range (slopeLoop T p q r s fun _ => x₀)
  swap
  · exact ⟨x₀, h, hw⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ θ ∈ Icc (-π) π, slopePoint T p q r s (x, θ) ∉ Z :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ =>
      contMDiff_slopePoint.continuous.continuousAt.eventually (hZ.isOpen_compl.mem_nhds fun h0 =>
        disjoint_left.1 h ⟨Circle.exp θ, slopeLoop_exp hdet _ θ⟩ h0)
  have h2 : ∀ᶠ x in 𝓝 x₀, |x₀ - x| < 2 * π :=
    (continuous_const.sub continuous_id).abs.continuousAt.eventually
      (gt_mem_nhds (by simpa using Real.pi_pos))
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[≠] x₀, x ≠ x₀)).exists
  refine ⟨x, disjoint_left.2 ?_, fun hw' => ?_⟩
  · rintro _ ⟨u, rfl⟩ hu
    exact hx1 _ ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩ hu
  · obtain ⟨u, rfl⟩ := hw
    obtain ⟨k, hk⟩ := (mem_range_slopeLoop_iff hdet (x := (x₀, Complex.arg (u : ℂ)))).1 hw'
    simp only at hk
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hx2
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hx2 : |k| < 1), Int.cast_zero, zero_mul] at hk
    exact hx (sub_eq_zero.1 hk).symm

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Circles around tunnels can be moved off a point. -/
theorem exists_sideCircle_ne {t : ℕ} {φ : Fin t → E3 → Y} {A : Set Y} (hφ : IsTunnelCharts A φ)
    (w : Y) : ∃ c : Fin t → ℝ, (∀ i, |c i| < 1) ∧ ∀ i u, φ i (sidePoint (c i) u) ≠ w := by
  have key : ∀ i, ∃ c : ℝ, |c| < 1 ∧ ∀ u, φ i (sidePoint c u) ≠ w := fun i => by
    by_cases h : ∃ u, φ i (sidePoint 0 u) = w
    · obtain ⟨u, rfl⟩ := h
      refine ⟨1 / 2, by norm_num, fun v hv => ?_⟩
      have := congrArg (· 2) ((hφ.1 i).2 hv)
      norm_num [sidePoint_two] at this
    · exact ⟨0, by simp, fun u hu => h ⟨u, hu⟩⟩
  choose c hc hcw using key
  exact ⟨c, hc, hcw⟩

/-- **Complete systems of discs above a side** are complete systems of the loops that die there. -/
theorem isCompleteSystem_compl {X : BasedThreeManifold} {U : BasedSide X} {V : Set X.carrier}
    (hV : U.carrier = V) {F : BasedSurface} {i : C(F, X.carrier)}
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hr : range i = frontier V)
    (h : ∀ x, i x ∈ Vᶜ) {g : ℕ} (hg : 0 < g) (hF : Surface.IsOfType F g 0 0)
    {a : Fin g → Circle → F} (ha : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a k))
    (hd : Pairwise fun j k => Disjoint (range (a j)) (range (a k)))
    (hw : ∀ k, F.point ∉ range (a k)) (hc : IsConnected (⋃ k, range (a k))ᶜ)
    (hb : ∀ k, BoundsIn i (.ofCircle (a k) (ha k)) Vᶜ) :
    (dyingLoops i h).IsCompleteSystem fun k => .ofCircle (a k) (ha k) := by
  obtain rfl := hV
  obtain ⟨f, hf, hs⟩ := U.exists_isSplittingSet
  obtain ⟨H, m, hm, -⟩ := Canon.IsSplittingSet.exists_middleSurface (M := X.toClosed) hf hs
  obtain ⟨h1, h2, h3⟩ := MOV.IsSide.reverse (M := X.toClosed) (U := U.carrier) ⟨⟨H, m⟩, hm.symm⟩
  have key : ∀ A : Set X.carrier, closure (closure U.carrier)ᶜ = A → ∀ h : ∀ x, i x ∈ A,
      (∀ k, BoundsIn i (.ofCircle (a k) (ha k)) A) →
        (dyingLoops i h).IsCompleteSystem fun k => .ofCircle (a k) (ha k) := by
    rintro _ rfl h hb
    exact isCompleteSystem_dyingLoops (M := X.toClosed.reverse) h1 hi (hr.trans h3.symm) h hg hF
      (by simpa only [SimpleClosedCurve.range_ofCircle] using hd)
      (by simpa only [SimpleClosedCurve.range_ofCircle] using hw)
      (by simpa only [SimpleClosedCurve.range_ofCircle] using hc) hb
  exact key _ h2 h hb

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A point off the circles around the tunnels and the one of the slope. -/
theorem notMem_range_upperCircle {t : ℕ} {φ : Fin t → E3 → Y} {c : Fin t → ℝ} {p q r s : ℤ}
    {f : Circle → ℝ} {w : Y} (hc : ∀ i u, φ i (sidePoint (c i) u) ≠ w)
    (hw : w ∉ range (slopeLoop T p q r s f)) (j : Fin (t + 1)) :
    w ∉ range (upperCircle T φ c p q r s f j) := by
  rintro ⟨u, hu⟩
  induction j using Fin.lastCases with
  | last => exact hw ⟨u, by simpa [upperCircle] using hu⟩
  | cast i => exact hc i u (by simpa [upperCircle] using hu)

section Filling

variable {oY : Manifold.Orientation (𝓡 3) Y} {p q r s : ℤ} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The upper circles bound discs** in what a map makes of the upper piece of a filling. -/
theorem boundsIn_upperCircle (Fl : Filling oY T p q r s M oM) {t : ℕ} {φ : Fin t → E3 → Y}
    (hφ : IsTunnelCharts T.closedTube φ) {c : Fin t → ℝ} (hc : ∀ i, |c i| < 1) {x : ℝ}
    (hx : Disjoint (range (slopeLoop T p q r s fun _ => x)) (⋃ i, φ i '' closedFeet))
    {F : BasedSurface} {N : Type*} [TopologicalSpace N] {i : C(F, N)} {κ : F → Y} {Ψ : M → N}
    (hΨ : Continuous Ψ) {A : Set N} (hA : MapsTo Ψ (Fl.upperBody φ) A)
    (hi : ∀ z, i z = Ψ (Fl.extend (κ z))) {b : Circle → F}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b) {j : Fin (t + 1)}
    (hbj : ∀ u, κ (b u) = upperCircle T φ c p q r s (fun _ => x) j u) :
    BoundsIn i (SimpleClosedCurve.ofCircle b hb) A := by
  obtain ⟨D, hD, hDU, -, hDu⟩ := exists_upperDisc hφ hc continuous_const hx Fl j
  refine boundsIn_ofCircle hb ⟨⟨fun z => Ψ (D z), hΨ.comp hD.continuous⟩, ?_, fun ζ u h => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hA (hDU (mem_range_self z))
  · exact (congrArg Ψ (hDu ζ u h)).trans ((hbj u).symm ▸ (hi (b u)).symm)

end Filling

section Dual

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  (E : DualTube X X₀ T)

/-- A map of the manifold which moves nothing near the core is one of the surgered manifold. -/
theorem DualTube.continuous_conj {Φ : X.carrier → X.carrier} (hΦ : Continuous Φ) (hi : Injective Φ)
    {l : ℝ} (hl : -1 < l) (h : ∀ x, levelFn T x ≤ l → Φ x = x) :
    Continuous fun y => E.toBase.symm (Φ (E.toBase y)) := by
  have hlev : ∀ y, levelFn T (E.toBase y) = levelFn E.tube y := fun y =>
    levelFn_eq_of_norm_eq fun r => E.exists_norm_eq_iff y r
  have hcore : ∀ {Z : BasedThreeManifold} {L : Knot.Link (𝓡 3) Z.carrier 1} (R : Knot.Tube L) t,
      levelFn R (L 0 t) = -1 := fun R t => by
    rw [← R.core 0 t, levelFn_apply, profile_of_le (by simp)]
    simp
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range (E.knot 0)
  · refine continuousAt_id.congr ?_
    obtain ⟨t, rfl⟩ := hy
    filter_upwards [(contMDiff_levelFn E.tube).continuous.continuousAt.eventually
      (gt_mem_nhds ((hcore E.tube t).trans_lt hl))] with z hz
    rw [h _ ((hlev z).trans_le hz.le), E.toBase.symm_apply_apply]
    rfl
  · have h1 : Φ (E.toBase y) ∉ range (K 0) := fun ⟨t, ht⟩ => by
      have h2 := h (K 0 t) ((hcore T t).trans_le hl.le)
      exact hy ((E.toBase_mem_core_iff y).1 ⟨t, hi (h2.trans ht)⟩)
    exact (DualTube.contMDiffAt_symm E h1).continuousAt.comp (f := fun y => Φ (E.toBase y))
      (hΦ.continuousAt.comp (E.contMDiffAt_toBase y hy).continuousAt)

/-- The closure of a set off the tube, in the surgered manifold. -/
theorem DualTube.closure_preimage {U : Set X.carrier} (hT : Disjoint T.closedTube (closure U)) :
    closure (E.toBase ⁻¹' U) = E.toBase ⁻¹' closure U := by
  have hc : ContinuousOn E.toBase.symm (closure U) := fun x hx =>
    (DualTube.contMDiffAt_symm E fun h => disjoint_left.1 hT (range_subset_closedTube T h)
      hx).continuousAt.continuousWithinAt
  rw [← E.toBase.image_symm_eq_preimage, ← E.toBase.image_symm_eq_preimage]
  exact subset_antisymm (closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed) hc.image_closure

/-- The frontier of an open set off the tube, in the surgered manifold. -/
theorem DualTube.frontier_preimage {U : Set X.carrier} (hU : IsOpen U)
    (hT : Disjoint T.closedTube (closure U)) :
    frontier (E.toBase ⁻¹' U) = E.toBase ⁻¹' frontier U := by
  have h2 : IsOpen (E.toBase ⁻¹' U) := isOpen_iff_mem_nhds.2 fun y hy =>
    (E.contMDiffAt_toBase y (DualTube.notMem_core E fun h => disjoint_left.1 hT h
      (subset_closure hy))).continuousAt (hU.mem_nhds hy)
  rw [h2.frontier_eq, hU.frontier_eq, DualTube.closure_preimage E hT, preimage_sdiff]

/-- A surface off the core is one of the surgered manifold. -/
theorem DualTube.isSmoothEmbedding_of_toBase {F : BasedSurface} {i : C(F, X.carrier)}
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hK : ∀ x, i x ∉ range (K 0))
    {i₀ : C(F, X₀.carrier)} (hi₀ : ∀ x, E.toBase (i₀ x) = i x) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i₀ := by
  have h1 : (i₀ : F → X₀.carrier) = E.toBase.symm ∘ i := funext fun x =>
    (E.toBase.symm_apply_apply _).symm.trans (congrArg E.toBase.symm (hi₀ x))
  have h2 : ContMDiff (𝓡 2) (𝓡 3) ∞ i₀ := fun x => h1 ▸
    (DualTube.contMDiffAt_symm E (hK x)).comp x (hi.contMDiff x)
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) h2
    (fun x y h => hi.isEmbedding.injective (by rw [← hi₀, h, hi₀])) fun x => ?_
  have h3 := hi.isImmersion.injective_mfderiv (by simp) x
  have h4 : i₀ x ∉ range (E.knot 0) := fun h => hK x (hi₀ x ▸ (E.toBase_mem_core_iff _).2 h)
  rw [show (i : F → X.carrier) = E.toBase ∘ i₀ from (funext hi₀).symm,
    mfderiv_comp x ((E.contMDiffAt_toBase _ h4).mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp))] at h3
  exact Injective.of_comp h3

/-- **Sides below the tube have a system for both manifolds.**  On the boundary of a side which
leaves the tube of a knot above it there are circles that bound discs above the side, and all but
one do so after surgery on the knot too, where the last one is exchanged for a dual one.  The last
ones are a meridian and a parallel of the tube, moved by a diffeomorphism that fixes a neighbourhood
of the core. -/
theorem exists_isExchangeSystem_of_isBelow {f : X.carrier → ℝ}
    (hf : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hw : X.basepoint ∉ T.closedTube) {U : BasedSide X} (hU : U.IsBelow f T.closedTube)
    {F : BasedSurface} {i : C(F, X.carrier)} (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i)
    (hr : range i = frontier U.carrier) {i₀ : C(F, X₀.carrier)} (hi₀ : ∀ x, E.toBase (i₀ x) = i x)
    (h₀ : ∀ x, i₀ x ∈ (E.toBase ⁻¹' U.carrier)ᶜ) (h : ∀ x, i x ∈ U.carrierᶜ) :
    ∃ (t : ℕ) (b b' : Fin (t + 1) → SimpleClosedCurve (𝓡 2) F)
      (Φ : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.carrier) (x y : ℝ),
      IsExchangeSystem ⊤ (dyingLoops i₀ h₀) (dyingLoops i h) b b' ∧
      (∀ j ≠ Fin.last t, (b j).range = (b' j).range) ∧ (∀ y, levelFn T y ≤ -1 / 4 → Φ y = y) ∧
      (∀ s, i (b' (Fin.last t) s) = Φ (T 0 (x, (Circle.exp (-(2 * π * s)) : ℂ)))) ∧
      ∀ s, i (b (Fin.last t) s) = Φ (T 0 (2 * π * s + y, (Circle.exp y : ℂ))) := by
  -- the mirrored tube
  have hlev : ∀ x, levelFn T.conj x = levelFn T x := fun x => levelFn_eq_of_norm_eq fun r =>
    ⟨fun ⟨p, hp, hx⟩ => ⟨(p.1, starRingEnd ℂ p.2), by simpa using hp, by
      rw [← hx, T.conj_apply]; simp⟩, fun ⟨p, hp, hx⟩ => ⟨(p.1, starRingEnd ℂ p.2),
        by simpa using hp, by rw [← hx, T.conj_apply]⟩⟩
  have hT : T.conj.closedTube = T.closedTube := Set.ext fun x => by
    rw [mem_closedTube_iff_levelFn, mem_closedTube_iff_levelFn, hlev]
  obtain ⟨t, φ, a, θ, Φ, hφ, hH, ha, hθ, hΦ, hid⟩ := exists_tunnelCharts_of_isBelow (T := T.conj)
    (f := f) (fun x hx => by simpa only [hlev] using hf x ((hlev x).symm.trans hx))
    (hT.symm ▸ hw) (U := U) (hT.symm ▸ hU)
  -- the surface, turned back to the tube with tunnels
  have hκ : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (Φ.symm ∘ i) := hi.diffeomorph_comp Φ.symm
  have hκr : range (Φ.symm ∘ i) = frontier (tunnelBody T.conj φ) := by
    rw [range_comp, hr, ← frontier_compl, ← hΦ]
    exact (Φ.symm.toHomeomorph.image_frontier _).trans
      (congrArg frontier (Φ.toEquiv.symm_image_image _))
  have hκK : ∀ x, Φ.symm (i x) ∈ K.complement := fun x => by
    have h1 : Φ.symm (i x) ∈ frontier (tunnelBody T.conj φ) := hκr ▸ mem_range_self x
    rw [← frontier_compl] at h1
    exact tunnelExterior_subset_complement (T := T.conj) (frontier_subset_closure h1)
  obtain ⟨oY, hoY⟩ : ∃ o, T.conj.PreservesOrientation o :=
    (T.conj.preserves_or_preserves_neg 0 X.orientation stdOrientationRealComplex).elim
      (fun h => ⟨_, fun j => Subsingleton.elim 0 j ▸ h⟩)
      fun h => ⟨_, fun j => Subsingleton.elim 0 j ▸ h⟩
  obtain ⟨hF, hcirc⟩ := isOfType_and_exists_upperCircles hoY hφ hH hκ hκr
  obtain ⟨c, hc, hcw⟩ := exists_sideCircle_ne hφ (Φ.symm (i F.point))
  have hZ : IsClosed (⋃ i, φ i '' closedFeet) := isClosed_iUnion_of_finite fun i =>
    (isCompact_closedFeet.image (continuous_chart hφ i)).isClosed
  have ha' : Disjoint (range (slopeLoop T.conj 1 0 0 1 fun _ => a)) (⋃ i, φ i '' closedFeet) :=
    disjoint_iUnion_right.2 fun j => by
      refine (ha j).mono ?_ (image_subset_range _ _)
      rintro _ ⟨u, rfl⟩
      exact ⟨u, by simp [slopeLoop]⟩
  have hθ' : Disjoint (range (slopeLoop T.conj 0 1 (-1) 1 fun _ => -θ)) (⋃ i, φ i '' closedFeet) :=
    disjoint_iUnion_right.2 fun j => by
      refine (hθ j).mono ?_ (image_subset_range _ _)
      rintro _ ⟨u, rfl⟩
      exact ⟨(u : ℂ).arg - θ, by simp [slopeLoop, sub_eq_add_neg]⟩
  obtain ⟨x, hx, hxw⟩ := exists_disjoint_slopeLoop (by norm_num) hZ ha' (Φ.symm (i F.point))
  obtain ⟨y, hy, hyw⟩ := exists_disjoint_slopeLoop (by norm_num) hZ hθ' (Φ.symm (i F.point))
  obtain ⟨b', hbs', hb', hd', hcon'⟩ := hcirc hc (by norm_num) hx
  obtain ⟨b, hbs, hb, hd, hcon⟩ := hcirc hc (by norm_num) hy
  have hκi := hκ.isEmbedding.injective
  have hbb : ∀ j : Fin t, b j.castSucc = b' j.castSucc := fun j => funext fun u =>
    hκi ((hb _ u).trans (Eq.trans (by simp [upperCircle]) (hb' _ u).symm))
  have hrb : ∀ j ≠ Fin.last t, (SimpleClosedCurve.ofCircle (b j) (hbs j)).range =
      (SimpleClosedCurve.ofCircle (b' j) (hbs' j)).range := fun j hj => by
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    rw [SimpleClosedCurve.range_ofCircle, SimpleClosedCurve.range_ofCircle, hbb]
  have hmer : ∀ s : ℝ, Φ.symm (i (b' (Fin.last t) (Circle.exp (2 * π * s)))) =
      T.conj 0 (x, (Circle.exp (2 * π * s) : ℂ)) := fun s => (hb' _ _).trans (by
    rw [upperCircle, Fin.snoc_last, slopeLoop_exp (by norm_num), slopePoint]
    simp)
  have hpar : ∀ s : ℝ, Φ.symm (i (b (Fin.last t) (Circle.exp (2 * π * s)))) =
      T.conj 0 (2 * π * s - -y, (Circle.exp (-y) : ℂ)) := fun s => (hb _ _).trans (by
    rw [upperCircle, Fin.snoc_last, slopeLoop_exp (by norm_num), slopePoint]
    simp)
  refine ⟨t, fun j => .ofCircle (b j) (hbs j), fun j => .ofCircle (b' j) (hbs' j), Φ, x, y,
    ⟨?_, ?_, fun j k hjk => ?_, fun j => ?_⟩, hrb, fun y hy => hid y ((hlev y).trans_le hy),
    fun s => ?_, fun s => ?_⟩
  · obtain ⟨U₀, hU₀⟩ := DualTube.exists_side E hf hw hU
    obtain ⟨g, -, -, ⟨Z, k, hs, hk⟩, hdis⟩ := hU
    have hUo : IsOpen U.carrier := hk ▸ isOpen_lt hs.cut.contMDiff.continuous continuous_const
    have hTU : Disjoint T.closedTube (closure U.carrier) :=
      disjoint_left.2 fun x hx => hdis x hx fun h => hw (h ▸ hx)
    have hr₀ : range i₀ = frontier (E.toBase ⁻¹' U.carrier) := by
      rw [DualTube.frontier_preimage E hUo hTU, ← hr]
      exact Set.ext fun z => ⟨fun ⟨x, hx⟩ => ⟨x, hx ▸ (hi₀ x).symm⟩, fun ⟨x, hx⟩ =>
        ⟨x, E.toBase.injective ((hi₀ x).trans hx)⟩⟩
    have hi₀' := DualTube.isSmoothEmbedding_of_toBase E hi (fun x hx => disjoint_left.1 hTU
      (DualTube.range_subset_closedTube T hx) (frontier_subset_closure (hr ▸ mem_range_self x))) hi₀
    refine isCompleteSystem_compl hU₀ hi₀' hr₀ h₀ (Nat.succ_pos t) hF hbs hd ?_ hcon fun j => ?_
    · rintro k ⟨u, hu⟩
      exact notMem_range_upperCircle hcw hyw k ⟨u, (hb k u).symm.trans (congrArg _ hu)⟩
    · obtain ⟨Fl, hFl⟩ := exists_dualFilling E (T' := T.conj) one_ne_zero fun s w => by
        rw [T.conj_apply, one_mul]
      have hup : Fl.upperBody φ = E.toBase ⁻¹' tunnelBody T.conj φ := by
        rw [← compl_inj_iff, Fl.compl_upperBody hφ, ← preimage_compl,
          ← E.toBase.image_symm_eq_preimage]
        exact image_congr fun y hy => hFl y (tunnelExterior_subset_complement (subset_closure hy))
      refine boundsIn_upperCircle Fl hφ hc hy (DualTube.continuous_conj E Φ.continuous Φ.injective
        (l := -1 / 4) (by norm_num) fun x hx => hid x ((hlev x).trans_le hx)) (fun z hz => ?_)
        (κ := Φ.symm ∘ i) (fun z => ?_) (hbs j) (hb j)
      · rw [hup] at hz
        rw [← preimage_compl, ← hΦ, mem_preimage, E.toBase.apply_symm_apply]
        exact mem_image_of_mem Φ hz
      · refine E.toBase.injective ?_
        rw [hi₀, E.toBase.apply_symm_apply, hFl ((Φ.symm ∘ i) z) (hκK z), E.toBase.apply_symm_apply]
        exact (Φ.apply_symm_apply _).symm
  · refine isCompleteSystem_compl rfl hi hr h (Nat.succ_pos t) hF hbs' hd' ?_ hcon' fun j => ?_
    · rintro k ⟨u, hu⟩
      exact notMem_range_upperCircle hcw hxw k ⟨u, (hb' k u).symm.trans (congrArg _ hu)⟩
    · refine boundsIn_upperCircle (Filling.meridian hoY) hφ hc hx (Ψ := Φ) (κ := Φ.symm ∘ i)
        Φ.continuous ?_ (fun z => ?_) (hbs' j) (hb' j)
      · rw [Filling.upperBody_meridian hoY hφ, ← hΦ]
        exact mapsTo_image _ _
      · exact ((congrArg Φ (Filling.extend_meridian hoY (hκK z))).trans
          (Φ.apply_symm_apply _)).symm
  · rw [SimpleClosedCurve.range_ofCircle, SimpleClosedCurve.range_ofCircle]
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl hjk
      | cast k => exact hbb k ▸ hd hjk
    | cast j => exact hbb j ▸ hd' hjk
  · by_cases hj : j = Fin.last t
    · subst hj
      exact .inr ⟨Body.bounds_top _,
        isTransverse_parallel_meridian hκ (T := T.conj) (a := x) (θ := -y) hpar hmer⟩
    · exact .inl (hrb j hj)
  · refine ((Φ.symm_apply_eq).1 (hmer s)).trans (congrArg Φ ?_)
    rw [T.conj_apply, Circle.exp_neg, Circle.coe_inv_eq_conj]
  · refine ((Φ.symm_apply_eq).1 (hpar s)).trans (congrArg Φ ?_)
    rw [T.conj_apply, sub_neg_eq_add, Circle.exp_neg, ← Circle.coe_inv_eq_conj, inv_inv]

end Dual

end RefinedNotions
