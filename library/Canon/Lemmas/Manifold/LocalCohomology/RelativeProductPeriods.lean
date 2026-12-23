/-
Closed forms on a product of manifolds with boundary, zero on parts of the boundary, are detected
by their periods.
-/
import Canon.Lemmas.Manifold.DifferentialForm.CylinderHomotopy
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.LocalCohomology.ClosedBox
import Canon.Lemmas.Manifold.LocalCohomology.ClosedDuality
import Canon.Lemmas.Manifold.LocalCohomology.ExternalPeriods
import Canon.Lemmas.Manifold.LocalCohomology.HalfSpaceContraction
import Canon.Lemmas.Manifold.LocalCohomology.NormalRepresentative
import Canon.Lemmas.Manifold.LocalCohomology.ProductConditions

/-!
# Periods on products of manifolds with boundary

Let `X` and `Y` be compact oriented manifolds whose boundaries are split into closed parts `R₁`,
`R₂` and `S₁`, `S₂`.  A closed form on `X × Y` with the condition of `R₁` and `S₁` is exact for
this condition if its integrals against the external products of closed forms vanishing near
`R₂` and near `S₂` vanish.  The proof is the induction over the compact subsets of `X` of
`Manifold.LocalCohomology.IsExternalPair.union`; over the preimage of a box the form is pulled
back from `Y` up to an exact one, by a contraction which keeps `R₁`.

## Main results

* `Manifold.LocalCohomology.exists_dual_family_relative`: dual families on one factor.
* `Manifold.LocalCohomology.isExternalPair_tangentialZero`
* `Manifold.LocalCohomology.mem_coboundariesOn_productTangentialZero_of_periods_eq_zero`
* `Manifold.LocalCohomology.exists_extDeriv_eq_of_periods_eq_zero`: with test forms which vanish
  near the parts.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

/-- **Dual families relative to a part of the boundary.**  Finitely many closed forms of degree
`j` zero on `S₂` and of degree `q` zero on `S₁` such that every closed form of the first kind is,
up to an exact one, the combination of the first with the pairings with the second as
coefficients. -/
theorem exists_dual_family_relative {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
    [IsManifold (𝓡∂ (k + 1)) ∞ M] {S₁ S₂ : Set M} (o : Orientation (𝓡∂ (k + 1)) M)
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (hd : Disjoint S₁ S₂)
    (hb : (𝓡∂ (k + 1)).boundary M = S₁ ∪ S₂) {j q : ℕ} (h : q + j = k + 1) :
    ∃ (m : ℕ) (φ : Fin m → (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin j]→L[ℝ] ℝ)
      (ψ : Fin m → (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ),
      (∀ i, φ i ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero S₂) univ j) ∧
      (∀ i, ψ i ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero S₁) univ q) ∧
      ∀ α ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero S₂) univ j,
        α - ∑ i, pairing o (ψ i) α • φ i ∈
          coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero S₂) univ j := by
  set Z := cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero S₂) (univ : Set M) j
  set B := coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero S₂) (univ : Set M) j
  have : FiniteDimensional ℝ (Z ⧸ B.comap Z.subtype) :=
    finiteDimensional_relative hS₂ (hb ▸ subset_union_right)
      (eventually_mem_of_boundary_eq_union hS₁ hd.symm (hb.trans (union_comm _ _))) j
  set b := finBasis ℝ (Z ⧸ B.comap Z.subtype)
  choose φ hφ using fun i => Submodule.Quotient.mk_surjective (B.comap Z.subtype) (b i)
  choose ψ hψ hψv using fun i =>
    exists_pairing_eq_relative (o := o) hS₁ hS₂ hd hb h (b.coord i)
  refine ⟨finrank ℝ (Z ⧸ B.comap Z.subtype), fun i => (φ i).1, ψ, fun i => (φ i).2, hψ,
    fun α hα => ?_⟩
  have hsum : Submodule.Quotient.mk (p := B.comap Z.subtype)
      ((⟨α, hα⟩ : Z) - ∑ i, pairing o (ψ i) α • φ i) = 0 := by
    rw [← Submodule.mkQ_apply, map_sub, map_sum]
    simp only [map_smul, Submodule.mkQ_apply, hφ, hψv _ ⟨α, hα⟩, Basis.coord_apply]
    exact sub_eq_zero.2 (b.sum_repr _).symm
  simpa using (Submodule.Quotient.mk_eq_zero _).1 hsum

variable {a b : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (a + 1)) X] [IsManifold (𝓡∂ (a + 1)) ∞ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (b + 1)) Y]
  [IsManifold (𝓡∂ (b + 1)) ∞ Y]

/-- Along a homotopy of the first factor, the pull-back of a form with the condition vanishes at
`((x, y), t)` on vectors whose component in `X` is tangent to `R` if the homotopy keeps `R` at
`(x, t)`, and on vectors whose component in `Y` is tangent to `S`. -/
theorem pullback_homotopy_apply_eq_zero {R : Set X} {S : Set Y} {U : Set X} {m : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) z [⋀^Fin m]→L[ℝ] ℝ}
    (hη : η ∈ smoothFormsOn (productTangentialZero R S) (U ×ˢ (univ : Set Y)) m)
    {G : X × ℝ → X} (hG : ContMDiff ((𝓡∂ (a + 1)).prod 𝓘(ℝ)) (𝓡∂ (a + 1)) ∞ G)
    {x : X} {y : Y} {t : ℝ} (hGU : G (x, t) ∈ U)
    (u : Fin m → (EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))) × ℝ)
    (hu : (G (x, t) ∈ R ∧ (∀ (v : EuclideanSpace ℝ (Fin (a + 1))) (s : ℝ), v 0 = 0 →
        (show EuclideanSpace ℝ (Fin (a + 1)) from
          mfderiv ((𝓡∂ (a + 1)).prod 𝓘(ℝ)) (𝓡∂ (a + 1)) G (x, t)
            ((v, s) : EuclideanSpace ℝ (Fin (a + 1)) × ℝ)) 0 = 0) ∧ ∀ i, (u i).1.1 0 = 0) ∨
      y ∈ S ∧ ∀ i, (u i).1.2 0 = 0) :
    pullback (((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))).prod 𝓘(ℝ)) ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1)))
      (fun w : (X × Y) × ℝ => (G (w.1.1, w.2), w.1.2)) η ((x, y), t) u = 0 := by
  set J := ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))).prod 𝓘(ℝ)
  set p : (X × Y) × ℝ := ((x, y), t)
  have hπ := ((hasMFDerivAt_fst (I := 𝓡∂ (a + 1)) (I' := 𝓡∂ (b + 1)) p.1).comp p
    (hasMFDerivAt_fst (I := (𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) (I' := 𝓘(ℝ)) p)).prodMk
      (hasMFDerivAt_snd (I := (𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) (I' := 𝓘(ℝ)) p)
  have hG' : HasMFDerivAt J ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1)))
      (fun w : (X × Y) × ℝ => (G (w.1.1, w.2), w.1.2)) p _ :=
    (((hG (x, t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hπ).prodMk
      ((hasMFDerivAt_snd (I := 𝓡∂ (a + 1)) (I' := 𝓡∂ (b + 1)) p.1).comp p
        (hasMFDerivAt_fst (I := (𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) (I' := 𝓘(ℝ)) p))
  refine (pullback_apply _ η p u).trans ?_
  rw [hG'.mfderiv]
  rcases hu with ⟨hR, hd, hv⟩ | ⟨hS, hv⟩
  · exact (hη _ ⟨hGU, trivial⟩).2.1 hR _ fun i => hd (u i).1.1 (u i).2 (hv i)
  · exact (hη _ ⟨hGU, trivial⟩).2.2 hS _ hv

variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]
  {R₁ R₂ : Set X} {S₁ S₂ : Set Y}
  (oX : Orientation (𝓡∂ (a + 1)) X) (oY : Orientation (𝓡∂ (b + 1)) Y)
  (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hR : Disjoint R₁ R₂)
  (hX : (𝓡∂ (a + 1)).boundary X = R₁ ∪ R₂)
  (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (hS : Disjoint S₁ S₂)
  (hY : (𝓡∂ (b + 1)).boundary Y = S₁ ∪ S₂)

include hR₁ hR₂ hR hX hS₁ hS₂ hS hY

/-- The tangential conditions of the parts are conditions under which periods are used. -/
theorem isExternalPair_tangentialZero :
    IsExternalPair oX oY (tangentialZero R₁) (tangentialZero R₂) (tangentialZero S₁)
      (tangentialZero S₂) (productTangentialZero R₁ S₁) (productTangentialZero R₂ S₂) where
  wedge_left := externalWedge_mem_productTangentialZero
  wedge_right := externalWedge_mem_productTangentialZero
  stable := isStableUnderExtDeriv_productTangentialZero (hX ▸ subset_union_left)
    (eventually_mem_of_boundary_eq_union hR₂ hR hX) (hY ▸ subset_union_left)
    (eventually_mem_of_boundary_eq_union hS₂ hS hY)
  stokes := isStokesPair_productTangentialZero oX oY hX.subset hY.subset
  duality _ hK := isDualityDetermined_of_isCompact_relative hR₁ hR₂ hR hX hK
  dual_family h := exists_dual_family_relative oY hS₁ hS₂ hS hY
    (h.trans finrank_euclideanSpace_fin)

open Classical in
/-- The preimage of a closed box of a chart is externally determined. -/
theorem isExternallyDetermined_closedHalfBox {c : X} {lo hi : Fin (a + 1) → ℝ}
    (hsub : closedHalfBox lo hi ⊆ (extChartAt (𝓡∂ (a + 1)) c).target) :
    IsExternallyDetermined oX oY (tangentialZero R₂) (tangentialZero S₂)
      (productTangentialZero R₁ S₁)
      ((extChartAt (𝓡∂ (a + 1)) c).symm '' closedHalfBox lo hi) := by
  rcases (closedHalfBox lo hi).eq_empty_or_nonempty with he | hne
  · rw [he, image_empty]
    exact isExternallyDetermined_empty
  intro r U₀ hU₀ hCU₀
  set e := extChartAt (𝓡∂ (a + 1)) c
  set C := closedHalfBox lo hi
  -- the centre, on `R₁` if possible, and a neighbourhood which avoids `R₁` if not
  obtain ⟨p, hp, U, hU, hCU, hUU₀, hpU⟩ : ∃ p ∈ C, ∃ U, IsOpen U ∧ e.symm '' C ⊆ U ∧ U ⊆ U₀ ∧
      (e.symm p ∈ R₁ ∨ Disjoint U R₁) := by
    by_cases h : ∃ z ∈ C, e.symm z ∈ R₁
    · obtain ⟨z, hz, hzR⟩ := h
      exact ⟨z, hz, U₀, hU₀, hCU₀, subset_rfl, Or.inl hzR⟩
    · push Not at h
      obtain ⟨z, hz⟩ := hne
      refine ⟨z, hz, U₀ \ R₁, hU₀.sdiff hR₁, fun x hx => ⟨hCU₀ hx, ?_⟩, sdiff_subset,
        Or.inr disjoint_sdiff_left⟩
      obtain ⟨w, hw, rfl⟩ := hx
      exact h w hw
  have hR₁b : R₁ ⊆ (𝓡∂ (a + 1)).boundary X := hX ▸ subset_union_left
  obtain ⟨G, V, hG, hV, hCV, hVU, hGU, hG0, hG1, hGR⟩ := exists_halfSpace_contraction hR₁ hR₁b
    (eventually_mem_of_boundary_eq_union hR₂ hR hX) (isCompact_closedHalfBox lo hi)
    ((convex_closedBox lo hi).inter (𝓡∂ (a + 1)).convex_range) hp hsub hU hCU
  have hVU₀ : V ⊆ U₀ := hVU.trans hUU₀
  set J := (𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))
  refine ⟨V, hV, hCV, hVU₀, fun η hη hper => ?_⟩
  set x₀ := e.symm p
  have hx₀ : x₀ ∈ V := hCV (mem_image_of_mem _ hp)
  -- the homotopy on the product
  set G' : (X × Y) × ℝ → X × Y := fun w => (G (w.1.1, w.2), w.1.2)
  have hG' : ContMDiff (J.prod 𝓘(ℝ)) J ∞ G' :=
    (hG.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  obtain ⟨hσs, hσd⟩ := isSmoothForm_pullback_of_mapsTo hη hG' fun w => ⟨hUU₀ (hGU _), trivial⟩
  have hι : ContMDiff (𝓡∂ (b + 1)) J ∞ (fun y : Y => (x₀, y)) :=
    contMDiff_const.prodMk contMDiff_id
  set φ₀ := pullback (𝓡∂ (b + 1)) J (fun y : Y => (x₀, y)) η
  obtain ⟨hφs, hφd⟩ := isSmoothForm_pullback_of_mapsTo hη hι fun y => ⟨hVU₀ hx₀, trivial⟩
  set P := pullback J (𝓡∂ (b + 1)) (Prod.snd : X × Y → Y) φ₀
  have hslice : ∀ t : ℝ, pullback J (J.prod 𝓘(ℝ)) (fun w : X × Y => (w, t))
      (pullback (J.prod 𝓘(ℝ)) J G' η) = pullback J J (fun w => G' (w, t)) η := fun t =>
    (pullback_comp (hG'.mdifferentiable (by simp))
      ((contMDiff_slice (I := J) (M := X × Y) t).mdifferentiable (by simp)) η).symm
  have h1 : pullback J J (fun w => G' (w, 1)) η = P := by
    rw [show (fun w => G' (w, 1)) = (fun y : Y => (x₀, y)) ∘ Prod.snd from
      funext fun w => by simp [G', hG1, x₀, e]]
    exact pullback_comp (hι.mdifferentiable (by simp)) mdifferentiable_snd η
  have h0 : ∀ z ∈ V ×ˢ (univ : Set Y), pullback J J (fun w => G' (w, 0)) η z = η z :=
    fun z hz => pullback_apply_of_eventuallyEq_id (f := fun w => G' (w, 0))
      (eventually_of_mem ((hV.prod isOpen_univ).mem_nhds hz)
        fun w hw => Prod.ext (hG0 w.1 hw.1) rfl) η
  have hPη : P - η ∈ coboundariesOn (productTangentialZero R₁ S₁) (V ×ˢ (univ : Set Y)) r := by
    cases r with
    | zero =>
      intro z hz
      have h := congrFun (pullback_slice_eq_of_closed_zero hσs hσd 0 1) z
      rw [hslice, hslice, h1, h0 z hz] at h
      show P z - η z = 0
      rw [h, sub_self]
    | succ l =>
      obtain ⟨ζ, hζs, hζd, hζ0⟩ := exists_cylinderPrimitive hσs hσd
      refine ⟨ζ, fun z hz => ⟨hζs.contDiffWithinAt z, fun hzR v hv => hζ0 z v fun t => ?_,
        fun hzS v hv => hζ0 z v fun t => ?_⟩, fun z hz => ?_⟩
      · rcases hpU with hp' | hd
        · refine pullback_homotopy_apply_eq_zero hη.1 hG (x := z.1) (y := z.2)
            (hUU₀ (hGU _)) _ (Or.inl ⟨(hGR hp' z.1 hz.1 hzR t).1,
              (hGR hp' z.1 hz.1 hzR t).2, Fin.cases rfl hv⟩)
        · exact (disjoint_left.1 hd (hVU hz.1) hzR).elim
      · exact pullback_homotopy_apply_eq_zero hη.1 hG (x := z.1) (y := z.2)
          (hUU₀ (hGU _)) _ (Or.inr ⟨hzS, Fin.cases rfl hv⟩)
      · rw [congrFun hζd z, Pi.sub_apply, hslice, hslice, h1, h0 z hz, Pi.sub_apply]
  suffices hP : P ∈ coboundariesOn (productTangentialZero R₁ S₁) (V ×ˢ (univ : Set Y)) r by
    rw [show η = P - (P - η) by abel]
    exact Submodule.sub_mem _ hP hPη
  by_cases hx₀R : x₀ ∈ R₁
  · -- the slice is zero
    rw [show P = 0 from funext fun z => ContinuousAlternatingMap.ext fun v => by
      refine (pullback_apply _ φ₀ z v).trans ((pullback_apply _ η z.2 _).trans ?_)
      refine (hη.1 _ ⟨hVU₀ hx₀, trivial⟩).2.1 hx₀R _ fun i => ?_
      rw [mfderiv_prod_right]
      rfl]
    exact Submodule.zero_mem _
  have hVR : Disjoint V R₁ := (hpU.resolve_left hx₀R).mono_left hVU
  have hφ : φ₀ ∈ cocyclesOn (I := 𝓡∂ (b + 1)) (tangentialZero S₁) univ r := by
    refine ⟨fun y _ => ⟨hφs.contDiffWithinAt y, fun hy v hv => ?_⟩, fun y _ => congrFun hφd y⟩
    refine (pullback_apply _ η y v).trans
      ((hη.1 _ ⟨hVU₀ hx₀, trivial⟩).2.2 hy _ fun i => ?_)
    rw [mfderiv_prod_right]
    exact hv i
  -- a pull-back from the second factor has the condition away from `R₁`
  have hsnd : ∀ {m : ℕ} {β : (y : Y) → TangentSpace (𝓡∂ (b + 1)) y [⋀^Fin m]→L[ℝ] ℝ},
      IsSmoothForm (𝓡∂ (b + 1)) β → (∀ y, β y ∈ tangentialZero S₁ m y) →
        pullback J (𝓡∂ (b + 1)) (Prod.snd : X × Y → Y) β ∈
          smoothFormsOn (productTangentialZero R₁ S₁) (V ×ˢ (univ : Set Y)) m := fun hβs hβ z hz => by
    refine ⟨(hβs.pullback contMDiff_snd).contDiffWithinAt z,
      fun hzR => absurd hzR (disjoint_left.1 hVR hz.1), fun hzS v hv => ?_⟩
    refine (pullback_apply _ _ z v).trans ?_
    rw [mfderiv_snd]
    exact hβ z.2 hzS _ hv
  have hS₁b : S₁ ⊆ (𝓡∂ (b + 1)).boundary Y := hY ▸ subset_union_left
  have hφex : φ₀ ∈ coboundariesOn (I := 𝓡∂ (b + 1)) (tangentialZero S₁) univ r := by
    by_cases hr : r ≤ b + 1
    swap
    · rw [show φ₀ = 0 from funext fun y => eq_zero_of_finrank_lt (by simp; omega) _]
      exact Submodule.zero_mem _
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hr
    refine mem_coboundariesOn_of_pairing_eq_zero_relative (o := oY) hS₁ hS₂ hS hY hj.symm hφ
      fun φ hφ' => ?_
    have h := isExternalPair_tangentialZero oX oY hR₁ hR₂ hR hX hS₁ hS₂ hS hY
    obtain ⟨x, hxV, hxi⟩ :=
      ((𝓡∂ (a + 1)).dense_interior (M := X)).inter_open_nonempty V hV ⟨x₀, hx₀⟩
    obtain ⟨θ₀, hθ₀, hθ₀i⟩ := exists_compactCocycle_integral_ne_zero (o := oX) hV
      (hX ▸ subset_union_right : R₂ ⊆ (𝓡∂ (a + 1)).boundary X) hxV hxi
    have hdim : r + (a + 1 + j) = finrank ℝ
        (EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))) := by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega
    have hθs : IsSmoothForm (𝓡∂ (a + 1)) θ₀ :=
      isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ₀.1.1 x (mem_univ x)).1
    have hW : externalWedge θ₀ φ ∈ compactCocyclesIn (productTangentialZero R₂ S₂)
        (V ×ˢ (univ : Set Y)) (a + 1 + j) := by
      have hc := h.mem_compactFormsIn hθ₀.1 hφ'.1
      exact ⟨hc, hc.1, (externalWedge_mem_compactCocyclesIn (I := 𝓡∂ (a + 1)) (J := 𝓡∂ (b + 1))
        (θ := θ₀) ⟨⟨fun x hx => ⟨(hθ₀.1.1 x hx).1, trivial⟩, hθ₀.1.2⟩,
          fun x hx => ⟨(hθ₀.2.1 x hx).1, trivial⟩, hθ₀.2.2⟩
        ⟨fun y hy => ⟨(hφ'.1 y hy).1, trivial⟩, hφ'.2⟩).2.2⟩
    have hψ : ContinuousInCharts (𝓡∂ (b + 1)) (wedgeForms φ₀ φ) :=
      (WedgeAlgebra.isSmoothForm_wedgeForms hφs (isSmoothForm_of_forall_contDiffWithinAt fun y =>
        (hφ'.1 y (mem_univ y)).1)).continuousInCharts
    have key := pairing_eq_zero_of_mem_coboundariesOn h.stokes hdim (hV.prod isOpen_univ) hPη hW
    rw [pairing_sub_left (oX.prod oY) hdim (hV.prod isOpen_univ)
      (hsnd hφs fun y => (hφ.1 y (mem_univ y)).2)
      (smoothFormsOn_anti (prod_mono hVU₀ subset_rfl) r hη.1) hW.1,
      hper (a + 1) j (by simp; omega) θ₀ (compactCocyclesIn_mono hVU₀ _ hθ₀) φ hφ', sub_zero,
      pairing_pullback_snd oX oY finrank_euclideanSpace_fin.symm
        (hj.symm.trans finrank_euclideanSpace_fin.symm) hθs hψ] at key
    simpa [hθ₀i] using key
  cases r with
  | zero =>
    intro z _
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hφex z.2 (mem_univ _)]
    rfl
  | succ l =>
    obtain ⟨β, hβ, hβd⟩ := hφex
    have hβs : IsSmoothForm (𝓡∂ (b + 1)) β :=
      isSmoothForm_of_forall_contDiffWithinAt fun y => (hβ y (mem_univ y)).1
    refine ⟨_, hsnd hβs fun y => (hβ y (mem_univ y)).2, fun z _ => ?_⟩
    rw [extDeriv_pullback hβs contMDiff_snd,
      show Manifold.extDeriv (𝓡∂ (b + 1)) β = φ₀ from funext fun y => hβd y (mem_univ y)]

/-- **Periods on products detect relative classes.**  A closed form with the condition of `R₁`
and `S₁` whose integrals against the external products of closed forms tangentially zero on `R₂`
and on `S₂` vanish is exact for this condition. -/
theorem mem_coboundariesOn_productTangentialZero_of_periods_eq_zero {r : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) z [⋀^Fin r]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (productTangentialZero R₁ S₁) univ r)
    (h0 : ∀ i j, r + (i + j) = a + 1 + (b + 1) →
      ∀ θ ∈ cocyclesOn (I := 𝓡∂ (a + 1)) (tangentialZero R₂) univ i,
      ∀ φ ∈ cocyclesOn (I := 𝓡∂ (b + 1)) (tangentialZero S₂) univ j,
        pairing (oX.prod oY) η (externalWedge θ φ) = 0) :
    η ∈ coboundariesOn (productTangentialZero R₁ S₁) univ r := by
  have h := isExternalPair_tangentialZero oX oY hR₁ hR₂ hR hX hS₁ hS₂ hS hY
  have hu : IsExternallyDetermined oX oY (tangentialZero R₂) (tangentialZero S₂)
      (productTangentialZero R₁ S₁) (univ : Set X) :=
    compact_induction_halfBox isExternallyDetermined_empty
      (fun _ _ h₁ h₂ a b c => h.union h₁ h₂ a b c)
      (fun _ h => isExternallyDetermined_of_forall_exists_between h)
      (fun _ _ _ hs =>
        isExternallyDetermined_closedHalfBox oX oY hR₁ hR₂ hR hX hS₁ hS₂ hS hY hs)
      isCompact_univ
  obtain ⟨V, -, hV, -, hI⟩ := hu r univ isOpen_univ subset_rfl
  rw [univ_subset_iff] at hV
  subst hV
  rw [← univ_prod_univ] at hη ⊢
  exact hI η hη fun i j hd θ hθ φ hφ => h0 i j (by simpa using hd) θ hθ.2 φ hφ

/-- **Exactness from periods on forms vanishing near the parts.**  A smooth closed form of
positive degree with the condition of `R₁` and `S₁` whose integrals against the external products
of closed forms vanishing near `R₂` and of closed forms vanishing near `S₂` vanish is the exterior
derivative of a smooth form with this condition. -/
theorem exists_extDeriv_eq_of_periods_eq_zero {r : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) z [⋀^Fin (r + 1)]→L[ℝ] ℝ}
    (hηs : IsSmoothForm ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) η)
    (hηd : Manifold.extDeriv ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) η = 0)
    (hηc : ∀ z, η z ∈ productTangentialZero R₁ S₁ (r + 1) z)
    (h0 : ∀ i j, r + 1 + (i + j) = a + 1 + (b + 1) →
      ∀ θ : (x : X) → TangentSpace (𝓡∂ (a + 1)) x [⋀^Fin i]→L[ℝ] ℝ,
        IsSmoothForm (𝓡∂ (a + 1)) θ → Manifold.extDeriv (𝓡∂ (a + 1)) θ = 0 →
        (∀ x ∈ R₂, ∀ᶠ x' in 𝓝 x, θ x' = 0) →
      ∀ φ : (y : Y) → TangentSpace (𝓡∂ (b + 1)) y [⋀^Fin j]→L[ℝ] ℝ,
        IsSmoothForm (𝓡∂ (b + 1)) φ → Manifold.extDeriv (𝓡∂ (b + 1)) φ = 0 →
        (∀ y ∈ S₂, ∀ᶠ y' in 𝓝 y, φ y' = 0) →
        pairing (oX.prod oY) η (externalWedge θ φ) = 0) :
    ∃ γ : (z : X × Y) → TangentSpace ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) z [⋀^Fin r]→L[ℝ] ℝ,
      IsSmoothForm ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) γ ∧
        (∀ z, γ z ∈ productTangentialZero R₁ S₁ r z) ∧
        Manifold.extDeriv ((𝓡∂ (a + 1)).prod (𝓡∂ (b + 1))) γ = η := by
  have hR₂b : R₂ ⊆ (𝓡∂ (a + 1)).boundary X := hX ▸ subset_union_right
  have hR₂o := eventually_mem_of_boundary_eq_union hR₁ hR.symm (hX.trans (union_comm _ _))
  have hS₂b : S₂ ⊆ (𝓡∂ (b + 1)).boundary Y := hY ▸ subset_union_right
  have hS₂o := eventually_mem_of_boundary_eq_union hS₁ hS.symm (hY.trans (union_comm _ _))
  have h := isExternalPair_tangentialZero oX oY hR₁ hR₂ hR hX hS₁ hS₂ hS hY
  have hη : η ∈ cocyclesOn (productTangentialZero R₁ S₁) univ (r + 1) :=
    ⟨fun z _ => ⟨hηs.contDiffWithinAt z, hηc z⟩, fun z _ => congrFun hηd z⟩
  have hη' : η ∈ cocyclesOn (productTangentialZero R₁ S₁)
      ((univ : Set X) ×ˢ (univ : Set Y)) (r + 1) := by rwa [univ_prod_univ]
  -- the second factor may be taken zero near `S₂`
  have hnear : ∀ i j, r + 1 + (i + j) = a + 1 + (b + 1) →
      ∀ θ ∈ cocyclesOn (I := 𝓡∂ (a + 1)) (tangentialZero R₂) univ i,
      (∀ x ∈ R₂, ∀ᶠ x' in 𝓝 x, θ x' = 0) →
      ∀ φ ∈ cocyclesOn (I := 𝓡∂ (b + 1)) (tangentialZero S₂) univ j,
        pairing (oX.prod oY) η (externalWedge θ φ) = 0 := by
    intro i j hd θ hθ hθ0 φ hφ
    have hd' : r + 1 + (i + j) = finrank ℝ
        (EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))) := by simpa using hd
    have hθs : IsSmoothForm (𝓡∂ (a + 1)) θ :=
      isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ.1 x (mem_univ x)).1
    have hφs : IsSmoothForm (𝓡∂ (b + 1)) φ :=
      isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
    have hθd : Manifold.extDeriv (𝓡∂ (a + 1)) θ = 0 := funext fun x => hθ.2 x (mem_univ x)
    cases j with
    | zero =>
      exact h0 i 0 hd θ hθs hθd hθ0 φ hφs (funext fun y => hφ.2 y (mem_univ y))
        (eventually_eq_zero_of_closed_zero hS₂ hS₂b hS₂o hφ)
    | succ j' =>
      obtain ⟨ν, hνs, hνc, hν⟩ := exists_extDeriv_eventually_eq hS₂ hS₂b hS₂o hφ
      set dν := Manifold.extDeriv (𝓡∂ (b + 1)) ν
      have hνm : ν ∈ smoothFormsOn (tangentialZero S₂) univ j' :=
        fun y _ => ⟨hνs.contDiffWithinAt y, hνc y⟩
      have hdν : dν ∈ cocyclesOn (I := 𝓡∂ (b + 1)) (tangentialZero S₂) univ (j' + 1) :=
        ⟨fun y _ => ⟨hνs.extDeriv.contDiffWithinAt y,
          isStableUnderExtDeriv_tangentialZero hS₂b hS₂o j' univ isOpen_univ ν hνm y trivial⟩,
          fun y _ => congrFun (extDeriv_extDeriv hνs) y⟩
      have hsub := Submodule.sub_mem _ hφ hdν
      have e₀ := h0 i (j' + 1) hd θ hθs hθd hθ0 (φ - dν)
        (isSmoothForm_of_forall_contDiffWithinAt fun y => (hsub.1 y (mem_univ y)).1)
        (funext fun y => hsub.2 y (mem_univ y))
        fun y hy => (hν y hy).mono fun y' h => by
          show φ y' - dν y' = 0
          rw [h, sub_self]
      have e₁ := h.pairing_coboundary (by simpa using hd) isOpen_univ hη'
        (mem_compactCocyclesIn_univ hθ) (φ := dν) ⟨ν, hνm, fun y _ => rfl⟩
      have hc := fun {α : (y : Y) → TangentSpace (𝓡∂ (b + 1)) y [⋀^Fin (j' + 1)]→L[ℝ] ℝ}
        (hα : α ∈ cocyclesOn (I := 𝓡∂ (b + 1)) (tangentialZero S₂) univ (j' + 1)) =>
          h.mem_compactFormsIn (mem_compactCocyclesIn_univ hθ).1 hα.1
      rw [show φ = (φ - dν) + dν by abel, externalWedge_add_right,
        pairing_add_right _ hd' (isOpen_univ.prod isOpen_univ) hη'.1 (hc hsub) (hc hdν), e₀, e₁,
        add_zero]
  obtain ⟨γ, hγ, hγd⟩ := mem_coboundariesOn_productTangentialZero_of_periods_eq_zero oX oY hR₁
    hR₂ hR hX hS₁ hS₂ hS hY hη fun i j hd θ hθ φ hφ => by
    cases i with
    | zero => exact hnear 0 j hd θ hθ (eventually_eq_zero_of_closed_zero hR₂ hR₂b hR₂o hθ) φ hφ
    | succ i' =>
      obtain ⟨ν, hνs, hνc, hν⟩ := exists_extDeriv_eventually_eq hR₂ hR₂b hR₂o hθ
      set dν := Manifold.extDeriv (𝓡∂ (a + 1)) ν
      have hνm : ν ∈ smoothFormsOn (tangentialZero R₂) univ i' :=
        fun x _ => ⟨hνs.contDiffWithinAt x, hνc x⟩
      have hdν : dν ∈ cocyclesOn (I := 𝓡∂ (a + 1)) (tangentialZero R₂) univ (i' + 1) :=
        ⟨fun x _ => ⟨hνs.extDeriv.contDiffWithinAt x,
          isStableUnderExtDeriv_tangentialZero hR₂b hR₂o i' univ isOpen_univ ν hνm x trivial⟩,
          fun x _ => congrFun (extDeriv_extDeriv hνs) x⟩
      have hsub := Submodule.sub_mem _ hθ hdν
      have e₀ := hnear (i' + 1) j hd (θ - dν) hsub (fun x hx => (hν x hx).mono fun x' h => by
        show θ x' - dν x' = 0
        rw [h, sub_self]) φ hφ
      have e₁ := h.pairing_coboundary_left (by simpa using hd) isOpen_univ hη' (τ := ν)
        ⟨hνm, univ, isCompact_univ, subset_rfl, fun x hx => absurd (mem_univ x) hx⟩ hφ
      have hd' : r + 1 + (i' + 1 + j) = finrank ℝ
          (EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin (b + 1))) := by simpa using hd
      rw [show θ = (θ - dν) + dν by abel, externalWedge_add_left,
        pairing_add_right _ hd' (isOpen_univ.prod isOpen_univ) hη'.1
          (h.mem_compactFormsIn (mem_compactCocyclesIn_univ hsub).1 hφ.1)
          (h.mem_compactFormsIn (mem_compactCocyclesIn_univ hdν).1 hφ.1), e₀, e₁, add_zero]
  exact ⟨γ, isSmoothForm_of_forall_contDiffWithinAt fun z => (hγ z (mem_univ z)).1,
    fun z => (hγ z (mem_univ z)).2, funext fun z => hγd z (mem_univ z)⟩

end Manifold.LocalCohomology
