/-
Parametrices whose germ at the boundary is the pair of a charge and its image.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.Extension

/-!
# Image charges at the boundary

The parametrix with image charges is, near a pair `(z, z)` with `z` on the boundary, exactly the
pull-back of the angular form by the difference of the embedding minus that by the difference with
the reflected map at the first or at the second point.  This is the germ on which the vanishing of
the faces at a seam rests.

## Main results

* `QuantisationTheory.BVBFV.exists_imageGermParametrix`: the parametrix, with its three germs.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BVBFV
open FieldTheoryResults.BVBFV (angularPullback thomPullback mapDifference boundaryDiagonal IsReflectedPair
  contDiffWithinAt_pullback_angular extDeriv_angularPullback isSmoothForm_thomPullback
  extDeriv_thomPullback extDeriv_eq_of_eq_add pullback_eq_zero_of_eq_sub pullback_pullback_eq)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {N : ℕ} (A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- Where a form is a charge minus an image, its differential is that of the Thom forms. -/
theorem extDeriv_eq_thom_sub {f g : P.M → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g) {η : P.PairForm n}
    {U : Set (P.M × P.M)} (hU : IsOpen U) {q : P.M × P.M} (hq : q ∈ U)
    (h0 : A₀.proj q.2 (A₀.e q.1 - A₀.e q.2) ≠ 0) (h1 : A₀.proj q.2 (f q.1 - g q.2) ≠ 0)
    (h : ∀ q' ∈ U, η q' = angularPullback A₀ A₀.e A₀.e q' - angularPullback A₀ f g q') :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q =
      (thomPullback A₀ f g - thomPullback A₀ A₀.e A₀.e) q := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hs : ∀ {a b : P.M → EuclideanSpace ℝ (Fin N)},
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ a →
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ b →
      A₀.proj q.2 (a q.1 - b q.2) ≠ 0 →
      Manifold.IsSmoothFormOn II {q} (angularPullback A₀ a b) := fun ha hb hab q' hq' => by
    obtain rfl : q' = q := hq'
    exact contDiffWithinAt_pullback_angular A₀ ha hb hab
  rw [Manifold.extDeriv_congr_of_eventuallyEq
      (η' := angularPullback A₀ A₀.e A₀.e - angularPullback A₀ f g)
      (eventually_of_mem (hU.mem_nhds hq) h),
    (hs A₀.contMDiff_e A₀.contMDiff_e h0).extDeriv_sub (hs hf hg h1) (mem_singleton q),
    extDeriv_angularPullback A₀ A₀.contMDiff_e A₀.contMDiff_e h0,
    extDeriv_angularPullback A₀ hf hg h1]
  ext v
  simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- **The parametrix with image charges and its germs.**  For a union `S` of components of the
boundary it has the tangential conditions of `S` at the first point and of the other components at
the second; it is the charge minus the first image near the pairs `(z, z)`, `z ∈ S`, minus the
second near those with `z ∉ S`, and the charge plus a smooth form near those of the interior. -/
theorem exists_imageGermParametrix (hor : A₀.orientation = P.orientation)
    {er : P.M → EuclideanSpace ℝ (Fin N)}
    (hers : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ er)
    (hA : IsReflectedPair A₀ er A₀.e) (hB : IsReflectedPair A₀ A₀.e er)
    {S : Set P.N} (hS : IsClopen S) :
    ∃ (η γ : P.PairForm n) (D : P.PairForm (n + 1)) (U UA UB : Set (P.M × P.M)),
      IsSmoothOnTwoPoints P η ∧
      (∀ z ∈ S, ∀ y, Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl id) η (z, y) = 0) ∧
      (∀ z ∈ Sᶜ, ∀ x, Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P.incl) η (x, z) = 0) ∧
      (∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
        Tendsto (fun r => chartSign P y *
          Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
            (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
          (𝓝[>] 0) (𝓝 1)) ∧
      Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0 ∧
      (∀ q, q.1 ≠ q.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) ∧
      (∀ z ∈ S, ∀ y, Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl id) D (z, y) = 0) ∧
      (∀ z ∈ Sᶜ, ∀ x, Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P.incl) D (x, z) = 0) ∧
      (IsOpen U ∧ (∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → (x, x) ∈ U) ∧
        Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) U γ ∧
        ∀ q ∈ U, η q = angularPullback A₀ A₀.e A₀.e q + γ q) ∧
      (IsOpen UA ∧ (∀ z ∈ S, (P.incl z, P.incl z) ∈ UA) ∧
        ∀ q ∈ UA, η q = angularPullback A₀ A₀.e A₀.e q - angularPullback A₀ er A₀.e q) ∧
      IsOpen UB ∧ (∀ z ∈ Sᶜ, (P.incl z, P.incl z) ∈ UB) ∧
        ∀ q ∈ UB, η q = angularPullback A₀ A₀.e A₀.e q - angularPullback A₀ A₀.e er q := by
  classical
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hes := A₀.contMDiff_e
  obtain ⟨WA, hWAo, hWAd, hWAne, hWAs⟩ := FieldTheoryResults.BVBFV.exists_imageRegion A₀ hers hes hA
  obtain ⟨WB, hWBo, hWBd, hWBne, hWBs⟩ := FieldTheoryResults.BVBFV.exists_imageRegion A₀ hes hers hB
  obtain ⟨O₀, hO₀, hd₀, hu₀⟩ := FieldTheoryResults.BVBFV.exists_diagonalRegion A₀
  obtain ⟨χ, fA, fB, UA₀, UB₀, hχ, hfA, hfB, hsχ, hsA, hsB, hone, hvA, hvB, hUAo, hUAd, hUAW,
    hUAv, hUBo, hUBd, hUBW, hUBv⟩ :=
    FieldTheoryResults.BVBFV.exists_imageCutOffs hS hO₀ hd₀ hWAo hWBo hWAd hWBd
  have hΩ : ∀ y u, (¬∀ v, inner ℝ (mvfderiv (𝓡∂ (n + 1)) A₀.e y v) u = 0) → (y, u) ∈ A₀.domain :=
    fun y u h h0 => h fun v => (A₀.inner_proj y v u).symm.trans (by
      rw [show A₀.proj y u = 0 from h0, inner_zero_right])
  have hdom : ∀ q ∈ O₀, q.1 ≠ q.2 → A₀.proj q.2 (A₀.e q.1 - A₀.e q.2) ≠ 0 := fun q hq hne =>
    hΩ _ _ (hu₀ q hq hne)
  let L₀ := angularPullback A₀ A₀.e A₀.e
  let LA := angularPullback A₀ er A₀.e
  let LB := angularPullback A₀ A₀.e er
  let cut : P.PairForm n := cutOffPullback P A₀.e χ A₀.angular
  have hcuts : IsSmoothOnTwoPoints P cut :=
    isSmoothOnTwoPoints_cutOffPullback P hes A₀.injective_mfderiv hχ hΩ
      (fun q hq => A₀.contDiffWithinAt_angular hq) (fun q hq hne => hdom q (hsχ hq) hne)
      fun x₀ => ⟨A₀.polar x₀, A₀.contDiffOn_polar x₀,
        fun p hp hw hr => A₀.polar_eq x₀ ⟨hp, hw⟩ hr 0⟩
  let γ : P.PairForm n := fun q => -(fA q • LA q + fB q • LB q)
  let η : P.PairForm n := fun q => χ q • L₀ q + γ q
  have hγ2 : IsSmoothOnTwoPointsIn P univ γ := by
    have h := ((hWAs.fun_smul_of_tsupport hWAo hfA hsA).add
      (hWBs.fun_smul_of_tsupport hWBo hfB hsB)).smul (-1)
    rwa [show γ = (-1 : ℝ) • ((fun q => fA q • LA q) + fun q => fB q • LB q) from
      funext fun q => (neg_one_smul ℝ (fA q • LA q + fB q • LB q)).symm]
  have hηs : IsSmoothOnTwoPoints P η := isSmoothOnTwoPointsIn_univ_iff.1
    ((isSmoothOnTwoPointsIn_univ_iff.2 hcuts).add hγ2)
  have hγs : Manifold.IsSmoothFormOn II (boundaryDiagonal P)ᶜ γ := by
    have h := ((Manifold.IsSmoothFormOn.fun_smul (U := WA) (η := LA) (W := (boundaryDiagonal P)ᶜ)
      (fun q hq => contDiffWithinAt_pullback_angular A₀ hers hes (hWAne q hq.2 hq.1)) hfA hsA).add
        (Manifold.IsSmoothFormOn.fun_smul (U := WB) (η := LB) (fun q hq =>
          contDiffWithinAt_pullback_angular A₀ hes hers (hWBne q hq.2 hq.1)) hfB hsB)).smul (-1)
    rwa [show γ = (-1 : ℝ) • ((fun q => fA q • LA q) + fun q => fB q • LB q) from
      funext fun q => (neg_one_smul ℝ (fA q • LA q + fB q • LB q)).symm]
  -- the three germs
  set U : Set (P.M × P.M) :=
    (interior {q | χ q = 1} ∩ O₀) ∩ Prod.fst ⁻¹' {x | (𝓡∂ (n + 1)).IsInteriorPoint x}
  set UA : Set (P.M × P.M) := UA₀ ∩ O₀
  set UB : Set (P.M × P.M) := UB₀ ∩ O₀
  have hU : IsOpen U := (isOpen_interior.inter hO₀).inter
    ((ModelWithCorners.isOpen_interior (I := 𝓡∂ (n + 1)) (M := P.M) (n := ∞) (by simp)).preimage
      continuous_fst)
  have hUd : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → (x, x) ∈ U := fun x hx =>
    ⟨⟨mem_interior_iff_mem_nhds.2 (hone x), hd₀ x⟩, hx⟩
  have hgU : Manifold.IsSmoothFormOn II U γ := hγs.mono fun q hq h =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hq.2 h.2
  have heU : ∀ q ∈ U, η q = L₀ q + γ q := fun q hq => by
    show χ q • L₀ q + γ q = _
    rw [show χ q = 1 from interior_subset (s := {q | χ q = 1}) hq.1.1, one_smul]
  have heA : ∀ q ∈ UA, η q = L₀ q - LA q := fun q hq => by
    show χ q • L₀ q + -(fA q • LA q + fB q • LB q) = _
    obtain ⟨h1, h2, h3, -⟩ := hUAv q hq.1
    rw [h1, h2, h3, one_smul, one_smul, zero_smul, add_zero]
    exact (sub_eq_add_neg _ _).symm
  have heB : ∀ q ∈ UB, η q = L₀ q - LB q := fun q hq => by
    show χ q • L₀ q + -(fA q • LA q + fB q • LB q) = _
    obtain ⟨h1, h2, h3, -⟩ := hUBv q hq.1
    rw [h1, h2, h3, one_smul, one_smul, zero_smul, zero_add]
    exact (sub_eq_add_neg _ _).symm
  have hΘs : ∀ {f g : P.M → EuclideanSpace ℝ (Fin N)},
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f →
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g → ∀ V,
      Manifold.IsSmoothFormOn II V (thomPullback A₀ f g - thomPullback A₀ A₀.e A₀.e) ∧
        ∀ q, Manifold.extDeriv II (thomPullback A₀ f g - thomPullback A₀ A₀.e A₀.e) q = 0 := by
    intro f g hf hg V
    have h1 := isSmoothForm_thomPullback A₀ hf hg
    have h2 := isSmoothForm_thomPullback A₀ hes hes
    refine ⟨(h1.isSmoothFormOn V).sub (h2.isSmoothFormOn V), fun q => ?_⟩
    rw [(h1.isSmoothFormOn univ).extDeriv_sub (h2.isSmoothFormOn univ) (mem_univ q),
      extDeriv_thomPullback A₀ hf hg, extDeriv_thomPullback A₀ hes hes]
    exact sub_zero 0
  have hdA : ∀ q ∈ UA, q.1 ≠ q.2 → Manifold.extDeriv II η q =
      (thomPullback A₀ er A₀.e - thomPullback A₀ A₀.e A₀.e) q := fun q hq hne =>
    extDeriv_eq_thom_sub A₀ hers hes (hUAo.inter hO₀) hq (hdom q hq.2 hne)
      (hWAne q (hUAW hq.1) fun h => hne h.1) heA
  have hdB : ∀ q ∈ UB, q.1 ≠ q.2 → Manifold.extDeriv II η q =
      (thomPullback A₀ A₀.e er - thomPullback A₀ A₀.e A₀.e) q := fun q hq hne =>
    extDeriv_eq_thom_sub A₀ hes hers (hUBo.inter hO₀) hq (hdom q hq.2 hne)
      (hWBne q (hUBW hq.1) fun h => hne h.1) heB
  have hne : IsOpen {q : P.M × P.M | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  set TI : P.PairForm (n + 1) :=
    (-1 : ℝ) • thomPullback A₀ A₀.e A₀.e + Manifold.extDeriv II γ
  have hΘ₀ : Manifold.IsSmoothForm II ((-1 : ℝ) • thomPullback A₀ A₀.e A₀.e) :=
    (isSmoothForm_thomPullback A₀ hes hes).const_smul (-1)
  obtain ⟨D, hDs, hDd, hdη, hDval⟩ := exists_closedExtension (η := η)
    (fun q hq => hηs.contDiffWithinAt q hq) fun x => by
      by_cases hx : (𝓡∂ (n + 1)).IsInteriorPoint x
      · refine ⟨U, TI, hU, hUd x hx, (hΘ₀.isSmoothFormOn U).add (hgU.extDeriv hU),
          fun q hq => ?_, fun q hq hqd => ?_⟩
        · rw [(hΘ₀.isSmoothFormOn U).extDeriv_add (hgU.extDeriv hU) hq,
            Manifold.extDeriv_smul, extDeriv_thomPullback A₀ hes hes, smul_zero,
            Manifold.extDeriv_extDeriv_apply hU hgU hq]
          exact add_zero 0
        · exact extDeriv_eq_of_eq_add A₀ (hU.inter hne) ⟨hq, hqd⟩
            (fun q' hq' => hdom q' hq'.1.1.2 hq'.2) (hgU.mono inter_subset_left)
            fun q' hq' => heU q' hq'.1
      · have hx' : x ∈ range P.incl := by
          rw [P.isBoundary.2.2.1]
          exact not_not.1 fun h =>
            hx (((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 h)
        obtain ⟨z, rfl⟩ := hx'
        by_cases hz : z ∈ S
        · exact ⟨UA, _, hUAo.inter hO₀, ⟨hUAd z hz, hd₀ _⟩, (hΘs hers hes UA).1,
            fun q _ => (hΘs hers hes UA).2 q, hdA⟩
        · exact ⟨UB, _, hUBo.inter hO₀, ⟨hUBd z hz, hd₀ _⟩, (hΘs hes hers UB).1,
            fun q _ => (hΘs hes hers UB).2 q, hdB⟩
  have hj₁ : ContMDiff ((𝓡 n).prod (𝓡∂ (n + 1))) II ∞ (Prod.map P.incl (id : P.M → P.M)) :=
    P.smooth_incl.prodMap contMDiff_id
  have hj₂ : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡 n)) II ∞ (Prod.map (id : P.M → P.M) P.incl) :=
    contMDiff_id.prodMap P.smooth_incl
  have hcA : mapDifference A₀.e A₀.e ∘ Prod.map P.incl id =
      mapDifference er A₀.e ∘ Prod.map P.incl id := funext fun w => Prod.ext rfl
    (congrArg (· - A₀.e w.2) (hA.1 _ (isBoundaryPoint_incl P w.1)).symm)
  have hcB : mapDifference A₀.e A₀.e ∘ Prod.map id P.incl =
      mapDifference A₀.e er ∘ Prod.map id P.incl := funext fun w => Prod.ext rfl
    (congrArg (A₀.e w.1 - ·) (hB.1 _ (isBoundaryPoint_incl P w.2)))
  have hη0A : ∀ z ∈ S, ∀ y, Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1))) II
      (Prod.map P.incl id) η (z, y) = 0 := fun z hz y => by
    refine pullback_eq_zero_of_eq_sub (a := L₀) (b := LA) (c := χ (P.incl z, y)) ?_
      (pullback_pullback_eq ((hj₁ _).mdifferentiableAt (by simp)) hes hes hers hes hcA A₀.angular)
    show χ (P.incl z, y) • L₀ (P.incl z, y) + -(fA (P.incl z, y) • LA (P.incl z, y) +
      fB (P.incl z, y) • LB (P.incl z, y)) = _
    rw [(hvA z hz y).1, (hvA z hz y).2, zero_smul ℝ (LB _), add_zero]
    exact (sub_eq_add_neg _ _).symm
  have hη0B : ∀ z ∈ Sᶜ, ∀ x, Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) II
      (Prod.map id P.incl) η (x, z) = 0 := fun z hz x => by
    refine pullback_eq_zero_of_eq_sub (a := L₀) (b := LB) (c := χ (x, P.incl z)) ?_
      (pullback_pullback_eq ((hj₂ _).mdifferentiableAt (by simp)) hes hes hes hers hcB A₀.angular)
    show χ (x, P.incl z) • L₀ (x, P.incl z) + -(fA (x, P.incl z) • LA (x, P.incl z) +
      fB (x, P.incl z) • LB (x, P.incl z)) = _
    rw [(hvB z hz x).1, (hvB z hz x).2, zero_smul ℝ (LA _), zero_add]
    exact (sub_eq_add_neg _ _).symm
  refine ⟨η, γ, D, U, UA, UB, hηs, hη0A, hη0B,
    fun y hy => FieldTheoryResults.BVBFV.tendsto_integral_spherePair_cutOff_add A₀ hor hU hy (hone y)
      (hUd y hy) hcuts hgU,
    hDs, hDd, hdη, fun z hz y => ?_, fun z hz x => ?_, ⟨hU, hUd, hgU, heU⟩,
    ⟨hUAo.inter hO₀, fun z hz => ⟨hUAd z hz, hd₀ _⟩, heA⟩,
    hUBo.inter hO₀, fun z hz => ⟨hUBd z hz, hd₀ _⟩, heB⟩
  · by_cases hy : P.incl z = y
    · subst hy
      refine pullback_eq_zero_of_eq_sub (a := thomPullback A₀ er A₀.e)
        (b := thomPullback A₀ A₀.e A₀.e) (c := (1 : ℝ)) ?_
        (pullback_pullback_eq ((hj₁ _).mdifferentiableAt (by simp)) hes hes hers hes hcA
          A₀.thom).symm
      show D (P.incl z, P.incl z) = _
      rw [hDval UA _ (hUAo.inter hO₀) (hΘs hers hes UA).1 hdA _ ⟨hUAd z hz, hd₀ _⟩,
        one_smul ℝ (thomPullback A₀ er A₀.e _), one_smul ℝ (thomPullback A₀ A₀.e A₀.e _)]
      rfl
    · exact (Manifold.BoundaryKernel.pullback_congr_apply (hdη _ hy).symm).trans
        (pullback_extDeriv_eq_zero (η := η) hj₁ (x := (z, y))
          (hηs.contDiffWithinAt _ hy)
          (eventually_of_mem ((hS.2.preimage continuous_fst).mem_nhds hz) fun w hw =>
            hη0A w.1 hw w.2))
  · by_cases hx : x = P.incl z
    · subst hx
      refine pullback_eq_zero_of_eq_sub (a := thomPullback A₀ A₀.e er)
        (b := thomPullback A₀ A₀.e A₀.e) (c := (1 : ℝ)) ?_
        (pullback_pullback_eq ((hj₂ _).mdifferentiableAt (by simp)) hes hes hes hers hcB
          A₀.thom).symm
      show D (P.incl z, P.incl z) = _
      rw [hDval UB _ (hUBo.inter hO₀) (hΘs hes hers UB).1 hdB _ ⟨hUBd z hz, hd₀ _⟩,
        one_smul ℝ (thomPullback A₀ A₀.e er _), one_smul ℝ (thomPullback A₀ A₀.e A₀.e _)]
      rfl
    · exact (Manifold.BoundaryKernel.pullback_congr_apply (hdη _ hx).symm).trans
        (pullback_extDeriv_eq_zero (η := η) hj₂ (x := (x, z))
          (hηs.contDiffWithinAt _ hx)
          (eventually_of_mem ((hS.1.isOpen_compl.preimage continuous_snd).mem_nhds hz) fun w hw =>
            hη0B w.2 hw w.1))

end QuantisationTheory.BVBFV
