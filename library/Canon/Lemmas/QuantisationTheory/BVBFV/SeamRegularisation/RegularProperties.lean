/-
The properties of the regularised propagator at a width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ChargeForms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ImageForms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashedKernel

/-!
# The regularised propagator at a width

Of the five summands of the regularised propagator the summand singular on the diagonal is smooth
on the blown-up pairs and the others are smooth on all pairs.  The differentials of charge and
image cancel against those of the two integrals and of the rest, so that the differential is the
squashed kernel.  Near the boundary the squashing is the identity, so the conditions on its parts
pass over, and small spheres see only the singular summand.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.regularPropagator_properties`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.extDeriv_regularPropagator_leafKernel`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.tendsto_integral_regularPropagator`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.vanishesOnParts_regularPropagator`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {χ ψ : P.M × P.M → ℝ} {η : P.PairForm (n + 1)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S]
  {seam : S → P.M} {V U : Set P.M} {B : S × ℝ → P.M} {p : P.M → S} {δ δ' ε : ℝ}
  {R : P.PairForm (n + 1)}
  {Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {C T : P.PairForm (n + 2)}
  {G : (z : (P.M × P.M) × (ℝ × ℝ)) →
    TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) z [⋀^Fin (n + 2)]→L[ℝ] ℝ}
  {Ω : Set ((P.M × P.M) × (ℝ × ℝ))}
  (h : IsSeamCollar (k := n + 1) seam V B p t δ) (hδ' : δ' ∈ Ioc 0 δ)
  (hR : IsSeamRegular seam t R (restDifferential t C T G))
  (hΨ : IsRestBase B δ' R (restDifferential t C T G) Ψ) (hε : ε ∈ Ioo 0 (δ' / 32))
  (himage : IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imagePart A es t ν χ ε))
  (hU : IsOpen U) (hUb : ∀ y, (𝓡∂ (n + 2)).IsBoundaryPoint y → y ∈ U)
  (hT : IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T)
  (hTc : Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T = 0)
  (hTV : ∀ a ∈ U, ∀ b ∈ V, T (a, b) = 0 ∧ T (b, a) = 0)
  (hG : IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) Ω G)
  (hGc : ∀ z ∈ Ω, Manifold.extDeriv (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) G z = 0)
  (hpath : ∀ z, imagePairPath V B p t ε z ∈ Ω) (hG0 : ∀ z, z.1.1 ∈ U ∨ z.1.2 ∈ U → G z = 0)

include h hδ' hR hΨ hε himage hU hUb hT hTc hTV hG hGc hpath hG0 in
/-- The summands regular on the diagonal are smooth, with their differential. -/
theorem IsSeamCollar.isSmoothForm_regularSummands :
    IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        ((regularisedAt V B p t R Ψ ε - imagePart A es t ν χ ε) +
          (squashShift V B p t T ε - imageShift V B p t G ε)) ∧
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          ((regularisedAt V B p t R Ψ ε - imagePart A es t ν χ ε) +
            (squashShift V B p t T ε - imageShift V B p t G ε)) =
        (Manifold.pullback _ _ (squashPair V B p t ε) (restDifferential t C T G) -
            Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imagePart A es t ν χ ε)) +
          ((Manifold.pullback _ _ (squashPair V B p t ε) T - T) -
            (Manifold.pullback _ _ (fun y => imagePairPath V B p t ε (y, 1)) G -
              Manifold.pullback _ _ (fun y => imagePairPath V B p t ε (y, 0)) G)) := by
  have hε8 : ε ∈ Ioo 0 (δ / 8) := ⟨hε.1, by linarith [hε.1, hε.2, hδ'.2]⟩
  obtain ⟨h₁, d₁⟩ := h.isSmoothForm_regularisedAt hR hδ' hΨ hε
  obtain ⟨h₂, d₂⟩ := h.squashShift_properties hε8 hT hTc hU hUb hTV
  obtain ⟨h₃, d₃⟩ := h.imageShift_properties hε8 hG hGc hpath hU hUb hG0
  have hsub : ∀ {a b : P.PairForm (n + 1)}, IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) a →
      IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) b →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (a - b) =
        Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) a -
          Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) b := fun {a b} ha hb => by
    have he := Manifold.extDeriv_add (ha.sub hb) hb
    rw [sub_add_cancel] at he
    exact eq_sub_of_add_eq he.symm
  exact ⟨(h₁.sub himage).add (h₂.sub h₃), by
    rw [Manifold.extDeriv_add (h₁.sub himage) (h₂.sub h₃), hsub h₁ himage, hsub h₂ h₃, d₁, d₂, d₃]⟩

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
include h in
/-- A squashing of small width is differentiable. -/
theorem IsSeamCollar.mdifferentiable_seamSquash (hε : ε ∈ Ioo 0 (δ / 8)) :
    MDifferentiable (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (seamSquash V B p t ε) := fun y => by
  have h1 := (h.contMDiff_squashPath hε).comp
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : ℝ))))
  refine ((h1 y).mdifferentiableAt (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  exact (congrArg Prod.fst (congrFun (h.squashPairPath_ends (ε := ε)).2 (z, z))).symm

omit [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S] in
/-- The regularised propagator is the singular summand and the regular ones. -/
theorem regularPropagator_eq :
    regularPropagator A es t ν χ ψ η V B p R Ψ T G ε = chargePart A χ ψ η +
      ((regularisedAt V B p t R Ψ ε - imagePart A es t ν χ ε) +
        (squashShift V B p t T ε - imageShift V B p t G ε)) := by
  rw [regularPropagator]
  abel

variable (hcharge : IsSmoothOnTwoPoints P (chargePart A χ ψ η))

include h hδ' hR hΨ hε himage hU hUb hT hTc hTV hG hGc hpath hG0 hcharge in
/-- **The regularised propagator is smooth on the blown-up pairs**, with the squashed kernel as
differential. -/
theorem IsSeamCollar.regularPropagator_properties
    (hTd : ∀ x, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (chargePart A χ ψ η) x = T x)
    (himaged : Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imagePart A es t ν χ ε) =
      Manifold.pullback _ _ (fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2)))) G)
    (hGV : ∀ z, z.1.1 ∉ V ∨ z.1.2 ∉ V → G z = 0) :
    IsSmoothOnTwoPoints P (regularPropagator A es t ν χ ψ η V B p R Ψ T G ε) ∧
      ∀ x, x.1 ≠ x.2 → Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (regularPropagator A es t ν χ ψ η V B p R Ψ T G ε) x =
        Manifold.pullback _ _ (squashPair V B p t ε) C x := by
  obtain ⟨hs, hd⟩ :=
    h.isSmoothForm_regularSummands hδ' hR hΨ hε himage hU hUb hT hTc hTV hG hGc hpath hG0
  rw [regularPropagator_eq]
  refine ⟨isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 hcharge).add
    (isSmoothOnTwoPointsIn_of_isSmoothFormOn (hs.isSmoothFormOn univ))), fun x hx => ?_⟩
  have hoff : IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) {z : P.M × P.M | z.1 ≠ z.2}
      (chargePart A χ ψ η) := fun z hz => hcharge.contDiffWithinAt z hz
  have hε8 : ε ∈ Ioo 0 (δ / 8) := ⟨hε.1, by linarith [hε.1, hε.2, hδ'.2]⟩
  have hend : (fun y => imagePairPath V B p t ε (y, 0)) =
      fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2))) := funext fun y =>
    Prod.ext (congrFun (h.squashPairPath_ends (ε := ε)).1 y)
      (Prod.ext (by simp [imagePairPath, imageHeightPath])
        (by simp [imagePairPath, imageHeightPath]))
  rw [hoff.extDeriv_add (hs.isSmoothFormOn _) hx, hTd x hx, hd, himaged,
    h.pullback_restDifferential hε8 C T hGV, hend]
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

include h hδ' hR hΨ hε himage hU hUb hT hTc hTV hG hGc hpath hG0 hcharge in
/-- **With a kernel for `C` the differential is the kernel of the squashed families.** -/
theorem IsSeamCollar.extDeriv_regularPropagator_leafKernel
    (hTd : ∀ x, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (chargePart A χ ψ η) x = T x)
    (himaged : Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imagePart A es t ν χ ε) =
      Manifold.pullback _ _ (fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2)))) G)
    (hGV : ∀ z, z.1.1 ∉ V ∨ z.1.2 ∉ V → G z = 0) {ι : Type*} [Fintype ι] {deg : ι → ℕ}
    (hdeg : ∀ r, deg r ≤ n + 2)
    {chi : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (deg r)]→L[ℝ] ℝ}
    {chi' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - deg r)]→L[ℝ] ℝ}
    (hCk : C = leafKernel deg hdeg chi chi') {x : P.M × P.M} (hx : x.1 ≠ x.2) :
    Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (regularPropagator A es t ν χ ψ η V B p R Ψ T G ε) x =
      leafKernel deg hdeg
        (fun r => Manifold.pullback (𝓡∂ (n + 2)) _ (seamSquash V B p t ε) (chi r))
        (fun r => Manifold.pullback (𝓡∂ (n + 2)) _ (seamSquash V B p t ε) (chi' r)) x := by
  have hε8 : ε ∈ Ioo 0 (δ / 8) := ⟨hε.1, by linarith [hε.1, hε.2, hδ'.2]⟩
  have hq := h.mdifferentiable_seamSquash hε8
  rw [(h.regularPropagator_properties hδ' hR hΨ hε himage hU hUb hT hTc hTV hG hGc hpath hG0 hcharge
    hTd himaged hGV).2 x hx, hCk, ← pullback_leafKernel hdeg chi chi' hq]
  rfl

include h hδ' hR hΨ hε himage hU hUb hT hTc hTV hG hGc hpath hG0 hcharge in
/-- **It is normalised on small spheres** where the singular summand is. -/
theorem IsSeamCollar.tendsto_integral_regularPropagator {y : P.M}
    (hy : (𝓡∂ (n + 2)).IsInteriorPoint y)
    (hlim : Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
        (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r)
          (chargePart A χ ψ η))) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
        (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r)
          (regularPropagator A es t ν χ ψ η V B p R Ψ T G ε))) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hs, -⟩ :=
    h.isSmoothForm_regularSummands hδ' hR hΨ hε himage hU hUb hT hTc hTV hG hGc hpath hG0
  rw [regularPropagator_eq, ← sub_neg_eq_add]
  refine tendsto_integral_spherePair_sub hcharge ?_ hy hlim
  rw [← neg_one_smul ℝ]
  exact hs.const_smul (-1)

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
include h hδ' hε hU hUb hTV hG0 in
/-- **The conditions on the parts of the boundary pass over.** -/
theorem IsSeamCollar.vanishesOnParts_regularPropagator {W : Set P.M}
    (hWi : ∀ x ∈ W, (𝓡∂ (n + 2)).IsInteriorPoint x) (hχW : tsupport χ ⊆ W ×ˢ W)
    (hRparts : VanishesOnParts P univ R)
    (hchargeparts : VanishesOnParts P univ (chargePart A χ ψ η)) :
    VanishesOnParts P univ (regularPropagator A es t ν χ ψ η V B p R Ψ T G ε) := by
  have hε8 : ε ∈ Ioo 0 (δ / 8) := ⟨hε.1, by linarith [hε.1, hε.2, hδ'.2]⟩
  obtain ⟨hK, hKV, -, hfix⟩ := h.middle_properties
  have hbd : ∀ z : P.N, ¬(𝓡∂ (n + 2)).IsInteriorPoint (P.incl z) := fun z =>
    ((𝓡∂ (n + 2)).isBoundaryPoint_iff_not_isInteriorPoint _).1 (isBoundaryPoint_incl P z)
  have hnV : ∀ z : P.N, P.incl z ∉ V := fun z hz => hbd z (h.isInteriorPoint _ hz)
  have hq := h.mdifferentiable_seamSquash hε8
  have hid : ∀ z : P.N, ∀ᶠ y in 𝓝 z, seamSquash V B p t ε (P.incl y) = P.incl y := fun z =>
    P.smooth_incl.continuous.continuousAt.eventually
      (eventually_of_mem (hK.isOpen_compl.mem_nhds fun hz => hnV z (hKV hz))
        fun y hy => hfix ε hε8 y hy)
  -- at a pair with a point on the boundary only the squashed rest and the charge are left
  have hval : ∀ x : P.M × P.M,
      ¬((𝓡∂ (n + 2)).IsInteriorPoint x.1 ∧ (𝓡∂ (n + 2)).IsInteriorPoint x.2) →
      regularPropagator A es t ν χ ψ η V B p R Ψ T G ε x = chargePart A χ ψ η x +
        Manifold.pullback _ _ (squashPair V B p t ε) R x := fun x hx => by
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs =>
      hx ⟨hWi _ (hχW hxs).1, hWi _ (hχW hxs).2⟩
    have hwin : (x, ε) ∉ cornerWindow V t := fun hc =>
      hx ⟨h.isInteriorPoint _ hc.1, h.isInteriorPoint _ hc.2.1⟩
    have hreg : regularisedAt V B p t R Ψ ε x =
        Manifold.pullback _ _ (squashPair V B p t ε) R x := by
      rw [regularisedAt, pullback_apply_congr (f := fun y : P.M × P.M => (y, ε))
        (η' := Manifold.pullback _ _ (squashWidth V B p t) R) (regularisedRest_of_notMem hwin)]
      exact pullback_pullback_at (g := fun y : P.M × P.M => (y, ε)) (h := squashWidth V B p t)
        ((h.contMDiffAt_squashWidth hε8).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const) R
    have himg : imagePart A es t ν χ ε x = 0 := by
      rw [imagePart, hχ0, zero_smul]
    rw [regularPropagator_eq]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hreg, himg, (h.squashShift_boundary hε8 hU hUb hTV x hx).1.self_of_nhds,
      (h.imageShift_boundary hε8 hU hUb hG0 x hx).1.self_of_nhds]
    abel
  constructor
  · intro z hz y hne hy
    have hne' : P.incl z ≠ seamSquash V B p t ε y := by
      by_cases hyV : y ∈ V
      · exact fun he => hnV z (he ▸ (h.seamSquash_coordinates hε8 hyV).1)
      · rwa [seamSquash, if_neg hyV]
    have hincl := (P.smooth_incl.mdifferentiableAt (by simp) (x := z))
    have hrest : Manifold.pullback ((𝓡 (n + 1)).prod (𝓡∂ (n + 2)))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Prod.map P.incl id)
        (Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (squashPair V B p t ε) R) (z, y) = 0 := by
      rw [pullback_pullback_at (g := Prod.map P.incl id) (h := squashPair V B p t ε)
        ((hq _).prodMap (hq _)) (hincl.prodMap mdifferentiableAt_id),
        Manifold.pullback_eq_of_eventuallyEq R (show (fun w => squashPair V B p t ε
          (Prod.map P.incl id w)) =ᶠ[𝓝 (z, y)] fun w => Prod.map P.incl id
            (Prod.map id (seamSquash V B p t ε) w) from
          ((continuousAt_fst (p := (z, y))).eventually (hid z)).mono fun w hw => Prod.ext hw rfl),
        ← pullback_pullback_at (g := Prod.map id (seamSquash V B p t ε))
          (h := Prod.map P.incl id) (hincl.prodMap mdifferentiableAt_id)
          (mdifferentiableAt_id.prodMap (hq _))]
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.pullback_apply]
      exact DFunLike.congr_fun (hRparts.1 z hz _ hne' (mem_univ _)) _
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply]
    show regularPropagator A es t ν χ ψ η V B p R Ψ T G ε (P.incl z, y) _ = (0 : ℝ)
    rw [hval (P.incl z, y) fun hi => hbd z hi.1, ContinuousAlternatingMap.add_apply]
    exact (congrArg₂ (· + ·) (DFunLike.congr_fun (hchargeparts.1 z hz y hne hy) v)
      (DFunLike.congr_fun hrest v)).trans (add_zero _)
  · intro z hz x hne hx
    have hne' : seamSquash V B p t ε x ≠ P.incl z := by
      by_cases hxV : x ∈ V
      · exact fun he => hnV z (he ▸ (h.seamSquash_coordinates hε8 hxV).1)
      · rwa [seamSquash, if_neg hxV]
    have hincl := (P.smooth_incl.mdifferentiableAt (by simp) (x := z))
    have hrest : Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡 (n + 1)))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Prod.map id P.incl)
        (Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (squashPair V B p t ε) R) (x, z) = 0 := by
      rw [pullback_pullback_at (g := Prod.map id P.incl) (h := squashPair V B p t ε)
        ((hq _).prodMap (hq _)) (mdifferentiableAt_id.prodMap hincl),
        Manifold.pullback_eq_of_eventuallyEq R (show (fun w => squashPair V B p t ε
          (Prod.map id P.incl w)) =ᶠ[𝓝 (x, z)] fun w => Prod.map id P.incl
            (Prod.map (seamSquash V B p t ε) id w) from
          ((continuousAt_snd (p := (x, z))).eventually (hid z)).mono fun w hw => Prod.ext rfl hw),
        ← pullback_pullback_at (g := Prod.map (seamSquash V B p t ε) id)
          (h := Prod.map id P.incl) (mdifferentiableAt_id.prodMap hincl)
          ((hq _).prodMap mdifferentiableAt_id)]
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.pullback_apply]
      exact DFunLike.congr_fun (hRparts.2 z hz _ hne' (mem_univ _)) _
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply]
    show regularPropagator A es t ν χ ψ η V B p R Ψ T G ε (x, P.incl z) _ = (0 : ℝ)
    rw [hval (x, P.incl z) fun hi => hbd z hi.2, ContinuousAlternatingMap.add_apply]
    exact (congrArg₂ (· + ·) (DFunLike.congr_fun (hchargeparts.2 z hz x hne hx) v)
      (DFunLike.congr_fun hrest v)).trans (add_zero _)

end QuantisationTheory.BVBFV.SeamRegularisation

end
