/-
The differential of the rest in the coordinates of the corner.
-/
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.LeafKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashLeaf
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashedKernel
import Canon.Lemmas.FieldTheoryResults.BV.RegularForms

/-!
# The differential of the rest at the corner

Along a map from a manifold without boundary the absolute height of a point has a minimum where
it vanishes, so a form at the absolute heights pulls back as by the map with the absolute heights.
At squashed pairs of the collar the absolute heights are smooth, and so are the leaves.  Hence
the differential of the rest pulls back to a form smooth on the domain of the heights; it is
closed there, the pairs with distinct feet being dense.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.pullback_absolutePullback`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.isSmoothFormOn_collarPoint_leafKernel`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.restDifferential_collarPoint`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] {k : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] {t : M → ℝ}

/-- **The absolute height along a map** from a manifold without boundary has, where differentiable,
the differential of `SeamRegularisation.absoluteHeight`: where it vanishes it has a minimum. -/
theorem hasMFDerivAt_abs_comp (ht : MDifferentiable (𝓡∂ (k + 1)) 𝓘(ℝ) t) {g : N → M} {z : N}
    {g' : TangentSpace I z →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
    (hg : HasMFDerivAt I (𝓡∂ (k + 1)) g z g')
    (h : MDifferentiableAt I 𝓘(ℝ) (fun y => |t (g y)|) z) :
    HasMFDerivAt I 𝓘(ℝ) (fun y => |t (g y)|) z ((absoluteHeight t (g z)).comp g') := by
  rcases ne_or_eq (t (g z)) 0 with h0 | h0
  · refine ((hasDerivAt_abs h0).hasFDerivAt.hasMFDerivAt.comp z
      ((ht (g z)).hasMFDerivAt.comp z hg)).congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
    show (show ℝ from mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t (g z) (g' v)) *
        (SignType.sign (t (g z)) : ℝ) =
      (SignType.sign (t (g z)) : ℝ) * (show ℝ from mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t (g z) (g' v))
    exact mul_comm _ _
  · have hmin : IsLocalMin ((fun y => |t (g y)|) ∘ (extChartAt I z).symm) (extChartAt I z z) := by
      refine IsLocalMin.comp_continuous ?_ (continuousAt_extChartAt_symm z)
      rw [extChartAt_to_inv]
      exact Eventually.of_forall fun y => by simp [h0]
    refine h.hasMFDerivAt.congr_mfderiv ?_
    rw [h.mfderiv, show writtenInExtChartAt I 𝓘(ℝ) z (fun y => |t (g y)|) =
      (fun y => |t (g y)|) ∘ (extChartAt I z).symm from by
        ext; simp [writtenInExtChartAt, chartAt_self_eq],
      I.range_eq_univ, fderivWithin_univ, hmin.fderiv_eq_zero]
    refine ContinuousLinearMap.ext fun v => ?_
    show (0 : ℝ) = absoluteHeight t (g z) (g' v)
    rw [absoluteHeight, h0]
    simp only [sign_zero, SignType.coe_zero]
    exact (zero_mul (show ℝ from mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t (g z) (g' v))).symm

/-- **A form at the absolute heights pulled back by a map from a manifold without boundary** is
the pull-back by the map with the absolute heights. -/
theorem pullback_absolutePullback {q : ℕ} (ht : MDifferentiable (𝓡∂ (k + 1)) 𝓘(ℝ) t)
    {f : N → M × M} {z : N} (hf : MDifferentiableAt I ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) f z)
    (h₁ : MDifferentiableAt I 𝓘(ℝ) (fun y => |t (f y).1|) z)
    (h₂ : MDifferentiableAt I 𝓘(ℝ) (fun y => |t (f y).2|) z)
    (G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.pullback I _ f (absolutePullback t G) z =
      Manifold.pullback I (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ))
        (fun y => (f y, (|t (f y).1|, |t (f y).2|))) G z := by
  have hd := hf.hasMFDerivAt
  have e₁ := hasMFDerivAt_abs_comp ht (g := fun y => (f y).1)
    ((hasMFDerivAt_fst (f z)).comp z hd) h₁
  have e₂ := hasMFDerivAt_abs_comp ht (g := fun y => (f y).2)
    ((hasMFDerivAt_snd (f z)).comp z hd) h₂
  have hΦ : HasMFDerivAt I (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ))
      (fun y => (f y, (|t (f y).1|, |t (f y).2|))) z _ :=
    hd.prodMk ⟨e₁.1.prodMk e₂.1, e₁.2.prodMk e₂.2⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, Manifold.pullback_apply, hΦ.mfderiv]
  rfl

end Map

variable {k : ℕ} {P : PolarisedManifold (k + 1)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) S] [IsManifold (𝓡 (k + 1)) ∞ S]
  [CompactSpace S] [T2Space S] {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S}
  {t : P.M → ℝ} {δ : ℝ} (h : IsSeamCollar (k := k + 1) seam V B p t δ)

omit [IsManifold (𝓡 (k + 1)) ∞ S] [CompactSpace S] [T2Space S] in
include h in
/-- The absolute heights of the squashed pair are smooth. -/
theorem IsSeamCollar.contMDiffAt_abs_height_collarPoint {z : (S × S) × (ℝ × ℝ × ℝ)}
    (hz : z.2 ∈ heightDomain δ) :
    ContMDiffAt (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ) ∞
        (fun y => |t (collarPoint B y).1|) z ∧
      ContMDiffAt (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ) ∞
        (fun y => |t (collarPoint B y).2|) z := by
  have hD : ∀ᶠ y in 𝓝 z, y.2 ∈ heightDomain δ :=
    continuous_snd.continuousAt.eventually ((isOpen_heightDomain δ).mem_nhds hz)
  have hs : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
      ContMDiffAt (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 𝓘(ℝ) ∞
        (fun y : (S × S) × (ℝ × ℝ × ℝ) =>
          squashHeight y.2.2.2 (g y.2) 0 + squashHeight y.2.2.2 (-g y.2) 0) z := fun {g} hg => by
    have hsq : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
        ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => squashHeight y.2.2 (g y) 0) {y | 0 < y.2.2} :=
      fun hg => isFlat_squashHeight.1.comp
        (contDiff_snd.snd.prodMk (hg.prodMk contDiff_const)).contDiffOn fun y hy => hy
    have hw : {y : ℝ × ℝ × ℝ | 0 < y.2.2} ∈ 𝓝 z.2 :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds hz.2.2.1
    exact (((hsq hg).add (hsq hg.neg)).contDiffAt hw).contMDiffAt.comp z contMDiffAt_snd
  refine ⟨(hs (g := fun y => y.1) contDiff_fst).congr_of_eventuallyEq ?_,
    (hs (g := fun y => y.2.1) contDiff_snd.fst).congr_of_eventuallyEq ?_⟩
  all_goals filter_upwards [hD] with y hy
  · rw [(h.collarPoint_coordinates hy).1.2.2, ← squashHeight_add_eq_abs hy.2.2.1]
  · rw [(h.collarPoint_coordinates hy).2.2.2, ← squashHeight_add_eq_abs hy.2.2.1]

omit [CompactSpace S] [T2Space S] in
include h in
/-- **A form at the absolute heights at squashed pairs of the collar** is smooth where it is so. -/
theorem IsSeamCollar.isSmoothFormOn_collarPoint_absolutePullback {q : ℕ}
    {Ω : Set ((P.M × P.M) × (ℝ × ℝ))}
    {G : (x : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 2)).prod (𝓡∂ (k + 2))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hG : Manifold.IsSmoothFormOn (((𝓡∂ (k + 2)).prod (𝓡∂ (k + 2))).prod 𝓘(ℝ, ℝ × ℝ)) Ω G)
    (hΩ : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
      (collarPoint B z, (|t (collarPoint B z).1|, |t (collarPoint B z).2|)) ∈ Ω) :
    Manifold.IsSmoothFormOn (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      {z | z.2 ∈ heightDomain δ}
      (Manifold.pullback _ _ (collarPoint B) (absolutePullback t G)) := by
  have hD : IsOpen {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} :=
    (isOpen_heightDomain δ).preimage continuous_snd
  refine (hG.pullback hD (fun z hz => (h.contMDiffAt_collarPoint hz).prodMk
    ((h.contMDiffAt_abs_height_collarPoint hz).1.prodMk_space
      (h.contMDiffAt_abs_height_collarPoint hz).2)) fun z hz => hΩ z hz).congr hD fun z hz => ?_
  exact pullback_absolutePullback (h.contMDiff_height.mdifferentiable (by simp))
    ((h.contMDiffAt_collarPoint hz).mdifferentiableAt (by simp))
    ((h.contMDiffAt_abs_height_collarPoint hz).1.mdifferentiableAt (by simp))
    ((h.contMDiffAt_abs_height_collarPoint hz).2.mdifferentiableAt (by simp)) G

omit [CompactSpace S] [T2Space S] in
include h in
/-- **A leaf at either squashed point of a pair of the collar** is smooth. -/
theorem IsSeamCollar.isSmoothFormOn_collarPoint_leaf {q : ℕ}
    {χ : (x : P.M) → TangentSpace (𝓡∂ (k + 2)) x [⋀^Fin q]→L[ℝ] ℝ}
    {dχ : (x : P.M) → TangentSpace (𝓡∂ (k + 2)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hχ : IsLeafRegular seam V p t δ χ dχ) :
    Manifold.IsSmoothFormOn (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z | z.2 ∈ heightDomain δ}
        (Manifold.pullback _ _ (fun z => (collarPoint B z).1) χ) ∧
      Manifold.IsSmoothFormOn (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z | z.2 ∈ heightDomain δ}
        (Manifold.pullback _ _ (fun z => (collarPoint B z).2) χ) := by
  have hD : IsOpen {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} :=
    (isOpen_heightDomain δ).preimage continuous_snd
  have key : ∀ (c : (S × S) × (ℝ × ℝ × ℝ) → P.M) (foot : S × S → S) (a : ℝ × ℝ × ℝ → ℝ),
      Continuous foot → ContDiff ℝ ∞ a →
      (∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
        ContMDiffAt (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (𝓡∂ (k + 2)) ∞ c z ∧
          c z ∈ V ∧ p (c z) = foot z.1 ∧ t (c z) = signedSquash z.2.2.2 (a z.2)) →
      Manifold.IsSmoothFormOn (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z | z.2 ∈ heightDomain δ} (Manifold.pullback _ _ c χ) := by
    intro c foot a hfoot ha hc z hz
    obtain ⟨O, hO, hzO, hread⟩ := hχ.reading (foot z.1)
    exact (hread.pullback (a := fun y (_ : Unit) => a y.2) (w := fun y => y.2.2.2)
      (O := {y : (S × S) × (ℝ × ℝ × ℝ) | y.2 ∈ heightDomain δ} ∩
        (fun y : (S × S) × (ℝ × ℝ × ℝ) => foot y.1) ⁻¹' O) h.pos
      (fun y hy _ => (h.param_inverse _ hy.1).1)
      (fun y _ => contMDiffAt_pi_space.2 fun _ => h.contMDiff_height y)
      (hD.inter (hO.preimage (hfoot.comp continuous_fst))) (fun y hy => (hc y hy.1).1)
      (fun y hy => ⟨(hc y hy.1).2.1, by
        show p (c y) ∈ O
        rw [(hc y hy.1).2.2.1]
        exact hy.2⟩)
      (fun y _ => contMDiffAt_pi_space.2 fun _ => (ha.contMDiff.comp contMDiff_snd) y)
      (fun y _ => (contDiff_snd.snd.contMDiff.comp contMDiff_snd) y) (fun y hy => hy.1.2.2.1)
      (fun y hy _ => (hc y hy.1).2.2.2)).1 z ⟨hz, hzO⟩
  exact ⟨key _ Prod.fst (fun y => y.1) continuous_fst contDiff_fst fun z hz =>
      ⟨contMDiffAt_fst.comp z (h.contMDiffAt_collarPoint hz), (h.collarPoint_coordinates hz).1⟩,
    key _ Prod.snd (fun y => y.2.1) continuous_snd contDiff_snd.fst fun z hz =>
      ⟨contMDiffAt_snd.comp z (h.contMDiffAt_collarPoint hz), (h.collarPoint_coordinates hz).2⟩⟩

variable {ι : Type} [Fintype ι] {deg : ι → ℕ} (hdeg : ∀ r, deg r ≤ k + 2)
  {chi : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (k + 2)) x [⋀^Fin (deg r)]→L[ℝ] ℝ}
  {chi' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (k + 2)) x [⋀^Fin (k + 2 - deg r)]→L[ℝ] ℝ}
  {dchi : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (k + 2)) x [⋀^Fin (deg r + 1)]→L[ℝ] ℝ}
  {dchi' : (r : ι) → (x : P.M) →
    TangentSpace (𝓡∂ (k + 2)) x [⋀^Fin (k + 2 - deg r + 1)]→L[ℝ] ℝ}
  (hchi : ∀ r, IsLeafRegular seam V p t δ (chi r) (dchi r))
  (hchi' : ∀ r, IsLeafRegular seam V p t δ (chi' r) (dchi' r))

omit [CompactSpace S] [T2Space S] in
include h hchi hchi' in
/-- **The kernel of regular leaves at squashed pairs of the collar** is smooth. -/
theorem IsSeamCollar.isSmoothFormOn_collarPoint_leafKernel :
    Manifold.IsSmoothFormOn (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      {z | z.2 ∈ heightDomain δ}
      (Manifold.pullback _ _ (collarPoint B) (leafKernel deg hdeg chi chi')) := by
  set J := ((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)
  set D := {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
  have hD : IsOpen D := (isOpen_heightDomain δ).preimage continuous_snd
  have hcast : ∀ {a b : ℕ} (e : a = b) (θ : P.PairForm a),
      Manifold.IsSmoothFormOn J D (Manifold.pullback J _ (collarPoint B) θ) →
      Manifold.IsSmoothFormOn J D (Manifold.pullback J _ (collarPoint B)
        (Manifold.LocalCohomology.castForm e θ)) := by
    rintro a b rfl θ hθ
    exact hθ
  have hwedge : ∀ r, Manifold.IsSmoothFormOn J D (Manifold.pullback J _ (collarPoint B)
      (Manifold.LocalCohomology.externalWedge (chi r) (chi' r))) := fun r => by
    obtain ⟨Bw, hBw⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt
      (E := (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ × ℝ))
      (A := ℝ) (p := deg r) (q := k + 2 - deg r)
    refine (show Manifold.IsSmoothFormOn J D (Manifold.wedgeForms
        (Manifold.pullback J _ (fun z => (collarPoint B z).1) (chi r))
        (Manifold.pullback J _ (fun z => (collarPoint B z).2) (chi' r))) from fun z hz => ?_).congr
      hD fun z hz => ?_
    · refine ((Bw.contDiff.comp_contDiffWithinAt
        ((h.isSmoothFormOn_collarPoint_leaf (hchi r)).1 z hz)).clm_apply
        ((h.isSmoothFormOn_collarPoint_leaf (hchi' r)).2 z hz)).congr (fun y _ => ?_) ?_ <;>
      rw [Manifold.WedgeAlgebra.formInChartB_wedgeForms, Function.comp_apply, hBw]
    · have hc := (h.contMDiffAt_collarPoint hz).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
      rw [Manifold.LocalCohomology.externalWedge, Manifold.WedgeAlgebra.pullback_wedgeForms]
      have e₁ : Manifold.pullback J _ (collarPoint B) (Manifold.pullback
          ((𝓡∂ (k + 2)).prod (𝓡∂ (k + 2))) (𝓡∂ (k + 2)) Prod.fst (chi r)) z =
          Manifold.pullback J _ (fun z => (collarPoint B z).1) (chi r) z :=
        Manifold.pullback_pullback_at mdifferentiableAt_fst hc (chi r)
      have e₂ : Manifold.pullback J _ (collarPoint B) (Manifold.pullback
          ((𝓡∂ (k + 2)).prod (𝓡∂ (k + 2))) (𝓡∂ (k + 2)) Prod.snd (chi' r)) z =
          Manifold.pullback J _ (fun z => (collarPoint B z).2) (chi' r) z :=
        Manifold.pullback_pullback_at mdifferentiableAt_snd hc (chi' r)
      exact congrArg₂ Manifold.wedgeAt e₁ e₂
  refine (Manifold.isSmoothFormOn_sum Finset.univ
    (f := fun r => ((-1 : ℝ) ^ (k + 1 + (k + 1 + 1) * deg r)) • Manifold.pullback J _
      (collarPoint B) (Manifold.LocalCohomology.castForm (Nat.add_sub_cancel' (hdeg r))
        (Manifold.LocalCohomology.externalWedge (chi r) (chi' r)))) fun r _ =>
      (hcast _ _ (hwedge r)).smul _).congr hD fun z _ => ContinuousAlternatingMap.ext fun v => ?_
  simp [leafKernel, Manifold.pullback_apply]
  rfl

include h hchi hchi' in
/-- **The differential of the rest at squashed pairs of the collar** is smooth and closed: it is
exact where the pair is off the diagonal of the seam, and these points are dense. -/
theorem IsSeamCollar.restDifferential_collarPoint {R : P.PairForm (k + 1)}
    {T : P.PairForm (k + 2)} {Ω : Set ((P.M × P.M) × (ℝ × ℝ))}
    {G : (x : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 2)).prod (𝓡∂ (k + 2))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin (k + 2)]→L[ℝ] ℝ}
    (hR : IsSeamRegular seam t R (restDifferential t (leafKernel deg hdeg chi chi') T G))
    (hT : Manifold.IsSmoothForm ((𝓡∂ (k + 2)).prod (𝓡∂ (k + 2))) T)
    (hG : Manifold.IsSmoothFormOn (((𝓡∂ (k + 2)).prod (𝓡∂ (k + 2))).prod 𝓘(ℝ, ℝ × ℝ)) Ω G)
    (hΩ : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
      (collarPoint B z, (|t (collarPoint B z).1|, |t (collarPoint B z).2|)) ∈ Ω) :
    Manifold.IsSmoothFormOn (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        {z | z.2 ∈ heightDomain δ}
        (Manifold.pullback _ _ (collarPoint B)
          (restDifferential t (leafKernel deg hdeg chi chi') T G)) ∧
      ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
        Manifold.extDeriv (((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          (Manifold.pullback _ _ (collarPoint B)
            (restDifferential t (leafKernel deg hdeg chi chi') T G)) z = 0 := by
  set J := ((𝓡 (k + 1)).prod (𝓡 (k + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)
  set D := {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
  have hD : IsOpen D := (isOpen_heightDomain δ).preimage continuous_snd
  have hs : Manifold.IsSmoothFormOn J D (Manifold.pullback J _ (collarPoint B)
      (restDifferential t (leafKernel deg hdeg chi chi') T G)) :=
    (((h.isSmoothFormOn_collarPoint_leafKernel hdeg hchi hchi').sub
      ((hT.isSmoothFormOn univ).pullback hD (fun z hz => h.contMDiffAt_collarPoint hz)
        (mapsTo_univ _ _))).add (h.isSmoothFormOn_collarPoint_absolutePullback hG hΩ)).congr hD
      fun z _ => ContinuousAlternatingMap.ext fun v => by
        simp [restDifferential, Manifold.pullback_apply]
        rfl
  refine ⟨hs, fun z hz => FieldTheoryResults.BV.eq_zero_of_mem_closure ((hs.extDeriv hD) z hz) ?_⟩
  obtain ⟨hRs, hRd⟩ := h.isSmoothFormOn_pullback_collarPoint hR
  have hoff : ∀ y ∈ offCorner S δ, Manifold.extDeriv J (Manifold.pullback J _ (collarPoint B)
      (restDifferential t (leafKernel deg hdeg chi chi') T G)) y = 0 := fun y hy => by
    rw [← Manifold.extDeriv_congr_of_eqOn (isOpen_offCorner δ) hRd hy]
    exact Manifold.extDeriv_extDeriv_apply (isOpen_offCorner δ) hRs hy
  have : (𝓝[≠] z.1.1).NeBot := by
    set φ := chartAt (EuclideanSpace ℝ (Fin (k + 1))) z.1.1
    have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin (k + 1))) (φ z.1.1)
    have hsrc := mem_chart_source (EuclideanSpace ℝ (Fin (k + 1))) z.1.1
    refine Tendsto.neBot (f := φ.symm) (x := 𝓝[≠] (φ z.1.1)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h' := (φ.continuousAt_symm (φ.map_source hsrc)).tendsto
      rw [φ.left_inv hsrc] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (φ.open_target.mem_nhds (φ.map_source hsrc))] with y hy hyt he
      exact hy ((φ.right_inv hyt).symm.trans (congrArg φ he))
  have hmap : Tendsto (fun a : S => ((a, z.1.2), z.2)) (𝓝[≠] z.1.1) (𝓝 z) :=
    (((continuous_id.prodMk continuous_const).prodMk continuous_const :
      Continuous fun a : S => ((a, z.1.2), z.2)).tendsto z.1.1).mono_left nhdsWithin_le_nhds
  by_cases he : z.1.1 = z.1.2
  · refine mem_closure_of_tendsto hmap ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact hoff _ ⟨hz, Or.inl fun e => ha (e.trans he.symm)⟩
  · exact subset_closure (hoff z ⟨hz, Or.inl he⟩)

end QuantisationTheory.BVBFV.SeamRegularisation

end
