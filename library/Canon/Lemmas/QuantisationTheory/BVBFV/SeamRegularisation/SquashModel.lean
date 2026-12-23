/-
Forms regular along strata, squashed in coordinates.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashMaps
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.StrataClosed

/-!
# The squashed model

In coordinates the squashing maps send a point, its heights and a positive width to the point
with squashed heights.  A form regular along the strata pulls back smoothly by them, and
the differential commutes with this when it does off the strata for small heights; so it is for a
form on a manifold that is locally such a form, along every map that becomes the squashed model.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.squashModel`: the map.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsStrataRegular.pullback_squashModel`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsStrataRegular.pullback_of_eq`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- The point with the squashed heights. -/
def squashModel (z : (X × (ι → ℝ)) × ℝ) : X × (ι → ℝ) :=
  (z.1.1, fun i => signedSquash z.2 (z.1.2 i))

/-- The points with small squashed heights and positive widths. -/
def squashDomain (U : Set X) (δ : ℝ) : Set ((X × (ι → ℝ)) × ℝ) :=
  {z | (z.1.1 ∈ U ∧ 0 < z.2) ∧ ∀ i, |signedSquash z.2 (z.1.2 i)| < δ}

variable {U : Set X} {δ : ℝ} {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [DecidableEq ι] in
theorem isOpen_squashDomain (hU : IsOpen U) : IsOpen (squashDomain (ι := ι) U δ) := by
  have hW : IsOpen {z : (X × (ι → ℝ)) × ℝ | z.1.1 ∈ U ∧ 0 < z.2} :=
    (hU.preimage (continuous_fst.comp continuous_fst)).inter (isOpen_Ioi.preimage continuous_snd)
  have hc : ∀ i, ContinuousOn (fun z : (X × (ι → ℝ)) × ℝ => |signedSquash z.2 (z.1.2 i)|)
      {z | z.1.1 ∈ U ∧ 0 < z.2} := fun i =>
    (contDiffOn_signedSquash.continuousOn.comp (continuous_snd.prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst))).continuousOn
        fun (z : (X × (ι → ℝ)) × ℝ) (hz : z.1.1 ∈ U ∧ 0 < z.2) =>
          show (z.2, z.1.2 i) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hz.2, trivial⟩).abs
  convert hW.inter (isOpen_iInter_of_finite fun i => (hc i).isOpen_inter_preimage hW
    (isOpen_Iio (a := δ))) using 1
  ext z
  simp only [squashDomain, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iio]
  exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩, fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩

/-- **A form regular along the strata, squashed in coordinates**, is smooth, and its differential
is the squashed differential. -/
theorem IsStrataRegular.pullback_squashModel {κ : Type*} [Fintype κ] {b : Basis κ ℝ X}
    {F' : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (hF : IsStrataRegular b U F) (hF' : IsStrataRegular b U F') (hδ : 0 < δ)
    (hoff : ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => {a : ℝ | a ≠ 0 ∧ |a| < δ}))
    (hderiv : ∀ z ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ}, extDeriv F z = F' z) :
    Manifold.IsSmoothFormOn 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) (squashDomain U δ)
        (Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel F) ∧
      ∀ z ∈ squashDomain U δ, Manifold.extDeriv 𝓘(ℝ, (X × (ι → ℝ)) × ℝ)
        (Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel F) z =
          Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel F' z := by
  classical
  set D := squashDomain (ι := ι) U δ
  have hD : IsOpen D := isOpen_squashDomain hF.isOpen
  set φ : (X × (ι → ℝ)) × ℝ → X := fun z => z.1.1
  set gp : ι → (X × (ι → ℝ)) × ℝ → ℝ := fun i z => squashHeight z.2 (z.1.2 i) 0
  set gm : ι → (X × (ι → ℝ)) × ℝ → ℝ := fun i z => squashHeight z.2 (-z.1.2 i) 0
  have hproj : ∀ i, ContDiff ℝ ∞ fun z : (X × (ι → ℝ)) × ℝ => z.1.2 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_fst)
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hgp : ∀ i, IsFlat D (gp i) := fun i =>
    isFlat_squashHeight.comp hD hopen
      (contDiff_snd.prodMk ((hproj i).prodMk contDiff_const)).contDiffOn fun z hz => hz.1.2
  have hgm : ∀ i, IsFlat D (gm i) := fun i =>
    isFlat_squashHeight.comp hD hopen
      (contDiff_snd.prodMk ((hproj i).neg.prodMk contDiff_const)).contDiffOn fun z hz => hz.1.2
  have hzero : ∀ i, ∀ z ∈ D, gp i z = 0 ∨ gm i z = 0 := fun i z hz => by
    rcases le_total (z.1.2 i) 0 with h | h
    · exact Or.inl (squashHeight_of_nonpos hz.1.2 h)
    · exact Or.inr (squashHeight_of_nonpos hz.1.2 (neg_nonpos.2 h))
  have hφ : ContDiffOn ℝ ∞ φ D := (contDiff_fst.comp contDiff_fst).contDiffOn
  have hmap : MapsTo φ D U := fun z hz => hz.1.1
  have hsmall : ∀ i, ∀ z ∈ D, |gp i z - gm i z| < δ := fun i z hz => hz.2 i
  have heq : ∀ {q : ℕ} (K : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ), ∀ z ∈ D,
      Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel K z =
        strataPullback K φ gp gm z := fun K z hz => by
    have hd : HasFDerivAt squashModel ((fderiv ℝ φ z).prod
        (ContinuousLinearMap.pi fun i => fderiv ℝ (gp i - gm i) z)) z :=
      ((hφ.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.prodMk
        (hasFDerivAt_pi.2 fun i => (((((hgp i).1.sub (hgm i).1)).contDiffAt
          (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt)
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (Manifold.pullback_apply (I := 𝓘(ℝ, (X × (ι → ℝ)) × ℝ)) (I' := 𝓘(ℝ, X × (ι → ℝ)))
      squashModel K z v).trans ?_
    rw [mfderiv_eq_fderiv, hd.fderiv]
    rfl
  have hev : ∀ z ∈ D,
      Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel F =ᶠ[𝓝 z]
        strataPullback F φ gp gm := fun z hz => eventually_of_mem (hD.mem_nhds hz) (heq F)
  have hs := contDiffOn_strataPullback b hF hD hgp hgm hzero hφ hmap
  constructor
  · intro z hz
    rw [show Manifold.formInChartB 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) z
        (Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel F) =
        Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel F from
      (Manifold.formInChart_modelSpace 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) (V := ℝ) z _).trans rfl]
    exact ((hs.contDiffAt (hD.mem_nhds hz)).congr_of_eventuallyEq (hev z hz)).contDiffWithinAt
  · intro z hz
    refine (congrFun (Manifold.extDeriv_self
      (Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel F)) z).trans ?_
    exact (hev z hz).extDeriv.eq_of_nhds.trans
      ((extDeriv_strataPullback b hF hF' hD hgp hgm hzero hφ hmap hδ hsmall hoff hderiv hz).trans
        (heq F' z hz).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N]

omit [IsManifold I' ∞ N] in
/-- **Squashed forms on a manifold.**  If `R` is read by the coordinates `Ψ` as a form regular
along the strata and `R'` as its differential, and `f` becomes the squashed model in them, the
pull-back of `R` by `f` is smooth with differential that of `R'`. -/
theorem IsStrataRegular.pullback_of_eq {κ : Type*} [Fintype κ] {b : Basis κ ℝ X}
    {F' : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (hF : IsStrataRegular b U F) (hF' : IsStrataRegular b U F') (hδ : 0 < δ)
    (hoff : ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => {a : ℝ | a ≠ 0 ∧ |a| < δ}))
    (hderiv : ∀ z ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ}, extDeriv F z = F' z)
    {R : (y : N) → TangentSpace I' y [⋀^Fin p]→L[ℝ] ℝ}
    {R' : (y : N) → TangentSpace I' y [⋀^Fin (p + 1)]→L[ℝ] ℝ} {Ω : Set N} {Ψ : N → X × (ι → ℝ)}
    (hΨ : ∀ y ∈ Ω, MDifferentiableAt I' 𝓘(ℝ, X × (ι → ℝ)) Ψ y)
    (hR : ∀ y ∈ Ω, R y = Manifold.pullback I' 𝓘(ℝ, X × (ι → ℝ)) Ψ F y)
    (hR' : ∀ y ∈ Ω, R' y = Manifold.pullback I' 𝓘(ℝ, X × (ι → ℝ)) Ψ F' y)
    {f : M → N} {g : M → (X × (ι → ℝ)) × ℝ} {O : Set M} (hO : IsOpen O)
    (hf : ∀ x ∈ O, ContMDiffAt I I' ∞ f x) (hfΩ : MapsTo f O Ω)
    (hg : ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) ∞ g x)
    (hgD : MapsTo g O (squashDomain U δ)) (hΨf : ∀ x ∈ O, Ψ (f x) = squashModel (g x)) :
    Manifold.IsSmoothFormOn I O (Manifold.pullback I I' f R) ∧
      ∀ x ∈ O, Manifold.extDeriv I (Manifold.pullback I I' f R) x =
        Manifold.pullback I I' f R' x := by
  obtain ⟨hs, hc⟩ := hF.pullback_squashModel hF' hδ hoff hderiv
  have hmodel : ∀ z ∈ squashDomain U δ,
      MDifferentiableAt 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel z := fun z hz => by
    refine DifferentiableAt.mdifferentiableAt ?_
    refine (differentiableAt_fst.comp z differentiableAt_fst).prodMk
      (differentiableAt_pi.2 fun i => ?_)
    have hs : DifferentiableAt ℝ (fun q : ℝ × ℝ => signedSquash q.1 q.2) (z.2, z.1.2 i) :=
      (contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (z.2, z.1.2 i) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hz.1.2, trivial⟩))).differentiableAt
          (by simp)
    exact hs.comp (f := fun z : (X × (ι → ℝ)) × ℝ => (z.2, z.1.2 i)) z (differentiableAt_snd.prodMk
      ((differentiableAt_pi.1 (differentiableAt_fst.snd) i)))
  have heq : ∀ {q : ℕ} (K : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin q]→L[ℝ] ℝ)
      (S : (y : N) → TangentSpace I' y [⋀^Fin q]→L[ℝ] ℝ),
      (∀ y ∈ Ω, S y = Manifold.pullback I' 𝓘(ℝ, X × (ι → ℝ)) Ψ K y) → ∀ x ∈ O,
      Manifold.pullback I I' f S x = Manifold.pullback I _ g
        (Manifold.pullback 𝓘(ℝ, (X × (ι → ℝ)) × ℝ) 𝓘(ℝ, X × (ι → ℝ)) squashModel K) x :=
      fun K S hS x hx => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h1 := mfderiv_comp x (hΨ _ (hfΩ hx)) ((hf x hx).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp x (hmodel _ (hgD hx)) ((hg x hx).mdifferentiableAt (by simp))
    have h3 : mfderiv I 𝓘(ℝ, X × (ι → ℝ)) (Ψ ∘ f) x =
        mfderiv I 𝓘(ℝ, X × (ι → ℝ)) (squashModel ∘ g) x :=
      Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hO.mem_nhds hx) hΨf)
    rw [h1, h2] at h3
    simp only [Manifold.pullback_apply, hS _ (hfΩ hx)]
    refine (Manifold.pullback_apply (I := I') (I' := 𝓘(ℝ, X × (ι → ℝ))) Ψ K (f x) _).trans ?_
    refine Eq.trans ?_ (Manifold.pullback_apply (I := 𝓘(ℝ, (X × (ι → ℝ)) × ℝ))
      (I' := 𝓘(ℝ, X × (ι → ℝ))) squashModel K (g x) _).symm
    rw [hΨf x hx]
    exact congrArg _ (funext fun i => DFunLike.congr_fun h3 (v i))
  refine ⟨(hs.pullback hO hg hgD).congr hO (heq F R hR), fun x hx => ?_⟩
  rw [Manifold.extDeriv_congr_of_eventuallyEq (eventually_of_mem (hO.mem_nhds hx) (heq F R hR)),
    hs.extDeriv_pullback hO hg hgD hx, heq F' R' hR' x hx]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, hc _ (hgD hx)]
  rfl

end QuantisationTheory.BVBFV.SeamRegularisation
