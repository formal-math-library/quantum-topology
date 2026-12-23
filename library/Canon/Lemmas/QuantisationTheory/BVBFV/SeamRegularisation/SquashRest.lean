/-
Forms on pairs regular along a seam, squashed with a varying width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashModel
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashPair

/-!
# The squashed rest of a propagator

A form on pairs, smooth off a seam with a given differential and, near pairs with points on it
which are not on the diagonal of the seam, read by the heights of the collar and further
coordinates as a form regular along the strata, pulls back by the squashings with a varying width
to a form smooth near every pair with a point outside the collar, whose differential there is the
pull-back of the given one.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsStrataReading`: coordinates in which the form and
  its differential are regular along the strata of given heights.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamRegular`: the conditions on the form.
* `QuantisationTheory.BVBFV.SeamRegularisation.squashWidth`: the squashing with a varying width.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsStrataReading.pullback`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamRegular.exists_nhds_pullback`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_nhds_pullback_squashWidth`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Reading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- On `Ω` the forms `R` and `R'` are the pull-backs by further coordinates and the heights `h`
of forms regular along the strata, the second the differential of the first off them for heights
below `δ`. -/
def IsStrataReading (R : (y : N) → TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ)
    (R' : (y : N) → TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ) (Ω : Set N) (h : N → ι → ℝ)
    (δ : ℝ) : Prop :=
  ∃ (m : ℕ) (φ : N → EuclideanSpace ℝ (Fin m)) (U : Set (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) × (ι → ℝ) →
      (EuclideanSpace ℝ (Fin m) × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)
    (F' : EuclideanSpace ℝ (Fin m) × (ι → ℝ) →
      (EuclideanSpace ℝ (Fin m) × (ι → ℝ)) [⋀^Fin (p + 1)]→L[ℝ] ℝ),
    IsStrataRegular (finBasis ℝ (EuclideanSpace ℝ (Fin m))) U F ∧
      IsStrataRegular (finBasis ℝ (EuclideanSpace ℝ (Fin m))) U F' ∧
      ContDiffOn ℝ ∞ F (U ×ˢ univ.pi fun _ => {a : ℝ | a ≠ 0 ∧ |a| < δ}) ∧
      (∀ z ∈ U ×ˢ univ.pi fun _ : ι => {a : ℝ | a ≠ 0 ∧ |a| < δ}, extDeriv F z = F' z) ∧
      MapsTo φ Ω U ∧ (∀ y ∈ Ω, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ φ y) ∧
      (∀ y ∈ Ω, R y = Manifold.pullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ))
        (fun y => (φ y, h y)) F y) ∧
      ∀ y ∈ Ω, R' y = Manifold.pullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (ι → ℝ))
        (fun y => (φ y, h y)) F' y

variable {I} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] [IsManifold I ∞ N]
  {R : (y : N) → TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ}
  {R' : (y : N) → TangentSpace I y [⋀^Fin (p + 1)]→L[ℝ] ℝ} {Ω : Set N} {h : N → ι → ℝ} {δ : ℝ}

omit [IsManifold I ∞ N] in
/-- The pull-back by a map whose heights are squashed ones is smooth, with differential the
pull-back of the differential. -/
theorem IsStrataReading.pullback (hR : IsStrataReading I R R' Ω h δ) (hδ : 0 < δ)
    (hΩδ : ∀ y ∈ Ω, ∀ i, |h y i| < δ)
    (hh : ∀ y ∈ Ω, ContMDiffAt I 𝓘(ℝ, ι → ℝ) ∞ h y) {f : M → N} {a : M → ι → ℝ} {w : M → ℝ}
    {O : Set M} (hO : IsOpen O) (hf : ∀ x ∈ O, ContMDiffAt I' I ∞ f x) (hfΩ : MapsTo f O Ω)
    (ha : ∀ x ∈ O, ContMDiffAt I' 𝓘(ℝ, ι → ℝ) ∞ a x)
    (hw : ∀ x ∈ O, ContMDiffAt I' 𝓘(ℝ) ∞ w x) (hwd : ∀ x ∈ O, 0 < w x)
    (heq : ∀ x ∈ O, ∀ i, h (f x) i = signedSquash (w x) (a x i)) :
    Manifold.IsSmoothFormOn I' O (Manifold.pullback I' I f R) ∧
      ∀ x ∈ O, Manifold.extDeriv I' (Manifold.pullback I' I f R) x =
        Manifold.pullback I' I f R' x := by
  obtain ⟨m, φ, U, F, F', hF, hF', hoff, hderiv, hmap, hφ, hread, hread'⟩ := hR
  exact hF.pullback_of_eq hF' hδ hoff hderiv (Ψ := fun y => (φ y, h y))
    (g := fun x => ((φ (f x), a x), w x))
    (fun y hy => ((hφ y hy).prodMk_space (hh y hy)).mdifferentiableAt (by simp)) hread hread' hO hf hfΩ
    (fun x hx => (((hφ _ (hfΩ hx)).comp x (hf x hx)).prodMk_space (ha x hx)).prodMk_space (hw x hx))
    (fun x hx => ⟨⟨hmap (hfΩ hx), hwd x hx⟩, fun i => heq x hx i ▸ hΩδ _ (hfΩ hx) i⟩)
    fun x hx => Prod.ext rfl (funext (heq x hx))

end Reading

variable {k q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M]

/-- The forms `R` and `R'` on pairs are **regular along the seam**: the first is smooth with
differential the second at pairs off it, and near each pair with a point on the seam which is not
on its diagonal both are read as forms regular along the strata of small heights. -/
structure IsSeamRegular (seam : S → M) (t : M → ℝ)
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    (R' : (x : M × M) →
      TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) : Prop where
  isSmoothFormOn : Manifold.IsSmoothFormOn ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
    ((range seam)ᶜ ×ˢ (range seam)ᶜ) R
  extDeriv_eq : ∀ x ∈ (range seam)ᶜ ×ˢ (range seam)ᶜ,
    Manifold.extDeriv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) R x = R' x
  both : ∀ s s' : S, s ≠ s' → ∃ (Ω : Set (M × M)) (δ : ℝ), IsOpen Ω ∧ (seam s, seam s') ∈ Ω ∧
    0 < δ ∧ (∀ x ∈ Ω, |t x.1| < δ ∧ |t x.2| < δ) ∧
    IsStrataReading ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) R R' Ω (fun x => ![t x.1, t x.2]) δ
  fst : ∀ (s : S) (y : M), y ∉ range seam → ∃ (Ω : Set (M × M)) (δ : ℝ), IsOpen Ω ∧
    (seam s, y) ∈ Ω ∧ 0 < δ ∧ (∀ x ∈ Ω, |t x.1| < δ) ∧
    IsStrataReading ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) R R' Ω (fun x (_ : Unit) => t x.1) δ
  snd : ∀ (x : M) (s : S), x ∉ range seam → ∃ (Ω : Set (M × M)) (δ : ℝ), IsOpen Ω ∧
    (x, seam s) ∈ Ω ∧ 0 < δ ∧ (∀ y ∈ Ω, |t y.2| < δ) ∧
    IsStrataReading ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) R R' Ω (fun x (_ : Unit) => t x.2) δ

variable {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}
  (h : IsSeamCollar (k := k) seam V B p t δ)

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- A point of the collar keeps its foot and gets the squashed height. -/
theorem IsSeamCollar.seamSquash_coordinates (hε : ε ∈ Ioo 0 (δ / 8)) {x : M} (hx : x ∈ V) :
    seamSquash V B p t ε x ∈ V ∧ p (seamSquash V B p t ε x) = p x ∧
      t (seamSquash V B p t ε x) = signedSquash ε (t x) := by
  rw [seamSquash, if_pos hx]
  exact h.param_mem (p x, signedSquash ε (t x)) ⟨mem_univ _,
    abs_lt.1 (abs_signedSquash_lt hε.1 (by linarith [hε.2]) (h.param_inverse x hx).1)⟩

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- The closed middle of the collar is in it and holds the seam. -/
theorem IsSeamCollar.middle_properties [CompactSpace S] [T2Space M] :
    IsClosed (B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2))) ∧
      B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)) ⊆ V ∧
      range seam ⊆ B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)) ∧
      ∀ ε ∈ Ioo 0 (δ / 8), ∀ x ∉ B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)),
        seamSquash V B p t ε x = x := by
  have hsub : (univ : Set S) ×ˢ Icc (-(δ / 2)) (δ / 2) ⊆ univ ×ˢ Ioo (-δ) δ :=
    prod_mono subset_rfl fun a ha => ⟨by linarith [ha.1, h.pos], by linarith [ha.2, h.pos]⟩
  refine ⟨((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (h.contMDiffOn_param.continuousOn.mono hsub)).isClosed,
    image_subset_iff.2 fun z hz => (h.param_mem z (hsub hz)).1,
    range_subset_iff.2 fun s => ⟨(s, 0), ⟨trivial, by linarith [h.pos], by linarith [h.pos]⟩,
      h.param_zero s⟩, fun ε hε x hx => ?_⟩
  by_cases hV : x ∈ V
  · refine seamSquash_of_le_abs h.param_inverse hε.1 (not_lt.1 fun hlt => hx ?_)
    exact ⟨(p x, t x), ⟨trivial, abs_le.1 (by linarith [hε.1, hε.2])⟩, (h.param_inverse x hV).2⟩
  · exact if_neg hV

variable [CompactSpace S] [T2Space M]
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- The squashing of pairs with the width a variable. -/
def squashWidth (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ) (z : (M × M) × ℝ) : M × M :=
  squashPair V B p t z.2 z.1

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
include h in
/-- The squashings are smooth in pair and width. -/
theorem IsSeamCollar.contMDiffAt_squashWidth {z : (M × M) × ℝ} (hz : z.2 ∈ Ioo 0 (δ / 8)) :
    ContMDiffAt (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
      ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ∞ (squashWidth V B p t) z := by
  have hq := contMDiffOn_seamSquash h.param_inverse h.isOpen h.contMDiffOn_param h.param_mem
    h.contMDiffOn_retraction h.contMDiff_height
  have hat : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod (𝓡∂ (k + 1))) (𝓡∂ (k + 1)) ∞
      (fun q : ℝ × M => seamSquash V B p t q.1 q.2) (z.2, x) := fun x =>
    hq.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)
  exact ((hat _).comp z (contMDiffAt_snd.prodMk (contMDiffAt_fst.comp z contMDiffAt_fst))).prodMk
    ((hat _).comp z (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp z contMDiffAt_fst)))

include h in
/-- **A map whose heights are squashed ones** pulls the form back to a smooth form, with
differential the pull-back of the differential, off the diagonal of the seam. -/
theorem IsSeamRegular.exists_nhds_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] (hR : IsSeamRegular seam t R R') {f : N → M × M}
    {a b w : N → ℝ} {W : Set N} (hW : IsOpen W)
    (hf : ∀ x ∈ W, ContMDiffAt I ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ∞ f x)
    (ha : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ) ∞ a x) (hb : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ) ∞ b x)
    (hw : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ) ∞ w x) (hwd : ∀ x ∈ W, 0 < w x) {z : N} (hz : z ∈ W)
    (ha' : (f z).1 ∈ range seam → ∀ᶠ x in 𝓝 z, t (f x).1 = signedSquash (w x) (a x))
    (hb' : (f z).2 ∈ range seam → ∀ᶠ x in 𝓝 z, t (f x).2 = signedSquash (w x) (b x))
    (hne : (f z).1 ∈ range seam → (f z).2 ∈ range seam → (f z).1 ≠ (f z).2) :
    ∃ O, IsOpen O ∧ z ∈ O ∧
      Manifold.IsSmoothFormOn I O (Manifold.pullback I _ f R) ∧
      ∀ z' ∈ O, Manifold.extDeriv I (Manifold.pullback I _ f R) z' =
        Manifold.pullback I _ f R' z' := by
  have hc : ContinuousOn f W := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have ht : ∀ x, ContMDiffAt (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ t x := fun x => h.contMDiff_height x
  have hK : IsClosed (range seam) := by
    have hr : range seam = (fun s => B (s, 0)) '' univ := by
      rw [image_univ]
      exact congrArg range (funext fun s => (h.param_zero s).symm)
    rw [hr]
    exact (isCompact_univ.image_of_continuousOn (h.contMDiffOn_param.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun s _ => ⟨trivial, by linarith [h.pos], h.pos⟩)).isClosed
  -- one point on the seam, read at the height `c`
  have hone : ∀ (π : M × M → M) (c : N → ℝ),
      ContMDiff ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (𝓡∂ (k + 1)) ∞ π → (∀ x ∈ W, ContMDiffAt I 𝓘(ℝ) ∞ c x) →
      (∀ᶠ x in 𝓝 z, t (π (f x)) = signedSquash (w x) (c x)) →
      (∃ (Ω : Set (M × M)) (δ : ℝ), IsOpen Ω ∧ f z ∈ Ω ∧ 0 < δ ∧ (∀ y ∈ Ω, |t (π y)| < δ) ∧
        IsStrataReading ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) R R' Ω (fun y (_ : Unit) => t (π y)) δ) →
      ∃ O, IsOpen O ∧ z ∈ O ∧
        Manifold.IsSmoothFormOn I O (Manifold.pullback I _ f R) ∧
        ∀ z' ∈ O, Manifold.extDeriv I (Manifold.pullback I _ f R) z' =
          Manifold.pullback I _ f R' z' := fun π c hπ hcs heq ⟨Ω, δ, hΩ, hzΩ, hδ, hΩδ, hread⟩ => by
    obtain ⟨U, hUe, hU, hzU⟩ := eventually_nhds_iff.1 heq
    have hO : IsOpen (U ∩ (W ∩ f ⁻¹' Ω)) := hU.inter (hc.isOpen_inter_preimage hW hΩ)
    refine ⟨_, hO, ⟨hzU, hz, hzΩ⟩, hread.pullback (a := fun x (_ : Unit) => c x) hδ
      (fun y hy _ => hΩδ y hy)
      (fun y _ => contMDiffAt_pi_space.2 fun _ => (ht _).comp y (hπ y)) hO
      (fun x hx => hf x hx.2.1) (fun x hx => hx.2.2)
      (fun x hx => contMDiffAt_pi_space.2 fun _ => hcs x hx.2.1) (fun x hx => hw x hx.2.1)
      (fun x hx => hwd x hx.2.1) fun x hx _ => hUe x hx.1⟩
  by_cases h₁ : (f z).1 ∈ range seam <;> by_cases h₂ : (f z).2 ∈ range seam
  · obtain ⟨s, hs⟩ := id h₁
    obtain ⟨s', hs'⟩ := id h₂
    obtain ⟨Ω, δ', hΩ, hzΩ, hδ', hΩδ, hread⟩ := hR.both s s' fun hss => hne h₁ h₂ (by
      rw [← hs, ← hs', hss])
    rw [hs, hs', Prod.mk.eta] at hzΩ
    obtain ⟨U, hUe, hU, hzU⟩ := eventually_nhds_iff.1 ((ha' h₁).and (hb' h₂))
    have hO : IsOpen (U ∩ (W ∩ f ⁻¹' Ω)) := hU.inter (hc.isOpen_inter_preimage hW hΩ)
    refine ⟨_, hO, ⟨hzU, hz, hzΩ⟩, hread.pullback (a := fun x => ![a x, b x]) hδ'
      (fun y hy i => ?_) (fun y _ => contMDiffAt_pi_space.2 fun i => ?_) hO
      (fun x hx => hf x hx.2.1) (fun x hx => hx.2.2)
      (fun x hx => contMDiffAt_pi_space.2 fun i => ?_) (fun x hx => hw x hx.2.1)
      (fun x hx => hwd x hx.2.1) fun x hx i => ?_⟩
    · fin_cases i <;> [exact (hΩδ y hy).1; exact (hΩδ y hy).2]
    · fin_cases i <;> [exact (ht _).comp y contMDiffAt_fst; exact (ht _).comp y contMDiffAt_snd]
    · fin_cases i <;> [exact ha x hx.2.1; exact hb x hx.2.1]
    · fin_cases i <;> [exact (hUe x hx.1).1; exact (hUe x hx.1).2]
  · obtain ⟨s, hs⟩ := id h₁
    obtain ⟨Ω, δ', hΩ, hzΩ, hδ', hΩδ, hread⟩ := hR.fst s _ h₂
    exact hone Prod.fst a contMDiff_fst ha (ha' h₁)
      ⟨Ω, δ', hΩ, by rwa [hs, Prod.mk.eta] at hzΩ, hδ', hΩδ, hread⟩
  · obtain ⟨s, hs⟩ := id h₂
    obtain ⟨Ω, δ', hΩ, hzΩ, hδ', hΩδ, hread⟩ := hR.snd _ s h₁
    exact hone Prod.snd b contMDiff_snd hb (hb' h₂)
      ⟨Ω, δ', hΩ, by rwa [hs, Prod.mk.eta] at hzΩ, hδ', hΩδ, hread⟩
  · have hO : IsOpen (W ∩ f ⁻¹' ((range seam)ᶜ ×ˢ (range seam)ᶜ)) :=
      hc.isOpen_inter_preimage hW (hK.isOpen_compl.prod hK.isOpen_compl)
    refine ⟨_, hO, ⟨hz, h₁, h₂⟩, hR.isSmoothFormOn.pullback hO (fun x hx => hf x hx.1)
      fun x hx => hx.2, fun x hx => ?_⟩
    rw [hR.isSmoothFormOn.extDeriv_pullback hO (fun x hx => hf x hx.1) (fun x hx => hx.2) hx]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply, hR.extDeriv_eq _ hx.2]
    rfl

include h in
/-- **Near a pair with a point outside the collar** the squashed form is smooth, with differential
the squashed differential. -/
theorem IsSeamCollar.exists_nhds_pullback_squashWidth (hR : IsSeamRegular seam t R R')
    {z : (M × M) × ℝ} (hz : z.2 ∈ Ioo 0 (δ / 8)) (hxy : z.1.1 ∉ V ∨ z.1.2 ∉ V) :
    ∃ O, IsOpen O ∧ z ∈ O ∧
      Manifold.IsSmoothFormOn (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ)) O
        (Manifold.pullback _ _ (squashWidth V B p t) R) ∧
      ∀ z' ∈ O, Manifold.extDeriv (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ))
        (Manifold.pullback _ _ (squashWidth V B p t) R) z' =
          Manifold.pullback _ _ (squashWidth V B p t) R' z' := by
  have hsq : ∀ {x : M}, seamSquash V B p t z.2 x ∈ range seam → x ∈ V := fun {x} hx => by
    by_contra hV
    rw [seamSquash, if_neg hV] at hx
    exact hV (h.range_subset hx)
  have hval : ∀ (π : M × M → M), Continuous π → π z.1 ∈ V →
      ∀ᶠ x in 𝓝 z, t (seamSquash V B p t x.2 (π x.1)) = signedSquash x.2 (t (π x.1)) :=
    fun π hπ hx => by
    filter_upwards [((h.isOpen.preimage (hπ.comp continuous_fst)).inter
      (isOpen_Ioo.preimage continuous_snd)).mem_nhds
        (show z ∈ (fun x : (M × M) × ℝ => π x.1) ⁻¹' V ∩ Prod.snd ⁻¹' Ioo 0 (δ / 8) from
          ⟨hx, hz⟩)] with x hx'
    exact (h.seamSquash_coordinates hx'.2 hx'.1).2.2
  have hW : IsOpen {x : (M × M) × ℝ | x.2 ∈ Ioo 0 (δ / 8)} := isOpen_Ioo.preimage continuous_snd
  refine hR.exists_nhds_pullback h (f := squashWidth V B p t)
    (a := fun x => t x.1.1) (b := fun x => t x.1.2) (w := fun x => x.2) hW
    (fun x hx => h.contMDiffAt_squashWidth hx)
    (fun x _ => (h.contMDiff_height.comp (contMDiff_fst.comp contMDiff_fst)) x)
    (fun x _ => (h.contMDiff_height.comp (contMDiff_snd.comp contMDiff_fst)) x)
    (fun x _ => contMDiff_snd x) (fun x hx => hx.1) hz
    (fun h₁ => hval Prod.fst continuous_fst (hsq h₁))
    (fun h₂ => hval Prod.snd continuous_snd (hsq h₂)) fun h₁ h₂ => ?_
  exact absurd (hxy.elim (fun h => h (hsq h₁)) fun h => h (hsq h₂)) id

end QuantisationTheory.BVBFV.SeamRegularisation
