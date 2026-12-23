import Canon.Other.Proofs.Lemmas.Knot.Virtual.Cellular
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowExtension
import Canon.Other.Proofs.Lemmas.Knot.Virtual.VisitTimes
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Faces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cellular links with one Gauss diagram are isomorphic

The Gauss diagram of a regular projection determines a neighbourhood of the shadow with the
projection in it, and when the link is cellular it determines the whole surface, as all the other
regions are discs. Links over one projection with the same upper strand at each crossing are
isotopic through interpolation of the heights.

## Main results

* `Canon.GaussDiagram.IsGaussDiagramOf.of_isIso`;
* `Canon.LinkInThickenedSurface.isIsomorphic_of_isCellular`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A Gauss diagram isomorphic to one of a link is one of that link. -/
theorem GaussDiagram.IsGaussDiagramOf.of_isIso {G G' : GaussDiagram}
    {S : ClosedOrientedManifold 2} {L : SurfaceLink S} (h : G'.IsGaussDiagramOf L)
    (hi : G.IsIso G') : G.IsGaussDiagramOf L := by
  obtain ⟨hgen, P, hinj, hrange, harr, hnext, hempty⟩ := h
  obtain ⟨hn, e, hpos, hnx⟩ := hi
  have hb : Bijective (Prod.map e (id : Bool → Bool)) := e.bijective.prodMap bijective_id
  refine ⟨hgen, P ∘ Prod.map e id, hinj.comp hb.1, fun p => ?_,
    fun a => ⟨(harr (e a)).1, (harr (e a)).2.1, hpos a ▸ (harr (e a)).2.2⟩, fun x => ?_, ?_⟩
  · rw [hb.2.range_comp]; exact hrange p
  · simp only [comp_apply, ← hnx]; exact hnext _
  · rw [hn, hempty]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi x => hi _, fun hi x => by obtain ⟨y, rfl⟩ := hb.2 x; exact hi y⟩)

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} (L : SurfaceLink S)

/-- A family of curves over the projection of a regular link, ordered in height at each double
point as the link is, is a link; in particular so is each stage of an interpolation of heights. -/
theorem isSurfaceLinkFamily_of_heights (hL : L.IsGeneric)
    {f : Fin L.numComponents → ℝ → openUnitInterval}
    (hf : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (f i)) (hper : ∀ i, Periodic (f i) 1)
    (hord : ∀ i j t u, L.shadow i t = L.shadow j u → L.height i t < L.height j u →
      (f i t : ℝ) < f j u) :
    IsSurfaceLinkFamily fun i t => ((L.shadow i t, f i t) : ThickenedSurface S) := by
  have hs : ∀ i, ContMDiff 𝓘(ℝ) thickenedModel ∞
      fun t => ((L.shadow i t, f i t) : ThickenedSurface S) :=
    fun i => (L.contMDiff_shadow i).prodMk (hf i)
  refine ⟨hs, fun i t => Prod.ext ?_ (hper i t), fun i t h => hL.immersed i t ?_,
    fun i j t u h => ?_⟩
  · simpa using L.shadow_add_int i t 1
  · show mfderiv 𝓘(ℝ) (𝓡 2) (Prod.fst ∘ fun t => ((L.shadow i t, f i t) : ThickenedSurface S))
      t (1 : ℝ) = 0
    rw [mfderiv_comp t mdifferentiableAt_fst ((hs i t).mdifferentiableAt (by simp))]
    refine Eq.trans ?_ (map_zero (mfderiv thickenedModel (𝓡 2) Prod.fst
      ((L.shadow i t, f i t) : ThickenedSurface S)))
    exact congrArg _ h
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    by_contra hne
    rcases (L.height_ne_of_shadow_eq (p := (i, t)) (q := (j, u)) h₁ hne).lt_or_gt with hlt | hlt
    · exact (hord i j t u h₁ hlt).ne (congrArg Subtype.val h₂)
    · exact (hord j i u t h₁.symm hlt).ne' (congrArg Subtype.val h₂)

end SurfaceLink

namespace LinkInThickenedSurface

/-- Cellular links in thickened surfaces with isomorphic Gauss diagrams are isomorphic. -/
theorem isIsomorphic_of_isCellular (L L' : LinkInThickenedSurface) (G G' : GaussDiagram)
    (hG : G.IsGaussDiagramOf L.link) (hG' : G'.IsGaussDiagramOf L'.link) (hGG : G.IsIso G')
    (hc : L.link.IsCellular) (hc' : L'.link.IsCellular) : L.IsIsomorphic L' := by
  classical
  obtain ⟨hgen, P, hinj, hrange, harr, hnext, hempty⟩ := hG
  obtain ⟨hgen', P', hinj', hrange', harr', hnext', hempty'⟩ := hG'.of_isIso hGG
  obtain ⟨e, h, heh⟩ :=
    GaussDiagram.exists_visit_correspondence hinj hrange hnext hempty hinj' hrange' hnext' hempty'
  rcases isEmpty_or_nonempty (Fin L.link.numComponents) with hn | hn
  · have hS : IsEmpty L.surface.carrier := ⟨fun x => (L.meets_component x).elim fun i _ => hn.false i⟩
    have hS' : IsEmpty L'.surface.carrier :=
      ⟨fun x => (L'.meets_component x).elim fun i _ => hn.false (e.symm i)⟩
    have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun x : L.surface.carrier =>
        (isEmptyElim x : L'.surface.carrier)) := fun x => isEmptyElim x
    refine ⟨hd.diffeomorphOfBijective ⟨fun x => isEmptyElim x, fun y => isEmptyElim y⟩, L'.link,
      fun x => isEmptyElim x, ⟨e, h, fun i => hn.elim i⟩, Equiv.refl _, fun _ => CircleReparam.id,
      fun i p => L'.link.curve i p.2, fun i => (L'.link.isFamily.smooth i).comp
        contDiff_snd.contMDiff, fun _ => L'.link.isFamily, fun _ _ => rfl, fun _ _ => rfl⟩
  -- the projection of the second link with the parameters and numbering of the first
  set γ : Fin L.link.numComponents → ℝ → L'.surface.carrier :=
    fun i t => L'.link.shadow (e i) ((h i).toFun t) with hγ
  have hγs : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (γ i) := fun i =>
    (L'.link.contMDiff_shadow (e i)).comp (h i).smooth.contMDiff
  have hγv : ∀ i t, (curveVelocity (𝓡 2) (γ i) t : EuclideanSpace ℝ (Fin 2)) =
      deriv (h i).toFun t • L'.link.shadowVelocity (e i) ((h i).toFun t) := fun i t =>
    curveVelocity_comp (I := 𝓡 2) (γ := L'.link.shadow (e i)) (h := (h i).toFun) (t := t)
      ((L'.link.contMDiff_shadow (e i) _).mdifferentiableAt (by simp)) ((h i).differentiable t)
  -- a parameter of a visit goes to a parameter of the same visit
  have hvisit : ∀ x i t, ((P x).1 = i ∧ ∃ k : ℤ, t = (P x).2 + k) ↔
      ((P' x).1 = e i ∧ ∃ k : ℤ, (h i).toFun t = (P' x).2 + k) := fun x i t => by
    obtain ⟨hx, k₀, hk₀⟩ := heh x
    constructor
    · rintro ⟨rfl, k, rfl⟩
      exact ⟨hx, k₀ + k, by rw [CircleReparam.map_add_int, hk₀]; push_cast; ring⟩
    · rintro ⟨hi, k, hk⟩
      obtain rfl : (P x).1 = i := e.injective (hx ▸ hi)
      refine ⟨rfl, k - k₀, (h (P x).1).strictMono.injective ?_⟩
      rw [CircleReparam.map_add_int, hk, hk₀]
      push_cast
      ring
  have hsame : ∀ i j (t u : ℝ), (i = j ∧ ∃ k : ℤ, u = t + k) ↔
      (e i = e j ∧ ∃ k : ℤ, (h j).toFun u = (h i).toFun t + k) := fun i j t u => by
    constructor
    · rintro ⟨rfl, k, rfl⟩
      exact ⟨rfl, k, (h i).map_add_int t k⟩
    · rintro ⟨hij, k, hk⟩
      obtain rfl : i = j := e.injective hij
      exact ⟨rfl, k, (h i).strictMono.injective (hk.trans ((h i).map_add_int t k).symm)⟩
  have hmatch : ∀ i j t u, L.link.shadow i t = L.link.shadow j u ↔ γ i t = γ j u :=
    fun i j t u => by
      rw [hγ, GaussDiagram.shadow_eq_iff_visits hgen hinj hrange (fun a => (harr a).1),
        GaussDiagram.shadow_eq_iff_visits hgen' hinj' hrange' (fun a => (harr' a).1)]
      simp only [hsame i j t u, hvisit]
  -- at a double point the two visits of an arrow go to those of the same arrow
  have hcross : ∀ i j t u, L.link.shadow i t = L.link.shadow j u →
      ¬(i = j ∧ ∃ k : ℤ, u = t + k) → ∃ a b,
        (L.link.height i t = L.link.height (P (a, b)).1 (P (a, b)).2 ∧
          L'.link.height (e i) ((h i).toFun t) = L'.link.height (P' (a, b)).1 (P' (a, b)).2 ∧
          L.link.shadowVelocity i t = L.link.shadowVelocity (P (a, b)).1 (P (a, b)).2 ∧
          L'.link.shadowVelocity (e i) ((h i).toFun t) =
            L'.link.shadowVelocity (P' (a, b)).1 (P' (a, b)).2) ∧
        (L.link.height j u = L.link.height (P (a, !b)).1 (P (a, !b)).2 ∧
          L'.link.height (e j) ((h j).toFun u) = L'.link.height (P' (a, !b)).1 (P' (a, !b)).2 ∧
          L.link.shadowVelocity j u = L.link.shadowVelocity (P (a, !b)).1 (P (a, !b)).2 ∧
          L'.link.shadowVelocity (e j) ((h j).toFun u) =
            L'.link.shadowVelocity (P' (a, !b)).1 (P' (a, !b)).2) ∧
        L.link.shadow i t = L.link.shadow (P (a, b)).1 (P (a, b)).2 ∧
        γ i t = L'.link.shadow (P' (a, b)).1 (P' (a, b)).2 := fun i j t u he hne => by
    obtain ⟨a, b, hit, hju⟩ := ((GaussDiagram.shadow_eq_iff_visits hgen hinj hrange
      (fun a => (harr a).1)).1 he).resolve_left hne
    obtain ⟨hi', k₁', hk₁'⟩ := (hvisit _ _ _).1 hit
    obtain ⟨hj', k₂', hk₂'⟩ := (hvisit _ _ _).1 hju
    obtain ⟨rfl, k₁, rfl⟩ := hit
    obtain ⟨rfl, k₂, rfl⟩ := hju
    refine ⟨a, b, ⟨L.link.height_add_int _ _ _, ?_, L.link.shadowVelocity_add_int _ _ _, ?_⟩,
      ⟨L.link.height_add_int _ _ _, ?_, L.link.shadowVelocity_add_int _ _ _, ?_⟩,
      L.link.shadow_add_int _ _ _, ?_⟩
    all_goals simp only [hγ, hk₁', hk₂', ← hi', ← hj', SurfaceLink.height_add_int,
      SurfaceLink.shadowVelocity_add_int, SurfaceLink.shadow_add_int]
  have hsign : ∀ i j t u, L.link.shadow i t = L.link.shadow j u →
      IsPositiveFrame (L.surface.orientation.orient (L.link.shadow i t))
        (planeFrame (L.link.shadowVelocity i t) (L.link.shadowVelocity j u)) →
      IsPositiveFrame (L'.surface.orientation.orient (γ i t))
        (planeFrame (curveVelocity (𝓡 2) (γ i) t) (curveVelocity (𝓡 2) (γ j) u)) := by
    intro i j t u he hpos
    have hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k) := fun ⟨hij, k, hk⟩ => by
      subst hij hk
      rw [L.link.shadowVelocity_add_int] at hpos
      exact (linearIndependent_of_isPositiveFrame hpos).injective.ne
        (show (0 : Fin 2) ≠ 1 by decide) rfl
    obtain ⟨a, b, ⟨-, -, hvi, hvi'⟩, ⟨-, -, hvj, hvj'⟩, hsh, hsh'⟩ := hcross i j t u he hne
    rw [hsh, hvi, hvj] at hpos
    rw [hγv, hγv, isPositiveFrame_planeFrame_smul_iff _ ((h i).deriv_pos t) ((h j).deriv_pos u),
      hvi', hvj', hsh']
    cases b
    · have hf : ¬G.isPositive a = true := fun hc => by
        refine not_isPositiveFrame_swap ((harr a).2.2.1 hc) ?_
        rw [(harr a).1]
        exact hpos
      have hs : IsPositiveFrame (L'.surface.orientation.orient
          (L'.link.shadow (P' (a, true)).1 (P' (a, true)).2))
          (planeFrame (L'.link.shadowVelocity (P' (a, false)).1 (P' (a, false)).2)
            (L'.link.shadowVelocity (P' (a, true)).1 (P' (a, true)).2)) :=
        (isPositiveFrame_or_swap _ (hgen'.transverse _ _ ((hrange' _).1 ⟨_, rfl⟩).1
          ((hrange' _).1 ⟨_, rfl⟩).1 (hinj'.ne (by simp)) (harr' a).1)).resolve_left
            fun hp => hf ((harr' a).2.2.2 hp)
      rw [(harr' a).1] at hs
      exact hs
    · exact (harr' a).2.2.1 ((harr a).2.2.2 hpos)
  obtain ⟨O, Φ, hO, hAO, hΦ, hΦi, hΦo, hval⟩ := L.link.exists_extension_near_shadow hn hgen hγs
    (fun i t => by
      rw [hγv]; exact smul_ne_zero ((h i).deriv_pos t).ne' (hgen'.immersed _ _))
    hmatch hsign
  have himage : Φ '' L.link.shadowImage = L'.link.shadowImage := by
    ext y
    simp only [SurfaceLink.shadowImage, image_iUnion, mem_iUnion, mem_image, mem_range]
    constructor
    · rintro ⟨i, _, ⟨t, rfl⟩, rfl⟩
      exact ⟨e i, (h i).toFun t, (hval i t).symm⟩
    · rintro ⟨i, u, rfl⟩
      obtain ⟨t, ht⟩ := (h (e.symm i)).surjective u
      exact ⟨e.symm i, _, ⟨t, rfl⟩, by rw [hval]; simp only [hγ, ht, e.apply_symm_apply]⟩
  obtain ⟨Ψ, hΨo, hΨΦ⟩ := exists_diffeomorph_eqOn_of_planeFaces
    L.link.isCompact_shadowImage.isClosed L'.link.isCompact_shadowImage.isClosed hc hc'
    (fun x => by
      obtain ⟨i, t, ht⟩ := L'.meets_component x
      exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, ht⟩)
    hO hAO hΦ hΦi hΦo himage
  have hΨval : ∀ i t, Ψ (L.link.shadow i t) = γ i t := fun i t =>
    (hΨΦ (mem_iUnion.2 ⟨i, t, rfl⟩)).trans (hval i t)
  -- the image of the first link
  let M : SurfaceLink L'.surface :=
    { numComponents := L.link.numComponents
      curve := fun i t => (Ψ (L.link.curve i t).1, (L.link.curve i t).2)
      isFamily :=
        { smooth := fun i => (Ψ.contMDiff.comp (L.link.contMDiff_shadow i)).prodMk
            (contMDiff_snd.comp (L.link.isFamily.smooth i))
          periodic := fun i t => by
            show ((Ψ (L.link.curve i (t + 1)).1, (L.link.curve i (t + 1)).2) :
              ThickenedSurface L'.surface) = _
            rw [L.link.isFamily.periodic i t]
          velocity_ne_zero := fun i t hz => by
            have hs : ContMDiff 𝓘(ℝ) thickenedModel ∞ fun t =>
                ((Ψ (L.link.curve i t).1, (L.link.curve i t).2) : ThickenedSurface L'.surface) :=
              (Ψ.contMDiff.comp (L.link.contMDiff_shadow i)).prodMk
                (contMDiff_snd.comp (L.link.isFamily.smooth i))
            have h₀ : (curveVelocity (𝓡 2) (γ i) t : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
              rw [hγv]; exact smul_ne_zero ((h i).deriv_pos t).ne' (hgen'.immersed _ _)
            refine h₀ ?_
            show mfderiv 𝓘(ℝ) (𝓡 2) (γ i) t (1 : ℝ) = 0
            rw [← show Prod.fst ∘ (fun t => ((Ψ (L.link.curve i t).1, (L.link.curve i t).2) :
                ThickenedSurface L'.surface)) = γ i from funext (hΨval i),
              mfderiv_comp t mdifferentiableAt_fst ((hs t).mdifferentiableAt (by simp))]
            refine Eq.trans ?_ (map_zero (mfderiv thickenedModel (𝓡 2) Prod.fst
              ((Ψ (L.link.curve i t).1, (L.link.curve i t).2) : ThickenedSurface L'.surface)))
            exact congrArg _ hz
          eq_imp := fun i j t u he => L.link.isFamily.eq_imp i j t u
            (Prod.ext (Ψ.injective (congrArg Prod.fst he)) (congrArg Prod.snd he :)) } }
  have hMgen : M.IsGeneric := by
    have hG0 : G.IsGaussDiagramOf L.link := ⟨hgen, P, hinj, hrange, harr, hnext, hempty⟩
    exact (hG0.map (L' := M) isOpen_univ (subset_univ _) Ψ.contMDiff.contMDiffOn
      Ψ.injective.injOn (fun x _ => hΨo x) (Equiv.refl _) (fun _ => CircleReparam.id)
      fun i t => rfl).1
  refine ⟨Ψ, M, hΨo, ⟨Equiv.refl _, fun _ => CircleReparam.id, fun i t => rfl⟩, ?_⟩
  -- interpolation of the two heights
  set σ : ℝ → ℝ := Real.smoothTransition
  set g : Fin L.link.numComponents → ℝ × ℝ → ℝ := fun i p =>
    (1 - σ p.1) * L.link.height i p.2 + σ p.1 * L'.link.height (e i) ((h i).toFun p.2) with hg
  have hmem : ∀ i p, g i p ∈ openUnitInterval := fun i p => by
    obtain ⟨a₀, a₁⟩ := (L.link.curve i p.2).2.2
    obtain ⟨b₀, b₁⟩ := (L'.link.curve (e i) ((h i).toFun p.2)).2.2
    have h₀ := Real.smoothTransition.nonneg p.1
    have h₁ := Real.smoothTransition.le_one p.1
    exact (convex_Ioo (0 : ℝ) 1) ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ (sub_nonneg.2 h₁) h₀ (sub_add_cancel _ _)
  have hheight : ∀ (N : SurfaceLink L'.surface) (k : Fin N.numComponents),
      ContDiff ℝ ∞ (N.height k) := fun N k =>
    (contMDiff_subtype_val.comp (contMDiff_snd.comp (N.isFamily.smooth k))).contDiff
  have hheight₀ : ∀ i, ContDiff ℝ ∞ (L.link.height i) := fun i => hheight M i
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      ((hheight₀ i).comp contDiff_snd)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hheight L'.link (e i)).comp ((h i).smooth.comp contDiff_snd)))
  have hgsub : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
      fun p => (⟨g i p, hmem i p⟩ : openUnitInterval) := fun i p =>
    (openUnitInterval.isLocalDiffeomorph_val ⟨g i p, hmem i p⟩).contMDiffAt_of_comp_o
      (g := fun p => (⟨g i p, hmem i p⟩ : openUnitInterval))
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hgs i).continuous.continuousAt)
      (hgs i).contMDiff.contMDiffAt
  refine ⟨e, h, fun i p => (γ i p.2, ⟨g i p, hmem i p⟩), fun i =>
    ((hγs i).comp contDiff_snd.contMDiff).prodMk (hgsub i), fun s => ?_, fun i t => ?_,
    fun i t => ?_⟩
  · have hγM : (fun i t => ((γ i t, ⟨g i (s, t), hmem i (s, t)⟩) : ThickenedSurface L'.surface)) =
        fun i t => (M.shadow i t, ⟨g i (s, t), hmem i (s, t)⟩) :=
      funext fun i => funext fun t => Prod.ext (hΨval i t).symm rfl
    rw [hγM]
    refine M.isSurfaceLinkFamily_of_heights hMgen
      (fun i => (hgsub i).comp (contDiff_const.prodMk contDiff_id).contMDiff)
      (fun i t => Subtype.ext ?_) fun i j t u he hlt => ?_
    · show g i (s, t + 1) = g i (s, t)
      simp only [hg]
      rw [show t + 1 = t + ((1 : ℤ) : ℝ) by norm_num, L.link.height_add_int,
        CircleReparam.map_add_int, L'.link.height_add_int]
    · have he' : L.link.shadow i t = L.link.shadow j u := Ψ.injective he
      have hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k) := fun ⟨hij, k, hk⟩ => by
        subst hij hk
        exact hlt.ne (L.link.height_add_int i t k).symm
      obtain ⟨a, b, ⟨hi, hi', -, -⟩, ⟨hj, hj', -, -⟩, -, -⟩ := hcross i j t u he' hne
      have hlt' : L'.link.height (e i) ((h i).toFun t) < L'.link.height (e j) ((h j).toFun u) := by
        have hlt₀ : L.link.height i t < L.link.height j u := hlt
        rw [hi, hj] at hlt₀
        rw [hi', hj']
        cases b
        · exact (harr' a).2.1
        · exact absurd hlt₀ (harr a).2.1.not_gt
      show g i (s, t) < g j (s, u)
      have hlt₀ : L.link.height i t < L.link.height j u := hlt
      have h₀ := Real.smoothTransition.nonneg s
      have h₁ := Real.smoothTransition.le_one s
      have e₁ := mul_le_mul_of_nonneg_left hlt₀.le (sub_nonneg.2 h₁)
      simp only [hg, σ]
      rcases h₀.eq_or_lt with h₀ | h₀
      · rw [← h₀] at e₁ ⊢; linarith
      · linarith [mul_lt_mul_of_pos_left hlt' h₀]
  · refine Prod.ext (hΨval i t).symm (Subtype.ext ?_)
    show g i (0, t) = L.link.height i t
    simp [hg, σ, Real.smoothTransition.zero]
  · refine Prod.ext rfl (Subtype.ext ?_)
    show g i (1, t) = L'.link.height (e i) ((h i).toFun t)
    simp [hg, σ, Real.smoothTransition.one]

end LinkInThickenedSurface

end Canon

end
