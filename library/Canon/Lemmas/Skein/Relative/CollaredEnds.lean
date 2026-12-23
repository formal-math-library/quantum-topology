/-
Parametrisations of relative framed links which are products near collared framed points.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.EndNormal.Junction
import Canon.Manifold.HalfLine

/-!
# Ends of a relative framed link in a collar

Let `c : [0, ∞) × N → W` be a collar of a part of the boundary of the manifold `W`, and let some
of the framed points of a relative framed link of `W` be intervals `η i` of `N`, seen at height
zero.  If the link, as a set, is the product of the intervals with the height in a thinner
collar, then it has a parametrisation with the same rectangles in which every end at one of these
framed points is the product run through at constant speed: read from the end, the rectangle is
`(s, t) ↦ c (κ s, η i t)` for small depths `s`.  So two such links glue to smooth bands.

The change of parameters is the transition germ from the rectangle to the product
(`Skein.exists_transition_germ_of_notMem`), extended to the rectangle by
`Skein.RelKauffmanCylinder.exists_rect_isotopy`.

## Main definitions

* `Skein.IsProductBelow c η L ε`: the set `L` is the product of the intervals `η` with the height,
  up to the height `ε`.
* `Skein.IsCollarMap I J c`: what is asked of the collar.
* `Skein.productEnd c γ κ`: the product of the interval `γ` with the height, at speed `κ`.

## Main results

* `Skein.IsRelLinkParam.exists_productEnds`: the parametrisation.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {l : ℕ} {c : EuclideanHalfSpace 1 × N → W} {η : Fin l → ℝ → N}

/-- The set `L` is the product of the intervals `η` with the height in the collar `c`, up to the
height `ε`. -/
def IsProductBelow (c : EuclideanHalfSpace 1 × N → W) (η : Fin l → ℝ → N) (L : Set W) (ε : ℝ) :
    Prop :=
  ∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < ε →
    (c q ∈ L ↔ ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, η i t = q.2)

/-- The product of the interval `γ` with the height in the collar `c`, run through at the speed
`κ`. -/
def productEnd (c : EuclideanHalfSpace 1 × N → W) (γ : ℝ → N) (κ : ℝ) (p : ℝ × ℝ) : W :=
  c (halfLineMk (κ * p.1), γ p.2)

omit [TopologicalSpace W] [TopologicalSpace N] in
/-- The product starts on the interval at height zero. -/
theorem productEnd_zero (c : EuclideanHalfSpace 1 × N → W) (γ : ℝ → N) (κ t : ℝ) :
    productEnd c γ κ (0, t) = c (halfLineMk 0, γ t) := by
  simp [productEnd]

variable (I J) in
/-- The map `c` is a collar of a part of the boundary: smooth, injective, open and immersed, and
the boundary points in its image are those of height zero. -/
structure IsCollarMap (c : EuclideanHalfSpace 1 × N → W) : Prop where
  /-- A collar is smooth. -/
  contMDiff : ContMDiff ((𝓡∂ 1).prod J) I ∞ c
  /-- A collar is injective. -/
  injective : Injective c
  /-- A collar is open. -/
  isOpenMap : IsOpenMap c
  /-- A collar is immersed. -/
  injective_mfderiv : ∀ q, Injective (mfderiv ((𝓡∂ 1).prod J) I c q)
  /-- The boundary points in a collar are those of height zero. -/
  mem_boundary_iff : ∀ q, c q ∈ I.boundary W ↔ halfLineCoord q.1 = 0

/-- The height of the product on the rectangle. -/
theorem halfLineCoord_productHeight {κ : ℝ} (hκ : 0 ≤ κ) {s : ℝ} (hs : 0 ≤ s) :
    halfLineCoord (halfLineMk (κ * s)) = κ * s :=
  halfLineCoord_mk_of_nonneg (mul_nonneg hκ hs)

/-- The product is smooth on the rectangle. -/
theorem IsCollarMap.contMDiffOn_productEnd (hc : IsCollarMap I J c) {γ : ℝ → N}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ γ (Icc (-1) 1)) {κ : ℝ} (hκ : 0 ≤ κ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (productEnd c γ κ) bandRect := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞ (fun p : ℝ × ℝ => halfLineMk (κ * p.1)) bandRect := by
    rw [contMDiffOn_iff_halfLineCoord_comp]
    exact ((contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn).congr fun p hp =>
      halfLineCoord_productHeight hκ hp.1.1
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun p : ℝ × ℝ => γ p.2) bandRect :=
    hγ.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  exact hc.contMDiff.comp_contMDiffOn (h1.prodMk h2)

/-- The product is injective on the rectangle. -/
theorem IsCollarMap.injOn_productEnd (hc : IsCollarMap I J c) {γ : ℝ → N}
    (hγ : InjOn γ (Icc (-1) 1)) {κ : ℝ} (hκ : 0 < κ) :
    InjOn (productEnd c γ κ) bandRect := by
  intro p hp q hq h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective h)
  have h3 := congrArg halfLineCoord h1
  rw [halfLineCoord_productHeight hκ.le hp.1.1, halfLineCoord_productHeight hκ.le hq.1.1] at h3
  exact Prod.ext (mul_left_cancel₀ hκ.ne' h3) (hγ hp.2 hq.2 h2)

/-- The boundary points of the product are those of depth zero. -/
theorem IsCollarMap.productEnd_mem_boundary_iff (hc : IsCollarMap I J c) (γ : ℝ → N) {κ : ℝ}
    (hκ : 0 < κ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    productEnd c γ κ p ∈ I.boundary W ↔ p.1 = 0 := by
  rw [productEnd, hc.mem_boundary_iff, halfLineCoord_productHeight hκ.le hp.1.1]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hκ.ne', fun h => by rw [h, mul_zero]⟩

/-- The product is immersed on the rectangle. -/
theorem IsCollarMap.injective_mfderivWithin_productEnd (hc : IsCollarMap I J c) {γ : ℝ → N}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ γ (Icc (-1) 1))
    (hγd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) J γ (Icc (-1) 1) t ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (productEnd c γ κ) bandRect p) := by
  set F : ℝ × ℝ → EuclideanHalfSpace 1 × N := fun p => (halfLineMk (κ * p.1), γ p.2) with hFdef
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
    (uniqueDiffOn_bandRect p hp).uniqueMDiffWithinAt
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞ (fun p : ℝ × ℝ => halfLineMk (κ * p.1)) bandRect := by
    rw [contMDiffOn_iff_halfLineCoord_comp]
    exact ((contDiff_const.mul contDiff_fst).contMDiff.contMDiffOn).congr fun q hq =>
      halfLineCoord_productHeight hκ.le hq.1.1
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun p : ℝ × ℝ => γ p.2) bandRect :=
    hγ.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  have hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod J) F bandRect p :=
    ((h1.prodMk h2) p hp).mdifferentiableWithinAt (by simp)
  have hcomp : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (productEnd c γ κ) bandRect p =
      (mfderiv ((𝓡∂ 1).prod J) I c (F p)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod J) F bandRect p) :=
    mfderiv_comp_mfderivWithin p (hc.contMDiff.mdifferentiableAt (by simp)) hF hu
  rw [hcomp]
  refine (hc.injective_mfderiv _).comp ?_
  -- the two components of the velocity
  have ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1)
      (fun p : ℝ × ℝ => halfLineMk (κ * p.1)) bandRect p :=
    (h1 p hp).mdifferentiableWithinAt (by simp)
  have hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J (fun p : ℝ × ℝ => γ p.2) bandRect p :=
    (h2 p hp).mdifferentiableWithinAt (by simp)
  have hprod : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod J) F bandRect p =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) (fun p : ℝ × ℝ => halfLineMk (κ * p.1)) bandRect p).prod
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (fun p : ℝ × ℝ => γ p.2) bandRect p) :=
    mfderivWithin_prodMk ha hb hu
  rw [hprod]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
  -- the height moves with the first variable
  have hA : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (halfLineCoord ∘ fun p : ℝ × ℝ =>
      halfLineMk (κ * p.1)) bandRect p : ℝ × ℝ →L[ℝ] ℝ) = κ • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (mfderivWithin_congr (f := fun p : ℝ × ℝ => κ * p.1)
      (fun q (hq : q ∈ bandRect) => halfLineCoord_productHeight hκ.le hq.1.1)
      (halfLineCoord_productHeight hκ.le hp.1.1)).trans <| mfderivWithin_eq_fderivWithin.trans <|
      ((hasFDerivAt_fst).const_mul κ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_bandRect p hp)
  have hA' : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (halfLineCoord ∘ fun p : ℝ × ℝ =>
      halfLineMk (κ * p.1)) bandRect p =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk (κ * p.1))).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) (fun p : ℝ × ℝ => halfLineMk (κ * p.1)) bandRect p) :=
    mfderiv_comp_mfderivWithin p ((contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp))
      ha hu
  have hv1' : (κ • ContinuousLinearMap.fst ℝ ℝ ℝ) v = 0 := by
    have e := congrArg (fun L => L v) (hA.symm.trans hA')
    refine e.trans ((congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk (κ * p.1))) hv1).trans ?_)
    exact map_zero (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk (κ * p.1)))
  have hv1'' : v.1 = 0 := (mul_eq_zero.1 hv1').resolve_left hκ.ne'
  -- the interval moves with the second variable
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E', L = mfderivWithin 𝓘(ℝ, ℝ) J γ (Icc (-1) 1) p.2 := ⟨_, rfl⟩
  have hB : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (fun p : ℝ × ℝ => γ p.2) bandRect p : ℝ × ℝ →L[ℝ] E') =
      L.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    have hs : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) bandRect p
        (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hasFDerivAt_snd.hasFDerivWithinAt
    subst hL
    exact (((hγ p.2 hp.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp p hs
      (fun q (hq : q ∈ bandRect) => hq.2)).mfderivWithin hu
  have hLv : L v.2 = 0 := (congrArg (fun M : ℝ × ℝ →L[ℝ] E' => M v) hB).symm.trans hv2
  have hv2' : v.2 = 0 := by
    by_contra hne
    refine hγd p.2 hp.2 ?_
    have h1 : L 1 = 0 := by
      have h2 : L ((v.2)⁻¹ • v.2) = (v.2)⁻¹ • L v.2 := L.map_smul _ _
      rwa [hLv, smul_zero, smul_eq_mul, inv_mul_cancel₀ hne] at h2
    subst hL
    exact ContinuousLinearMap.ext_ring h1
  exact Prod.ext hv1'' hv2'

variable [IsManifold I ∞ W] [T2Space W] [T2Space N] {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- **One end in the collar.**  A rectangle of a relative framed link which is a product near
collared framed points has, with the same image and unchanged beyond the depth `1 / 4` from the
end, a parametrisation which near its end at such a framed point is the product. -/
theorem IsRelLinkParam.exists_productEnd (h : IsRelLinkParam I univ ξ b a)
    (hc : IsCollarMap I J c) (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (η i) (Icc (-1) 1))
    (hηd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) J (η i) (Icc (-1) 1) t ≠ 0)
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t')
    {ε : ℝ} (hε : 0 < ε) (hL : IsProductBelow c η (bandSet b ∪ arcSet a) ε) {κ : ℝ} (hκ : 0 < κ)
    {i : Fin l} {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = c (halfLineMk 0, η i t)) :
    ∃ (a' : Fin m → ℝ × ℝ → W) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧ IsRelLinkParam I univ ξ b a' ∧
      (∀ j', a' j' '' bandRect = a j' '' bandRect) ∧ (∀ j', j' ≠ j → a' j' = a j') ∧
      (∀ s ∈ Icc (1 / 4 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a' j) e (s, t) = endGerm (a j) e (s, t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j) e (0, t) = endGerm (a j) e (0, t)) ∧
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a' j) e (s, t) = productEnd c (η i) κ (s, t) := by
  -- a speed below the height of the product, changed to `κ` at the end
  obtain ⟨κ₀, hκ₀, hκε⟩ : ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < ε := ⟨ε / 2, half_pos hε, half_lt_self hε⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = endGerm (a j) e := ⟨_, rfl⟩
  obtain ⟨G', hG'def⟩ : ∃ G', G' = productEnd c (η i) κ₀ := ⟨_, rfl⟩
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G bandRect := hGdef ▸ h.contMDiffOn_endGerm j e
  have hGi : InjOn G bandRect := hGdef ▸ h.injOn_endGerm j e
  have hGd : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G bandRect p) := fun p hp =>
    hGdef ▸ h.injective_mfderivWithin_endGerm j e hp
  have hGB : ∀ p ∈ bandRect, G p ∈ I.boundary W ↔ p.1 = 0 ∨ p.1 = 1 := fun p hp => by
    rw [← regionBoundary_univ_eq_boundary, hGdef]
    exact h.endGerm_mem_regionBoundary_iff j e hp
  have hG' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G' bandRect :=
    hG'def ▸ hc.contMDiffOn_productEnd (hη i) hκ₀.le
  have hG'i : InjOn G' bandRect :=
    hG'def ▸ hc.injOn_productEnd (fun t ht t' ht' e' => (hηi i i t ht t' ht' e').2) hκ₀
  have hG'd : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G' bandRect p) := fun p hp =>
    hG'def ▸ hc.injective_mfderivWithin_productEnd (hη i) (hηd i) hκ₀ hp
  have hG'B : ∀ p ∈ bandRect, 0 < p.1 → p.1 ≤ 1 / 2 → G' p ∉ I.boundary W := by
    intro p hp h1 _ hB
    rw [hG'def, hc.productEnd_mem_boundary_iff (η i) hκ₀ hp] at hB
    exact h1.ne' hB
  have hedge : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ bandRect := fun t ht =>
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have h0 : ∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) = G' (0, t) := fun t ht => by
    rw [hGdef, hG'def, hje t ht, productEnd_zero]
  -- the product lies in the rectangle
  have hGimg : G '' bandRect = a j '' bandRect := hGdef ▸ image_endGerm (a j) e
  have hsub : G' '' bandRect ⊆ G '' bandRect := by
    obtain ⟨R, hRc, hRd, hRcov⟩ := h.exists_isClosed_rest j
    have hcl : IsClosed (G '' bandRect) :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hG.continuousOn).isClosed
    have hpre : IsPreconnected (G' '' bandRect) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ hG'.continuousOn
    have hinL : G' '' bandRect ⊆ bandSet b ∪ arcSet a := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hG'def, productEnd, hL _ ?_]
      · exact ⟨i, p.2, hp.2, rfl⟩
      · rw [halfLineCoord_productHeight hκ₀.le hp.1.1]
        nlinarith [hp.1.2]
    have hmeet : (G' '' bandRect ∩ G '' bandRect).Nonempty :=
      ⟨G' (0, 0), mem_image_of_mem _ (hedge 0 (by norm_num)),
        h0 0 (by norm_num) ▸ mem_image_of_mem G (hedge 0 (by norm_num))⟩
    intro x hx
    by_contra hxG
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 hpre _ _ hcl hRc
      ((hinL.trans hRcov).trans (union_subset_union_left _ hGimg.ge)) hmeet
      ⟨x, hx, ((hRcov (hinL hx)).resolve_left (hGimg ▸ hxG))⟩
    exact disjoint_left.1 hRd (hGimg ▸ hy1) hy2
  -- an open set in which the rectangle is the product
  obtain ⟨O, hOdef⟩ : ∃ O : Set (EuclideanHalfSpace 1 × N),
      O = (fun q => halfLineCoord q.1) ⁻¹' Iio κ₀ ∩
        Prod.snd ⁻¹' (⋃ i' : {i' : Fin l // i' ≠ i}, η i' '' Icc (-1) 1)ᶜ := ⟨_, rfl⟩
  have hOo : IsOpen O := hOdef ▸ ((isOpen_Iio.preimage (continuous_halfLineCoord.comp
      continuous_fst)).inter ((isClosed_iUnion_of_finite fun i' : {i' : Fin l // i' ≠ i} =>
        (isCompact_Icc.image_of_continuousOn (hη i').continuousOn).isClosed).isOpen_compl.preimage
          continuous_snd))
  have hU0 : ∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) ∈ c '' O := fun t ht => by
    rw [h0 t ht, hG'def, productEnd_zero]
    refine mem_image_of_mem c ?_
    rw [hOdef]
    refine ⟨by simpa using hκ₀, fun hm => ?_⟩
    obtain ⟨⟨i', hi'⟩, t', ht', he⟩ := mem_iUnion.1 hm
    exact hi' (hηi i' i t' ht' t ht he).1
  have hGU : G '' bandRect ∩ c '' O = G' '' bandRect ∩ c '' O := by
    refine subset_antisymm ?_ fun x hx => ⟨hsub hx.1, hx.2⟩
    rintro _ ⟨hxG, q, hq, rfl⟩
    refine ⟨?_, mem_image_of_mem c hq⟩
    rw [hOdef] at hq
    obtain ⟨hqκ, hqη⟩ := hq
    have hxL : c q ∈ bandSet b ∪ arcSet a := by
      obtain ⟨p, hp, he⟩ := hxG
      have hp' : endFlip e p ∈ bandRect := endFlip_mem hp
      refine Or.inr ⟨j, (endFlip e p).1, (endFlip e p).2, hp'.1.1, hp'.1.2, abs_le.2 hp'.2, ?_⟩
      rw [← he, hGdef, endGerm_eq_comp_endFlip, Function.comp_apply]
    obtain ⟨i', t, ht, hit⟩ := (hL q (lt_trans hqκ hκε)).1 hxL
    obtain rfl : i' = i := by
      by_contra hne
      exact hqη (mem_iUnion.2 ⟨⟨i', hne⟩, t, ht, hit⟩)
    refine ⟨(halfLineCoord q.1 / κ₀, t), ⟨⟨div_nonneg (halfLineCoord_nonneg _) hκ₀.le,
      (div_le_one hκ₀).2 (le_of_lt hqκ)⟩, ht⟩, ?_⟩
    rw [hG'def, productEnd]
    simp only [mul_div_cancel₀ _ hκ₀.ne', halfLineMk_coord, hit]
  -- the change of parameters
  obtain ⟨η₁, Θ, hη₁, hΘ, hΘ0, htop, hbot, hder, hΘR⟩ :=
    exists_transition_germ_of_notMem hG hG' hGi hG'i hGd hG'd hGB hG'B h0
      (hc.isOpenMap O hOo) hU0 hGU
  obtain ⟨ν, hν, hνκ⟩ : ∃ ν : ℝ, 0 < ν ∧ κ₀ * ν = κ :=
    ⟨κ / κ₀, div_pos hκ hκ₀, mul_div_cancel₀ κ hκ₀.ne'⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ × ℝ →L[ℝ] ℝ × ℝ, σ =
      (ν • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := ⟨_, rfl⟩
  have hσ : ∀ s t, σ (s, t) = (ν * s, t) := fun s t => by simp [hσdef]
  have hσm : ∀ s ∈ Icc (0 : ℝ) (η₁ / ν), ν * s ∈ Icc (0 : ℝ) η₁ := fun s hs =>
    ⟨mul_nonneg hν.le hs.1, by rw [mul_comm]; exact (le_div_iff₀ hν).1 hs.2⟩
  obtain ⟨δ, Φ, hδ, hδ4, hδη₁, -, hsm, -, hone, hall⟩ :=
    RelKauffmanCylinder.exists_rect_isotopy (div_pos hη₁ hν) (Θ := Θ ∘ σ) (hΘ.comp σ.contDiff)
      (fun t ht => by rw [comp_apply, hσ, mul_zero, hΘ0 t ht])
      (fun s hs => by rw [comp_apply, hσ, htop _ (hσm s hs)])
      (fun s hs => by rw [comp_apply, hσ, hbot _ (hσm s hs)])
      (fun t ht => by
        rw [fderiv_comp _ (hΘ.differentiable (by simp) _) σ.differentiableAt,
          σ.fderiv, hσ, mul_zero]
        refine (hder t ht).comp (g := fderiv ℝ Θ (0, t)) fun a b hab => ?_
        obtain ⟨a₁, a₂⟩ := a
        obtain ⟨b₁, b₂⟩ := b
        have hab' := ((hσ a₁ a₂).symm.trans hab).trans (hσ b₁ b₂)
        rw [Prod.ext_iff] at hab'
        exact Prod.ext (mul_left_cancel₀ hν.ne' hab'.1) hab'.2)
      (fun s hs t ht => by
        rw [comp_apply, hσ]
        exact (hΘR _ (hσm s hs) t ht).1.1.1) (η₀ := 1 / 4) (by norm_num)
  obtain ⟨hΦimg, hΦinj, hΦd, hΦ0, hΦfix⟩ := hall 1 ⟨zero_le_one, le_rfl⟩
  have hΦmem : ∀ p ∈ bandRect, Φ 1 p ∈ bandRect := fun p hp =>
    hΦimg.subset (mem_image_of_mem _ hp)
  have hΦ1 : ∀ t ∈ Icc (-1 : ℝ) 1, Φ 1 (1, t) = (1, t) := fun t ht =>
    hΦfix 1 ⟨zero_le_one, le_rfl⟩ t ht (Or.inr (by norm_num))
  have hΦs : ContDiffOn ℝ ∞ (Φ 1) bandRect :=
    hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩
  have hΦfst : ∀ p ∈ bandRect, ((Φ 1 p).1 = 0 ∨ (Φ 1 p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1) := by
    intro p hp
    have hqm := hΦmem p hp
    constructor
    · rintro (h1 | h1)
      · have h2 : Φ 1 (Φ 1 p) = Φ 1 p := by
          rw [show Φ 1 p = (0, (Φ 1 p).2) from Prod.ext h1 rfl]
          exact hΦ0 _ hqm.2
        exact Or.inl (hΦinj hqm hp h2 ▸ h1)
      · have h2 : Φ 1 (Φ 1 p) = Φ 1 p := by
          rw [show Φ 1 p = (1, (Φ 1 p).2) from Prod.ext h1 rfl]
          exact hΦ1 _ hqm.2
        exact Or.inr (hΦinj hqm hp h2 ▸ h1)
    · rintro (h1 | h1)
      · rw [show p = (0, p.2) from Prod.ext h1 rfl, hΦ0 _ hp.2]
        exact Or.inl rfl
      · rw [show p = (1, p.2) from Prod.ext h1 rfl, hΦ1 _ hp.2]
        exact Or.inr rfl
  classical
  refine ⟨Function.update a j (endGerm (G ∘ Φ 1) e), δ, hδ, hδ4, ?_, fun j' => ?_,
    fun j' hj' => Function.update_of_ne hj' _ _, fun s hs t ht => ?_, fun t ht => ?_,
    fun s hs t ht => ?_⟩
  · refine h.update_endGerm j e (hG.comp hΦs.contMDiffOn hΦmem) (fun p hp => ?_)
      (fun p hp q hq hpq => hΦinj hp hq (hGi (hΦmem p hp) (hΦmem q hq) hpq))
      (fun p hp => ⟨mem_univ _, ?_⟩) (fun t ht => ⟨?_, ?_⟩)
      (fun i' s t ht p hp => ?_) fun j₁ hj₁ p' hp' p hp heq => ?_
    · exact KRel.injective_mfderivWithin_comp_of_within hG uniqueDiffOn_bandRect hΦmem hp
        (hΦs.differentiableOn (by simp) p hp) (hΦd p hp) (hGd _ (hΦmem p hp))
    · rw [regionBoundary_univ_eq_boundary]
      exact (hGB _ (hΦmem p hp)).trans (hΦfst p hp)
    · show G (Φ 1 (0, t)) = endGerm (a j) e (0, t)
      rw [hΦ0 t ht, hGdef]
    · show G (Φ 1 (1, t)) = endGerm (a j) e (1, t)
      rw [hΦ1 t ht, hGdef]
    · rw [Function.comp_apply, hGdef, endGerm_eq_comp_endFlip, Function.comp_apply]
      exact h.2.2.2.2.2.1 i' j s t ht _ (endFlip_mem (hΦmem p hp))
    · rw [Function.comp_apply, hGdef, endGerm_eq_comp_endFlip, Function.comp_apply] at heq
      exact hj₁ (h.2.2.2.2.1 j₁ j p' hp' _ (endFlip_mem (hΦmem p hp)) heq).1
  · rcases eq_or_ne j' j with rfl | hne
    · rw [Function.update_self,
        show endGerm (G ∘ Φ 1) e '' bandRect = (G ∘ Φ 1) '' bandRect from image_endGerm _ e,
        image_comp]
      rw [show Φ 1 '' bandRect = bandRect from hΦimg, hGimg]
    · rw [Function.update_of_ne hne]
  · rw [Function.update_self, endGerm_endGerm, Function.comp_apply,
      hΦfix s ⟨by linarith [hs.1], hs.2⟩ t ht (Or.inl hs.1), hGdef]
  · rw [Function.update_self, endGerm_endGerm, Function.comp_apply, hΦ0 t ht, hGdef]
  · rw [Function.update_self, endGerm_endGerm, Function.comp_apply, hone s hs t ht, comp_apply,
      hσ, (hΘR _ (hσm s ⟨hs.1, hs.2.trans hδη₁⟩) t ht).2, hG'def]
    simp only [productEnd, ← mul_assoc, hνκ]

/-- **All the ends in the collar.**  A relative framed link which is a product near collared
framed points is parametrised, with the same bands, so that every end at such a framed point
is the product run through at the speed `κ`, to some depth `δ`. -/
theorem IsRelLinkParam.exists_productEnds (h : IsRelLinkParam I univ ξ b a)
    (hc : IsCollarMap I J c) (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (η i) (Icc (-1) 1))
    (hηd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) J (η i) (Icc (-1) 1) t ≠ 0)
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t')
    {ε : ℝ} (hε : 0 < ε) (hL : IsProductBelow c η (bandSet b ∪ arcSet a) ε) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ (a' : Fin m → ℝ × ℝ → W) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧ IsRelLinkParam I univ ξ b a' ∧
      arcSet a' = arcSet a ∧
      (∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j) e (0, t) = endGerm (a j) e (0, t)) ∧
      ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = c (halfLineMk 0, η i t)) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a' j) e (s, t) = productEnd c (η i) κ (s, t) := by
  classical
  have hset : ∀ {a₁ a₂ : Fin m → ℝ × ℝ → W}, (∀ j, a₁ j '' bandRect = a₂ j '' bandRect) →
      arcSet a₁ = arcSet a₂ := by
    intro a₁ a₂ he
    rw [← arcBandSet_eq_arcSet, ← arcBandSet_eq_arcSet]
    exact iUnion_congr he
  suffices key : ∀ T : Finset (Fin m × Bool), ∃ (a' : Fin m → ℝ × ℝ → W) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 / 4 ∧ IsRelLinkParam I univ ξ b a' ∧ arcSet a' = arcSet a ∧
      (∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j) e (0, t) = endGerm (a j) e (0, t)) ∧
      ∀ j e i, (j, e) ∈ T →
        (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = c (halfLineMk 0, η i t)) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a' j) e (s, t) = productEnd c (η i) κ (s, t) by
    obtain ⟨a', δ, hδ, hδ4, hp, hs, h0, hprod⟩ := key Finset.univ
    exact ⟨a', δ, hδ, hδ4, hp, hs, h0, fun j e i => hprod j e i (Finset.mem_univ _)⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    exact ⟨a, 1 / 4, by norm_num, le_rfl, h, rfl, fun _ _ _ _ => rfl,
      fun _ _ _ hm => absurd hm (Finset.notMem_empty _)⟩
  | insert je T hje ih =>
    obtain ⟨a₁, δ₁, hδ₁, hδ₁4, hp₁, hs₁, h0₁, hprod₁⟩ := ih
    obtain ⟨j, e⟩ := je
    by_cases hex : ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = c (halfLineMk 0, η i t)
    · obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨a₂, δ₂, hδ₂, hδ₂4, hp₂, himg, hoth, hfar, hend, hnew⟩ :=
        hp₁.exists_productEnd hc hη hηd hηi hε (by rwa [hs₁]) hκ (i := i₀) (j := j) (e := e)
          (fun t ht => by rw [h0₁ j e t ht, hi₀ t ht])
      -- near the other ends nothing moves
      have hkeep : ∀ j' e', (j', e') ≠ (j, e) → ∀ s ∈ Icc (0 : ℝ) (1 / 4),
          ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j') e' (s, t) = endGerm (a₁ j') e' (s, t) := by
        intro j' e' hne s hs t ht
        rcases eq_or_ne j' j with rfl | hne'
        · obtain rfl : e' = !e := by
            rcases Bool.eq_or_eq_not e' e with rfl | rfl
            · exact absurd rfl hne
            · rfl
          have := hfar (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-t)
            ⟨by linarith [ht.2], by linarith [ht.1]⟩
          cases e <;> simpa [endGerm] using this
        · rw [hoth j' hne']
      refine ⟨a₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁4, hp₂,
        (hset himg).trans hs₁, fun j' e' t ht => ?_, fun j' e' i hm hi s hs t ht => ?_⟩
      · rcases eq_or_ne (j', e') (j, e) with he | he
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
          rw [hend t ht, h0₁ _ _ t ht]
        · rw [hkeep j' e' he 0 ⟨le_rfl, by norm_num⟩ t ht, h0₁ j' e' t ht]
      · rcases eq_or_ne (j', e') (j, e) with he | he
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
          have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
          obtain rfl : i = i₀ := (hηi i i₀ 0 h00 0 h00 (Prod.ext_iff.1
            (hc.injective ((hi 0 h00).symm.trans (hi₀ 0 h00)))).2).1
          exact hnew s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ t ht
        · rw [hkeep j' e' he s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans hδ₁4)⟩ t ht]
          exact hprod₁ j' e' i ((Finset.mem_insert.1 hm).resolve_left he) hi s
            ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht
    · refine ⟨a₁, δ₁, hδ₁, hδ₁4, hp₁, hs₁, h0₁, fun j' e' i hm hi => ?_⟩
      rcases Finset.mem_insert.1 hm with he | hm
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        exact absurd ⟨i, hi⟩ hex
      · exact hprod₁ j' e' i hm hi

end Skein
