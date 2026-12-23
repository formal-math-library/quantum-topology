import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Relative.EndNormal.Germ
import Canon.Lemmas.Skein.Relative.EndNormal.TransitionGerm
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.RectIsotopy

/-!
# Two parametrisations of a relative framed link near a common end

Two relative framed links with the same framed points which agree near a framed point are
parametrised, near that framed point, by the ends of two rectangles with the same end edge and
the same image.  This file joins the two parametrisations: the rectangle of the first link is
reparametrised, through rectangles with the same image which are not changed away from the end,
into a rectangle which near the end is the rectangle of the second link
(`Skein.exists_reparam_family_end`).

The two rectangles, read from their ends (`Skein.endGerm`), differ near the end edge by the
transition germ of `Skein.exists_transition_germ`; the germ is the last member of an isotopy of
the rectangle which moves nothing away from the end edge
(`Skein.RelKauffmanCylinder.exists_rect_isotopy`); the first rectangle composed with the members
of the isotopy is the family, and `Skein.IsRelLinkParam.update_endGerm` shows that its members
parametrise relative framed links.

## Main results

* `Skein.image_endGerm`: a rectangle read from an end has the same image.
* `Skein.IsRelLinkParam.exists_isClosed_rest`: the rest of the link is closed and misses the
  rectangle.
* `Skein.exists_endGerm_transition`: the change of parameters at a common end.
* `Skein.exists_reparam_family_end`: the junction.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] in
/-- A rectangle read from one of its ends has the same image. -/
theorem image_endGerm (a : ℝ × ℝ → W) (e : Bool) :
    endGerm a e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [endGerm_eq_comp_endFlip, image_comp]
  congr 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact endFlip_mem hp
  · intro hq
    exact ⟨endFlip e q, endFlip_mem hq, endFlip_endFlip e q⟩

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The rest of a relative framed link.**  Beside one of its rectangles, a relative framed
link consists of a closed set which does not meet the rectangle. -/
theorem IsRelLinkParam.exists_isClosed_rest (h : IsRelLinkParam I N ξ b a) (j : Fin m) :
    ∃ R : Set W, IsClosed R ∧ Disjoint (a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) R ∧
      bandSet b ∪ arcSet a ⊆ a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ R := by
  refine ⟨bandSet b ∪ ⋃ j₁ : {j₁ : Fin m // j₁ ≠ j}, a j₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
    IsClosed.union ?_ (isClosed_iUnion_of_finite fun j₁ => ?_), ?_, ?_⟩
  · rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => h.1.isCompact_band i).isClosed
  · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (h.2.2.1 j₁).continuousOn).isClosed
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ (hx | hx)
    · obtain ⟨i, s, t, ht, hbx⟩ := hx
      exact h.2.2.2.2.2.1 i j s t ht p hp hbx
    · obtain ⟨⟨j₁, hj₁⟩, p', hp', heq⟩ := mem_iUnion.1 hx
      exact hj₁ (h.2.2.2.2.1 j₁ j p' hp' p hp heq).1
  · rintro x (hx | ⟨j₁, s, t, hs0, hs1, ht, rfl⟩)
    · exact Or.inr (Or.inl hx)
    · have hp : ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
      by_cases hj : j₁ = j
      · subst hj
        exact Or.inl ⟨_, hp, rfl⟩
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨j₁, hj⟩, _, hp, rfl⟩))

/-- **The change of parameters at a common end.**  Let `(b, a)` and `(b', a')` parametrise two
relative framed links which agree in an open set `U`, and let the end `e` of the rectangle `a j` and
the end `e'` of the rectangle `a' j'` be the same arc in `U`.  Then near this arc the two rectangles,
read from these ends, differ by a smooth map `Θ` of the plane which fixes the end edge, maps the two
side edges into the side lines and has injective derivative along the end edge. -/
theorem exists_endGerm_transition {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W}
    {a' : Fin m' → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') {U : Set W} (hU : IsOpen U)
    (hL : (bandSet b ∪ arcSet a) ∩ U = (bandSet b' ∪ arcSet a') ∩ U) {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) ∈ U) {j' : Fin m'} {e' : Bool}
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = endGerm (a' j') e' (0, t)) :
    ∃ (η₁ : ℝ) (Θ : ℝ × ℝ → ℝ × ℝ), 0 < η₁ ∧ ContDiff ℝ ∞ Θ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Θ (0, t) = (0, t)) ∧
      (∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, 1)).2 = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, -1)).2 = -1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Injective (fderiv ℝ Θ (0, t))) ∧
      ∀ s ∈ Icc (0 : ℝ) η₁, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
        endGerm (a j) e (Θ (s, t)) = endGerm (a' j') e' (s, t) := by
  have hedge : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have harc : ∀ {m₁ : ℕ} (a₁ : Fin m₁ → ℝ × ℝ → W) (j₁ : Fin m₁),
      a₁ j₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ arcSet a₁ := by
    rintro m₁ a₁ j₁ _ ⟨p, hp, rfl⟩
    exact ⟨j₁, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
  -- the open set in which the two rectangles agree
  obtain ⟨R, hRc, hRd, hRcov⟩ := h.exists_isClosed_rest j
  obtain ⟨R', hRc', hRd', hRcov'⟩ := h'.exists_isClosed_rest j'
  refine exists_transition_germ (B := regionBoundary I N) (h.contMDiffOn_endGerm j e)
    (h'.contMDiffOn_endGerm j' e') (h.injOn_endGerm j e) (h'.injOn_endGerm j' e')
    (fun p hp => h.injective_mfderivWithin_endGerm j e hp)
    (fun p hp => h'.injective_mfderivWithin_endGerm j' e' hp)
    (fun p hp => h.endGerm_mem_regionBoundary_iff j e hp)
    (fun p hp => h'.endGerm_mem_regionBoundary_iff j' e' hp) h0
    (hU.inter (hRc.union hRc').isOpen_compl) (fun t ht => ⟨hje t ht, ?_⟩) ?_
  · rintro (h3 | h3)
    · exact Set.disjoint_left.1 hRd (image_endGerm (a j) e ▸ mem_image_of_mem _ (hedge t ht)) h3
    · rw [h0 t ht] at h3
      exact Set.disjoint_left.1 hRd' (image_endGerm (a' j') e' ▸ mem_image_of_mem _ (hedge t ht)) h3
  · rw [bandRect, image_endGerm, image_endGerm]
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      have hxL : x ∈ (bandSet b ∪ arcSet a) ∩ U := ⟨Or.inr (harc a j hx), hxW.1⟩
      rw [hL] at hxL
      rcases hRcov' hxL.1 with h1 | h1
      · exact ⟨h1, hxW⟩
      · exact absurd (Or.inr h1) hxW.2
    · rintro ⟨hx, hxW⟩
      have hxL : x ∈ (bandSet b' ∪ arcSet a') ∩ U := ⟨Or.inr (harc a' j' hx), hxW.1⟩
      rw [← hL] at hxL
      rcases hRcov hxL.1 with h1 | h1
      · exact ⟨h1, hxW⟩
      · exact absurd (Or.inl h1) hxW.2

/-- **The junction of two parametrisations at an end.**  Let `(b, a)` and `(b', a')` parametrise
two relative framed links which agree in an open set `U` containing the framed point `ξ i`, and
let the end `e` of the rectangle `a j` and the end `e'` of the rectangle `a' j'` be this framed
point.  Then the rectangle `a j` is the first member of a smooth family `A v` of
parametrisations of the same rectangle, all equal to `a j` away from the end (at the depths
`s ≥ η₀`), whose member `A 1` agrees with `a' j'` near the end: read from the end `e` it is the
rectangle `a' j'` read from the end `e'`, to some depth `η`.  With `A v` in the place of `a j`
the bands parametrise the same relative framed link. -/
theorem exists_reparam_family_end {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W}
    {a' : Fin m' → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') {i : Fin k} {U : Set W} (hU : IsOpen U)
    (hUξ : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U)
    (hL : (bandSet b ∪ arcSet a) ∩ U = (bandSet b' ∪ arcSet a') ∩ U)
    {j : Fin m} {e : Bool} (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {j' : Fin m'} {e' : Bool} (hje' : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j') e' (0, t) = ξ i t)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ ∃ A : ℝ → ℝ × ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 q.2)
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ b (Function.update a j (A v))) ∧
      (∀ v ∈ Icc (0 : ℝ) 1,
        A v '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A 0 q = a j q) ∧
      (∀ v, ∀ s ∈ Icc η₀ 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (A v) e (s, t) = endGerm (a j) e (s, t)) ∧
      ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (A 1) e (s, t) = endGerm (a' j') e' (s, t) := by
  -- the first rectangle read from its end
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → W, G = endGerm (a j) e := ⟨_, rfl⟩
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    hGdef ▸ h.contMDiffOn_endGerm j e
  have hGi : InjOn G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := hGdef ▸ h.injOn_endGerm j e
  have hGd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := fun p hp =>
    hGdef ▸ h.injective_mfderivWithin_endGerm j e hp
  have hGB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      G p ∈ regionBoundary I N ↔ p.1 = 0 ∨ p.1 = 1 := fun p hp =>
    hGdef ▸ h.endGerm_mem_regionBoundary_iff j e hp
  have hGa : ∀ q, G q = a j (endFlip e q) := fun q => by
    rw [hGdef, endGerm_eq_comp_endFlip, Function.comp_apply]
  have hGimg : G '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    hGdef ▸ image_endGerm (a j) e
  -- the transition germ and the isotopy of the rectangle
  obtain ⟨η₁, Θ, hη₁, hΘ, hΘ0, htop, hbot, hder, hΘR⟩ :=
    exists_endGerm_transition h h' hU hL (fun t ht => hje t ht ▸ hUξ t ht)
      fun t ht => (hje t ht).trans (hje' t ht).symm
  obtain ⟨η, Φ, hη, hηη₀, hηη₁, -, hsm, hzero, hone, hall⟩ :=
    RelKauffmanCylinder.exists_rect_isotopy hη₁ hΘ hΘ0 htop hbot hder
      (fun s hs t ht => (hΘR s hs t ht).1.1.1) hη₀
  have hc01 : ∀ v : ℝ, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hΦmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Φ u p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun u hu p hp =>
    (hall u hu).1 ▸ mem_image_of_mem (Φ u) hp
  have hΦinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (Φ u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun u hu => (hall u hu).2.1
  have hΦ0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, Φ u (0, t) = (0, t) := fun u hu =>
    (hall u hu).2.2.2.1
  have hΦfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      η₀ ≤ s ∨ 1 / 2 ≤ s → Φ u (s, t) = (s, t) := fun u hu => (hall u hu).2.2.2.2
  have hΦ1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, Φ u (1, t) = (1, t) := fun u hu t ht =>
    hΦfix u hu 1 ⟨zero_le_one, le_rfl⟩ t ht (Or.inr (by norm_num))
  have hΦs : ∀ u, ContDiffOn ℝ ∞ (Φ u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun u =>
    hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩
  have hΦfst : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ((Φ u p).1 = 0 ∨ (Φ u p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1) := by
    intro u hu p hp
    obtain ⟨q, hq⟩ : ∃ q, q = Φ u p := ⟨_, rfl⟩
    have hqm : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := hq ▸ hΦmem u hu p hp
    rw [← hq]
    constructor
    · rintro (h1 | h1)
      · have h2 : Φ u q = q := by
          rw [show q = (0, q.2) from Prod.ext h1 rfl]
          exact hΦ0 u hu _ hqm.2
        rw [← hΦinj u hu hqm hp (h2.trans hq)]
        exact Or.inl h1
      · have h2 : Φ u q = q := by
          rw [show q = (1, q.2) from Prod.ext h1 rfl]
          exact hΦ1 u hu _ hqm.2
        rw [← hΦinj u hu hqm hp (h2.trans hq)]
        exact Or.inr h1
    · rintro (h1 | h1)
      · rw [hq, show p = (0, p.2) from Prod.ext h1 rfl, hΦ0 u hu _ hp.2]
        exact Or.inl rfl
      · rw [hq, show p = (1, p.2) from Prod.ext h1 rfl, hΦ1 u hu _ hp.2]
        exact Or.inr rfl
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  refine ⟨η, hη, hηη₀, fun v => endGerm (fun p => G (Φ (Real.smoothTransition v) p)) e,
    ?_, fun v _ => ?_, fun v _ => ?_, fun q hq => ?_, fun v s hs t ht => ?_,
    fun s hs t ht => ?_⟩
  · -- smoothness in the time and the point
    have h1 : ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ × ℝ => (Real.smoothTransition q.1, endFlip e q.2))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((contDiff_endFlip e).comp contDiff_snd)).contDiffOn
    have hκ : ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ × ℝ => endFlip e (Φ (Real.smoothTransition q.1) (endFlip e q.2)))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (contDiff_endFlip e).comp_contDiffOn
        (hsm.comp h1 fun q hq => ⟨mem_univ _, endFlip_mem hq.2⟩)
    have h2 := (h.2.2.1 j).comp hκ.contMDiffOn fun q hq =>
      endFlip_mem (hΦmem _ (hc01 q.1) _ (endFlip_mem hq.2))
    refine h2.congr fun q _ => ?_
    change endGerm (fun p => G (Φ (Real.smoothTransition q.1) p)) e q.2 =
      a j (endFlip e (Φ (Real.smoothTransition q.1) (endFlip e q.2)))
    rw [endGerm_eq_comp_endFlip, Function.comp_apply, hGa]
  · -- the family consists of parametrisations of the link
    have hu := hc01 v
    beta_reduce
    generalize Real.smoothTransition v = u at hu ⊢
    refine h.update_endGerm j e (hG.comp (hΦs u).contMDiffOn fun p hp => hΦmem u hu p hp)
      (fun p hp => ?_) (fun p hp q hq hpq => hΦinj u hu hp hq
        (hGi (hΦmem u hu p hp) (hΦmem u hu q hq) hpq))
      (fun p hp => ⟨?_, (hGB _ (hΦmem u hu p hp)).trans (hΦfst u hu p hp)⟩)
      (fun t ht => ⟨?_, ?_⟩) (fun i' s t ht p hp => ?_) (fun j₁ hj₁ p' hp' p hp heq => ?_)
    · exact KRel.injective_mfderivWithin_comp_of_within hG hD (fun p hp => hΦmem u hu p hp) hp
        ((hΦs u).differentiableOn (by simp) p hp) ((hall u hu).2.2.1 p hp)
        (hGd _ (hΦmem u hu p hp))
    · rw [hGa]
      exact (h.2.2.2.2.2.2.1 j _ (endFlip_mem (hΦmem u hu p hp))).1
    · show G (Φ u (0, t)) = endGerm (a j) e (0, t)
      rw [hΦ0 u hu t ht, hGdef]
    · show G (Φ u (1, t)) = endGerm (a j) e (1, t)
      rw [hΦ1 u hu t ht, hGdef]
    · rw [hGa]
      exact h.2.2.2.2.2.1 i' j s t ht _ (endFlip_mem (hΦmem u hu p hp))
    · exact hj₁ (h.2.2.2.2.1 j₁ j p' hp' _ (endFlip_mem (hΦmem u hu p hp))
        (heq.trans (hGa _))).1
  · -- the rectangle is not changed as a set
    have hu := hc01 v
    beta_reduce
    generalize Real.smoothTransition v = u at hu ⊢
    rw [image_endGerm, ← hGimg]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Φ u p, hΦmem u hu p hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ : q ∈ Φ u '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
        rw [(hall u hu).1]
        exact hq
      exact ⟨p, hp, rfl⟩
  · change endGerm (fun p => G (Φ (Real.smoothTransition 0) p)) e q = a j q
    rw [Real.smoothTransition.zero, endGerm_eq_comp_endFlip, Function.comp_apply,
      hzero _ (endFlip_mem hq), hGa, endFlip_endFlip]
  · change endGerm (endGerm (fun p => G (Φ (Real.smoothTransition v) p)) e) e (s, t) = _
    rw [endGerm_endGerm, hΦfix _ (hc01 v) s ⟨hη₀.le.trans hs.1, hs.2⟩ t ht (Or.inl hs.1),
      hGdef]
  · change endGerm (endGerm (fun p => G (Φ (Real.smoothTransition 1) p)) e) e (s, t) = _
    rw [endGerm_endGerm, Real.smoothTransition.one, hone s hs t ht,
      hGdef, (hΘR s ⟨hs.1, hs.2.trans hηη₁⟩ t ht).2]

end Skein
