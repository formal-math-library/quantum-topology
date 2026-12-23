/-
Straight ends of the arcs of a generalized framed link, and isotopies of one arc.
-/
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.RogerYang.Span.StraightenArc
import Canon.Lemmas.Skein.RogerYang.Stack.Isotopy

/-!
# Straight ends of a link

The ends of the arcs of a link, the puncture of an end, straightness of an end in the chart of its
puncture, and isotopies which move one arc only.

## Main definitions

* `Skein.RogerYang.Straighten.endPoint A e`: the puncture of an end of a band.
* `Skein.RogerYang.Straighten.HasStraightEnd χ a j e`: the end `e` of the `j`-th arc is straight
  in the chart of its puncture.
* `Skein.RogerYang.Straighten.linkOf h`: the link swept out by a parametrisation.

## Main statements

* `Skein.RogerYang.Straighten.mk_eq_of_family`: a family of arcs in place of one arc is an isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {χ : Sbar → OpenPartialHomeomorph Sbar ℂ}

/-- The puncture of the end `e` of a band. -/
def endPoint (A : ℝ × ℝ → Sbar × ℝ) (e : Bool) : Sbar :=
  (A (endFlip e (0, 0))).1

/-- The end `e` of the `j`-th arc is straight in the chart of its puncture. -/
def HasStraightEnd (χ : Sbar → OpenPartialHomeomorph Sbar ℂ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
    (j : Fin m) (e : Bool) : Prop :=
  ∃ (δ : ℝ) (ζ : ℂ) (h w : ℝ), δ ≤ 1 / 2 ∧
    IsStraightEnd (χ (endPoint (a j) e)) (a j ∘ endFlip e) δ ζ h w

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A straight end is straight on every shorter interval. -/
theorem IsStraightEnd.mono {χ : OpenPartialHomeomorph Sbar ℂ} {A : ℝ × ℝ → Sbar × ℝ} {δ δ' : ℝ}
    {ζ : ℂ} {h w : ℝ} (hA : IsStraightEnd χ A δ ζ h w) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsStraightEnd χ A δ' ζ h w :=
  ⟨⟨h0, hle.trans_lt hA.1.2⟩, hA.2.1, hA.2.2.1, fun p hp =>
    hA.2.2.2 p (endRect_mono hle hp)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A narrowed straight end is straight. -/
theorem IsStraightEnd.comp_narrow {χ : OpenPartialHomeomorph Sbar ℂ} {A : ℝ × ℝ → Sbar × ℝ}
    {δ : ℝ} {ζ : ℂ} {h w l : ℝ} (hA : IsStraightEnd χ A δ ζ h w) (hl : 0 < l) (hl1 : l ≤ 1) :
    IsStraightEnd χ (A ∘ fun p : ℝ × ℝ => (p.1, l * p.2)) δ ζ h (w * l) := by
  refine ⟨hA.1, hA.2.1, mul_pos hA.2.2.1 hl, ?_⟩
  rintro ⟨t, s⟩ ⟨ht, hs⟩
  obtain ⟨h1, h2⟩ := hA.2.2.2 (t, l * s) ⟨ht, by constructor <;> nlinarith [hs.1, hs.2]⟩
  exact ⟨h1, h2.trans (Prod.ext rfl (by simp [straightSnd, mul_assoc]))⟩

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The points swept out depend only on the arcs on the rectangle. -/
theorem bandSystemSet_update_congr (j : Fin m) {A : ℝ × ℝ → Sbar × ℝ}
    (hA : EqOn A (a j) bandRect) :
    bandSystemSet c (Function.update a j A) = bandSystemSet c a := by
  simp only [bandSystemSet, arcBandSet]
  congr 1
  refine iUnion_congr fun k => image_congr fun p hp => ?_
  rcases eq_or_ne k j with rfl | hk
  · rw [Function.update_self]; exact hA hp
  · rw [Function.update_of_ne hk]

/-- The rest of a link is compact. -/
theorem isCompact_restSet (h : IsLinkParam V c a) (j : Fin m) : IsCompact (restSet c a j) := by
  refine (bandSet_eq_iUnion c ▸ isCompact_iUnion fun i => h.1.isCompact_band i).union
    (isCompact_iUnion fun j' => isCompact_iUnion fun _ => ?_)
  exact (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).image_of_continuousOn
    (h.2.2.1 j').continuousOn

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The link swept out by a parametrisation. -/
def linkOf (h : IsLinkParam V c a) : Link V :=
  ⟨bandSystemSet c a, n, m, c, a, h, rfl⟩

/-- **A family of arcs in place of one arc is an isotopy.** -/
theorem mk_eq_of_family (h : IsLinkParam V c a) (j : Fin m) {𝒜 : ℝ → ℝ × ℝ → Sbar × ℝ}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ => 𝒜 p.1 p.2)
      (univ ×ˢ bandRect))
    (h0 : EqOn (𝒜 0) (a j) bandRect) (harc : ∀ u, IsArcParam V (𝒜 u))
    (hd : ∀ u, Disjoint (𝒜 u '' bandRect) (restSet c a j)) :
    LinkClass.mk (linkOf (h.update_arc j (harc 1) (hd 1))) = LinkClass.mk (linkOf h) := by
  refine (Quot.sound ?_).symm
  refine ⟨n, m, fun _ => c, fun u => Function.update a j (𝒜 u),
    ⟨h.isSmoothBandDeformation_const.1, fun k => ?_⟩, fun u _ => h.update_arc j (harc u) (hd u),
    (bandSystemSet_update_congr j h0).symm, rfl⟩
  rcases eq_or_ne k j with rfl | hk
  · simp only [Function.update_self]
    exact hsm
  · simp only [Function.update_of_ne hk]
    exact h.isSmoothBandDeformation_const.2 k

omit [T2Space Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- A family of arcs read from the other end. -/
theorem contMDiffOn_family_endFlip {𝒜 : ℝ → ℝ × ℝ → Sbar × ℝ} (e : Bool)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ => 𝒜 p.1 p.2)
      (univ ×ˢ bandRect)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ × ℝ => (𝒜 p.1 ∘ endFlip e) p.2) (univ ×ˢ bandRect) :=
  hsm.comp (contDiff_fst.prodMk ((contDiff_endFlip e).comp contDiff_snd)).contMDiff.contMDiffOn
    fun _ hp => ⟨trivial, mapsTo_endFlip e hp.2⟩

end Skein.RogerYang.Straighten
