/-
Straight ends of the arcs of a generalized framed link, and replacing one arc of a link.
-/
import Canon.Skein.RogerYang.Link
import Canon.Lemmas.Skein.RogerYang.Span.StraightenPlane

/-!
# Straight ends of arcs at punctures

An arc of a generalized framed link has a straight end at a puncture `v` when, in a chart `χ` of
the surface centred at `v`, it is near that end the vertical ribbon over a segment issuing from
the origin, of constant height interval.  The two ends of an arc are treated alike by the flip
`t ↦ 1 - t`.

An arc of a link may be replaced by any arc with the same properties whose band misses the other
components.

## Main definitions

* `Skein.RogerYang.Straighten.IsEndChart V χ v`: a smooth chart centred at `v` whose domain
  contains no other puncture.
* `Skein.RogerYang.Straighten.endFlip e`: the identity or the flip of the rectangle.
* `Skein.RogerYang.Straighten.IsStraightEnd χ A δ ζ m w`: the band `A` is
  `(χ⁻¹ (t ζ), m + w s)` for `t ≤ δ`.
* `Skein.RogerYang.Straighten.IsArcParam V A`: `A` alone parametrises a generalized framed arc.

## Main statements

* `Skein.RogerYang.Straighten.exists_isEndChart`: charts centred at punctures exist.
* `Skein.RogerYang.IsLinkParam.update_arc`: replacing an arc of a link.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar}

namespace Straighten

/-- The map `χ` is a smooth complex chart centred at `v` whose domain meets `V` in `v` at most. -/
structure IsEndChart (V : Set Sbar) (χ : OpenPartialHomeomorph Sbar ℂ) (v : Sbar) : Prop where
  mem_source : v ∈ χ.source
  map_self : χ v = 0
  contMDiffOn : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ χ χ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ.symm χ.target
  inter_subset : χ.source ∩ V ⊆ {v}

/-- Smooth charts centred at a point and missing a closed set of other points exist. -/
theorem exists_isEndChart [IsManifold (𝓡 2) ∞ Sbar] (v : Sbar) (hV : IsClosed (V \ {v})) :
    ∃ χ : OpenPartialHomeomorph Sbar ℂ, IsEndChart V χ v := by
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) v
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let T : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := L.toHomeomorph.trans (Homeomorph.addRight (-(L (e v))))
  let χ : OpenPartialHomeomorph Sbar ℂ :=
    (e.trans T.toOpenPartialHomeomorph).restrOpen (V \ {v})ᶜ hV.isOpen_compl
  have hT : ∀ x, T x = L x + -(L (e v)) := fun x => rfl
  have hTs : ∀ y, T.symm y = L.symm (y - -(L (e v))) := fun y =>
    congrArg L.symm (sub_eq_add_neg y _).symm
  refine ⟨χ, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [χ, e]
  · change T (e v) = 0
    rw [hT, add_neg_cancel]
  · have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ T := by
      have hd : ContDiff ℝ ∞ fun x => L x + -(L (e v)) := L.contDiff.add contDiff_const
      exact hd.contMDiff
    exact h.comp_contMDiffOn ((contMDiffOn_chart (x := v)).mono fun x hx => hx.1.1)
  · have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ T.symm := by
      have hd : ContDiff ℝ ∞ fun y => L.symm (y - -(L (e v))) :=
        L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
      exact (show T.symm = fun y => L.symm (y - -(L (e v))) from funext hTs) ▸ hd.contMDiff
    exact (contMDiffOn_chart_symm (x := v)).comp h.contMDiffOn fun y hy => hy.1.2
  · rintro x ⟨hx, hxV⟩
    by_contra h
    exact hx.2 ⟨hxV, h⟩

/-- The identity of the rectangle, or its flip `t ↦ 1 - t`: it carries the end `t = 0` to the
chosen end of a band. -/
def endFlip : Bool → ℝ × ℝ → ℝ × ℝ
  | false => id
  | true => fun p => (1 - p.1, p.2)

theorem endFlip_endFlip (e : Bool) (p : ℝ × ℝ) : endFlip e (endFlip e p) = p := by
  cases e <;> simp [endFlip]

theorem contDiff_endFlip (e : Bool) : ContDiff ℝ ∞ (endFlip e) := by
  cases e
  · exact contDiff_id
  · exact (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

theorem mapsTo_endFlip (e : Bool) : MapsTo (endFlip e) bandRect bandRect := by
  rintro p ⟨⟨h₁, h₂⟩, hs⟩
  cases e
  · exact ⟨⟨h₁, h₂⟩, hs⟩
  · exact ⟨⟨sub_nonneg.2 h₂, sub_le_self _ h₁⟩, hs⟩

theorem image_endFlip (e : Bool) : endFlip e '' bandRect = bandRect :=
  Subset.antisymm (mapsTo_endFlip e).image_subset
    fun p hp => ⟨endFlip e p, mapsTo_endFlip e hp, endFlip_endFlip e p⟩

/-- The band `A` has at `t = 0` a straight end of length `δ` in the chart `χ`, with the velocity
`ζ`, the centre height `m` and the half-width `w`. -/
def IsStraightEnd (χ : OpenPartialHomeomorph Sbar ℂ) (A : ℝ × ℝ → Sbar × ℝ) (δ : ℝ) (ζ : ℂ)
    (m w : ℝ) : Prop :=
  δ ∈ Ioo (0 : ℝ) 1 ∧ ζ ≠ 0 ∧ 0 < w ∧
    ∀ p ∈ endRect δ, straightFst ζ p ∈ χ.target ∧
      A p = (χ.symm (straightFst ζ p), straightSnd m w p)

/-- The map `A` of the plane alone parametrises a generalized framed arc: a smoothly embedded
rectangle over a puncture exactly in its two ends, which are vertical and run through upwards. -/
structure IsArcParam (V : Set Sbar) (A : ℝ × ℝ → Sbar × ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A bandRect
  injective_mfderivWithin : ∀ p ∈ bandRect, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) A bandRect p)
  injOn : InjOn A bandRect
  mem_iff : ∀ p ∈ bandRect, (A p).1 ∈ V ↔ p.1 = 0 ∨ p.1 = 1
  vertical : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (A (t, s)).1 = (A (t, 0)).1
  strictMonoOn : ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (A (t, s)).2) (Icc (-1) 1)

end Straighten

open Straighten

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- Each arc of a link is an arc. -/
theorem IsLinkParam.isArcParam (h : IsLinkParam V c a) (j : Fin m) : IsArcParam V (a j) := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, -⟩ := h
  exact ⟨h3 j, h4 j, fun p hp q hq e => (h5 j j p hp q hq e).2, h6 j, h7 j, h8 j⟩

/-- The points of a link outside its `j`-th arc. -/
def restSet (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ) (j : Fin m) :
    Set (Sbar × ℝ) :=
  bandSet c ∪ ⋃ (j' : Fin m) (_ : j' ≠ j), a j' '' bandRect

/-- An arc of a link misses the rest of the link. -/
theorem IsLinkParam.disjoint_image_restSet (h : IsLinkParam V c a) (j : Fin m) :
    Disjoint (a j '' bandRect) (restSet c a j) := by
  obtain ⟨-, -, -, -, h5, -, -, -, h9⟩ := h
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ (hx | hx)
  · exact disjoint_right.1 h9 (mem_iUnion.2 ⟨j, mem_image_of_mem _ hp⟩) hx
  · simp only [mem_iUnion] at hx
    obtain ⟨j', hj', q, hq, e⟩ := hx
    exact hj' (h5 j' j q hq p hp e).1

/-- **Replacing an arc of a link.** -/
theorem IsLinkParam.update_arc (h : IsLinkParam V c a) (j : Fin m) {A : ℝ × ℝ → Sbar × ℝ}
    (hA : IsArcParam V A) (hd : Disjoint (A '' bandRect) (restSet c a j)) :
    IsLinkParam V c (Function.update a j A) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have key : ∀ (P : (ℝ × ℝ → Sbar × ℝ) → Prop), P A → (∀ k, P (a k)) →
      ∀ k, P (Function.update a j A k) := fun P hP ha k => by
    rcases eq_or_ne k j with rfl | hk
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hk]; exact ha k
  have hout : ∀ {p q : ℝ × ℝ} {k : Fin m}, p ∈ bandRect → q ∈ bandRect → k ≠ j →
      A p ≠ a k q := fun {p q k} hp hq hk e =>
    disjoint_left.1 hd (mem_image_of_mem A hp)
      (Or.inr (e ▸ mem_biUnion (x := k) hk (mem_image_of_mem (a k) hq)))
  refine ⟨h1, h2, key (fun f => ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f bandRect)
    hA.contMDiffOn h3, key (fun f => ∀ p ∈ bandRect,
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f bandRect p))
      hA.injective_mfderivWithin h4, ?_,
    key (fun f => ∀ p ∈ bandRect, (f p).1 ∈ V ↔ p.1 = 0 ∨ p.1 = 1) hA.mem_iff h6,
    key (fun f => ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (f (t, s)).1 = (f (t, 0)).1)
      hA.vertical h7,
    key (fun f => ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (f (t, s)).2) (Icc (-1) 1))
      hA.strictMonoOn h8, ?_⟩
  · intro k k' p hp q hq e
    by_cases hk : k = j <;> by_cases hk' : k' = j
    · rw [hk, hk', Function.update_self] at e
      exact ⟨hk.trans hk'.symm, hA.injOn hp hq e⟩
    · rw [hk, Function.update_self, Function.update_of_ne hk'] at e
      exact absurd e (hout hp hq hk')
    · rw [hk', Function.update_self, Function.update_of_ne hk] at e
      exact absurd e.symm (hout hq hp hk)
    · rw [Function.update_of_ne hk, Function.update_of_ne hk'] at e
      exact h5 k k' p hp q hq e
  · rw [arcBandSet, disjoint_iUnion_right]
    intro k
    rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      exact (hd.mono_right subset_union_left).symm
    · rw [Function.update_of_ne hk]
      exact h9.mono_right (subset_iUnion (fun k => a k '' bandRect) k)

end Skein.RogerYang
