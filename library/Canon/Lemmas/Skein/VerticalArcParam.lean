/-
Vertical bands over arcs of a surface are boundary tangles.
-/
import Canon.Skein.BoundaryTangle
import Canon.Skein.VerticalBand
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Vertical arcs are boundary tangles

A curve `γ` of a surface `S`, smooth on `[0, 1]` and ending on the boundary of `S`, together with
a height function `η` and a half-width `r`, gives the vertical band
`Skein.verticalBand γ η r : (t, s) ↦ (γ t, η t + r * s)` in the thickened surface `S × ℝ`.  This
file proves that a finite family of such bands, over curves whose crossings are separated by the
heights, parametrises a boundary tangle in the sense of `Skein.IsTangleParam`.  Since the curves
reach the boundary, smoothness and differentials are taken within the closed domain.

## Main results

* `Skein.contMDiffOn_curve_height`, `Skein.hasMFDerivWithinAt_curve_height`: smoothness and
  derivative, within a set, of a band `(t, s) ↦ (γ t, ζ (t, s))` lying over a curve.
* `Skein.contMDiffOn_verticalArc`, `Skein.injective_mfderivWithin_verticalArc`: a vertical band
  is smooth on the rectangle `[0, 1] × [-1, 1]` and its differential there is injective.
* `Skein.isTangleParam_verticalArcs`: vertical bands over arcs parametrise a boundary tangle.
* `Skein.isTangleParam_reverse`: running through the rectangles of a boundary tangle in the
  reverse direction gives a parametrisation of the same tangle.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

section Within

variable {γ : ℝ → S} {ζ : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} {D : Set ℝ} {T : Set (ℝ × ℝ)}

/-- A band lying over a curve `γ` of `S`, the point of parameter `(t, s)` being `(γ t, ζ (t, s))`,
is smooth on a set `T` of parameters when `γ` is smooth on a set `D` containing the first
coordinates of the points of `T` and the height function `ζ` is smooth on `T`. -/
theorem contMDiffOn_curve_height (hT : T ⊆ Prod.fst ⁻¹' D) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I n γ D)
    (hζ : ContDiffOn ℝ n ζ T) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) n (fun p : ℝ × ℝ => (γ p.1, ζ p)) T :=
  (hγ.comp contDiff_fst.contMDiff.contMDiffOn hT).prodMk hζ.contMDiffOn

/-- The derivative within `T` of the band `(t, s) ↦ (γ t, ζ (t, s))` over a curve `γ`: its first
component is the derivative of `γ` applied to the first coordinate, its second component is the
derivative of the height function. -/
theorem hasMFDerivWithinAt_curve_height {p : ℝ × ℝ} (hT : T ⊆ Prod.fst ⁻¹' D)
    {γ' : ℝ →L[ℝ] TangentSpace I (γ p.1)} (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ D p.1 γ')
    {ζ' : ℝ × ℝ →L[ℝ] ℝ} (hζ : HasFDerivWithinAt ζ ζ' T p) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (γ q.1, ζ q)) T p
      ((γ'.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod ζ') := by
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) T p
      (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (hasFDerivWithinAt_fst).hasMFDerivWithinAt
  exact (HasMFDerivWithinAt.comp p hγ h1 hT).prodMk hζ.hasMFDerivWithinAt

/-- A linear map of the plane whose first component is a nonzero linear map of the first
coordinate and whose second component does not vanish on the second basis vector is injective. -/
theorem injective_prod_comp_fst {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (γ' : ℝ →L[ℝ] V) (ζ' : ℝ × ℝ →L[ℝ] ℝ) (h1 : γ' ≠ 0) (h2 : ζ' (0, 1) ≠ 0) :
    Function.Injective ((γ'.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod ζ') := by
  have hγ1 : γ' 1 ≠ 0 := by
    intro h
    apply h1
    ext
    simpa using h
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv1 : γ' v.1 = 0 := congrArg Prod.fst hv
  have hv2 : ζ' v = 0 := congrArg Prod.snd hv
  have e1 : v.1 = 0 := by
    have : γ' v.1 = v.1 • γ' 1 := by
      rw [← map_smul]
      simp
    rw [this] at hv1
    exact (smul_eq_zero.1 hv1).resolve_right hγ1
  have e2 : v.2 = 0 := by
    have : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [e1]
    rw [this, map_smul] at hv2
    exact (smul_eq_zero.1 hv2).resolve_right h2
  exact Prod.ext e1 e2

end Within

section BandRect

variable {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}

/-- The first coordinate of a point of the rectangle `[0, 1] × [-1, 1]` lies in `[0, 1]`. -/
theorem bandRect_subset_fst : bandRect ⊆ Prod.fst ⁻¹' Icc (0 : ℝ) 1 := fun _ hp => hp.1

/-- The rectangle `[0, 1] × [-1, 1]` has unique derivatives. -/
theorem uniqueMDiffOn_bandRect : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) bandRect :=
  ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn

/-- The vertical band `Skein.verticalBand γ η r` over a curve `γ` with height `η` and
half-width `r` is smooth on the rectangle `[0, 1] × [-1, 1]` when `γ` and `η` are smooth on
`[0, 1]`. -/
theorem contMDiffOn_verticalArc (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1))
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (verticalBand γ η r) bandRect := by
  refine contMDiffOn_curve_height (ζ := fun p => η p.1 + r * p.2) bandRect_subset_fst hγ ?_
  exact (hη.comp contDiff_fst.contDiffOn bandRect_subset_fst).add
    (contDiff_const.mul contDiff_snd).contDiffOn

/-- The differential along the rectangle `[0, 1] × [-1, 1]` of the vertical band
`Skein.verticalBand γ η r` is injective at a point where the curve `γ` has nonzero velocity,
if the half-width `r` is not zero. -/
theorem injective_mfderivWithin_verticalArc {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc 0 1) p.1)
    (hγ' : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) p.1 ≠ 0)
    (hη : DifferentiableWithinAt ℝ η (Icc 0 1) p.1) (hr : r ≠ 0) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalBand γ η r) bandRect p) := by
  have hζ : HasFDerivWithinAt (fun q : ℝ × ℝ => η q.1 + r * q.2)
      ((fderivWithin ℝ η (Icc 0 1) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        r • ContinuousLinearMap.snd ℝ ℝ ℝ) bandRect p :=
    (hη.hasFDerivWithinAt.comp p hasFDerivWithinAt_fst bandRect_subset_fst).add
      (hasFDerivWithinAt_snd.const_mul r)
  have h : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalBand γ η r) bandRect p _ :=
    hasMFDerivWithinAt_curve_height (I := I) bandRect_subset_fst hγ.hasMFDerivWithinAt hζ
  rw [h.mfderivWithin (uniqueMDiffOn_bandRect p hp)]
  refine injective_prod_comp_fst _ _ hγ' ?_
  simpa using hr

end BandRect

section Constructor

variable {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {γ : Fin m → ℝ → S}
  {η : Fin m → ℝ → ℝ} {r : Fin m → ℝ}

/-- Two points of vertical bands over curves can only coincide if they lie over the same point of
the surface and the heights of the two curves there differ by at most the sum of the
half-widths. -/
theorem abs_sub_le_of_verticalArc_eq {x y s s' r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) (h : x + r * s = y + r' * s') :
    |x - y| ≤ r + r' := by
  have e : x - y = r' * s' - r * s := by linarith
  rw [e, abs_le]
  have h1 : -r ≤ r * s ∧ r * s ≤ r := by
    constructor <;> nlinarith [hs.1, hs.2]
  have h2 : -r' ≤ r' * s' ∧ r' * s' ≤ r' := by
    constructor <;> nlinarith [hs'.1, hs'.2]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Vertical arcs form a boundary tangle.**  Let `c` be a family of closed bands in the
thickened surface `S × ℝ`, and for each `j` let `γ j` be a curve of `S`, smooth with nonzero
velocity on `[0, 1]`, which meets the boundary of `S` exactly at its two end points, these lying
in the end locus `X`.  Give the `j`-th curve the height function `η j` and the half-width
`r j > 0`.  Assume that where two of the curves cross, or one crosses itself, the heights differ
by more than the sum of the half-widths, and likewise for two distinct end points over the same
connected component of `X`.  Then the closed bands `c` and the vertical bands
`Skein.verticalBand (γ j) (η j) (r j)`, if disjoint from each other, parametrise a boundary tangle
with end locus `X`. -/
theorem isTangleParam_verticalArcs
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c)
    (hdisj : Disjoint (bandSet c)
      (arcBandSet fun j => verticalBand (γ j) (η j) (r j)))
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    (hr : ∀ j, 0 < r j)
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' →
      (j = j' ∧ t = t') ∨ r j + r j' < |η j t - η j' t'|)
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hX : ∀ j, γ j 0 ∈ X ∧ γ j 1 ∈ X)
    (hht : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn X (γ j t) = connectedComponentIn X (γ j' t') →
      (j = j' ∧ t = t') ∨ r j + r j' < |η j t - η j' t'|) :
    IsTangleParam I X c (fun j => verticalBand (γ j) (η j) (r j)) := by
  have hbd' : ∀ j, ∀ p ∈ bandRect,
      (verticalBand (γ j) (η j) (r j) p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
        p.1 = 0 ∨ p.1 = 1) := by
    intro j p hp
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => (hbd j p.1 hp.1).1 h.1, fun h => ⟨(hbd j p.1 hp.1).2 h, mem_univ _⟩⟩
  have hcancel : ∀ j (x s s' : ℝ), x + r j * s = x + r j * s' → s = s' := by
    intro j x s s' h
    exact mul_left_cancel₀ (hr j).ne' (add_left_cancel h)
  refine ⟨⟨hc, fun j => contMDiffOn_verticalArc (hγ j) (hη j), ?_, ?_, hbd', hdisj⟩, ?_, ?_, ?_⟩
  · intro j p hp
    exact injective_mfderivWithin_verticalArc hp
      ((hγ j).mdifferentiableOn (by simp) p.1 hp.1) (hγ' j p.1 hp.1)
      ((hη j).differentiableOn (by simp) p.1 hp.1) (hr j).ne'
  · intro j j' p hp p' hp' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases hinj j j' p.1 hp.1 p'.1 hp'.1 h1 with ⟨rfl, ht⟩ | hgap
    · refine ⟨rfl, Prod.ext ht ?_⟩
      rw [ht] at h2
      exact hcancel j _ _ _ h2
    · exact absurd (abs_sub_le_of_verticalArc_eq (hr j).le (hr j').le hp.2 hp'.2 h2)
        (not_le.2 hgap)
  · intro j t ht s _
    refine ⟨?_, rfl⟩
    rcases ht with rfl | rfl
    · exact (hX j).1
    · exact (hX j).2
  · intro j t _ s _ s' _ hss'
    have := mul_lt_mul_of_pos_left hss' (hr j)
    simpa [verticalBand] using this
  · intro p hp q hq hpb hqb hcomp hheight
    have arc : ∀ x ∈ bandSystemSet c (fun j => verticalBand (γ j) (η j) (r j)),
        x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
        ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), ∃ s ∈ Icc (-1 : ℝ) 1, x = (γ j t, η j t + r j * s) := by
      intro x hx hxb
      rcases hx with ⟨i, s, t, ht, rfl⟩ | hx
      · exact absurd hxb
          (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hc.2.2.2.2 i s t ht))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        obtain ⟨u, hu, rfl⟩ := hj
        exact ⟨j, u.1, (hbd' j u hu).1 hxb, u.2, hu.2, rfl⟩
    obtain ⟨j, t, ht, s, hs, rfl⟩ := arc p hp hpb
    obtain ⟨j', t', ht', s', hs', rfl⟩ := arc q hq hqb
    rcases hht j j' t ht t' ht' hcomp with ⟨rfl, rfl⟩ | hgap
    · have : s = s' := hcancel j _ _ _ hheight
      rw [this]
    · exact absurd (abs_sub_le_of_verticalArc_eq (hr j).le (hr j').le hs hs' hheight)
        (not_le.2 hgap)

/-- The empty family of closed bands is a band family. -/
theorem isBandFamily_fin_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] (c : Fin 0 → ℝ × ℝ → M) : IsBandFamily J c :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The empty family of closed bands sweeps out the empty set. -/
theorem bandSet_fin_zero {M : Type*} (c : Fin 0 → ℝ × ℝ → M) : bandSet c = ∅ := by
  ext x
  simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨i, -⟩
  exact i.elim0

/-- With no closed band and a single rectangle, the set of points of the bands is the image of
the rectangle `[0, 1] × [-1, 1]`. -/
theorem bandSystemSet_fin_zero_one {M : Type*} (c : Fin 0 → ℝ × ℝ → M) (a : ℝ × ℝ → M) :
    bandSystemSet c (fun _ : Fin 1 => a) = a '' bandRect := by
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet]
  exact iUnion_const _

/-- The ends with label `l` of a single rectangle: the points `a (0, s)` if the end `t = 0` has
the label `l`, and the points `a (1, s)` if the end `t = 1` has the label `l`. -/
theorem mem_bandEnds_fin_one {M L : Type*} (a : ℝ × ℝ → M) (σ : Fin 1 → Bool → L) (l : L)
    (p : M) :
    p ∈ bandEnds (fun _ : Fin 1 => a) σ l ↔
      ∃ s ∈ Icc (-1 : ℝ) 1, (σ 0 false = l ∧ a (0, s) = p) ∨ (σ 0 true = l ∧ a (1, s) = p) := by
  simp [bandEnds]

/-- **A vertical arc is a boundary tangle.**  Let `γ` be a curve of `S`, smooth with nonzero
velocity and injective on `[0, 1]`, which meets the boundary of `S` exactly at its two end
points, these lying in the end locus `X`.  With a height function `η` and a half-width `r > 0`
such that the two ends, if they lie over the same connected component of `X`, have heights
further apart than `2 * r`, the vertical band `Skein.verticalBand γ η r` alone parametrises a
boundary tangle with end locus `X`. -/
theorem isTangleParam_verticalArc {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ} (c : Fin 0 → ℝ × ℝ → S × ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1))
    (hγ' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0)
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hr : 0 < r) (hinj : InjOn γ (Icc 0 1))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hX₀ : γ 0 ∈ X) (hX₁ : γ 1 ∈ X)
    (hht : connectedComponentIn X (γ 0) = connectedComponentIn X (γ 1) → 2 * r < |η 0 - η 1|) :
    IsTangleParam I X c (fun _ : Fin 1 => verticalBand γ η r) := by
  refine isTangleParam_verticalArcs (γ := fun _ => γ) (η := fun _ => η) (r := fun _ => r)
    (isBandFamily_fin_zero _ c) ?_ (fun _ => hγ) (fun _ => hγ') (fun _ => hη) (fun _ => hr)
    ?_ (fun _ => hbd) (fun _ => ⟨hX₀, hX₁⟩) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j j' t ht t' ht' h
    exact Or.inl ⟨Subsingleton.elim _ _, hinj ht ht' h⟩
  · intro j j' t ht t' ht' h
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · right
      have := hht h
      linarith
    · right
      have := hht h.symm
      rw [abs_sub_comm] at this
      linarith
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩

end Constructor

/-! ### Reversing the direction of the arcs -/

section Reverse

variable {M : Type*} {L : Type*} {m : ℕ}

/-- Reversing the direction `t ↦ 1 - t` of the rectangle `[0, 1] × [-1, 1]` maps it to itself. -/
theorem bandRect_reverse_mem {p : ℝ × ℝ} (hp : p ∈ bandRect) : (1 - p.1, p.2) ∈ bandRect :=
  ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

/-- Running through rectangles in the reverse direction does not change the set they sweep
out. -/
theorem arcBandSet_reverse (a : Fin m → ℝ × ℝ → M) :
    arcBandSet (fun j p => a j (1 - p.1, p.2)) = arcBandSet a := by
  ext x
  simp only [arcBandSet, mem_iUnion, mem_image]
  constructor
  · rintro ⟨j, p, hp, rfl⟩
    exact ⟨j, _, bandRect_reverse_mem hp, rfl⟩
  · rintro ⟨j, p, hp, rfl⟩
    exact ⟨j, (1 - p.1, p.2), bandRect_reverse_mem hp, by simp⟩

/-- Running through rectangles in the reverse direction exchanges the two ends of each: the
ends with label `l` are the same when the two labels of each rectangle are exchanged. -/
theorem bandEnds_reverse (a : Fin m → ℝ × ℝ → M) (σ : Fin m → Bool → L) (l : L) :
    bandEnds (fun j p => a j (1 - p.1, p.2)) σ l = bandEnds a (fun j b => σ j (!b)) l := by
  ext x
  simp only [bandEnds, mem_ofPred_eq, sub_zero, sub_self, Bool.not_false, Bool.not_true]
  refine exists_congr fun j => exists_congr fun s => and_congr_right fun _ => ?_
  exact or_comm

end Reverse

/-- The differential of the reversal `(t, s) ↦ (1 - t, s)` of the rectangle is injective. -/
theorem injective_mfderivWithin_reverse {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (1 - q.1, q.2)) bandRect p) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (1 - q.1, q.2))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
  rw [mfderivWithin_eq_fderivWithin,
    hd.hasFDerivWithinAt.fderivWithin (uniqueMDiffOn_bandRect.uniqueDiffOn p hp)]
  intro v w hvw
  have h1 := congrArg Prod.fst hvw
  have h2 := congrArg Prod.snd hvw
  change -v.1 = -w.1 at h1
  change v.2 = w.2 at h2
  exact Prod.ext (neg_inj.1 h1) h2

/-- **Reversing the arcs of a boundary tangle.**  Running through the rectangles of a boundary
tangle in the reverse direction `t ↦ 1 - t` gives a parametrisation of the same tangle. -/
theorem isTangleParam_reverse {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) :
    IsTangleParam I X c (fun j p => a j (1 - p.1, p.2)) := by
  obtain ⟨⟨hc, hsm, hder, hinj, hbd, hdisj⟩, hend, hmono, hht⟩ := h
  have hρ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => (1 - q.1, q.2)) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hmaps : bandRect ⊆ (fun q : ℝ × ℝ => (1 - q.1, q.2)) ⁻¹' bandRect :=
    fun p hp => bandRect_reverse_mem hp
  have hflip : ∀ t ∈ ({0, 1} : Set ℝ), (1 : ℝ) - t ∈ ({0, 1} : Set ℝ) := by
    rintro t (rfl | rfl) <;> simp
  refine ⟨⟨hc, fun j => (hsm j).comp hρ.contMDiffOn hmaps, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j p hp
    have hcomp := mfderivWithin_comp (x := p)
      ((hsm j).mdifferentiableOn (by simp) _ (bandRect_reverse_mem hp))
      ((hρ.mdifferentiable (by simp)) p).mdifferentiableWithinAt hmaps
      (uniqueMDiffOn_bandRect p hp)
    change Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (a j ∘ fun q : ℝ × ℝ => (1 - q.1, q.2)) bandRect p)
    rw [hcomp]
    exact (hder j _ (bandRect_reverse_mem hp)).comp (injective_mfderivWithin_reverse hp)
  · intro j j' p hp p' hp' e
    obtain ⟨rfl, e'⟩ := hinj j j' _ (bandRect_reverse_mem hp) _ (bandRect_reverse_mem hp') e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    exact ⟨rfl, Prod.ext (by linarith) e2⟩
  · intro j p hp
    rw [hbd j _ (bandRect_reverse_mem hp)]
    constructor
    · rintro (e | e)
      · right; simp only at e; linarith
      · left; simp only at e; linarith
    · rintro (e | e)
      · right; simp only; linarith
      · left; simp only; linarith
  · rw [arcBandSet_reverse]
    exact hdisj
  · intro j t ht s hs
    simpa using hend j (1 - t) (hflip t ht) s hs
  · intro j t ht
    exact hmono j (1 - t) (hflip t ht)
  · have e : bandSystemSet c (fun j p => a j (1 - p.1, p.2)) = bandSystemSet c a := by
      rw [bandSystemSet, bandSystemSet, arcBandSet_reverse]
    rw [e]
    exact hht

end Skein
