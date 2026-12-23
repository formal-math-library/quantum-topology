/-
Stated tangles of the strip without points of its right edge read in the strip, and the
stretching of the thickened surface.
-/
import Canon.Lemmas.Skein.BigonTriangleParamLift
import Canon.Lemmas.Skein.BigonTriangleSqueeze
import Canon.Lemmas.Skein.NotchedStrip.Basic

/-!
# Stretching the thickened strip without points of its right edge

The surface `Skein.NotchedStrip.surface N` is the strip `[0, 1] × ℝ` without the points `(1, y)`,
`y ∈ N`, of its right edge.  A parametrisation in the strip of a stated tangle of the surface
comes from a parametrisation in the surface, with the same states.  The stretching
`((x, y), h) ↦ ((φ x, y), h)` of the thickened strip by an increasing function `φ` that fixes
`0` and `1` restricts to the thickened surface, and it is the end of an interior diffeotopy
there: a stated tangle of the surface and its image under the stretching are isotopic.

## Main definitions and statements

* `Skein.NotchedStrip.exists_param_of_incl`: a parametrisation in the strip of a stated tangle
  of the surface comes from a parametrisation in the surface.
* `Skein.NotchedStrip.stretch N φ`: the stretching of the thickened surface.
* `Skein.NotchedStrip.incl_stretch`: it is the stretching of the thickened strip.
* `Skein.NotchedStrip.exists_isInteriorDiffeotopy_stretch`: it is the end of an interior
  diffeotopy.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace NotchedStrip

variable {N : TopologicalSpace.Closeds ℝ}

/-! ### Parametrisations in the surface -/

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}

/-- **A stated tangle of the surface read in the strip.**  A parametrisation in the strip of a
stated tangle of the surface agrees, on the strips `ℝ × [-1, 1]` of the closed bands and on the
rectangles `[0, 1] × [-1, 1]` of the bands with ends, with the image of a parametrisation of the
tangle in the surface, with the same states. -/
theorem exists_param_of_incl
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : incl N '' T₁.1.1 = bandSystemSet c a) (hT' : ∀ l, incl N '' T₁.1.2 l = bandEnds a σ l) :
    ∃ (c' : Fin n → ℝ × ℝ → surface N × ℝ) (a' : Fin m → ℝ × ℝ → surface N × ℝ),
      IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) c' a' ∧
        T₁.1 = (bandSystemSet c' a', bandEnds a' σ) ∧
        (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → incl N (c' i p) = c i p) ∧
        ∀ j, ∀ p ∈ bandRect, incl N (a' j p) = a j p := by
  have hne : Nonempty (surface N) :=
    ⟨toSurface N ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), (0 : ℝ))⟩
  have hV : ∀ p ∈ bandSystemSet c a, p.1 ∈ surface N := by
    intro p hp
    rw [← hT] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact q.1.2
  obtain ⟨c', a', hpar, hc', ha'⟩ := h.exists_thickened_opens hV
  have hX : (Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ) ⁻¹'
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) =
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) := by
    ext y
    rw [mem_preimage, mem_boundary_strip_iff, mem_boundary_iff]
  rw [hX] at hpar
  have hB : incl N '' bandSystemSet c' a' = bandSystemSet c a := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases hq with ⟨i, s, t, ht, rfl⟩ | hq
      · exact Or.inl ⟨i, s, t, ht, (hc' i (s, t) (abs_le.1 ht)).symm⟩
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact Or.inr (mem_iUnion.2 ⟨j, p, hp, (ha' j p hp).symm⟩)
    · rintro (⟨i, s, t, ht, rfl⟩ | hx)
      · exact ⟨c' i (s, t), Or.inl ⟨i, s, t, ht, rfl⟩, hc' i (s, t) (abs_le.1 ht)⟩
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨a' j p, Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩), ha' j p hp⟩
  have hrect : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have hE : ∀ l, incl N '' bandEnds a' σ l = bandEnds a σ l := by
    intro l
    ext x
    constructor
    · rintro ⟨q, ⟨j, s, hs, hq | hq⟩, rfl⟩
      · exact ⟨j, s, hs, Or.inl ⟨hq.1, by
          rw [← hq.2]; exact (ha' j _ (hrect 0 (Or.inl rfl) s hs)).symm⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨hq.1, by
          rw [← hq.2]; exact (ha' j _ (hrect 1 (Or.inr rfl) s hs)).symm⟩⟩
    · rintro ⟨j, s, hs, hx | hx⟩
      · exact ⟨a' j (0, s), ⟨j, s, hs, Or.inl ⟨hx.1, rfl⟩⟩,
          (ha' j _ (hrect 0 (Or.inl rfl) s hs)).trans hx.2⟩
      · exact ⟨a' j (1, s), ⟨j, s, hs, Or.inr ⟨hx.1, rfl⟩⟩,
          (ha' j _ (hrect 1 (Or.inr rfl) s hs)).trans hx.2⟩
  refine ⟨c', a', hpar, Prod.ext ?_ (funext fun l => ?_), hc', ha'⟩
  · exact incl_injective.image_injective (hT.trans hB.symm)
  · exact incl_injective.image_injective ((hT' l).trans (hE l).symm)

/-! ### The stretching -/

variable {φ : ℝ → ℝ}

variable (N) in
/-- The stretching of the thickened surface along its first coordinate by the function `φ`: the
point `((x, y), h)` goes to `((φ x, y), h)`. -/
def stretch (φ : ℝ → ℝ) (p : surface N × ℝ) : surface N × ℝ :=
  (toSurface N (Bigon.stretch φ (incl N p)).1, p.2)

/-- The stretching of the thickened strip by an increasing function that fixes `0` and `1` maps
the points over the surface to points over the surface. -/
theorem stretch_incl_mem (hm : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (p : surface N × ℝ) :
    (Bigon.stretch φ (incl N p)).1 ∈ surface N := by
  rw [mem_surface_iff]
  intro hx
  have hx' : φ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
    rw [← Bigon.coe_projIcc_of_strictMono hm h0 h1]
    exact hx
  exact (mem_surface_iff (p.1 : Icc (0 : ℝ) 1 × ℝ)).1 p.1.2 (hm.injective (hx'.trans h1.symm))

/-- The stretching of the thickened surface by an increasing function that fixes `0` and `1` is
the stretching of the thickened strip. -/
theorem incl_stretch (hm : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (p : surface N × ℝ) :
    incl N (stretch N φ p) = Bigon.stretch φ (incl N p) :=
  Prod.ext (coe_toSurface (stretch_incl_mem hm h0 h1 p)) rfl

/-- **The stretching of the thickened surface is the end of an interior diffeotopy.**  For a
smooth function `φ` with `φ 0 = 0`, `φ 1 = 1` and positive derivative, the stretching
`((x, y), h) ↦ ((φ x, y), h)` of the thickening of the strip without the points `(1, y)`,
`y ∈ N`, is the end of an interior diffeotopy: the restriction of the one of the thickened
strip, which fixes the points over the removed points. -/
theorem exists_isInteriorDiffeotopy_stretch (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hd : ∀ x, 0 < deriv φ x) :
    ∃ Φ : ℝ → surface N × ℝ → surface N × ℝ,
      IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Φ ∧ Φ 1 = stretch N φ := by
  obtain ⟨Φ₀, hΦ₀, hΦ₀1⟩ := Bigon.exists_isInteriorDiffeotopy_stretch hφ h0 h1 hd
  have hV : ∀ x : Icc (0 : ℝ) 1 × ℝ, x ∉ surface N →
      x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
    intro x hx
    rw [mem_surface_iff, Classical.not_imp] at hx
    exact (mem_boundary_strip_iff x).2 (Or.inr hx.1)
  obtain ⟨Ψ, hΨ, hΨ1⟩ := hΦ₀.exists_thickened_opens hV
  refine ⟨Ψ, hΨ, funext fun p => incl_injective ?_⟩
  rw [incl_stretch (strictMono_of_deriv_pos hd) h0 h1, ← hΦ₀1]
  exact hΨ1 p

end NotchedStrip

end Skein
