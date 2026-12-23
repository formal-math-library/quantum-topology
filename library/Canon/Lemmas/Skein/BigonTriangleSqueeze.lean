/-
Interior diffeotopies of the thickening of a surface without some boundary points, and the
stretching of the thickened bigon without a point of its right edge.
-/
import Canon.Lemmas.Skein.BigonSqueeze
import Canon.Lemmas.Skein.BigonTriangleExchange
import Canon.Lemmas.Skein.TangleParamOpens

/-!
# Stretching the thickened model triangle

An interior diffeotopy of a thickened surface `N × ℝ` fixes the boundary points.  So it maps the
thickening of an open subset `V` of `N` whose complement consists of boundary points into
itself, and its restriction is an interior diffeotopy of `V × ℝ`.

The model triangle `Skein.BigonTriangle.surface` is the strip `[0, 1] × ℝ` without the point
`(1, 1/2)` of its right edge.  The stretching `((x, y), h) ↦ ((φ x, y), h)` of the thickened
strip by an increasing function `φ` that fixes `0` and `1` therefore restricts to the thickened
triangle, and it is the end of an interior diffeotopy there: a stated tangle of the triangle and
its image under the stretching are isotopic.

## Main definitions and statements

* `Skein.IsInteriorDiffeotopy.exists_thickened_opens`: the restriction of an interior diffeotopy
  to the thickening of an open subset with complement in the boundary.
* `Skein.BigonTriangle.stretch φ`: the stretching of the thickened triangle.
* `Skein.BigonTriangle.incl_stretch`: it is the stretching of the thickened strip.
* `Skein.BigonTriangle.exists_isInteriorDiffeotopy_stretch`: it is the end of an interior
  diffeotopy.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {V : TopologicalSpace.Opens N}

/-- The differential of the inclusion of the thickening of an open subset into the thickening of
the surface is injective. -/
theorem injective_mfderiv_prodMap_subtype_val (p : V × ℝ) :
    Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ)) p) := by
  have h1 : MDifferentiableAt I I (Subtype.val : V → N) p.1 :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p.2 := mdifferentiableAt_id
  rw [mfderiv_prodMap h1 h2, Manifold.mfderiv_opens_subtype_val, mfderiv_id]
  exact Function.injective_id.prodMap Function.injective_id

/-- A family of maps of the thickening of an open subset which is, read in the thickening of the
surface, the restriction of an interior diffeotopy, is an interior diffeotopy. -/
theorem IsInteriorDiffeotopy.of_thickened_val {Φ : ℝ → N × ℝ → N × ℝ} {Ψ : ℝ → V × ℝ → V × ℝ}
    (h : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ)
    (hΨ : ∀ u p, (((Ψ u p).1 : N), (Ψ u p).2) = Φ u ((p.1 : N), p.2)) :
    IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Ψ := by
  have hval : ∀ p q : V × ℝ, ((p.1 : N), p.2) = ((q.1 : N), q.2) → p = q := fun p q e =>
    Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × V × ℝ => Ψ q.1 q.2 := by
    refine contMDiff_thickened_of_val ?_
    have e : (fun q : ℝ × V × ℝ => (((Ψ q.1 q.2).1 : N), (Ψ q.1 q.2).2)) =
        (fun q : ℝ × N × ℝ => Φ q.1 q.2) ∘
          Prod.map (id : ℝ → ℝ) (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ)) :=
      funext fun q => hΨ q.1 q.2
    rw [e]
    exact h.contMDiff.comp (contMDiff_id.prodMap contMDiff_prodMap_subtype_val)
  refine ⟨hsm, funext fun p => hval _ _ ?_, fun u hu p q e => hval _ _ (h.injective u hu ?_),
    fun u hu p => ?_, fun u hu p hp => ?_⟩
  · rw [hΨ, h.zero]
    rfl
  · rw [← hΨ, ← hΨ, e]
  · have hΨu : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ u) p :=
      (hsm.comp (contMDiff_const.prodMk contMDiff_id) p).mdifferentiableAt (by simp)
    have hι : ∀ q : V × ℝ, MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ)) q := fun q =>
      contMDiff_prodMap_subtype_val.mdifferentiableAt (by simp)
    have hΦu : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Φ u)
        (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) p) :=
      (h.contMDiff_apply u _).mdifferentiableAt (by simp)
    have hcomm : Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) ∘ Ψ u =
        Φ u ∘ Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) := funext fun q => hΨ u q
    have hinj : Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) ∘ Ψ u) p) := by
      rw [hcomm, mfderiv_comp p hΦu (hι p)]
      exact (h.injective_mfderiv u hu _).comp (injective_mfderiv_prodMap_subtype_val p)
    rw [mfderiv_comp p (hι _) hΨu] at hinj
    exact Function.Injective.of_comp hinj
  · have hne : Φ u ((p.1 : N), p.2) ≠ ((p.1 : N), p.2) := fun e =>
      hp (hval _ _ ((hΨ u p).trans e))
    obtain ⟨i1, i2⟩ := h.isInteriorPoint u hu _ hne
    refine ⟨(isInteriorPoint_thickened_opens_iff p).2 i1,
      (isInteriorPoint_thickened_opens_iff _).2 ?_⟩
    rw [hΨ]
    exact i2

/-- **Restriction of an interior diffeotopy.**  Let `V` be an open subset of the surface `N`
whose complement consists of boundary points.  An interior diffeotopy of the thickening of `N`
fixes the points over the complement of `V`, so it maps the thickening of `V` into itself; there
is an interior diffeotopy of the thickening of `V` whose end is the restriction of its end. -/
theorem IsInteriorDiffeotopy.exists_thickened_opens {Φ : ℝ → N × ℝ → N × ℝ}
    (h : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ) (hV : ∀ x : N, x ∉ V → x ∈ I.boundary N) :
    ∃ Ψ : ℝ → V × ℝ → V × ℝ, IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Ψ ∧
      ∀ p : V × ℝ, (((Ψ 1 p).1 : N), (Ψ 1 p).2) = Φ 1 ((p.1 : N), p.2) := by
  have hχ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  -- the diffeotopy run by the smooth step: all its maps are maps of the diffeotopy on `[0, 1]`
  have hstep : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) fun u => Φ (Real.smoothTransition u) := by
    refine ⟨?_, ?_, fun u _ => h.injective _ (hχ u), fun u _ => h.injective_mfderiv _ (hχ u),
      fun u _ => h.isInteriorPoint _ (hχ u)⟩
    · have e : (fun q : ℝ × N × ℝ => Φ (Real.smoothTransition q.1) q.2) =
          (fun q : ℝ × N × ℝ => Φ q.1 q.2) ∘
            Prod.map Real.smoothTransition (id : N × ℝ → N × ℝ) := rfl
      rw [e]
      exact h.contMDiff.comp (Real.smoothTransition.contDiff.contMDiff.prodMap contMDiff_id)
    · show Φ (Real.smoothTransition 0) = id
      rw [Real.smoothTransition.zero, h.zero]
  have hmem : ∀ (u : ℝ) (p : V × ℝ), (Φ (Real.smoothTransition u) ((p.1 : N), p.2)).1 ∈ V := by
    intro u p
    by_contra hc
    have hb : Φ (Real.smoothTransition u) ((p.1 : N), p.2) ∈
        (I.prod 𝓘(ℝ, ℝ)).boundary (N × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.2 (hV _ hc)
    have hfix := h.apply_of_mem_boundary (hχ u) hb
    have e := h.injective _ (hχ u) hfix
    exact hc (by rw [e]; exact p.1.2)
  refine ⟨fun u p => (⟨(Φ (Real.smoothTransition u) ((p.1 : N), p.2)).1, hmem u p⟩,
    (Φ (Real.smoothTransition u) ((p.1 : N), p.2)).2), hstep.of_thickened_val fun u p => rfl,
    fun p => ?_⟩
  show Φ (Real.smoothTransition 1) ((p.1 : N), p.2) = Φ 1 ((p.1 : N), p.2)
  rw [Real.smoothTransition.one]

end Opens

namespace BigonTriangle

variable {φ : ℝ → ℝ}

/-- The stretching of the thickened surface along its first coordinate by the function `φ`: the
point `((x, y), h)` goes to `((φ x, y), h)`. -/
def stretch (φ : ℝ → ℝ) (p : surface × ℝ) : surface × ℝ :=
  (toSurface (Bigon.stretch φ (incl p)).1, p.2)

/-- The stretching of the thickened strip by an increasing function that fixes `0` and `1` maps
the points over the surface to points over the surface. -/
theorem stretch_incl_mem (hm : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (p : surface × ℝ) :
    (Bigon.stretch φ (incl p)).1 ∈ surface := by
  rw [mem_surface_iff]
  intro hx
  have hx' : φ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
    rw [← Bigon.coe_projIcc_of_strictMono hm h0 h1]
    exact hx
  exact (mem_surface_iff (p.1 : Icc (0 : ℝ) 1 × ℝ)).1 p.1.2 (hm.injective (hx'.trans h1.symm))

/-- The stretching of the thickened surface by an increasing function that fixes `0` and `1` is
the stretching of the thickened strip. -/
theorem incl_stretch (hm : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (p : surface × ℝ) :
    incl (stretch φ p) = Bigon.stretch φ (incl p) :=
  Prod.ext (coe_toSurface (stretch_incl_mem hm h0 h1 p)) rfl

/-- **The stretching of the thickened model triangle is the end of an interior diffeotopy.**  For
a smooth function `φ` with `φ 0 = 0`, `φ 1 = 1` and positive derivative, the stretching
`((x, y), h) ↦ ((φ x, y), h)` of the thickening of the strip without the point `(1, 1/2)` is the
end of an interior diffeotopy: the restriction of the one of the thickened strip, which fixes
the points over the removed point. -/
theorem exists_isInteriorDiffeotopy_stretch (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hd : ∀ x, 0 < deriv φ x) :
    ∃ Φ : ℝ → surface × ℝ → surface × ℝ,
      IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Φ ∧ Φ 1 = stretch φ := by
  obtain ⟨Φ₀, hΦ₀, hΦ₀1⟩ := Bigon.exists_isInteriorDiffeotopy_stretch hφ h0 h1 hd
  have hV : ∀ x : Icc (0 : ℝ) 1 × ℝ, x ∉ surface →
      x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
    intro x hx
    rw [mem_surface_iff, Classical.not_imp] at hx
    exact (mem_boundary_strip_iff x).2 (Or.inr hx.1)
  obtain ⟨Ψ, hΨ, hΨ1⟩ := hΦ₀.exists_thickened_opens hV
  refine ⟨Ψ, hΨ, funext fun p => incl_injective ?_⟩
  rw [incl_stretch (strictMono_of_deriv_pos hd) h0 h1, ← hΦ₀1]
  exact hΨ1 p

end BigonTriangle

end Skein
