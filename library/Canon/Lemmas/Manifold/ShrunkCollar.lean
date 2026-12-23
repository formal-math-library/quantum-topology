/-
A collar cut down to a given height.
-/
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Cutting a collar down

A collar `c : [0, ∞) × N → W` in a manifold `W` may reach far into `W`.  For `δ > 0` the collar
`Manifold.shrunkCollar c δ`, which sends `(t, y)` to `c (SmoothReparam.shrink δ t, y)`, is again
a collar of the same face; it agrees with `c` below the height `δ / 4` and stays in the part of
`c` below the height `δ`.  If `c` preserves a pair of orientations, so does the shrunk collar.
Constructions which move `W` along a collar, such as `Manifold.collarTwist`, can so be kept
inside any given neighbourhood `c ({t < δ} × N)` of the face.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

section Algebra

variable {N W : Type*} {c : EuclideanHalfSpace 1 × N → W} {δ : ℝ}

/-- The collar `c` cut down to the height `δ`: the point `(t, y)` goes to
`c (SmoothReparam.shrink δ t, y)`. -/
def shrunkCollar (c : EuclideanHalfSpace 1 × N → W) (δ : ℝ) (p : EuclideanHalfSpace 1 × N) : W :=
  c (halfLineMap (SmoothReparam.shrink δ) p.1, p.2)

/-- The half-line coordinate of a point of the half line moved by the shrinking function is
below `δ`. -/
theorem halfLineCoord_halfLineMap_shrink_lt (hδ : 0 < δ) (t : EuclideanHalfSpace 1) :
    halfLineCoord (halfLineMap (SmoothReparam.shrink δ) t) < δ := by
  change halfLineCoord (halfLineMk (SmoothReparam.shrink δ (halfLineCoord t))) < δ
  rw [halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg hδ (halfLineCoord_nonneg t))]
  exact SmoothReparam.shrink_lt hδ _

/-- Below the height `δ / 4` the shrunk collar is the collar. -/
theorem shrunkCollar_of_lt (hδ : 0 < δ) {p : EuclideanHalfSpace 1 × N} (hp : p.1.1 0 < δ / 4) :
    shrunkCollar c δ p = c p := by
  unfold shrunkCollar
  rw [halfLineMap_eq_self (SmoothReparam.shrink_of_le hδ (le_of_lt hp))]

/-- The shrunk collar agrees with the collar near the boundary. -/
theorem exists_eq_shrunkCollar (c : EuclideanHalfSpace 1 × N → W) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → c p = shrunkCollar c δ p :=
  ⟨δ / 4, by linarith, fun _ hp => (shrunkCollar_of_lt hδ hp).symm⟩

/-- The shrunk collar stays in the part of the collar below the height `δ`. -/
theorem shrunkCollar_mem_image (c : EuclideanHalfSpace 1 × N → W) (hδ : 0 < δ)
    (p : EuclideanHalfSpace 1 × N) : shrunkCollar c δ p ∈ c '' {q | q.1.1 0 < δ} :=
  ⟨(halfLineMap (SmoothReparam.shrink δ) p.1, p.2), halfLineCoord_halfLineMap_shrink_lt hδ p.1,
    rfl⟩

/-- The shrunk collar of an injective collar is injective. -/
theorem injective_shrunkCollar (hinj : Injective c) (hδ : 0 < δ) :
    Injective (shrunkCollar c δ) := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj h)
  exact Prod.ext (injective_halfLineMap (SmoothReparam.strictMono_shrink hδ)
    (SmoothReparam.shrink_zero hδ) h1) h2

/-- Twisting along a shrunk collar, seen in a second collar which fits together with the first
near a corner.  Let `f` and `h` be collars in `X` with `f (s, i (t, x)) = h (t, o (s, x))` for
`s` and `t` below `δ`, and suppose that below these heights the collars meet only so:
`h (t, c) = f (s, q)` only if `c = o (s, x)` and `q = i (t, x)` for some `x`.  Then, for `t`
below `δ`, the twist of `f`, cut down to the height `δ`, moves the point `h (t, c)` to
`h (t, c')`, where `c'` is the image of `c` under the twist of `o`, cut down to the height
`δ`. -/
theorem collarTwist_shrunkCollar_apply_of_corner {Y A D X : Type*}
    {f : EuclideanHalfSpace 1 × Y → X} {h : EuclideanHalfSpace 1 × A → X}
    {o : EuclideanHalfSpace 1 × D → A} {i : EuclideanHalfSpace 1 × D → Y} (hfinj : Injective f)
    (hoinj : Injective o) (hδ : 0 < δ)
    (hcorner : ∀ (s t : EuclideanHalfSpace 1) (x : D), s.1 0 < δ → t.1 0 < δ →
      f (s, i (t, x)) = h (t, o (s, x)))
    (hface : ∀ (s t : EuclideanHalfSpace 1) (c : A) (q : Y), s.1 0 < δ → t.1 0 < δ →
      h (t, c) = f (s, q) → ∃ x : D, c = o (s, x) ∧ q = i (t, x))
    (Φ : ℝ → ℝ) {t : EuclideanHalfSpace 1} (ht : t.1 0 < δ) (c : A) :
    collarTwist (shrunkCollar f δ) Φ (h (t, c)) = h (t, collarTwist (shrunkCollar o δ) Φ c) := by
  have hr : ∀ s : EuclideanHalfSpace 1, (halfLineMap (SmoothReparam.shrink δ) s).1 0 < δ :=
    halfLineCoord_halfLineMap_shrink_lt hδ
  by_cases hc : c ∈ range (shrunkCollar o δ)
  · obtain ⟨⟨s, x⟩, rfl⟩ := hc
    have e1 : h (t, shrunkCollar o δ (s, x)) = shrunkCollar f δ (s, i (t, x)) :=
      (hcorner _ t x (hr s) ht).symm
    rw [e1, collarTwist_apply (injective_shrunkCollar hfinj hδ),
      collarTwist_apply (injective_shrunkCollar hoinj hδ)]
    exact hcorner _ t x (hr _) ht
  · rw [collarTwist_of_notMem_range hc, collarTwist_of_notMem_range]
    rintro ⟨⟨s, q⟩, hq⟩
    obtain ⟨x, hx, -⟩ := hface _ t c q (hr s) ht hq.symm
    exact hc ⟨(s, x), hx.symm⟩

end Algebra

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W} {δ : ℝ}

/-- The shrunk collar of a collar which is a local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shrunkCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hδ : 0 < δ) : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ (shrunkCollar c δ) := fun p =>
  IsLocalDiffeomorphAt.comp I W
    (isLocalDiffeomorph_prodMap_halfLineMap (J := J) (N := N) (SmoothReparam.contDiff_shrink δ)
      (SmoothReparam.deriv_shrink_pos hδ) (SmoothReparam.shrink_zero hδ) p) (hc _)

variable [FiniteDimensional ℝ F] [IsManifold I 1 W] [IsManifold J 1 N]

/-- If a collar preserves a pair of orientations, so does the collar cut down to the height
`δ`: it does so near the boundary, where it is the collar, and every point is joined to the
boundary by a half line on which the shrunk collar is a local diffeomorphism. -/
theorem Orientation.Preserves.shrunkCollar
    {oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)} {oW : Orientation I W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hco : oP.Preserves oW c) (hδ : 0 < δ) :
    oP.Preserves oW (shrunkCollar c δ) := by
  intro p
  have hU : IsPreconnected ((fun t : EuclideanHalfSpace 1 => (t, p.2)) ''
      {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t}) :=
    (isPreconnected_setOf_lt_halfLineCoord (-1)).image _
      (Continuous.prodMk_left p.2).continuousOn
  have hmem : ∀ t : EuclideanHalfSpace 1, ((t, p.2) : EuclideanHalfSpace 1 × N) ∈
      (fun t : EuclideanHalfSpace 1 => (t, p.2)) ''
        {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t} := fun t =>
    ⟨t, lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg t), rfl⟩
  have h₀ : oP.PreservesAt oW (Manifold.shrunkCollar c δ) (halfLineMk 0, p.2) := by
    refine (hco (halfLineMk 0, p.2)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : EuclideanHalfSpace 1 × N | halfLineCoord q.1 < δ / 4} :=
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    have hmem0 : ((halfLineMk 0, p.2) : EuclideanHalfSpace 1 × N) ∈
        {q : EuclideanHalfSpace 1 × N | halfLineCoord q.1 < δ / 4} := by
      change halfLineCoord (halfLineMk 0) < δ / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith
    filter_upwards [hopen.mem_nhds hmem0] with q hq
    exact (shrunkCollar_of_lt hδ hq).symm
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun q _ => isLocalDiffeomorph_shrunkCollar hc hδ q) (hmem _) (hmem p.1)

end Smooth

end Manifold
