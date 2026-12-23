/-
A surface whose ends are cylinders is pushed into the interior of its compact piece.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.Skein.FiniteGeneration.EndBordism
import Canon.Lemmas.Surface.EndCylinder.Profile

/-!
# Pushing a surface into the interior of its compact piece

Let `F` be an oriented surface without boundary with finitely many ends, cut at a bicollared
level `c` in the ends (`Surface.IsEndLevel`, `Surface.LevelCollar`).  Suppose that every end is a
cylinder: beyond the level it is the image of `(c, ∞) × Circle` under a map `Ψ j` defined on
`(c - ε, ∞) × Circle`, an injective local diffeomorphism which near the level is the bicollar read
through a parametrisation of the circle that cuts off the puncture.  Then the whole surface can
be pushed into the interior of the compact piece `Surface.endPiece e f c`: there is an injective
local diffeomorphism of `F` into itself, preserving the orientation, whose range is the interior
of the piece.  It is the identity below the bicollar, and it moves the points of the cylinders
along their lines `Ψ j (·, w)` by a profile which maps `(c - ε, ∞)` onto `(c - ε, c)`.

Composing with the inverse of the inclusion of the bordism which the piece is
(`Surface.IsEndLevel.exists_bordism_endPiece`), the surface is mapped onto the interior of a
compact bordism from the empty manifold.

## Main results

* `Surface.IsEndLevel.exists_injective_range_eq_interior_endPiece`: the push of the surface onto
  the interior of its compact piece.
* `Surface.IsEndLevel.exists_bordism_injective_range_eq_interior`: the surface is mapped onto the
  interior of a bordism from the empty manifold by an injective local diffeomorphism which
  preserves the orientations.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Jordan

noncomputable section

namespace Surface.IsEndLevel

variable {F : Type} [TopologicalSpace F] [T2Space F] [LocallyCompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c : ℝ}
  {ι : Type*} [Finite ι] {e : ι → OpenPartialHomeomorph ℂ F}

/-- **The push of a surface with cylinder ends onto the interior of its compact piece.**  At a
bicollared level `c` in the ends, let `φ j` parametrise the circle which cuts off the puncture
`j`, and let `Ψ j` be a map from `ℝ × Circle` which on `(c - ε j, ∞) × Circle` is an injective
local diffeomorphism, agrees with the bicollar `(s, w) ↦ β (s, φ j w)` at the times `c + s` with
`|s| < ε j`, and maps `(c, ∞) × Circle` onto the punctured disc of the end `j` beyond the level.
Then there is an injective local diffeomorphism of the surface into itself which preserves the
orientation and whose range is the interior of the compact piece. -/
theorem exists_injective_range_eq_interior_endPiece (h : IsEndLevel e f c)
    (D : LevelCollar o f c) {φ : ι → C(Circle, D.L.carrier)}
    (hφ : ∀ j, BordismB.ClosedOrientedManifold.IsParam D.L (h.endComponent D j) (φ j))
    {Ψ : ι → ℝ × Circle → F} {ε : ι → ℝ} (hε : ∀ j, 0 < ε j)
    (hloc : ∀ j (p : ℝ × Circle), c - ε j < p.1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (Ψ j) p)
    (hinj : ∀ j, InjOn (Ψ j) {p | c - ε j < p.1})
    (hβ : ∀ j (s : ℝ) (w : Circle), |s| < ε j → Ψ j (c + s, w) = D.β (s, φ j w))
    (himage : ∀ j, Ψ j '' {p | c < p.1} = e j '' (inside (endCurve (e j) f c) \ {0})) :
    ∃ G : F → F, Injective G ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ G ∧ o.Preserves o G ∧
      range G = interior (endPiece e f c) := by
  have he := h.isEndCharts
  -- a width of the bicollar which serves all ends
  obtain ⟨δ, hδ0, hδD, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ D.δ ∧ ∀ j, δ ≤ ε j := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨D.δ, D.δ_pos, le_rfl, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ε
      exact ⟨min (ε j₀) D.δ, lt_min (hε j₀) D.δ_pos, min_le_right _ _,
        fun j => (min_le_left _ _).trans (hj₀ j)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = δ / 3 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  obtain ⟨μ, hμc, hμd, hμl, hμr⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_range_eq_Iio hb0
  have hμm : StrictMono μ := strictMono_of_deriv_pos hμd
  have hμlδ : ∀ t, t ≤ -δ → μ t = t := fun t ht => hμl t (by linarith)
  have hμimg : μ '' Ioi (-δ) = Ioo (-δ) 0 :=
    MonotoneInterpolation.image_Ioi_of_range_eq_Iio hμm hμlδ hμr
  -- the window, the profile map and the closed set off which it is the identity
  obtain ⟨W, hW⟩ : ∃ W : Set (ℝ × Circle), W = {p | c - δ < p.1} := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ × Circle → ℝ × Circle, k = fun p => (c + μ (p.1 - c), p.2) :=
    ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Set (ℝ × Circle), C₀ = {p | c - 2 * b ≤ p.1} := ⟨_, rfl⟩
  have hmemW : ∀ p : ℝ × Circle, p ∈ W ↔ c - δ < p.1 := fun p => by rw [hW]; rfl
  have hmemC₀ : ∀ p : ℝ × Circle, p ∈ C₀ ↔ c - 2 * b ≤ p.1 := fun p => by rw [hC₀]; rfl
  have hkapp : ∀ p : ℝ × Circle, k p = (c + μ (p.1 - c), p.2) := fun p => by rw [hk]
  have hWo : IsOpen W := by
    rw [hW]
    exact isOpen_lt continuous_const continuous_fst
  have hq : ∀ j, ∀ z ∈ W, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (Ψ j) z :=
    fun j z hz => hloc j z (by have := (hmemW z).1 hz; linarith [hδε j])
  have hinjW : ∀ j, InjOn (Ψ j) W := fun j => (hinj j).mono fun p hp => by
    have := (hmemW p).1 hp
    show c - ε j < p.1
    linarith [hδε j]
  -- the maps `Ψ j` near the level
  have hΨβ : ∀ j (p : ℝ × Circle), |p.1 - c| < δ → Ψ j p = D.β (p.1 - c, φ j p.2) :=
    fun j p hp => by
      have h1 := hβ j (p.1 - c) p.2 (lt_of_lt_of_le hp (hδε j))
      rwa [add_sub_cancel] at h1
  have hcomp : ∀ j (θ : Circle), ConnectedComponents.mk (φ j θ) = h.endComponent D j :=
    fun j θ => ((hφ j).eq_mk θ).symm
  -- below the level the cylinders lie in the interior of the piece
  have hlow : ∀ j (p : ℝ × Circle), c - δ < p.1 → p.1 < c →
      Ψ j p ∈ interior (endPiece e f c) := fun j p h1 h2 => by
    have hs : |p.1 - c| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have hsD : |p.1 - c| < D.δ := lt_of_lt_of_le hs hδD
    rw [hΨβ j p hs]
    refine h.mem_interior_endPiece_of_lt D
      ((h.β_mem_endPiece_iff D (hcomp j p.2) hsD).2 (by linarith)) ?_
    rw [D.f_β (p.1 - c, φ j p.2) hsD]
    show c + (p.1 - c) < c
    linarith
  -- from the level on they are the closed ends
  have hhigh : ∀ j, Ψ j '' {p | c ≤ p.1} =
      e j '' (closure (inside (endCurve (e j) f c)) \ {0}) := fun j => by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases (show c ≤ p.1 from hp).eq_or_lt with heq | hlt
      · have hs : |p.1 - c| < δ := by rw [← heq, sub_self, abs_zero]; exact hδ0
        have hx : Ψ j p ∈ D.circle (h.endComponent D j) := by
          rw [hΨβ j p hs, ← heq, sub_self, ← hcomp j p.2]
          exact D.mem_circle_mk (φ j p.2)
        rw [← h.image_endCurve D j] at hx
        obtain ⟨z, hz, hzx⟩ := hx
        refine ⟨z, ⟨?_, (h.endCurve_subset j hz).1⟩, hzx⟩
        rw [(h.isJordanCurve_endCurve D j).closure_inside]
        exact Or.inr hz
      · have hx : Ψ j p ∈ Ψ j '' {p | c < p.1} := mem_image_of_mem _ hlt
        rw [himage j] at hx
        exact image_mono (sdiff_subset_sdiff_left subset_closure) hx
    · rintro ⟨z, ⟨hzcl, hz0⟩, rfl⟩
      rw [(h.isJordanCurve_endCurve D j).closure_inside] at hzcl
      rcases hzcl with hin | hσ
      · have hx : e j z ∈ e j '' (inside (endCurve (e j) f c) \ {0}) :=
          mem_image_of_mem _ ⟨hin, hz0⟩
        rw [← himage j] at hx
        exact image_mono (fun (p : ℝ × Circle) (hp : c < p.1) => (le_of_lt hp : c ≤ p.1)) hx
      · have hx : e j z ∈ D.circle (h.endComponent D j) := by
          rw [← h.image_endCurve D j]
          exact mem_image_of_mem _ hσ
        obtain ⟨⟨s, y⟩, ⟨hs, hy⟩, hsy⟩ := hx
        obtain rfl : s = 0 := hs
        have hy' : y ∈ range (φ j) := by
          rw [(hφ j).range_eq]
          exact hy
        obtain ⟨θ, rfl⟩ := hy'
        refine ⟨(c, θ), le_refl c, ?_⟩
        rw [hΨβ j (c, θ) (by simp only [sub_self, abs_zero]; exact hδ0), ← hsy]
        simp only [sub_self]
  have hhigh_not : ∀ j (p : ℝ × Circle), c ≤ p.1 → Ψ j p ∉ interior (endPiece e f c) :=
    fun j p hp hx => by
      rw [h.interior_endPiece] at hx
      refine hx (Set.mem_iUnion.2 ⟨j, ?_⟩)
      rw [← hhigh j]
      exact mem_image_of_mem _ hp
  have hhigh_target : ∀ j (p : ℝ × Circle), c ≤ p.1 → Ψ j p ∈ (e j).target := fun j p hp => by
    have hx : Ψ j p ∈ Ψ j '' {p | c ≤ p.1} := mem_image_of_mem _ hp
    rw [hhigh j] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    rw [← hzx]
    exact he.mem_target hz.2
  -- the cylinders of different ends are disjoint
  have hdisj : Pairwise fun i j => Disjoint (Ψ i '' W) (Ψ j '' W) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hp' := (hmemW p).1 hp
    have hq' := (hmemW q).1 hq
    by_cases hpc : c ≤ p.1
    · by_cases hqc : c ≤ q.1
      · exact (he.pairwise_disjoint hij).le_bot
          ⟨hhigh_target i p hpc, hqp ▸ hhigh_target j q hqc⟩
      · exact hhigh_not i p hpc (hqp ▸ hlow j q hq' (not_le.1 hqc))
    · by_cases hqc : c ≤ q.1
      · exact hhigh_not j q hqc (hqp.symm ▸ hlow i p hp' (not_le.1 hpc))
      · have hps : |p.1 - c| < δ := abs_lt.2 ⟨by linarith, by linarith [not_le.1 hpc]⟩
        have hqs : |q.1 - c| < δ := abs_lt.2 ⟨by linarith, by linarith [not_le.1 hqc]⟩
        rw [hΨβ i p hps, hΨβ j q hqs] at hqp
        have hyy : φ j q.2 = φ i p.2 :=
          (Prod.mk.inj (D.injOn_β (show |(q.1 - c, φ j q.2).1| < D.δ from
            lt_of_lt_of_le hqs hδD) (show |(p.1 - c, φ i p.2).1| < D.δ from
            lt_of_lt_of_le hps hδD) hqp)).2
        have hcc : h.endComponent D j = h.endComponent D i := by
          rw [← hcomp j q.2, ← hcomp i p.2, hyy]
        have h1 : D.β (0, φ i p.2) ∈ D.circle (h.endComponent D i) := by
          rw [← hcomp i p.2]
          exact D.mem_circle_mk _
        exact (he.pairwise_disjoint hij).le_bot
          ⟨h.circle_endComponent_subset D i h1, h.circle_endComponent_subset D j (hcc ▸ h1)⟩
  -- the closed set off which the push is the identity
  have hCW : C₀ ⊆ W := fun p hp => by
    have := (hmemC₀ p).1 hp
    rw [hmemW]
    linarith
  have hC : IsClosed (⋃ j, Ψ j '' C₀) := by
    refine isClosed_iUnion_of_finite fun j => ?_
    have hsplit : C₀ = Icc (c - 2 * b) c ×ˢ (univ : Set Circle) ∪ {p | c ≤ p.1} := by
      ext p
      rw [hmemC₀]
      simp only [mem_union, mem_prod, mem_Icc, mem_univ, and_true]
      change c - 2 * b ≤ p.1 ↔ (c - 2 * b ≤ p.1 ∧ p.1 ≤ c) ∨ c ≤ p.1
      constructor
      · intro hp
        rcases le_total p.1 c with h1 | h1
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr h1
      · rintro (⟨h1, -⟩ | h1)
        · exact h1
        · linarith
    rw [hsplit, image_union]
    refine IsClosed.union ?_ ?_
    · refine ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn fun p hp => ?_).isClosed
      refine (hq j p ?_).contMDiffAt.continuousAt.continuousWithinAt
      rw [hmemW]
      have := hp.1.1
      linarith
    · rw [hhigh j]
      exact he.isClosed_image j isClosed_closure (h.isBounded_inside_endCurve j).closure
  -- the profile map
  have hkW : MapsTo k W W := fun p hp => by
    have h1 := (hmemW p).1 hp
    have h2 : μ (-δ) < μ (p.1 - c) := hμm (by linarith)
    rw [hμlδ (-δ) le_rfl] at h2
    rw [hmemW, hkapp]
    show c - δ < c + μ (p.1 - c)
    linarith
  have hkinj : InjOn k W := fun p _ q _ hpq => by
    rw [hkapp, hkapp] at hpq
    have h1 : μ (p.1 - c) = μ (q.1 - c) := add_left_cancel (Prod.mk.inj hpq).1
    have h2 : p.1 - c = q.1 - c := hμm.injective h1
    have h3 : p.2 = q.2 := (Prod.mk.inj hpq).2
    exact Prod.ext (by linarith) h3
  have hkid : ∀ z ∉ C₀, k z = z := fun z hz => by
    have h1 : z.1 < c - 2 * b := not_le.1 fun h' => hz ((hmemC₀ z).2 h')
    rw [hkapp, hμl (z.1 - c) (by linarith)]
    exact Prod.ext (by simp) rfl
  have hkimg : k '' W = {p | c - δ < p.1 ∧ p.1 < c} := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : μ (z.1 - c) ∈ μ '' Ioi (-δ) :=
        ⟨z.1 - c, by have := (hmemW z).1 hz; show -δ < z.1 - c; linarith, rfl⟩
      rw [hμimg] at h1
      rw [hkapp]
      exact ⟨by show c - δ < c + μ (z.1 - c); linarith [h1.1],
        by show c + μ (z.1 - c) < c; linarith [h1.2]⟩
    · rintro ⟨h1, h2⟩
      have h3 : p.1 - c ∈ μ '' Ioi (-δ) := by
        rw [hμimg]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨t, ht, hte⟩ := h3
      refine ⟨(c + t, p.2), ?_, ?_⟩
      · rw [hmemW]
        show c - δ < c + t
        linarith [show -δ < t from ht]
      · rw [hkapp]
        refine Prod.ext ?_ rfl
        show c + μ (c + t - c) = p.1
        rw [add_sub_cancel_left, hte]
        ring
  have hkloc : ∀ z ∈ W, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ k z := by
    intro z _
    have hc1 : ContDiff ℝ ∞ fun t : ℝ => c + μ (t - c) :=
      contDiff_const.add (hμc.comp (contDiff_id.sub contDiff_const))
    have hd1 : ∀ t, deriv (fun t : ℝ => c + μ (t - c)) t ≠ 0 := fun t => by
      have h1 : HasDerivAt μ (deriv μ (t - c)) (t - c) :=
        ((hμc.differentiable (by simp)) (t - c)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t - c) 1 t := (hasDerivAt_id t).sub_const c
      have h3 : HasDerivAt (fun t : ℝ => c + μ (t - c)) (deriv μ (t - c) * 1) t :=
        (h1.comp t h2).const_add c
      rw [h3.deriv, mul_one]
      exact (hμd (t - c)).ne'
    have h1 := (Manifold.isLocalDiffeomorph_of_deriv_ne_zero hc1 hd1 z.1).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z.2)
    rw [hk]
    exact h1
  -- the push
  refine ⟨Manifold.implantFamily Ψ W k, Manifold.injective_implantFamily hinjW hdisj hkinj hkW,
    Manifold.isLocalDiffeomorphAt_implantFamily hWo hq hinjW hdisj hCW hC hkloc hkid hkW, ?_, ?_⟩
  · -- the orientation: the push is the identity near a point of every line of the cylinders
    have hGloc := Manifold.isLocalDiffeomorphAt_implantFamily (I := 𝓡∂ 2) hWo hq hinjW hdisj hCW
      hC hkloc hkid hkW
    have hoff : ∀ x, x ∉ ⋃ j, Ψ j '' C₀ → o.PreservesAt o (Manifold.implantFamily Ψ W k) x := by
      intro x hx
      refine (Manifold.Orientation.preservesAt_id o x).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
      exact (Manifold.implantFamily_of_notMem_image hinjW hdisj hkid
        fun j hj => hy (Set.mem_iUnion.2 ⟨j, hj⟩)).symm
    intro x
    by_cases hx : x ∈ ⋃ j, Ψ j '' C₀
    · obtain ⟨j, p, hp, rfl⟩ := Set.mem_iUnion.1 hx
      have hpC := (hmemC₀ p).1 hp
      have hS : IsPreconnected (Ψ j '' (Ioi (c - δ) ×ˢ ({p.2} : Set Circle))) := by
        refine (isPreconnected_Ioi.prod isPreconnected_singleton).image _ fun z hz => ?_
        exact (hq j z ((hmemW z).2 hz.1)).contMDiffAt.continuousAt.continuousWithinAt
      have hp₀W : ((c - 5 * b / 2, p.2) : ℝ × Circle) ∈ W := by
        rw [hmemW]
        show c - δ < c - 5 * b / 2
        linarith
      have hx₀ : Ψ j (c - 5 * b / 2, p.2) ∉ ⋃ i, Ψ i '' C₀ := by
        intro hmem
        obtain ⟨i, z, hz, hzx⟩ := Set.mem_iUnion.1 hmem
        have hzC := (hmemC₀ z).1 hz
        by_cases hij : i = j
        · subst hij
          have := congrArg Prod.fst (hinjW i (hCW hz) hp₀W hzx)
          have h1 : z.1 = c - 5 * b / 2 := this
          linarith
        · exact (hdisj hij).le_bot ⟨mem_image_of_mem _ (hCW hz), hzx ▸ mem_image_of_mem _ hp₀W⟩
      refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
        (by simp) hS (fun y _ => hGloc y) (x₀ := Ψ j (c - 5 * b / 2, p.2))
        ⟨(c - 5 * b / 2, p.2), ⟨?_, rfl⟩, rfl⟩ (hoff _ hx₀) ⟨p, ⟨?_, rfl⟩, rfl⟩
      · show c - δ < c - 5 * b / 2
        linarith
      · show c - δ < p.1
        linarith
    · exact hoff x hx
  · -- the range
    rw [Manifold.range_implantFamily hinjW hdisj k, hkimg]
    ext x
    constructor
    · rintro (hx | hx)
      · rw [h.interior_endPiece]
        intro hmem
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hmem
        rw [← hhigh j] at hj
        obtain ⟨p, hp, rfl⟩ := hj
        refine hx (Set.mem_iUnion.2 ⟨j, p, ?_, rfl⟩)
        rw [hmemW]
        have : c ≤ p.1 := hp
        linarith
      · obtain ⟨j, p, hp, rfl⟩ := Set.mem_iUnion.1 hx
        exact hlow j p hp.1 hp.2
    · intro hx
      by_cases hxW : x ∈ ⋃ j, Ψ j '' W
      · obtain ⟨j, p, hp, rfl⟩ := Set.mem_iUnion.1 hxW
        refine Or.inr (Set.mem_iUnion.2 ⟨j, p, ⟨(hmemW p).1 hp, ?_⟩, rfl⟩)
        by_contra hpc
        exact hhigh_not j p (not_lt.1 hpc) hx
      · exact Or.inl hxW

variable [BoundarylessManifold (𝓡∂ 2) F]

/-- **A surface with cylinder ends is the interior of a compact bordism.**  Under the hypotheses
of `Surface.IsEndLevel.exists_injective_range_eq_interior_endPiece`, there are a bordism `W` from
the empty manifold to a closed one-manifold and an injective local diffeomorphism of the surface
into `W` which preserves the orientations and whose range is the interior of `W`. -/
theorem exists_bordism_injective_range_eq_interior (h : IsEndLevel e f c)
    (D : LevelCollar o f c) {φ : ι → C(Circle, D.L.carrier)}
    (hφ : ∀ j, BordismB.ClosedOrientedManifold.IsParam D.L (h.endComponent D j) (φ j))
    {Ψ : ι → ℝ × Circle → F} {ε : ι → ℝ} (hε : ∀ j, 0 < ε j)
    (hloc : ∀ j (p : ℝ × Circle), c - ε j < p.1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (Ψ j) p)
    (hinj : ∀ j, InjOn (Ψ j) {p | c - ε j < p.1})
    (hβ : ∀ j (s : ℝ) (w : Circle), |s| < ε j → Ψ j (c + s, w) = D.β (s, φ j w))
    (himage : ∀ j, Ψ j '' {p | c < p.1} = e j '' (inside (endCurve (e j) f c) \ {0})) :
    ∃ (L : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) L) (K : F → W.carrier),
      Injective K ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ K ∧ o.Preserves W.orientation K ∧
        range K = (𝓡∂ 2).interior W.carrier := by
  obtain ⟨G, hGinj, hGloc, hGo, hGrange⟩ :=
    h.exists_injective_range_eq_interior_endPiece D hφ hε hloc hinj hβ himage
  obtain ⟨L, W, j, hj, hjinj, -, hjint, hjimg⟩ := h.exists_bordism_endPiece D
  refine ⟨L, W, ?_⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hSo : IsOpen ((𝓡∂ 2).interior W.carrier) := (𝓡∂ 2).isOpen_interior hn
  -- every point of the pushed surface comes from a unique interior point of the bordism
  have hex : ∀ x, ∃ w ∈ (𝓡∂ 2).interior W.carrier, j w = G x := fun x => by
    have hx : G x ∈ j '' (𝓡∂ 2).interior W.carrier := by
      rw [hjimg, ← hGrange]
      exact mem_range_self x
    exact hx
  rcases isEmpty_or_nonempty W.carrier with hW | hW
  · have hF : IsEmpty F := ⟨fun x => hW.elim (hex x).choose⟩
    refine ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, ?_⟩
    exact Set.ext fun w => isEmptyElim w
  · have hKj : ∀ x, j (invFunOn j ((𝓡∂ 2).interior W.carrier) (G x)) = G x :=
      fun x => invFunOn_eq (hex x)
    have hKmem : ∀ x, invFunOn j ((𝓡∂ 2).interior W.carrier) (G x) ∈
        (𝓡∂ 2).interior W.carrier := fun x => invFunOn_mem (hex x)
    have hKloc : ∀ x, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
        (invFunOn j ((𝓡∂ 2).interior W.carrier) ∘ G) x := fun x => by
      have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFunOn j ((𝓡∂ 2).interior W.carrier))
          (G x) := by
        rw [← hKj x]
        exact Manifold.isLocalDiffeomorphAt_invFunOn hSo hjinj.injOn (hKmem x)
          (hjint _ (hKmem x)).1
      exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier (hGloc x) h1
    refine ⟨invFunOn j ((𝓡∂ 2).interior W.carrier) ∘ G, fun x y hxy => ?_, hKloc, fun x => ?_, ?_⟩
    · refine hGinj ?_
      rw [← hKj x, ← hKj y]
      exact congrArg j hxy
    · have hjK : j ∘ (invFunOn j ((𝓡∂ 2).interior W.carrier) ∘ G) = G := funext hKj
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := j) (hjint _ (hKmem x)).2 ?_
        ((hjint _ (hKmem x)).1.mdifferentiableAt hn) ((hKloc x).mdifferentiableAt hn)
      rw [hjK]
      exact hGo x
    · ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact hKmem x
      · intro hw
        have hjw : j w ∈ range G := by
          rw [hGrange, ← hjimg]
          exact mem_image_of_mem _ hw
        obtain ⟨x, hx⟩ := hjw
        refine ⟨x, ?_⟩
        show invFunOn j ((𝓡∂ 2).interior W.carrier) (G x) = w
        rw [hx]
        exact hjinj.injOn.leftInvOn_invFunOn hw

end Surface.IsEndLevel
