/-
A parametrisation of a tangle by vertical bands over the curves of a diagram is the tangle of the
diagram, with the heights of its cores.
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram
import Canon.Lemmas.Skein.TangleIsotopyOpens
import Canon.Lemmas.Skein.WideStrip

/-!
# Vertical bands over a diagram

Let `c`, `a` parametrise a stated tangle of a triangulated surface.  If every annulus `c i` is
the vertical band of half-width `r` over the closed curve `y i` of a diagram and every rectangle
`a j` the vertical band of half-width `r` over the arc `x j`, then the heights of the cores are
admissible for the diagram and the tangle is the tangle of the diagram with these heights.

## Main results

* `Skein.isDiagramParam_of_vertical`, `Skein.ofParam_eq_faceDiagramTangle_of_vertical`: the statement
  for given smooth heights `ηc`, `ηa` with which the bands are vertical.
* `Skein.IsCoreDiagram.exists_coreHeights`: the cores of a parametrisation with cores over a
  diagram have smooth heights; the heights of the arcs are continued by constants beyond their
  ends, near which they are constant.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
  {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ} {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ} {r : ℝ}

/-- Annuli which are vertical over the closed curves of a diagram are, on the closed strips, the
vertical annuli over these curves. -/
theorem loopBands_apply_of_vertical
    (hc : ∀ i τ s, |s| ≤ 1 → c i (τ, s) = (lam.arcCurve (g i) (y i) τ, ηc i τ + r * s))
    (i : Fin n) (τ s : ℝ) (hs : |s| ≤ 1) : loopBands lam g y ηc r i (τ, s) = c i (τ, s) :=
  (hc i τ s hs).symm

/-- Rectangles which are vertical over the arcs of a diagram are, on the rectangle
`[0, 1] × [-1, 1]`, the vertical bands over these arcs. -/
theorem arcBands_apply_of_vertical
    (ha : ∀ j, ∀ p ∈ bandRect, a j p = (lam.arcCurve (f j) (x j) p.1, ηa j p.1 + r * p.2))
    (j : Fin m) (p : ℝ × ℝ) (hp : p ∈ bandRect) : arcBands lam f x ηa r j p = a j p :=
  (ha j p hp).symm

/-- The vertical annuli over the closed curves of a diagram have the points of the annuli `c i`
which are vertical over these curves. -/
theorem bandSet_loopBands_of_vertical
    (hc : ∀ i τ s, |s| ≤ 1 → c i (τ, s) = (lam.arcCurve (g i) (y i) τ, ηc i τ + r * s)) :
    bandSet (loopBands lam g y ηc r) = bandSet c := by
  ext q
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, (loopBands_apply_of_vertical hc i s t ht).symm⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, loopBands_apply_of_vertical hc i s t ht⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **Vertical bands over a diagram are admissible.**  If `c`, `a` parametrise a tangle, the
annuli `c i` are the vertical bands of half-width `r` and smooth heights `ηc i` over the closed
curves of a diagram, and the rectangles `a j` the vertical bands of half-width `r` and smooth
heights `ηa j` over its arcs, then the heights are admissible for the diagram. -/
theorem isDiagramParam_of_vertical
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (hηc : ∀ i, ContDiff ℝ ∞ (ηc i))
    (hηa : ∀ j, ContDiff ℝ ∞ (ηa j)) (hr : 0 < r)
    (hc : ∀ i τ s, |s| ≤ 1 → c i (τ, s) = (lam.arcCurve (g i) (y i) τ, ηc i τ + r * s))
    (ha : ∀ j, ∀ p ∈ bandRect, a j p = (lam.arcCurve (f j) (x j) p.1, ηa j p.1 + r * p.2)) :
    IsDiagramParam lam g y f x ηc ηa r := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hper : ∀ i τ, lam.arcCurve (g i) (y i) (τ + 1) = lam.arcCurve (g i) (y i) τ ∧
      ηc i (τ + 1) = ηc i τ := by
    intro i τ
    have h := hca.1.1.2.1 i τ 0
    rw [hc i (τ + 1) 0 h0, hc i τ 0 h0, Prod.mk.injEq] at h
    exact ⟨h.1, by simpa using h.2⟩
  have hcurve : ∀ i, lam.arcCurve (g i) (y i) = fun τ => (c i (τ, 0)).1 := by
    intro i
    funext τ
    rw [hc i τ 0 h0]
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (loopBands lam g y ηc r i) := by
    intro i
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun p : ℝ × ℝ => lam.arcCurve (g i) (y i) p.1 := by
      rw [hcurve i]
      exact contMDiff_fst.comp ((hca.1.1.1 i).comp
        (contDiff_fst.prodMk contDiff_const).contMDiff)
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => ηc i p.1 + r * p.2 :=
      (((hηc i).comp contDiff_fst).add (contDiff_const.mul contDiff_snd)).contMDiff
    exact h1.prodMk h2
  have hband : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (loopBands lam g y ηc r) :=
    IsBandFamily.of_eqOn_strip hca.1.1 hsm
      (fun i s t => by
        change (lam.arcCurve (g i) (y i) (s + 1), ηc i (s + 1) + r * t) =
          (lam.arcCurve (g i) (y i) s, ηc i s + r * t)
        rw [(hper i s).1, (hper i s).2])
      (loopBands_apply_of_vertical hc)
  exact ⟨hηc, fun i τ => (hper i τ).2, hηa, hr,
    (hca.congr_arcs (arcBands_apply_of_vertical ha)).congr_closed hband
      (bandSet_loopBands_of_vertical hc)⟩

/-- **A tangle of vertical bands over a diagram is the tangle of the diagram.** -/
theorem ofParam_eq_faceDiagramTangle_of_vertical
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (hc : ∀ i τ s, |s| ≤ 1 → c i (τ, s) = (lam.arcCurve (g i) (y i) τ, ηc i τ + r * s))
    (ha : ∀ j, ∀ p ∈ bandRect, a j p = (lam.arcCurve (f j) (x j) p.1, ηa j p.1 + r * p.2))
    (hp : IsDiagramParam lam g y f x ηc ηa r) (σ : Fin m → Bool → ℤˣ) :
    StatedTangle.ofParam hca σ = faceDiagramTangle hp σ := by
  have harc : arcBandSet (arcBands lam f x ηa r) = arcBandSet a :=
    iUnion_congr fun j => image_congr (arcBands_apply_of_vertical ha j)
  have hends : ∀ (j : Fin m) (b : Bool), ∀ s ∈ Icc (-1 : ℝ) 1,
      arcBands lam f x ηa r j (endParam b, s) = a j (endParam b, s) := by
    intro j b s hs
    refine arcBands_apply_of_vertical ha j _ ⟨?_, hs⟩
    cases b
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change bandSystemSet c a = bandSystemSet (loopBands lam g y ηc r) (arcBands lam f x ηa r)
    rw [bandSystemSet, bandSystemSet, bandSet_loopBands_of_vertical hc, harc]
  · change bandEnds a σ = bandEnds (arcBands lam f x ηa r) σ
    funext l
    ext q
    constructor
    · rintro ⟨j, s, hs, h | h⟩
      · exact ⟨j, s, hs, Or.inl ⟨h.1, (hends j false s hs).trans h.2⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨h.1, (hends j true s hs).trans h.2⟩⟩
    · rintro ⟨j, s, hs, h | h⟩
      · exact ⟨j, s, hs, Or.inl ⟨h.1, (hends j false s hs).symm.trans h.2⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨h.1, (hends j true s hs).symm.trans h.2⟩⟩

/-- A function on the line which is smooth on `[0, 1]` and constant near both ends of `[0, 1]`
is smooth on the line after it is continued by its values at the ends. -/
theorem contDiff_comp_projIcc_of_flat {h : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) {δ : ℝ}
    (hδ : 0 < δ) (h₀ : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ → h τ = h 0)
    (h₁ : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - δ ≤ τ → h τ = h 1) :
    ContDiff ℝ ∞ fun τ => h (projIcc (0 : ℝ) 1 zero_le_one τ) := by
  have hproj : ∀ τ ∈ Icc (0 : ℝ) 1, (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) = τ := fun τ hτ =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one hτ)
  refine contDiff_iff_contDiffAt.2 fun τ₀ => ?_
  rcases lt_or_ge τ₀ δ with hlt | hge
  · -- constant near `τ₀`
    have hev : (fun τ => h (projIcc (0 : ℝ) 1 zero_le_one τ)) =ᶠ[nhds τ₀] fun _ => h 0 := by
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      rcases le_or_gt τ 0 with hτ0 | hτ0
      · rw [projIcc_of_le_left zero_le_one hτ0]
      · have hmem : (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) ∈ Icc (0 : ℝ) 1 :=
          (projIcc (0 : ℝ) 1 zero_le_one τ).2
        have hle : (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) ≤ δ := by
          rw [coe_projIcc]
          exact max_le hδ.le ((min_le_right _ _).trans hτ.out.le)
        exact h₀ _ hmem hle
    exact contDiffAt_const.congr_of_eventuallyEq hev
  rcases lt_or_ge (1 - δ) τ₀ with hgt | hle
  · have hev : (fun τ => h (projIcc (0 : ℝ) 1 zero_le_one τ)) =ᶠ[nhds τ₀] fun _ => h 1 := by
      filter_upwards [Ioi_mem_nhds hgt] with τ hτ
      rcases le_or_gt 1 τ with hτ1 | hτ1
      · rw [projIcc_of_right_le zero_le_one hτ1]
      · have hmem : (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) ∈ Icc (0 : ℝ) 1 :=
          (projIcc (0 : ℝ) 1 zero_le_one τ).2
        have hge' : 1 - δ ≤ (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) := by
          rw [coe_projIcc]
          exact le_max_of_le_right (le_min (by linarith) hτ.out.le)
        exact h₁ _ hmem hge'
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- an interior point of `[0, 1]`
    have hmem : τ₀ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.trans_le hge, by linarith⟩
    have hev : (fun τ => h (projIcc (0 : ℝ) 1 zero_le_one τ)) =ᶠ[nhds τ₀] h := by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with τ hτ
      rw [hproj τ ⟨hτ.1.le, hτ.2.le⟩]
    exact (hh.contDiffAt (Icc_mem_nhds hmem.1 hmem.2)).congr_of_eventuallyEq hev

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The heights of the cores over a diagram.**  If the cores of the annuli `c i` and of the
rectangles `a j` of a tangle lie over the curves of a diagram, there are smooth heights, those
of the closed curves of the period `1`, with which the core of `c i` is the closed curve `y i`
at the height `ηc i` and the core of `a j` is the arc `x j` at the height `ηa j`.  The height of
the core of a rectangle is constant near its two ends and is continued by these constants beyond
them. -/
theorem IsCoreDiagram.exists_coreHeights (hcore : IsCoreDiagram lam g y f x c a)
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) :
    ∃ (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (ηc i)) ∧
      (∀ i τ, ηc i (τ + 1) = ηc i τ) ∧ (∀ j, ContDiff ℝ ∞ (ηa j)) ∧
      (∀ i τ, c i (τ, 0) = (lam.arcCurve (g i) (y i) τ, ηc i τ)) ∧
      ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, a j (τ, 0) = (lam.arcCurve (f j) (x j) τ, ηa j τ) := by
  have hproj : ∀ τ ∈ Icc (0 : ℝ) 1, (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ) = τ := fun τ hτ =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one hτ)
  have hzero : ∀ τ ∈ Icc (0 : ℝ) 1, ((τ, 0) : ℝ × ℝ) ∈ bandRect := fun τ hτ =>
    ⟨hτ, by norm_num, zero_le_one⟩
  refine ⟨fun i τ => (c i (τ, 0)).2,
    fun j τ => (a j ((projIcc (0 : ℝ) 1 zero_le_one τ : ℝ), 0)).2, fun i => ?_, fun i τ => ?_,
    fun j => ?_, fun i τ => Prod.ext (hcore.loop_core i τ) rfl, fun j τ hτ => ?_⟩
  · have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun τ : ℝ => (c i (τ, 0)).2 :=
      contMDiff_snd.comp ((hca.1.1.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff)
    exact contMDiff_iff_contDiff.1 h
  · change (c i (τ + 1, 0)).2 = (c i (τ, 0)).2
    rw [hca.1.1.2.1 i τ 0]
  · have hon : ContDiffOn ℝ ∞ (fun τ => (a j (τ, 0)).2) (Icc 0 1) := by
      have h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun τ : ℝ => (a j (τ, 0)).2) (Icc 0 1) :=
        contMDiff_snd.comp_contMDiffOn ((hca.1.2.1 j).comp
          (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun τ hτ => hzero τ hτ)
      exact contMDiffOn_iff_contDiffOn.1 h
    obtain ⟨δ₀, h₀, ρ₀, hδ₀, -, hv₀⟩ := hcore.vertical_ends j false
    obtain ⟨δ₁, h₁, ρ₁, hδ₁, -, hv₁⟩ := hcore.vertical_ends j true
    have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    refine contDiff_comp_projIcc_of_flat (h := fun τ => (a j (τ, 0)).2) hon
      (lt_min hδ₀ hδ₁) (fun τ hτ hle => ?_) fun τ hτ hle => ?_
    · have e1 := hv₀ τ hτ (by
        change |τ - 0| ≤ δ₀
        rw [sub_zero, abs_of_nonneg hτ.1]
        exact hle.trans (min_le_left _ _)) 0 hs0
      have e2 := hv₀ 0 ⟨le_rfl, zero_le_one⟩ (by
        change |(0 : ℝ) - 0| ≤ δ₀
        simpa using hδ₀.le) 0 hs0
      change (a j (τ, 0)).2 = (a j (0, 0)).2
      rw [e1, e2]
    · have e1 := hv₁ τ hτ (by
        change |τ - 1| ≤ δ₁
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.2])]
        linarith [min_le_right δ₀ δ₁]) 0 hs0
      have e2 := hv₁ 1 ⟨zero_le_one, le_rfl⟩ (by
        change |(1 : ℝ) - 1| ≤ δ₁
        simpa using hδ₁.le) 0 hs0
      change (a j (τ, 0)).2 = (a j (1, 0)).2
      rw [e1, e2]
  · change a j (τ, 0) = (lam.arcCurve (f j) (x j) τ,
      (a j ((projIcc (0 : ℝ) 1 zero_le_one τ : ℝ), 0)).2)
    rw [hproj τ hτ]
    exact Prod.ext (hcore.arc_core j τ hτ) rfl

end Skein
