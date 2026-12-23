/-
Two compact locally flat subsets of a surface are made transverse by an isotopy with compact
support.
-/
import Canon.Lemmas.Surface.FinitePosition.CompactSupport
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main

/-!
# Transverse position with compact support

Let `α` and `β` be compact subsets of a Hausdorff space each of which is a line in a planar
chart near each of its points: for instance two multicurves of a surface, which may be wild.
Then `β` can be moved, by an isotopy of the space with compact support, to a set `β'` which is
transverse to `α`: at each common point one planar chart shows `α` as the real axis and `β'` as
the imaginary axis.  In particular `α` and `β'` have finitely many common points, so the
geometric intersection number of `α` and `β` is finite.

The proof calls the general-position machine of `Canon.Lemmas.MarkedSurface.GeneralPosition`
for the space marked at all points off the compact set made of `β` and the closed squares of
finitely many line charts of `α`: the ambient isotopy which it returns moves no marked point.

## Main statements

* `Surface.exists_isotopic_transverse`: the move.
* `Surface.finite_inter_of_forall_exists_chart`: a compact and a closed set which are transverse
  have finitely many common points.
* `Surface.exists_isotopic_finite_inter`, `Surface.geometricIntersection_ne_top`: finiteness.
-/

open Set Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- **Transverse position.**  Two compact subsets `α`, `β` of a Hausdorff space, each of them a
line in a planar chart near each of its points: `β` is isotopic with compact support to a set
which is transverse to `α`, the two being the real and the imaginary axis in a planar chart at
each common point. -/
theorem exists_isotopic_transverse [T2Space X] {α β : Set X} (hα : IsCompact α)
    (hαflat : ∀ p ∈ α, MarkedSurface.PlanarAt α p {z | z.im = 0}) (hβ : IsCompact β)
    (hβflat : ∀ p ∈ β, MarkedSurface.PlanarAt β p {z | z.im = 0}) :
    ∃ β', IsotopicWithCompactSupport β β' ∧ ∀ x ∈ α ∩ β', ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ e x = 0 ∧ e '' (α ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (β' ∩ e.source) = {z | z.re = 0} ∩ e.target := by
  -- line charts of `α` whose images contain the closed unit square
  have hchart : ∀ x ∈ α, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧ e x = 0 ∧
      MarkedSurface.diamond 1 ⊆ e.target ∧
      e '' (α ∩ e.source) = {z | z.im = 0} ∩ e.target := by
    intro x hx
    obtain ⟨e₀, hx₀, hx0, hK₀⟩ := hαflat x hx
    obtain ⟨e, r, hr, hxe, hxe0, hd, hsrc, hsc⟩ :=
      MarkedSurface.exists_chart_diamond e₀ hx₀ hx0 isOpen_univ (mem_univ x)
    refine ⟨e, hxe, hxe0, hd, ?_⟩
    rw [MarkedSurface.image_inter_source_eq_iff] at hK₀ ⊢
    intro y hy
    rw [hK₀ y (hsrc hy).1, hsc y hy]
    simp [hr.ne']
  choose e hxe hxe0 hd hKe using hchart
  -- finitely many half squares cover `α`
  obtain ⟨t, ht⟩ := hα.elim_nhds_subcover'
    (fun x hx => (e x hx).symm '' {z | |z.re| + |z.im| < 1 / 2}) fun x hx => by
      have hO : IsOpen {z : ℂ | |z.re| + |z.im| < 1 / 2} :=
        isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
          (continuous_abs.comp Complex.continuous_im)) continuous_const
      have hsub : {z : ℂ | |z.re| + |z.im| < 1 / 2} ⊆ (e x hx).target := fun z hz =>
        hd x hx (show |z.re| + |z.im| ≤ 1 from by
          have hz' : |z.re| + |z.im| < 1 / 2 := hz
          linarith)
      refine ((e x hx).isOpen_image_symm_of_subset_target hO hsub).mem_nhds ⟨0, ?_, ?_⟩
      · show |(0 : ℂ).re| + |(0 : ℂ).im| < 1 / 2
        simp
      · rw [← hxe0 x hx, (e x hx).left_inv (hxe x hx)]
  -- the compact set off which nothing moves
  set C : Set X := β ∪ ⋃ x ∈ t, (e x x.2).symm '' MarkedSurface.diamond 1 with hCdef
  have hC : IsCompact C :=
    hβ.union (t.isCompact_biUnion fun x _ => isCompact_image_symm_diamond _ (hd x x.2))
  have hαC : α ⊆ C := fun x hx => by
    obtain ⟨i, hi, z, hz, hzx⟩ :
        ∃ i ∈ t, x ∈ (e i i.2).symm '' {z | |z.re| + |z.im| < 1 / 2} := by
      simpa using ht hx
    refine Or.inr (mem_biUnion hi ⟨z, ?_, hzx⟩)
    have hz' : |z.re| + |z.im| < 1 / 2 := hz
    exact show |z.re| + |z.im| ≤ 1 by linarith
  have hL : MarkedSurface.IsCurveDiagram Cᶜ β :=
    ⟨hβ, fun p hp _ => Or.inl (hβflat p hp), fun p hp hpM => absurd (Or.inl hp) hpM,
      finite_empty.subset fun p hp => hp.2 (Or.inl hp.1)⟩
  obtain ⟨β', hiso, -, hgood⟩ :=
    MarkedSurface.exists_ambientIsotopic_isGeneralAt_charts_of (M := Cᶜ) (K := α)
      (fun L hL e he hMe hKe h1 h2 =>
        MarkedSurface.exists_ambientIsotopic_isGeneralAt_of_line hL e he hMe hKe h1 h2)
      hL t (fun x => e x x.2) (fun x _ => hd x x.2)
      (fun x hx y hy hyd =>
        hy.2 (Or.inr (mem_biUnion hx ⟨_, hyd, (e x x.2).left_inv hy.1⟩)))
      (fun x _ => hKe x x.2)
  refine ⟨β', .of_ambientIsotopic_compl hC hiso, ?_⟩
  rintro x ⟨hxα, hxβ'⟩
  obtain ⟨i, hi, z, hz, hzx⟩ :
      ∃ i ∈ t, x ∈ (e i i.2).symm '' {z | |z.re| + |z.im| < 1 / 2} := by
    simpa using ht hxα
  rcases hgood i hi x ⟨hxα, z, show |z.re| + |z.im| ≤ 1 / 2 from le_of_lt hz, hzx⟩ with
    h | ⟨-, f, hf⟩ | ⟨hxM, -⟩
  · exact absurd hxβ' h
  · exact ⟨f, hf⟩
  · exact absurd (hαC hxα) hxM

/-- Two sets which are transverse at each common point, the first compact and the second closed,
have finitely many common points. -/
theorem finite_inter_of_forall_exists_chart {α β : Set X} (hα : IsCompact α) (hβ : IsClosed β)
    (h : ∀ x ∈ α ∩ β, ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ e x = 0 ∧ e '' (α ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (β ∩ e.source) = {z | z.re = 0} ∩ e.target) :
    (α ∩ β).Finite := by
  choose e hxe hxe0 hαe hβe using h
  obtain ⟨t, ht⟩ := (hα.inter_right hβ).elim_nhds_subcover' (fun x hx => (e x hx).source)
    fun x hx => (e x hx).open_source.mem_nhds (hxe x hx)
  refine (t.finite_toSet.image Subtype.val).subset fun y hy => ?_
  obtain ⟨i, hi, hyi⟩ : ∃ i ∈ t, y ∈ (e i i.2).source := by
    simpa using ht hy
  have h1 : (e i i.2 y).im = 0 :=
    ((MarkedSurface.image_inter_source_eq_iff _).1 (hαe i i.2) y hyi).1 hy.1
  have h2 : (e i i.2 y).re = 0 :=
    ((MarkedSurface.image_inter_source_eq_iff _).1 (hβe i i.2) y hyi).1 hy.2
  have h3 : e i i.2 y = e i i.2 i := by
    rw [hxe0 i i.2]
    exact Complex.ext h2 h1
  exact ⟨i, hi, ((e i i.2).injOn hyi (hxe i i.2) h3).symm⟩

/-- **Finite position.**  Two compact subsets `α`, `β` of a Hausdorff space, each of them a line
in a planar chart near each of its points: `β` is isotopic with compact support to a set which
has finitely many points in common with `α`. -/
theorem exists_isotopic_finite_inter [T2Space X] {α β : Set X} (hα : IsCompact α)
    (hαflat : ∀ p ∈ α, MarkedSurface.PlanarAt α p {z | z.im = 0}) (hβ : IsCompact β)
    (hβflat : ∀ p ∈ β, MarkedSurface.PlanarAt β p {z | z.im = 0}) :
    ∃ β', IsotopicWithCompactSupport β β' ∧ (α ∩ β').Finite := by
  obtain ⟨β', hiso, htr⟩ := exists_isotopic_transverse hα hαflat hβ hβflat
  exact ⟨β', hiso, finite_inter_of_forall_exists_chart hα (hiso.isCompact hβ).isClosed htr⟩

/-- The geometric intersection number of two compact subsets of a Hausdorff space, each of them
a line in a planar chart near each of its points, is finite. -/
theorem geometricIntersection_ne_top [T2Space X] {α β : Set X} (hα : IsCompact α)
    (hαflat : ∀ p ∈ α, MarkedSurface.PlanarAt α p {z | z.im = 0}) (hβ : IsCompact β)
    (hβflat : ∀ p ∈ β, MarkedSurface.PlanarAt β p {z | z.im = 0}) :
    geometricIntersection α β ≠ ⊤ := by
  obtain ⟨β', hiso, hfin⟩ := exists_isotopic_finite_inter hα hαflat hβ hβflat
  exact ne_top_of_le_ne_top (encard_ne_top_iff.2 hfin)
    (geometricIntersection_le_encard_inter (IsotopicWithCompactSupport.refl α) hiso)

end Surface
