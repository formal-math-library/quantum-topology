/-
Replacing an arc of a simple diagram at a marked point by another arc.
-/
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.GeneralPosition.Assemble
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main

/-!
# Replacing an arc of a simple diagram

Let `L` be a simple diagram in general position with a curve diagram `K`, let `β` be an arc of
`L` from the marked point `m` to a point `b` off `K`, and let `α` be another arc from `m` to
`b`, which meets `K ∪ L` in `m` and `b` only.  If the new set `L \ β ∪ α` is a line in a planar
chart at every point of `α` other than `m`, and `K ∪ L ∪ α` is a star at `m`, then `L \ β ∪ α`
is again a simple diagram in general position with `K`.

The proof at `m` is a computation in the star chart of `K ∪ L ∪ α`: each of `K`, `L`, `β`, `α`
is near `m` a union of arcs from `m`, hence the star on some of the directions, and so are
`L \ β ∪ α` and its union with `K`.

## Main results

* `MarkedSurface.IsSimpleDiagram.isClosed_diff_arc`: a simple diagram without the inner points
  of one of its arcs is closed.
* `MarkedSurface.hasArcs_of_isArc`: an arc is near its first end point a union of arcs from
  that point.
* `MarkedSurface.mem_star_sdiff_union`: the star on the directions `D₁ \ D₂ ∪ D₃`.
* `MarkedSurface.IsStarChart.exists_diff_union_arc`: the computation in the star chart.
* `MarkedSurface.IsSimpleDiagram.diff_union_arc`: the new diagram is simple and in general
  position with `K`.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A simple diagram without the inner points of one of its arcs, none of which is marked, is
closed: the arc contains a neighbourhood, in the diagram, of each of its inner points. -/
theorem IsSimpleDiagram.isClosed_diff_arc [T2Space S] {L β : Set S} {a b : S}
    (hL : IsSimpleDiagram M L)
    (hβ : Jordan.IsArc β a b) (hβL : β ⊆ L) (hβM : β ∩ M ⊆ {a, b}) :
    IsClosed (L \ β ∪ {a, b}) := by
  have hloc : ∀ z ∈ β \ {a, b}, ∃ U : Set S, IsOpen U ∧ z ∈ U ∧ L ∩ U ⊆ β \ {a, b} := by
    rintro z ⟨hzβ, hzab⟩
    have hzM : z ∉ M := fun h => hzab (hβM ⟨hzβ, h⟩)
    have hline : PlanarAt L z {w | w.im = 0} :=
      (hL.1.unmarked z (hβL hzβ) hzM).resolve_right fun hc => hL.2 z ⟨hβL hzβ, hzM, hc⟩
    obtain ⟨U, hU, hzU, hLU⟩ := exists_isOpen_inter_subset_of_isArc hβ hβL hzβ
      (fun h => hzab (Or.inl h)) (fun h => hzab (Or.inr h)) hline
    refine ⟨U ∩ {a, b}ᶜ, hU.inter ((finite_singleton b).insert a).isClosed.isOpen_compl,
      ⟨hzU, hzab⟩, ?_⟩
    rintro y ⟨hyL, hyU, hyab⟩
    exact ⟨hLU ⟨hyL, hyU⟩, hyab⟩
  choose! U hU hzU hLU using hloc
  have heq : L \ β ∪ {a, b} = L \ ⋃ z ∈ β \ {a, b}, U z := by
    ext y
    constructor
    · intro hy
      have hyL : y ∈ L := by
        rcases hy with hy | rfl | rfl
        · exact hy.1
        · exact hβL hβ.left_mem
        · exact hβL hβ.right_mem
      refine ⟨hyL, fun hyU => ?_⟩
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hyU
      have h1 := hLU z hz ⟨hyL, hyz⟩
      rcases hy with hy | hy
      · exact hy.2 h1.1
      · exact h1.2 hy
    · rintro ⟨hyL, hyU⟩
      by_cases hyβ : y ∈ β
      · right
        by_contra hyab
        exact hyU (mem_iUnion₂.2 ⟨y, ⟨hyβ, hyab⟩, hzU y ⟨hyβ, hyab⟩⟩)
      · exact Or.inl ⟨hyL, hyβ⟩
  rw [heq]
  exact hL.1.isCompact.isClosed.sdiff (isOpen_biUnion fun z hz => hU z hz)

/-- An arc is, near its first end point, a union of arcs from that point: of one arc, a short
initial piece of it. -/
theorem hasArcs_of_isArc [T2Space S] {A : Set S} {p q : S} (h : Jordan.IsArc A p q) :
    HasArcs A p (Finset.univ : Finset Unit) := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  intro V hV
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ 0 h0).preimage_mem_nhdsWithin hV)
  obtain ⟨τ, hτ0, hτ1, hτε⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ < ε :=
    ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, τ * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hτ0.le ht.1, (mul_le_one₀ hτ1 ht.1 ht.2)⟩
  have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, γ (τ * t) ∈ V := fun t ht => by
    refine hεV ⟨?_, hmaps t ht⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hmaps t ht).1]
    exact (mul_le_of_le_one_right hτ0.le ht.2).trans_lt hτε
  refine ⟨fun _ t => γ (τ * t), fun _ _ => hγ.comp (by fun_prop) hmaps, fun _ _ => by simp,
    fun _ _ t ht heq => ?_, fun _ _ t ht => ⟨mem_image_of_mem γ (hmaps t ht), hsmall t ht⟩,
    (γ '' Icc τ 1)ᶜ, ?_, ?_⟩
  · have := hinj (hmaps t (Ioc_subset_Icc_self ht)) h0 heq
    exact (mul_pos hτ0 ht.1).ne' this
  · refine ((isCompact_Icc.image_of_continuousOn
      (hγ.mono (Icc_subset_Icc hτ0.le le_rfl))).isClosed.isOpen_compl).mem_nhds ?_
    rintro ⟨s, hs, heq⟩
    have := hinj ⟨hτ0.le.trans hs.1, hs.2⟩ h0 heq
    linarith [hs.1]
  · rintro _ ⟨⟨s, hs, rfl⟩, hsW⟩
    have hsτ : s < τ := by
      by_contra hle
      exact hsW ⟨s, ⟨not_lt.1 hle, hs.2⟩, rfl⟩
    refine mem_iUnion₂.2 ⟨(), Finset.mem_univ _, s / τ,
      ⟨div_nonneg hs.1 hτ0.le, (div_le_one hτ0).2 hsτ.le⟩, ?_⟩
    change γ (τ * (s / τ)) = γ s
    rw [mul_div_cancel₀ s hτ0.ne']

/-- The star on the directions `D₁ \ D₂ ∪ D₃`, for sets of unit directions with `D₃` not
empty: the points of the star on `D₁` off the star on `D₂`, and the star on `D₃`. -/
theorem mem_star_sdiff_union [DecidableEq ℂ] {D₁ D₂ D₃ : Finset ℂ} (h₁ : ∀ u ∈ D₁, ‖u‖ = 1)
    (h₂ : ∀ u ∈ D₂, ‖u‖ = 1) (hne₃ : D₃.Nonempty) (z : ℂ) :
    z ∈ star (D₁ \ D₂ ∪ D₃) ↔ (z ∈ star D₁ ∧ z ∉ star D₂) ∨ z ∈ star D₃ := by
  have hzero : ∀ D : Finset ℂ, D.Nonempty → (0 : ℂ) ∈ star D := fun D hD => by
    obtain ⟨u, hu⟩ := hD
    exact ⟨u, hu, 0, le_rfl, by simp⟩
  rw [star_union, mem_union]
  constructor
  · rintro (⟨u, hu, t, ht, rfl⟩ | hz₃)
    · obtain ⟨hu₁, hu₂⟩ := Finset.mem_sdiff.1 hu
      rcases ht.eq_or_lt with rfl | htpos
      · exact Or.inr (by simpa using hzero D₃ hne₃)
      · refine Or.inl ⟨⟨u, hu₁, t, ht, rfl⟩, ?_⟩
        rintro ⟨u', hu', s, hs, heq⟩
        have hts : t = s := by
          have h := congrArg norm heq
          rwa [norm_mul, norm_mul, h₁ u hu₁, h₂ u' hu', mul_one, mul_one, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs] at h
        rw [← hts] at heq
        exact hu₂ (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 htpos.ne') heq ▸ hu')
    · exact Or.inr hz₃
  · rintro (⟨⟨u, hu, t, ht, rfl⟩, hz₂⟩ | hz₃)
    · exact Or.inl ⟨u, Finset.mem_sdiff.2 ⟨hu, fun hu₂ => hz₂ ⟨u, hu₂, t, ht, rfl⟩⟩, t, ht, rfl⟩
    · exact Or.inr hz₃

/-- **The computation in the star chart.**  Let `K ∪ L ∪ α` be a star at `m` in a chart, `K`
and `L` being near `m` unions of arcs from `m`, and let `β ⊆ L` and `α` be arcs from `m`.  Then
in the same chart, near `m`, the set `L \ β ∪ α` is the star on some of the directions, and so
is its union with `K`. -/
theorem IsStarChart.exists_diff_union_arc [T2Space S] {K L α β : Set S} {m b : S}
    {D : Finset ℂ} {U : Set S} {f : S → ℂ} (hA : IsStarChart (K ∪ L ∪ α) m D U f)
    (hD : ∀ u ∈ D, ‖u‖ = 1) {ι κ : Type*} {IK : Finset ι} {IL : Finset κ}
    (hK : HasArcs K m IK) (hL : HasArcs L m IL) (hβ : Jordan.IsArc β m b) (hβL : β ⊆ L)
    (hα : Jordan.IsArc α m b) :
    ∃ D₁ ⊆ D, D₁.Nonempty ∧ ∃ D₂ ⊆ D, D₂.Nonempty ∧ ∃ δ > 0, ∀ x ∈ U, ‖f x‖ < δ →
      (x ∈ L \ β ∪ α ↔ f x ∈ star D₁) ∧ (x ∈ K ∪ (L \ β ∪ α) ↔ f x ∈ star D₂) := by
  classical
  obtain ⟨DK, hDK, -, δK, hδK, hiffK⟩ :=
    hA.exists_subset_of_hasArcs hD (fun x hx => Or.inl (Or.inl hx)) hK
  obtain ⟨DL, hDL, -, δL, hδL, hiffL⟩ :=
    hA.exists_subset_of_hasArcs hD (fun x hx => Or.inl (Or.inr hx)) hL
  obtain ⟨Dβ, hDβ, -, δβ, hδβ, hiffβ⟩ :=
    hA.exists_subset_of_hasArcs hD (fun x hx => Or.inl (Or.inr (hβL hx))) (hasArcs_of_isArc hβ)
  obtain ⟨Dα, hDα, hneα, δα, hδα, hiffα⟩ :=
    hA.exists_subset_of_hasArcs hD (fun x hx => Or.inr hx) (hasArcs_of_isArc hα)
  have hneα' : Dα.Nonempty := hneα Finset.univ_nonempty
  have hD₁ : DL \ Dβ ∪ Dα ⊆ D := Finset.union_subset (Finset.sdiff_subset.trans hDL) hDα
  have hne₁ : (DL \ Dβ ∪ Dα).Nonempty := hneα'.mono Finset.subset_union_right
  refine ⟨DL \ Dβ ∪ Dα, hD₁, hne₁, DK ∪ (DL \ Dβ ∪ Dα), Finset.union_subset hDK hD₁,
    hne₁.mono Finset.subset_union_right, min (min δK δL) (min δβ δα),
    lt_min (lt_min hδK hδL) (lt_min hδβ hδα), fun x hx hxδ => ?_⟩
  have hxK : ‖f x‖ < δK := hxδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hxL : ‖f x‖ < δL := hxδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxβ : ‖f x‖ < δβ := hxδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxα : ‖f x‖ < δα := hxδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h₁ : x ∈ L \ β ∪ α ↔ f x ∈ star (DL \ Dβ ∪ Dα) := by
    rw [mem_star_sdiff_union (fun u hu => hD u (hDL hu)) (fun u hu => hD u (hDβ hu)) hneα',
      mem_union, mem_sdiff, hiffL x hx hxL, hiffβ x hx hxβ, hiffα x hx hxα]
  refine ⟨h₁, ?_⟩
  rw [star_union]
  exact or_congr (hiffK x hx hxK) h₁

/-- **The star of the new diagram.**  If `K ∪ L ∪ α` is a star at `m` in a planar or in a
half-planar chart, `K` and `L` being near `m` unions of arcs from `m`, and `β ⊆ L` and `α` are
arcs from `m`, then `L \ β ∪ α` and `K ∪ (L \ β ∪ α)` are stars at `m` in a chart of the same
kind. -/
theorem exists_star_diff_union_arc [T2Space S] {K L α β : Set S} {m b : S} {ι κ : Type*}
    {IK : Finset ι} {IL : Finset κ} (hK : HasArcs K m IK) (hL : HasArcs L m IL)
    (hβ : Jordan.IsArc β m b) (hβL : β ⊆ L) (hα : Jordan.IsArc α m b)
    (hstar : ∃ D : Finset ℂ, D.Nonempty ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
      (PlanarAt (K ∪ L ∪ α) m (star D) ∨
        ((∀ u ∈ D, 0 < u.im) ∧ HalfPlanarAt (K ∪ L ∪ α) m (star D)))) :
    (∃ D₁ : Finset ℂ, D₁.Nonempty ∧ (∀ u ∈ D₁, ‖u‖ = 1) ∧
        (PlanarAt (L \ β ∪ α) m (star D₁) ∨
          ((∀ u ∈ D₁, 0 < u.im) ∧ HalfPlanarAt (L \ β ∪ α) m (star D₁)))) ∧
      ∃ D₂ : Finset ℂ, D₂.Nonempty ∧ (∀ u ∈ D₂, ‖u‖ = 1) ∧
        (PlanarAt (K ∪ (L \ β ∪ α)) m (star D₂) ∨
          ((∀ u ∈ D₂, 0 < u.im) ∧ HalfPlanarAt (K ∪ (L \ β ∪ α)) m (star D₂))) := by
  obtain ⟨D, -, hD1, ⟨e, hpe, hp0, hAe⟩ | ⟨him, e, hpe, hp0, hAe⟩⟩ := hstar
  · rw [image_inter_source_eq_iff] at hAe
    obtain ⟨D₁, hD₁, hne₁, D₂, hD₂, hne₂, δ, hδ, hiff⟩ :=
      (isStarChart_of_isometry isometry_id e hpe hp0 hAe).exists_diff_union_arc hD1 hK hL hβ
        hβL hα
    obtain ⟨e', hpe', hp0', h₁, h₂⟩ := exists_chart_of_forall_of_isOpen e hpe
      (e.isOpen_inter_preimage Metric.isOpen_ball)
      (⟨hpe, by rw [mem_preimage, hp0]; exact Metric.mem_ball_self hδ⟩ :
        m ∈ e.source ∩ e ⁻¹' Metric.ball 0 δ)
      (Homeomorph.refl ℂ) (K₁ := L \ β ∪ α) (K₂ := K ∪ (L \ β ∪ α)) (A₁ := star D₁)
      (A₂ := star D₂) (fun x hx hxU => (hiff x hx (by simpa using hxU.2)).1)
      (fun x hx hxU => (hiff x hx (by simpa using hxU.2)).2)
    exact ⟨⟨D₁, hne₁, fun u hu => hD1 u (hD₁ hu), Or.inl ⟨e', hpe', hp0'.trans hp0, h₁⟩⟩,
      D₂, hne₂, fun u hu => hD1 u (hD₂ hu), Or.inl ⟨e', hpe', hp0'.trans hp0, h₂⟩⟩
  · rw [image_inter_source_eq_iff] at hAe
    obtain ⟨D₁, hD₁, hne₁, D₂, hD₂, hne₂, δ, hδ, hiff⟩ :=
      (isStarChart_of_isometry isometry_subtype_coe e hpe hp0 hAe).exists_diff_union_arc hD1
        hK hL hβ hβL hα
    have hopen : IsOpen {z : halfPlane | ‖(z : ℂ)‖ < δ} :=
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    obtain ⟨e', hpe', hp0', h₁, h₂⟩ := exists_chart_of_forall_of_isOpen e hpe
      (e.isOpen_inter_preimage hopen)
      (⟨hpe, by change ‖(e m : ℂ)‖ < δ; rw [hp0, norm_zero]; exact hδ⟩ :
        m ∈ e.source ∩ e ⁻¹' {z : halfPlane | ‖(z : ℂ)‖ < δ})
      (Homeomorph.refl halfPlane) (K₁ := L \ β ∪ α) (K₂ := K ∪ (L \ β ∪ α))
      (A₁ := (fun z : halfPlane => (z : ℂ)) ⁻¹' star D₁)
      (A₂ := (fun z : halfPlane => (z : ℂ)) ⁻¹' star D₂)
      (fun x hx hxU => (hiff x hx hxU.2).1) (fun x hx hxU => (hiff x hx hxU.2).2)
    exact ⟨⟨D₁, hne₁, fun u hu => hD1 u (hD₁ hu), Or.inr ⟨fun u hu => him u (hD₁ hu),
        e', hpe', (congrArg Subtype.val hp0').trans hp0, h₁⟩⟩,
      D₂, hne₂, fun u hu => hD1 u (hD₂ hu), Or.inr ⟨fun u hu => him u (hD₂ hu),
        e', hpe', (congrArg Subtype.val hp0').trans hp0, h₂⟩⟩

/-- **Replacing an arc of a simple diagram.**  Let the simple diagram `L` be in general position
with the curve diagram `K`, let `β` be an arc of `L` from the marked point `m` to a point `b`
off `K`, without marked inner points, and `α` an arc from `m` to `b` which meets `K ∪ L` in `m`
and `b` only and has no marked point but `m`.  If `α` is a line in a planar chart at its inner
points, the new set `L \ β ∪ α` is a line in a planar chart at `b`, and `K ∪ L ∪ α` is a star
at `m`, then `L \ β ∪ α` is a simple diagram in general position with `K`. -/
theorem IsSimpleDiagram.diff_union_arc [T2Space S] {K L α β : Set S} {m b : S}
    (hK : IsCurveDiagram M K) (hL : IsSimpleDiagram M L) (hKL : InGeneralPosition M K L)
    (hm : m ∈ M) (hβ : Jordan.IsArc β m b) (hβL : β ⊆ L) (hβM : β ∩ M ⊆ {m, b}) (hbK : b ∉ K)
    (hα : Jordan.IsArc α m b) (hαKL : α ∩ (K ∪ L) = {m, b}) (hαM : α ∩ M = {m})
    (hflat : ∀ x ∈ α, x ≠ m → x ≠ b → PlanarAt α x {w | w.im = 0})
    (hflatb : PlanarAt (L \ β ∪ α) b {w | w.im = 0})
    (hstar : ∃ D : Finset ℂ, D.Nonempty ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
      (PlanarAt (K ∪ L ∪ α) m (star D) ∨
        ((∀ u ∈ D, 0 < u.im) ∧ HalfPlanarAt (K ∪ L ∪ α) m (star D)))) :
    IsSimpleDiagram M (L \ β ∪ α) ∧ InGeneralPosition M K (L \ β ∪ α) := by
  have hKc : IsClosed K := hK.isCompact.isClosed
  have hLc : IsClosed L := hL.1.isCompact.isClosed
  have hαc : IsClosed α := hα.isCompact.isClosed
  have hβc : IsClosed β := hβ.isCompact.isClosed
  have hmL : m ∈ L := hβL hβ.left_mem
  have hαL : ∀ y ∈ α, y ∈ L → y = m ∨ y = b := fun y hy hyL => hαKL.subset ⟨hy, Or.inr hyL⟩
  have hαK : ∀ y ∈ α, y ∈ K → y = m := fun y hy hyK =>
    (hαKL.subset ⟨hy, Or.inl hyK⟩).resolve_right fun h => hbK (h ▸ hyK)
  have hαm : ∀ y ∈ α, y ∈ M → y = m := fun y hy hyM => hαM.subset ⟨hy, hyM⟩
  -- off the two arcs the new set is the old one
  have hO : IsOpen (α ∪ β)ᶜ := (hαc.union hβc).isOpen_compl
  have hLeq : L ∩ (α ∪ β)ᶜ = (L \ β ∪ α) ∩ (α ∪ β)ᶜ := by
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff, mem_compl_iff]
    tauto
  have hmemO : ∀ y ∈ L \ β ∪ α, y ∉ α → y ∈ L ∧ y ∈ (α ∪ β)ᶜ := fun y hy hyα =>
    ⟨(hy.resolve_right hyα).1, fun h => h.elim hyα (hy.resolve_right hyα).2⟩
  -- the new set is a line at the points of the new arc other than `m`
  have hline : ∀ x ∈ α, x ≠ m → PlanarAt (L \ β ∪ α) x {w | w.im = 0} := by
    intro x hx hxm
    by_cases hxb : x = b
    · exact hxb ▸ hflatb
    · refine (hflat x hx hxm hxb).of_inter_eq hLc.isOpen_compl
        (fun hxL => (hαL x hx hxL).elim hxm hxb) ?_
      ext y
      simp only [mem_inter_iff, mem_union, mem_sdiff, mem_compl_iff]
      tauto
  -- the stars at `m`
  obtain ⟨IL, -, hLarcs⟩ := hL.1.exists_hasArcs_of_mem hmL hm
  obtain ⟨IK, hKarcs⟩ : ∃ IK : Finset ℂ, HasArcs K m IK := by
    by_cases hmK : m ∈ K
    · obtain ⟨IK, -, h⟩ := hK.exists_hasArcs_of_mem hmK hm
      exact ⟨IK, h⟩
    · refine ⟨∅, fun V _ => ⟨fun _ _ => m, by simp, by simp, by simp, by simp, Kᶜ,
        hKc.isOpen_compl.mem_nhds hmK, ?_⟩⟩
      rintro y ⟨hy, hy'⟩
      exact absurd hy hy'
  obtain ⟨hstar₁, hstar₂⟩ := exists_star_diff_union_arc hKarcs hLarcs hβ hβL hα hstar
  -- the new set is a curve diagram
  have hd : IsCurveDiagram M (L \ β ∪ α) := by
    refine ⟨?_, fun p hp hpM => ?_, fun p hp hpM => ?_, ?_⟩
    · have hcl : IsClosed (L \ β ∪ α) := by
        have h := (hL.isClosed_diff_arc hβ hβL hβM).union hαc
        have heq : L \ β ∪ {m, b} ∪ α = L \ β ∪ α := by
          ext y
          simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ((hy | rfl | rfl) | hy)
            · exact Or.inl hy
            · exact Or.inr hα.left_mem
            · exact Or.inr hα.right_mem
            · exact Or.inr hy
          · rintro (hy | hy)
            · exact Or.inl (Or.inl hy)
            · exact Or.inr hy
        rwa [heq] at h
      exact (hL.1.isCompact.union hα.isCompact).of_isClosed_subset hcl
        (union_subset_union_left _ sdiff_subset)
    · by_cases hpα : p ∈ α
      · exact Or.inl (hline p hpα fun h => hpM (h ▸ hm))
      · obtain ⟨hpL, hpO⟩ := hmemO p hp hpα
        exact (hL.1.unmarked p hpL hpM).imp (PlanarAt.of_inter_eq · hO hpO hLeq)
          (PlanarAt.of_inter_eq · hO hpO hLeq)
    · by_cases hpα : p ∈ α
      · exact hαm p hpα hpM ▸ hstar₁
      · obtain ⟨hpL, hpO⟩ := hmemO p hp hpα
        obtain ⟨dirs, hne, hnorm, hch⟩ := hL.1.marked p hpL hpM
        exact ⟨dirs, hne, hnorm, hch.imp (PlanarAt.of_inter_eq · hO hpO hLeq)
          fun h => ⟨h.1, HalfPlanarAt.of_inter_eq h.2 hO hpO hLeq⟩⟩
    · refine hL.1.finite_marked.subset ?_
      rintro y ⟨hy | hy, hyM⟩
      · exact ⟨hy.1, hyM⟩
      · exact ⟨hαm y hy hyM ▸ hmL, hyM⟩
  refine ⟨⟨hd, fun p hp => ?_⟩, inGeneralPosition_of_forall_isGeneralAt hK hd fun x hxK => ?_⟩
  · -- no crossing
    obtain ⟨hpL', hpM, hpc⟩ := hp
    by_cases hpα : p ∈ α
    · exact (hline p hpα fun h => hpM (h ▸ hm)).not_cross hpc
    · obtain ⟨hpL, hpO⟩ := hmemO p hpL' hpα
      exact hL.2 p ⟨hpL, hpM, hpc.of_inter_eq hO hpO hLeq.symm⟩
  · -- general position at the points of `K`
    by_cases hx : x ∈ L \ β ∪ α
    · by_cases hxα : x ∈ α
      · have hxm : x = m := hαK x hxα hxK
        subst hxm
        obtain ⟨U, hU, hUeq⟩ := hKL.1.2 x ⟨hxK, hmL⟩ hm
        refine Or.inr (Or.inr ⟨hm, ⟨U, hU, Subset.antisymm ?_ ?_⟩, hstar₂⟩)
        · rintro y ⟨⟨hyK, hy | hy⟩, hyU⟩
          · exact hUeq.subset ⟨⟨hyK, hy.1⟩, hyU⟩
          · exact hαK y hy hyK
        · rintro y rfl
          exact ⟨⟨hxK, Or.inr hxα⟩, mem_of_mem_nhds hU⟩
      · obtain ⟨hxL, hxO⟩ := hmemO x hx hxα
        have hgen : IsGeneralAt M K L x := by
          by_cases hxM : x ∈ M
          · exact Or.inr (Or.inr ⟨hxM, hKL.1.2 x ⟨hxK, hxL⟩ hxM,
              hKL.2.marked x (Or.inl hxK) hxM⟩)
          · exact Or.inr (Or.inl ⟨hxM, hKL.1.1 x ⟨hxK, hxL⟩ hxM⟩)
        exact hgen.of_inter_eq hO hxO hLeq
    · exact Or.inl hx

end MarkedSurface
