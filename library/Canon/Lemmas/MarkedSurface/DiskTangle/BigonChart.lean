/-
The chart of a bigon between a tangle in a disc and the boundary circle of the disc.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonPlane
import Canon.Lemmas.MarkedSurface.DiskTangle.CrossTail
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Model
import Canon.Lemmas.MarkedSurface.DiskTangle.Tent

/-!
# The chart of a bigon

Let `K₀` be a tangle without crossings in a disc `B` with boundary circle `Γ`, inside a room
`D`, and let an arc `σ` of `K₀` cut off, with an arc `Γ₁` of `Γ`, a disc `E` that contains
nothing else of `K₀` and no marked point.  Then `E` lies in a planar chart of the surface, inside
the interior of the room and inside any given neighbourhood of `E`, in which `K₀` is the real
axis, `Γ` is the graph of the tent function and `B` is the part below the graph.

The statement is carried to the plane by the parametrisation of the room: there `Γ` is a Jordan
curve with the crosscut `σ`, the disc `E` is one of the two cells, and the rest of the diagram
is a closed set which near `σ` is `σ` together with a tail at each end that leaves the cell of
`Γ`.  The chart of this picture in the plane is `MarkedSurface.exists_homeomorph_bigon`, and
the tails at the two ends come from the crossing charts
(`MarkedSurface.IsDisk.exists_tail_of_crossesAt`).

## Main results

* `MarkedSurface.IsDiskTangle.exists_bigon_chart_of`: the chart of a bigon, from the chart of a
  bigon in the plane and the tail at a crossing end.
* `MarkedSurface.IsDiskTangle.exists_bigon_chart`: the chart of a bigon.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

variable [T2Space S] {M : Set S}

omit [T2Space S] in
/-- In plane coordinates `ψ` of a room `D`, with inverse `φ`, a set `U` that is open in the
surface is seen in the open unit disc as an open set, and what a set `K₀` does inside `U` is
seen there. -/
private theorem exists_isOpen_of_param {D C : Set S} {φ : ℂ → S} {ψ : S → ℂ}
    (hφc : ContinuousOn φ (closedBall 0 1)) (hφψ : ∀ x ∈ D, φ (ψ x) = x)
    (hball : ∀ y ∈ D \ C, ψ y ∈ ball (0 : ℂ) 1) {U K₀ A : Set S} (hU : IsOpen U)
    (hKU : K₀ ∩ U ⊆ A) {x : S} (hx : x ∈ D \ C) (hxU : x ∈ U) :
    ∃ O : Set ℂ, IsOpen O ∧ ψ x ∈ O ∧ ψ '' (K₀ ∩ D) ∩ O ⊆ ψ '' A := by
  refine ⟨ball (0 : ℂ) 1 ∩ φ ⁻¹' U,
    (hφc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hU,
    ⟨hball x hx, ?_⟩, ?_⟩
  · rw [mem_preimage, hφψ x hx.1]
    exact hxU
  · rintro _ ⟨⟨y, ⟨hyK, hyD⟩, rfl⟩, -, hyU⟩
    rw [mem_preimage, hφψ y hyD] at hyU
    exact mem_image_of_mem ψ (hKU ⟨hyK, hyU⟩)

/-- **The chart of a bigon**, from the chart of a bigon in the plane (`hplane`) and the tail of
the tangle at a crossing end of an arc (`htail`).  An outermost arc `σ` of a tangle without
crossings in a disc `B` with room `D`, cutting off the disc `E` with the arc `Γ₁` of the
boundary circle `Γ`, has a planar chart around `E`, inside any given open set `U` around `E`
and inside the interior of the room, in which `K₀` is the real axis, `Γ` is the graph of the
tent function and `B` is the part below it. -/
theorem IsDiskTangle.exists_bigon_chart_of
    (hplane : ∀ {Γ Γ₁ Γ₂ σ K W : Set ℂ} {u v : ℂ}, Jordan.IsCut Γ Γ₁ Γ₂ σ u v → IsClosed K →
      K ∩ Jordan.cell (Γ₁ ∪ σ) = σ →
      (∀ x ∈ σ, x ≠ u → x ≠ v → ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧ K ∩ O ⊆ σ) →
      (∃ (O t : Set ℂ) (q : ℂ), IsOpen O ∧ u ∈ O ∧ Jordan.IsArc t u q ∧ t ⊆ K ∧
        t ∩ Jordan.cell Γ = {u} ∧ K ∩ O ⊆ σ ∪ t) →
      (∃ (O t : Set ℂ) (q : ℂ), IsOpen O ∧ v ∈ O ∧ Jordan.IsArc t v q ∧ t ⊆ K ∧
        t ∩ Jordan.cell Γ = {v} ∧ K ∩ O ⊆ σ ∪ t) →
      IsOpen W → Jordan.cell (Γ₁ ∪ σ) ⊆ W →
      ∃ (Ψ : ℂ ≃ₜ ℂ) (N : Set ℂ), IsOpen N ∧ Jordan.cell (Γ₁ ∪ σ) ⊆ N ∧ N ⊆ W ∧
        closedBall (0 : ℂ) 3 ⊆ Ψ '' N ∧ (∀ z ∈ N, z ∈ K ↔ (Ψ z).im = 0) ∧
        (∀ z ∈ N, z ∈ Γ ↔ (Ψ z).im = tent (Ψ z).re) ∧
        ∀ z ∈ N, z ∈ Jordan.cell Γ ↔ (Ψ z).im ≤ tent (Ψ z).re)
    (htail : ∀ {B Γ K₀ σ V : Set S} {u v : S}, IsDisk B Γ → IsOpen (B \ Γ) →
      Jordan.IsArc σ u v → σ ⊆ K₀ ∩ B → σ ∩ Γ = {u, v} → CrossesAt K₀ Γ u → IsOpen V →
      u ∈ V → ∃ (U t : Set S) (q : S), IsOpen U ∧ u ∈ U ∧ Jordan.IsArc t u q ∧ t ⊆ K₀ ∩ V ∧
        t ∩ B = {u} ∧ K₀ ∩ U ⊆ σ ∪ t)
    (hM : M.Finite) {D C B Γ K₀ F σ Γ₁ E U : Set S}
    {u v : S} (h : IsDiskTangle M B Γ K₀ F) (hD : IsRoom M D C B Γ F)
    (hc : tangleCrossings M B Γ K₀ = ∅) (hσ : Jordan.IsArc σ u v)
    (hσK : σ ⊆ K₀ ∩ B) (hσΓ : σ ∩ Γ = {u, v}) (hΓ₁ : Jordan.IsArc Γ₁ u v) (hΓ₁Γ : Γ₁ ⊆ Γ \ F)
    (hE : IsDisk E (σ ∪ Γ₁)) (hEB : E ⊆ B) (hEM : E ∩ M = ∅) (hKE : K₀ ∩ E = σ)
    (hU : IsOpen U) (hEU : E ⊆ U) :
    ∃ e : OpenPartialHomeomorph S ℂ, closedBall (0 : ℂ) 3 ⊆ e.target ∧ e.source ⊆ U ∩ (D \ C) ∧
      e.source ∩ M = ∅ ∧ e.source ∩ F = ∅ ∧ E ⊆ e.source ∧
      e '' (K₀ ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (Γ ∩ e.source) = {z | z.im = tent z.re} ∩ e.target ∧
      e '' (B ∩ e.source) = {z | z.im ≤ tent z.re} ∩ e.target := by
  -- where the sets lie
  have hBD : B ⊆ D := hD.subset
  have hΓB : Γ ⊆ B := h.disk.circle_subset_disc
  have hBΓD : B \ Γ ⊆ D \ C := (hD.disk.isOpen_diff_of_subset hD.isOpen h.disk hBD).1
  have hEσ : E \ (σ ∪ Γ₁) ⊆ B \ Γ := (h.disk.isOpen_diff_of_subset h.isOpen hE hEB).1
  have hσE : σ ⊆ E := fun x hx => (hKE ▸ hx : x ∈ K₀ ∩ E).2
  have hFC : F ⊆ C := fun x hx => (hD.boundary ▸ hx : x ∈ Γ ∩ C).2
  have hΓ₁C : ∀ x ∈ Γ₁, x ∉ C := fun x hx hxC =>
    (hΓ₁Γ hx).2 (hD.boundary ▸ ⟨(hΓ₁Γ hx).1, hxC⟩)
  have hσBΓ : ∀ x ∈ σ, x ≠ u → x ≠ v → x ∈ B \ Γ := by
    intro x hx hxu hxv
    refine ⟨(hσK hx).2, fun hxΓ => ?_⟩
    rcases (hσΓ ▸ ⟨hx, hxΓ⟩ : x ∈ ({u, v} : Set S)) with h1 | h1
    · exact hxu h1
    · exact hxv h1
  have hσC : ∀ x ∈ σ, x ∉ C := by
    intro x hx
    by_cases hxu : x = u
    · exact hxu ▸ hΓ₁C u hΓ₁.left_mem
    by_cases hxv : x = v
    · exact hxv ▸ hΓ₁C v hΓ₁.right_mem
    exact (hBΓD (hσBΓ x hx hxu hxv)).2
  have hED : E ⊆ D \ C := by
    intro x hx
    by_cases hxb : x ∈ σ ∪ Γ₁
    · refine ⟨hBD (hEB hx), ?_⟩
      rcases hxb with hxb | hxb
      · exact hσC x hxb
      · exact hΓ₁C x hxb
    · exact hBΓD (hEσ ⟨hx, hxb⟩)
  have hED' : E ⊆ D := fun x hx => (hED hx).1
  have hσD : σ ⊆ D := hσE.trans hED'
  -- plane coordinates of the room
  obtain ⟨φ, ψ, hφc, hψc, hψφ, hφψ, hψmem, hφD, hφC, hopen'⟩ := hD.disk.exists_param
  have hopen := hopen' hD.isOpen
  have hφi : InjOn φ (closedBall 0 1) := LeftInvOn.injOn hψφ
  have hψi : InjOn ψ D := LeftInvOn.injOn hφψ
  have hball : ∀ y ∈ D \ C, ψ y ∈ ball (0 : ℂ) 1 := by
    intro y hy
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hψmem y hy.1))
      fun h1 => hy.2 ?_)
    rw [← hφC]
    exact ⟨ψ y, mem_sphere_zero_iff_norm.2 h1, hφψ y hy.1⟩
  have hφball : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ D \ C := by
    intro z hz
    have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    refine ⟨hφD ▸ mem_image_of_mem φ hzc, fun hzC => ?_⟩
    rw [← hφC] at hzC
    obtain ⟨w, hw, hwz⟩ := hzC
    have h1 := hφi (sphere_subset_closedBall hw) hzc hwz
    rw [h1, mem_sphere_zero_iff_norm] at hw
    rw [mem_ball_zero_iff, hw] at hz
    exact lt_irrefl _ hz
  have hDc : IsCompact D := hφD ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hφc
  have hmem : ∀ (T : Set S), T ⊆ D → ∀ z ∈ closedBall (0 : ℂ) 1, (z ∈ ψ '' T ↔ φ z ∈ T) := by
    intro T hT z hz
    constructor
    · rintro ⟨y, hyT, rfl⟩
      rwa [hφψ y (hT hyT)]
    · intro hzT
      exact ⟨φ z, hzT, hψφ z hz⟩
  -- the picture in the plane
  have hcellΓ : Jordan.cell (ψ '' Γ) = ψ '' B :=
    h.disk.cell_image (hψc.mono hBD) (hψi.mono hBD)
  have hcellE : Jordan.cell (ψ '' Γ₁ ∪ ψ '' σ) = ψ '' E := by
    rw [union_comm, ← image_union]
    exact hE.cell_image (hψc.mono hED') (hψi.mono hED')
  have hΓ₁D : Γ₁ ⊆ D := fun x hx => hBD (hΓB (hΓ₁Γ hx).1)
  have hJ : Jordan.IsJordanCurve (ψ '' Γ) :=
    h.disk.isJordanCurve_image (hψc.mono hBD) (hψi.mono hBD)
  have hΓ₁' : Jordan.IsArc (ψ '' Γ₁) (ψ u) (ψ v) :=
    hΓ₁.image (hψc.mono hΓ₁D) (hψi.mono hΓ₁D)
  obtain ⟨Γ₂, hΓ₂, hΓun, hΓint⟩ :=
    hJ.exists_arc_compl hΓ₁' (image_mono (hΓ₁Γ.trans sdiff_subset))
  have hcut : Jordan.IsCut (ψ '' Γ) (ψ '' Γ₁) Γ₂ (ψ '' σ) (ψ u) (ψ v) := by
    refine ⟨hJ, hΓ₁', hΓ₂, hΓun, hΓint, hσ.image (hψc.mono hσD) (hψi.mono hσD), ?_⟩
    rw [h.disk.inside_image (hψc.mono hBD) (hψi.mono hBD)]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxu : x = u
    · exact Or.inr (Or.inl (congrArg ψ hxu))
    by_cases hxv : x = v
    · exact Or.inr (Or.inr (congrArg ψ hxv))
    exact Or.inl (mem_image_of_mem ψ (hσBΓ x hx hxu hxv))
  have hK' : IsClosed (ψ '' (K₀ ∩ D)) :=
    ((hDc.inter_left h.closed).image_of_continuousOn (hψc.mono inter_subset_right)).isClosed
  have hKE' : ψ '' (K₀ ∩ D) ∩ Jordan.cell (ψ '' Γ₁ ∪ ψ '' σ) = ψ '' σ := by
    rw [hcellE, ← hψi.image_inter inter_subset_right hED', inter_right_comm, hKE,
      inter_eq_left.2 hσD]
  -- the rest of the diagram near the inner points of the arc
  have hline : ∀ x ∈ ψ '' σ, x ≠ ψ u → x ≠ ψ v →
      ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧ ψ '' (K₀ ∩ D) ∩ O ⊆ ψ '' σ := by
    rintro _ ⟨x, hx, rfl⟩ hxu hxv
    have hxu' : x ≠ u := fun h1 => hxu (by rw [h1])
    have hxv' : x ≠ v := fun h1 => hxv (by rw [h1])
    have hxBΓ := hσBΓ x hx hxu' hxv'
    have hxM : x ∉ M := fun hxM => (hEM ▸ ⟨hσE hx, hxM⟩ : x ∈ (∅ : Set S))
    obtain ⟨K, hKd, hKB⟩ := h.diagram
    have hxK : x ∈ K := (hKB ▸ ⟨(hσK hx).1, hxBΓ⟩ : x ∈ K ∩ (B \ Γ)).1
    have hl : PlanarAt K₀ x {w | w.im = 0} := by
      rcases hKd.unmarked x hxK hxM with h1 | h1
      · exact h1.of_inter_eq h.isOpen hxBΓ hKB
      · have h2 : x ∈ tangleCrossings M B Γ K₀ :=
          ⟨hxBΓ, hxM, h1.of_inter_eq h.isOpen hxBΓ hKB⟩
        rw [hc] at h2
        exact absurd h2 (notMem_empty x)
    obtain ⟨U', hU', hxU', hKU'⟩ :=
      exists_isOpen_inter_subset_of_isArc hσ (hσK.trans inter_subset_left) hx hxu' hxv' hl
    exact exists_isOpen_of_param hφc hφψ hball hU' hKU' (hBΓD hxBΓ) hxU'
  -- the tails at the two ends
  have htail' : ∀ {a b : S}, Jordan.IsArc σ a b → σ ∩ Γ = {a, b} → a ∈ Γ₁ →
      ∃ (O t : Set ℂ) (q : ℂ), IsOpen O ∧ ψ a ∈ O ∧ Jordan.IsArc t (ψ a) q ∧
        t ⊆ ψ '' (K₀ ∩ D) ∧ t ∩ Jordan.cell (ψ '' Γ) = {ψ a} ∧
        ψ '' (K₀ ∩ D) ∩ O ⊆ ψ '' σ ∪ t := by
    intro a b hσab hσΓab haΓ₁
    have haσ : a ∈ σ := hσab.left_mem
    have haDC : a ∈ D \ C := hED (hσE haσ)
    obtain ⟨U', t, q, hU', haU', ht, htK, htB, hKU'⟩ := htail h.disk h.isOpen hσab hσK hσΓab
      (h.crosses a ⟨(hσK haσ).1, (hΓ₁Γ haΓ₁).1⟩ (hΓ₁Γ haΓ₁).2) hD.isOpen haDC
    have htD : t ⊆ D := fun x hx => (htK hx).2.1
    obtain ⟨O, hO, haO, hKO⟩ := exists_isOpen_of_param hφc hφψ hball hU' hKU' haDC haU'
    refine ⟨O, ψ '' t, ψ q, hO, haO, ht.image (hψc.mono htD) (hψi.mono htD),
      image_mono fun x hx => ⟨(htK hx).1, htD hx⟩, ?_, ?_⟩
    · rw [hcellΓ, ← hψi.image_inter htD hBD, htB, image_singleton]
    · rw [← image_union]
      exact hKO
  have hu' := htail' hσ hσΓ hΓ₁.left_mem
  have hv' : ∃ (O t : Set ℂ) (q : ℂ), IsOpen O ∧ ψ v ∈ O ∧ Jordan.IsArc t (ψ v) q ∧
      t ⊆ ψ '' (K₀ ∩ D) ∧ t ∩ Jordan.cell (ψ '' Γ) = {ψ v} ∧
      ψ '' (K₀ ∩ D) ∩ O ⊆ ψ '' σ ∪ t :=
    htail' hσ.symm (by rw [pair_comm]; exact hσΓ) hΓ₁.right_mem
  -- the open set around the bigon
  have hMc : IsClosed M := hM.isClosed
  have hWo : IsOpen (ball (0 : ℂ) 1 ∩ φ ⁻¹' (U ∩ Mᶜ)) :=
    (hφc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      (hU.inter hMc.isOpen_compl)
  have hEW : Jordan.cell (ψ '' Γ₁ ∪ ψ '' σ) ⊆ ball (0 : ℂ) 1 ∩ φ ⁻¹' (U ∩ Mᶜ) := by
    rw [hcellE]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hball x (hED hx), ?_⟩
    rw [mem_preimage, hφψ x (hED' hx)]
    exact ⟨hEU hx, fun hxM => (hEM ▸ ⟨hx, hxM⟩ : x ∈ (∅ : Set S))⟩
  obtain ⟨Ψ, N, hNo, hEN, hNW, h3, hNK, hNΓ, hNB⟩ :=
    hplane hcut hK' hKE' hline hu' hv' hWo hEW
  have hNball : N ⊆ ball (0 : ℂ) 1 := fun z hz => (hNW hz).1
  have hNc : N ⊆ closedBall (0 : ℂ) 1 := hNball.trans ball_subset_closedBall
  -- the chart
  let e : OpenPartialHomeomorph S ℂ :=
    { toFun := fun x => Ψ (ψ x)
      invFun := fun w => φ (Ψ.symm w)
      source := φ '' N
      target := Ψ '' N
      map_source' := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, hz, by rw [hψφ z (hNc hz)]⟩
      map_target' := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, hz, by rw [Ψ.symm_apply_apply]⟩
      left_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        show φ (Ψ.symm (Ψ (ψ (φ z)))) = φ z
        rw [Ψ.symm_apply_apply, hψφ z (hNc hz)]
      right_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        show Ψ (ψ (φ (Ψ.symm (Ψ z)))) = Ψ z
        rw [Ψ.symm_apply_apply, hψφ z (hNc hz)]
      open_source := hopen N hNo hNball
      open_target := Ψ.isOpenMap N hNo
      continuousOn_toFun := Ψ.continuous.comp_continuousOn (hψc.mono (by
        rintro _ ⟨z, hz, rfl⟩
        exact (hφball z (hNball hz)).1))
      continuousOn_invFun := hφc.comp Ψ.symm.continuous.continuousOn (by
        rintro _ ⟨z, hz, rfl⟩
        show Ψ.symm (Ψ z) ∈ closedBall (0 : ℂ) 1
        rw [Ψ.symm_apply_apply]
        exact hNc hz) }
  have hsrc : e.source = φ '' N := rfl
  have htgt : e.target = Ψ '' N := rfl
  have heval : ∀ z ∈ N, e (φ z) = Ψ z := fun z hz => by
    show Ψ (ψ (φ z)) = Ψ z
    rw [hψφ z (hNc hz)]
  -- membership in a subset of the room, read in the chart
  have hiff : ∀ (T : Set S) (A : Set ℂ), T ⊆ D → (∀ z ∈ N, z ∈ ψ '' T ↔ Ψ z ∈ A) →
      e '' (T ∩ e.source) = A ∩ e.target := by
    intro T A hT hTA
    rw [image_inter_source_eq_iff]
    rintro _ ⟨z, hz, rfl⟩
    rw [heval z hz, ← hTA z hz, hmem T hT z (hNc hz)]
  refine ⟨e, htgt ▸ h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hNW hz).2.1, hφball z (hNball hz)⟩
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hzM⟩
    exact (hNW hz).2.2 hzM
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hzF⟩
    exact (hφball z (hNball hz)).2 (hFC hzF)
  · intro x hx
    refine ⟨ψ x, hEN (hcellE ▸ mem_image_of_mem ψ hx), hφψ x (hED' hx)⟩
  · have h1 : e '' (K₀ ∩ D ∩ e.source) = {z | z.im = 0} ∩ e.target :=
      hiff (K₀ ∩ D) {z | z.im = 0} inter_subset_right fun z hz => hNK z hz
    rw [← h1]
    congr 1
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, by
      obtain ⟨z, hz, rfl⟩ := hx.2
      exact (hφball z (hNball hz)).1⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  · exact hiff Γ {z | z.im = tent z.re} (hΓB.trans hBD) fun z hz => hNΓ z hz
  · exact hiff B {z | z.im ≤ tent z.re} hBD fun z hz => by
      rw [← hcellΓ]
      exact hNB z hz

/-- **The chart of a bigon.**  An outermost arc `σ` of a tangle without crossings in a disc `B`
with room `D`, cutting off the disc `E` with the arc `Γ₁` of the boundary circle `Γ`, has a
planar chart around `E`, inside any given open set `U` around `E` and inside the interior of
the room, without marked points and corners, in which `K₀` is the real axis, `Γ` is the graph of
the tent function and `B` is the part below it.  (Without the hypothesis `hc` the arc `σ` may
turn at a crossing of `K₀`, and there is no such chart.) -/
theorem IsDiskTangle.exists_bigon_chart (hM : M.Finite) {D C B Γ K₀ F σ Γ₁ E U : Set S}
    {u v : S} (h : IsDiskTangle M B Γ K₀ F) (hD : IsRoom M D C B Γ F)
    (hc : tangleCrossings M B Γ K₀ = ∅) (hσ : Jordan.IsArc σ u v)
    (hσK : σ ⊆ K₀ ∩ B) (hσΓ : σ ∩ Γ = {u, v}) (hΓ₁ : Jordan.IsArc Γ₁ u v) (hΓ₁Γ : Γ₁ ⊆ Γ \ F)
    (hE : IsDisk E (σ ∪ Γ₁)) (hEB : E ⊆ B) (hEM : E ∩ M = ∅) (hKE : K₀ ∩ E = σ)
    (hU : IsOpen U) (hEU : E ⊆ U) :
    ∃ e : OpenPartialHomeomorph S ℂ, closedBall (0 : ℂ) 3 ⊆ e.target ∧ e.source ⊆ U ∩ (D \ C) ∧
      e.source ∩ M = ∅ ∧ e.source ∩ F = ∅ ∧ E ⊆ e.source ∧
      e '' (K₀ ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (Γ ∩ e.source) = {z | z.im = tent z.re} ∩ e.target ∧
      e '' (B ∩ e.source) = {z | z.im ≤ tent z.re} ∩ e.target :=
  h.exists_bigon_chart_of exists_homeomorph_bigon IsDisk.exists_tail_of_crossesAt hM hD hc hσ
    hσK hσΓ hΓ₁ hΓ₁Γ hE hEB hEM hKE hU hEU

end MarkedSurface
