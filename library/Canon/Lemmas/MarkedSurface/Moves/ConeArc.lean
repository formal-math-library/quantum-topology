/-
The lens of a cone move: an arc from the marked point that replaces a piece of a new arc.
-/
import Canon.Lemmas.MarkedSurface.Moves.ConePatch
import Canon.Lemmas.MarkedSurface.Moves.FlatArc
import Canon.Lemmas.MarkedSurface.Moves.ArcReplace
import Canon.Lemmas.MarkedSurface.Moves.ConeArcMove
import Canon.Lemmas.MarkedSurface.Moves.ConeLens
import Canon.Lemmas.MarkedSurface.Moves.ConePatchHalfPlanar
import Canon.Lemmas.Jordan.Annulus

/-!
# The lens of a cone move

Let the diagram `L'` come from `L` by a cone move at the marked point `m` relative to the simple
diagram `K`: in a chart disc at `m` in which `K` and `L` are stars, the rays of `L` are replaced
by arcs.  If `L'` meets `K` in other points than `L` does, some ray of `K` crosses one of the
new arcs.  This file produces the lens that removes the first such crossing: the piece `β` of
the new arc from `m` to a point `b` just beyond the crossing, and an arc `α` from `m` to `b`
that runs along the ray of `K` on the side of `b` without meeting `K` or `L'` again.

The arc `α` is a straight ray near `m` in the chart in which `K ∪ L'` is a star
(`MarkedSurface.exists_isArc_of_planarAt_or_halfPlanarAt`), it runs in the face of the
complement of `K ∪ L'` along the ray of `K` (`MarkedSurface.IsConePatch.exists_face`), and it
ends with a short segment in the chart of the crossing.  The curve `α ∪ β` bounds a disc in the
chart disc (`MarkedSurface.exists_isDisk_of_conePatch`), and replacing `β` by `α` gives a
simple diagram in general position with `K` (`MarkedSurface.IsSimpleDiagram.diff_union_arc`)
that again comes from `L` by a cone move.  Planar and half-planar chart discs are treated at
once as cone patches (`MarkedSurface.IsConePatch`).

## Main statements

* `MarkedSurface.exists_isConePatch_of_planar`: the planar chart disc of a cone move is a cone
  patch.
* `MarkedSurface.IsConePatch.exists_lens`: the lens in a cone patch.
* `MarkedSurface.IsConeMove.exists_isArc_inter_eq`: the lens of a cone move.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The planar chart disc of a cone move is a cone patch: the parametrisation is the inverse of
the chart on the closed unit disc, and the planar part is the punctured open unit disc. -/
theorem exists_isConePatch_of_planar {K L L' : Set S} {m : S} {dK dL : Finset ℂ} (hm : m ∈ M)
    (hdd : Disjoint dK dL) (hn : ∀ v ∈ dK ∪ dL, ‖v‖ = 1) (e : OpenPartialHomeomorph S ℂ)
    (hme : m ∈ e.source) (hm0 : e m = 0) (hball : closedBall 0 1 ⊆ e.target)
    (hM : e.source ∩ M = {m}) (hK : e '' (K ∩ e.source) = star dK ∩ e.target)
    (hL : e '' (L ∩ e.source) = star dL ∩ e.target) {A : Set ℂ} (hA : A ⊆ ball 0 1)
    (hLA : L' \ e.symm '' A = L \ e.symm '' A) {arc : ℂ → Set S}
    (harc : ∀ v ∈ dL, Jordan.IsArc (arc v) m (e.symm v))
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ e.symm '' closedBall 0 1 = ⋃ v ∈ dL, arc v) :
    ∃ E : OpenPartialHomeomorph S ℂ,
      IsConePatch M K L L' m dK dL (closedBall 0 1) (ball 0 1 \ {0}) e.symm E arc := by
  have hΩ : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hΩtar : ball (0 : ℂ) 1 \ {0} ⊆ e.target := fun z hz => hball (ball_subset_closedBall hz.1)
  have hsymm0 : e.symm 0 = m := by rw [← hm0, e.left_inv hme]
  have htarget : ((e.symm.restrOpen _ hΩ).symm).target = ball (0 : ℂ) 1 \ {0} :=
    inter_eq_right.2 hΩtar
  have hstar : ∀ (X : Set S) (D : Finset ℂ), e '' (X ∩ e.source) = star D ∩ e.target →
      X ∩ e.symm '' closedBall 0 1 = e.symm '' (star D ∩ closedBall 0 1) := by
    intro X D hX
    rw [image_inter_source_eq_iff] at hX
    ext x
    constructor
    · rintro ⟨hxX, z, hz, rfl⟩
      refine ⟨z, ⟨?_, hz⟩, rfl⟩
      have h1 := (hX _ (e.map_target (hball hz))).1 hxX
      rwa [e.right_inv (hball hz)] at h1
    · rintro ⟨z, ⟨hzD, hz⟩, rfl⟩
      refine ⟨(hX _ (e.map_target (hball hz))).2 ?_, z, hz, rfl⟩
      rwa [e.right_inv (hball hz)]
  refine ⟨(e.symm.restrOpen _ hΩ).symm, ?_⟩
  refine
    { mem_marked := hm
      disjoint := hdd
      norm_eq := hn
      isCompact := isCompact_closedBall 0 1
      subset_ball := sdiff_subset
      insert_subset := ?_
      smul_mem := ?_
      dir_mem := fun v hv => mem_closedBall_zero_iff.2 (hn v hv).le
      continuousOn := e.continuousOn_symm.mono hball
      injOn := e.symm.injOn.mono hball
      apply_zero := hsymm0
      target_eq := htarget
      symm_apply := fun _ _ => rfl
      inside_subset := ?_
      planar_subset := ?_
      inter_marked := ?_
      inter_left := hstar K dK hK
      inter_right := hstar L dL hL
      exists_eq := ⟨A, fun a ha => ⟨ball_subset_closedBall (hA ha), hA ha⟩, hLA⟩
      isArc := harc
      arc_inter := hdisj
      inter_arc := hL'
      mem_of_mem := ?_ }
  · rintro z (rfl | hz)
    · exact mem_closedBall_self zero_le_one
    · exact ball_subset_closedBall hz.1
  · intro v hv s hs hs1
    have hnorm : ‖(s : ℂ) * v‖ = s := by
      rw [norm_mul, hn v hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    refine ⟨mem_ball_zero_iff.2 (hnorm.trans_lt hs1), fun h0 => hs.ne' ?_⟩
    rw [← hnorm, h0, norm_zero]
  · intro J hJ hJΩ h0J z hz
    have hJball : J ⊆ ball 0 1 := by
      intro w hw
      rcases hJΩ hw with rfl | hw'
      · exact mem_ball_self one_pos
      · exact hw'.1
    refine ⟨?_, fun h0 => (Jordan.disjoint_inside J).le_bot ⟨hz, ?_⟩⟩
    · by_contra hzb
      exact (Jordan.disjoint_inside_outside J).le_bot
        ⟨hz, Jordan.compl_ball_subset_outside hJ hJball hzb⟩
    · rw [mem_singleton_iff.1 h0]
      exact h0J
  · refine ⟨e.source ∩ e ⁻¹' ball 0 1, (e.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hme, by rw [mem_preimage, hm0]; exact mem_ball_self one_pos⟩, ?_⟩
    intro g G _ _ _ hgW hmg x hx
    obtain ⟨hxe, hxb⟩ := hgW hx
    have hx0 : e x ≠ 0 := fun h0 => hmg (by
      rwa [← e.injOn hxe hme (h0.trans hm0.symm)])
    have h1 : e x ∈ ((e.symm.restrOpen _ hΩ).symm).target := by
      rw [htarget]
      exact ⟨hxb, hx0⟩
    have h2 := ((e.symm.restrOpen _ hΩ).symm).map_target h1
    rwa [show ((e.symm.restrOpen _ hΩ).symm).symm (e x) = e.symm (e x) from rfl,
      e.left_inv hxe] at h2
  · refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨0, mem_closedBall_self zero_le_one, hsymm0⟩, hm⟩)
    rintro _ ⟨⟨z, hz, rfl⟩, hzM⟩
    exact hM ▸ (⟨e.map_target (hball hz), hzM⟩ : e.symm z ∈ e.source ∩ M)
  · intro z hz _
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz) with h1 | h1
    · exact Or.inr (Or.inr h1)
    · by_cases h0 : z = 0
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨mem_ball_zero_iff.2 h1, h0⟩)

/-- **The lens in the chart disc of a cone move.**  If the cone move changes the intersection
with `K`, there are an initial piece `β` of one of the new arcs, from `m` to a point `b` just
beyond the first crossing of a ray of `K` with the new arcs, and an arc `α` from `m` to `b` that
meets `K ∪ L'` in its end points only, such that `α ∪ β` bounds a disc in the chart disc that
meets `L'` in `β`, and `L' \ β ∪ α` is again a simple diagram in general position with `K`. -/
theorem IsConePatch.exists_lens [T2Space S] {K L L' : Set S} {m : S} {dK dL : Finset ℂ}
    {T Ω : Set ℂ} {ψ : ℂ → S} {E : OpenPartialHomeomorph S ℂ} {arc : ℂ → Set S}
    (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) (hK : IsSimpleDiagram M K)
    (hL' : IsSimpleDiagram M L') (hKL' : InGeneralPosition M K L') (hne : K ∩ L' ≠ K ∩ L) :
    ∃ (α β B lam : Set S) (b : S) (v₀ : ℂ), v₀ ∈ dL ∧ Jordan.IsArc lam b (ψ v₀) ∧
      β ∪ lam = arc v₀ ∧ β ∩ lam = {b} ∧ α ⊆ ψ '' insert 0 Ω ∧ β ⊆ ψ '' insert 0 Ω ∧
      α ∩ L' = {m, b} ∧ Jordan.IsArc β m b ∧ β ⊆ L' ∧ b ∉ K ∧ (K ∩ (β \ {m})).Nonempty ∧
      Jordan.IsArc α m b ∧ α ∩ (K ∪ L') = {m, b} ∧ IsDisk B (α ∪ β) ∧ IsOpen (B \ (α ∪ β)) ∧
      B ∩ M = {m} ∧ B ∩ L' = β ∧ IsSimpleDiagram M (L' \ β ∪ α) ∧
      InGeneralPosition M K (L' \ β ∪ α) := by
  classical
  have hKc : IsClosed K := hK.1.isCompact.isClosed
  have hL'c : IsClosed L' := hL'.1.isCompact.isClosed
  obtain ⟨u, hu, t₀, ht₀, ht₀1, hp, hfirst⟩ := h.exists_first_crossing hL'c hKL'.1 hne
  obtain ⟨V, β, lam, α₃, b, c₃, v₀, hv₀, hβ, hlam, hun, hint, hbK, hKβ, hbE, hVE, hVX, hVcomp,
    hκ, harc, hα₃, hα₃V⟩ := h.exists_face hKc hL'c hKL'.1 hu ht₀ ht₀1 hp hfirst
  have hβarc : β ⊆ arc v₀ := hun ▸ subset_union_left
  have hlamarc : lam ⊆ arc v₀ := hun ▸ subset_union_right
  have hβL' : β ⊆ L' := fun x hx => (h.arc_subset hv₀ (hβarc hx)).1
  have hbL' : b ∈ L' := hβL' hβ.right_mem
  have hmL' : m ∈ L' := hβL' hβ.left_mem
  have hbV : b ∉ V := fun hb => hVX.le_bot ⟨hb, Or.inr hbL'⟩
  have hmV : m ∉ V := fun hm => hVX.le_bot ⟨hm, Or.inr hmL'⟩
  -- the arc `α` from `m` through the face to `b`
  obtain ⟨α, hα, hαV, hstar⟩ := exists_isArc_of_planarAt_or_halfPlanarAt
    (hKL'.2.marked m (Or.inr hmL') h.mem_marked) hVX hVcomp h.planar_subset hκ harc hα₃ hα₃V
    hbV hmV hβ.ne
  have hαX : α ∩ (K ∪ L') = {m, b} := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · by_contra hxmb
      exact hVX.le_bot ⟨hαV ⟨hx.1, hxmb⟩, hx.2⟩
    · rintro x (rfl | rfl)
      · exact ⟨hα.left_mem, Or.inr hmL'⟩
      · exact ⟨hα.right_mem, Or.inr hbL'⟩
  have hαL' : α ∩ L' = {m, b} := by
    refine Subset.antisymm (fun x hx => hαX ▸ ⟨hx.1, Or.inr hx.2⟩) ?_
    rintro x (rfl | rfl)
    · exact ⟨hα.left_mem, hmL'⟩
    · exact ⟨hα.right_mem, hbL'⟩
  have hαE : ∀ x ∈ α, x ≠ m → x ∈ E.source := by
    intro x hx hxm
    by_cases hxb : x = b
    · rw [hxb]
      exact hbE
    · exact hVE (hαV ⟨hx, fun hh => hh.elim hxm hxb⟩)
  have hαΩ : α ⊆ ψ '' insert 0 Ω := by
    intro x hx
    by_cases hxm : x = m
    · exact ⟨0, mem_insert _ _, by rw [hxm, h.apply_zero]⟩
    · have hxE := hαE x hx hxm
      rw [h.source_eq] at hxE
      exact image_mono (subset_insert _ _) hxE
  have hβΩ : β ⊆ ψ '' insert 0 Ω := by
    intro x hx
    rcases h.arc_subset_image hv₀ (hβarc hx) with hx' | hx'
    · exact hx'
    · rw [mem_singleton_iff] at hx'
      have h1 : x ∈ β ∩ lam := ⟨hx, hx' ▸ hlam.right_mem⟩
      rw [hint, mem_singleton_iff] at h1
      exact absurd (h1.symm.trans hx') hlam.ne
  -- the disc bounded by `α ∪ β`
  obtain ⟨B, hB, hBo, hBM, hBL⟩ := exists_isDisk_of_conePatch h.isCompact h.continuousOn h.injOn
    h.apply_zero h.subset_ball h.insert_subset h.target_eq h.symm_apply h.inside_subset
    h.inter_marked (fun v hv => h.dir_mem v (Finset.mem_union_right _ hv))
    (fun v hv => h.norm_eq v (Finset.mem_union_right _ hv)) h.isArc h.arc_inter h.inter_arc hv₀
    hβ hlam hun hint hα hαL' hαΩ hβΩ
  have hsubB : α ∪ β ⊆ B := by
    obtain ⟨f, -, hfB, hfC⟩ := hB
    rw [← hfB, ← hfC]
    exact image_subset_range _ _
  have hmlam : m ∉ lam := fun hm => hβ.ne (by
    have h1 : m ∈ β ∩ lam := ⟨hβ.left_mem, hm⟩
    rwa [hint] at h1)
  -- the new set is flat along `α` and at `b`
  have hF1 : ∀ x ∈ α, x ≠ m → x ≠ b → PlanarAt α x {w | w.im = 0} := fun x hx hxm hxb =>
    planarAt_of_isArc_of_mem_source E hα hx hxm hxb (hαE x hx hxm)
  have hαlam : α ∩ lam = {b} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hα.right_mem, hlam.left_mem⟩)
    rintro x ⟨hxα, hxlam⟩
    rcases hαL'.subset ⟨hxα, (h.arc_subset hv₀ (hlamarc hxlam)).1⟩ with rfl | rfl
    · exact absurd hxlam hmlam
    · rfl
  have hF2 : PlanarAt (L' \ β ∪ α) b {w | w.im = 0} := by
    have h1 : PlanarAt (α ∪ lam) b {w | w.im = 0} := planarAt_of_isArc_of_mem_source E
      (hα.union hlam hαlam) (Or.inl hα.right_mem) hβ.ne.symm hlam.ne hbE
    have hcl : IsClosed (⋃ w ∈ (dL.erase v₀ : Finset ℂ), arc w) :=
      (dL.erase v₀).finite_toSet.isClosed_biUnion fun w hw =>
        (h.isArc w (Finset.mem_of_mem_erase hw)).isClosed
    have hbU : b ∈ E.source ∩ (⋃ w ∈ (dL.erase v₀ : Finset ℂ), arc w)ᶜ := by
      refine ⟨hbE, fun hb => ?_⟩
      obtain ⟨w, hw, hbw⟩ := mem_iUnion₂.1 hb
      have h2 : b ∈ arc w ∩ arc v₀ := ⟨hbw, hβarc hβ.right_mem⟩
      rw [h.arc_inter w (Finset.mem_of_mem_erase hw) v₀ hv₀ (Finset.ne_of_mem_erase hw)] at h2
      exact hβ.ne (mem_singleton_iff.1 h2).symm
    refine h1.of_inter_eq (E.open_source.inter hcl.isOpen_compl) hbU ?_
    ext y
    constructor
    · rintro ⟨hy | hy, hyU⟩
      · exact ⟨Or.inr hy, hyU⟩
      · refine ⟨?_, hyU⟩
        by_cases hyβ : y ∈ β
        · have h2 : y ∈ β ∩ lam := ⟨hyβ, hy⟩
          rw [hint, mem_singleton_iff] at h2
          exact Or.inr (h2 ▸ hα.right_mem)
        · exact Or.inl ⟨(h.arc_subset hv₀ (hlamarc hy)).1, hyβ⟩
    · rintro ⟨hy | hy, hyU⟩
      · have hyT : y ∈ ψ '' T := by
          have h2 := hyU.1
          rw [h.source_eq] at h2
          exact image_mono h.subset h2
        have hy' : y ∈ ⋃ v ∈ dL, arc v := h.inter_arc ▸ ⟨hy.1, hyT⟩
        obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hy'
        have hwv : w = v₀ := by
          by_contra hwv
          exact hyU.2 (mem_iUnion₂.2 ⟨w, Finset.mem_erase.2 ⟨hwv, hw⟩, hyw⟩)
        rw [hwv, ← hun] at hyw
        exact ⟨Or.inr (hyw.resolve_left hy.2), hyU⟩
      · exact ⟨Or.inl hy, hyU⟩
  -- the new set is a simple diagram in general position with `K`
  have hβM : β ∩ M ⊆ {m, b} := fun x hx =>
    Or.inl (hBM ▸ (⟨hsubB (Or.inr hx.1), hx.2⟩ : x ∈ B ∩ M) : x ∈ ({m} : Set S))
  have hαM : α ∩ M = {m} :=
    Subset.antisymm (fun x hx => hBM ▸ (⟨hsubB (Or.inl hx.1), hx.2⟩ : x ∈ B ∩ M))
      (singleton_subset_iff.2 ⟨hα.left_mem, h.mem_marked⟩)
  obtain ⟨hsimple, hgen⟩ := IsSimpleDiagram.diff_union_arc hK.1 hL' hKL' h.mem_marked hβ hβL'
    hβM hbK hα hαX hαM hF1 hF2 hstar
  exact ⟨α, β, B, lam, b, v₀, hv₀, hlam, hun, hint, hαΩ, hβΩ, hαL', hβ, hβL', hbK, hKβ, hα,
    hαX, hB, hBo, hBM, hBL, hsimple, hgen⟩

/-- **The lens of a cone move** (C-ARC).  Let `L'` come from `L` by a cone move at `m` relative
to the simple diagram `K`, let `L'` be a simple diagram in general position with `K`, and let
`L'` meet `K` in other points than `L` does.  Then there are an arc `β` of `L'` from `m` to a
point `b` off `K`, which crosses `K`, and an arc `α` from `m` to `b` that meets `K ∪ L'` in its
end points only, such that `α ∪ β` bounds a disc whose only marked point is `m` and which meets
`L'` in `β`; and `L' \ β ∪ α` is a simple diagram in general position with `K` which comes from
`L` by a cone move at `m` relative to `K`. -/
theorem IsConeMove.exists_isArc_inter_eq [T2Space S] {K L L' : Set S} {m : S}
    (hK : IsSimpleDiagram M K) (hL' : IsSimpleDiagram M L') (hmove : IsConeMove M K L L' m)
    (hKL' : InGeneralPosition M K L') (hne : K ∩ L' ≠ K ∩ L) :
    ∃ (α β B : Set S) (b : S), Jordan.IsArc β m b ∧ β ⊆ L' ∧ b ∉ K ∧
      (K ∩ (β \ {m})).Nonempty ∧ Jordan.IsArc α m b ∧ α ∩ (K ∪ L') = {m, b} ∧
      IsDisk B (α ∪ β) ∧ IsOpen (B \ (α ∪ β)) ∧ B ∩ M = {m} ∧ B ∩ L' = β ∧
      IsSimpleDiagram M (L' \ β ∪ α) ∧ InGeneralPosition M K (L' \ β ∪ α) ∧
      IsConeMove M K L (L' \ β ∪ α) m := by
  obtain ⟨hm, dK, dL, hdd, hn, hcase⟩ := hmove
  rcases hcase with ⟨e, hme, hm0, hball, hM, hKe, hLe, ⟨A, hAc, hA, hLA⟩, arc, harc, hdisj,
    hLarc⟩ | ⟨e, hme, hm0, hball, hM, him, hKe, hLe, ⟨A, hAc, hA, hLA⟩, arc, harc, hdisj, hLarc⟩
  · obtain ⟨E, hpatch⟩ := exists_isConePatch_of_planar hm hdd hn e hme hm0 hball hM hKe hLe hA
      hLA harc hdisj hLarc
    obtain ⟨α, β, B, lam, b, v₀, hv₀, hlam, hun, hint, hαΩ, hβΩ, hαL', hβ, hβL', hbK, hKβ, hα,
      hαX, hB, hBo, hBM, hBL, hsimple, hgen⟩ := hpatch.exists_lens hK hL' hKL' hne
    have hsub : e.symm '' insert 0 (ball (0 : ℂ) 1 \ {0}) ⊆ e.symm '' ball 0 1 :=
      image_mono (insert_subset (mem_ball_self one_pos) sdiff_subset)
    exact ⟨α, β, B, b, hβ, hβL', hbK, hKβ, hα, hαX, hB, hBo, hBM, hBL, hsimple, hgen,
      isConeMove_diff_union_arc_of_planar hm hdd hn e hme hm0 hball hM hKe hLe hAc hA hLA harc
        hdisj hLarc hv₀ hβ hlam hun hint hα (hαΩ.trans hsub) (hβΩ.trans hsub) hαL'⟩
  · obtain ⟨E, hpatch⟩ := exists_isConePatch_of_halfPlanar hL'.1 hm hdd hn e hme hm0 hball hM him
      hKe hLe hA hLA harc hdisj hLarc
    obtain ⟨α, β, B, lam, b, v₀, hv₀, hlam, hun, hint, hαΩ, hβΩ, hαL', hβ, hβL', hbK, hKβ, hα,
      hαX, hB, hBo, hBM, hBL, hsimple, hgen⟩ := hpatch.exists_lens hK hL' hKL' hne
    have hsub : (fun z => e.symm (halfPlaneFold z)) '' insert 0 (ball (0 : ℂ) 1 ∩ {z | 0 < z.im})
        ⊆ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ < 1} := by
      rintro _ ⟨z, hz, rfl⟩
      have him0 : 0 ≤ z.im := by
        rcases hz with rfl | ⟨-, hz⟩
        · simp
        · exact le_of_lt hz
      refine ⟨halfPlaneFold z, ?_, rfl⟩
      show ‖(halfPlaneFold z : ℂ)‖ < 1
      rw [coe_halfPlaneFold him0]
      rcases hz with rfl | ⟨hz, -⟩
      · simp
      · exact mem_ball_zero_iff.1 hz
    have hlam' : ∃ z : halfPlane, (z : ℂ) = v₀ ∧ Jordan.IsArc lam b (e.symm z) :=
      ⟨halfPlaneFold v₀, coe_halfPlaneFold (him v₀ (Finset.mem_union_right _ hv₀)).le, hlam⟩
    exact ⟨α, β, B, b, hβ, hβL', hbK, hKβ, hα, hαX, hB, hBo, hBM, hBL, hsimple, hgen,
      isConeMove_diff_union_arc_of_halfPlanar hm hdd hn e hme hm0 hball hM him hKe hLe hAc hA
        hLA harc hdisj hLarc hv₀ hβ hlam' hun hint hα (hαΩ.trans hsub) (hβΩ.trans hsub) hαL'⟩

end MarkedSurface
