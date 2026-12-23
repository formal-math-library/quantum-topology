/-
Transport of chord systems along a homeomorphism.
-/
import Canon.Lemmas.Surface.ChordSystem
import Canon.Lemmas.Surface.ChordHomotopy
import Canon.Lemmas.Surface.CrossChords
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Transport of chord systems along a homeomorphism

Let `W₀ k` and `W k` be charts (open embeddings of the plane) of two Hausdorff spaces `S₀` and
`S`, and let `Θ : S₀ ≃ₜ S` be a homeomorphism that carries the open unit disc of every chart
`W₀ k` onto the open unit disc of the chart `W k`.

* `Surface.image_image_closedBall_of_image_image_ball`,
  `Surface.image_image_sphere_of_image_image_ball`: then `Θ` matches the closed unit discs and
  the unit circles of the charts as well.
* `Surface.IsChordSystem.exists_of_homeomorph`: a chord system for the charts `W₀ k` with the
  four axis points is carried by `Θ` to a chord system for the charts `W k`, with four points of
  the unit circle whose chords cross.
* `Surface.IsChordSystem.exists_of_homeomorph_arcs`: the same, with the arcs of the new system
  named as the images of the old arcs.

The images under `Θ` of the chords of the charts `W₀ k` are not chords of the charts `W k`, but
they are paths inside the discs of these charts with the same ends, hence homotopic to chords
(`Surface.homotopic_chordPath_of_forall_mem_range`); the homomorphism induced by `Θ` therefore
carries the loops of the old system to the loops of the new one
(`FundamentalGroup.map_fromPath_trans_trans_symm`), and it is an isomorphism.
-/

open Metric Set

/-- The homomorphism induced by a continuous map `f` carries the class of a loop
`q₀ · (c₀ · r₀) · q₀⁻¹` to the class of `q · (c · r) · q⁻¹` when `q` and `r` are the images of
`q₀` and `r₀` under `f` and `c` is homotopic to the image of `c₀`. -/
theorem FundamentalGroup.map_fromPath_trans_trans_symm {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x₀ a₀ b₀ : X} {a b : Y} (ha : a = f a₀) (hb : b = f b₀)
    (q₀ : Path x₀ a₀) (c₀ : Path a₀ b₀) (r₀ : Path b₀ a₀)
    (q : Path (f x₀) a) (c : Path a b) (r : Path b a)
    (hq : ∀ t, q t = f (q₀ t)) (hc : ((c₀.map f.continuous).cast ha hb).Homotopic c)
    (hr : ∀ t, r t = f (r₀ t)) :
    FundamentalGroup.map f x₀ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (q₀.trans ((c₀.trans r₀).trans q₀.symm)))) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (q.trans ((c.trans r).trans q.symm))) := by
  subst ha hb
  have hq' : q = q₀.map f.continuous := Path.ext (funext hq)
  have hr' : r = r₀.map f.continuous := Path.ext (funext hr)
  subst hq' hr'
  show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((q₀.trans ((c₀.trans r₀).trans q₀.symm)).map f.continuous)) = _
  congr 1
  apply Quotient.sound
  rw [Path.map_trans, Path.map_trans, Path.map_trans, Path.map_symm]
  exact Path.Homotopic.hcomp (Path.Homotopic.refl _)
    (Path.Homotopic.hcomp (Path.Homotopic.hcomp hc (Path.Homotopic.refl _))
      (Path.Homotopic.refl _))

namespace Surface

section Discs

variable {S₀ S : Type*} [TopologicalSpace S₀] [TopologicalSpace S]

/-- The closure of the image of the open unit disc under a continuous map of the plane to a
Hausdorff space is the image of the closed unit disc. -/
theorem closure_image_ball [T2Space S] {W : EuclideanSpace ℝ (Fin 2) → S} (hW : Continuous W) :
    closure (W '' ball 0 1) = W '' closedBall 0 1 := by
  apply subset_antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 1).image hW).isClosed
  · rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact image_closure_subset_closure_image hW

/-- A homeomorphism that matches the images of the open unit disc under two continuous maps of
the plane to Hausdorff spaces matches the images of the closed unit disc. -/
theorem image_image_closedBall_of_image_image_ball [T2Space S₀] [T2Space S] (Θ : S₀ ≃ₜ S)
    {W₀ : EuclideanSpace ℝ (Fin 2) → S₀} {W : EuclideanSpace ℝ (Fin 2) → S}
    (hW₀ : Continuous W₀) (hW : Continuous W) (h : Θ '' (W₀ '' ball 0 1) = W '' ball 0 1) :
    Θ '' (W₀ '' closedBall 0 1) = W '' closedBall 0 1 := by
  rw [← closure_image_ball hW₀, ← closure_image_ball hW, Θ.image_closure, h]

/-- A homeomorphism that matches the images of the open unit disc under two continuous injective
maps of the plane to Hausdorff spaces matches the images of the unit circle. -/
theorem image_image_sphere_of_image_image_ball [T2Space S₀] [T2Space S] (Θ : S₀ ≃ₜ S)
    {W₀ : EuclideanSpace ℝ (Fin 2) → S₀} {W : EuclideanSpace ℝ (Fin 2) → S}
    (hW₀ : Continuous W₀) (hW₀i : Function.Injective W₀) (hW : Continuous W)
    (hWi : Function.Injective W) (h : Θ '' (W₀ '' ball 0 1) = W '' ball 0 1) :
    Θ '' (W₀ '' sphere 0 1) = W '' sphere 0 1 := by
  have hs : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = closedBall 0 1 \ ball 0 1 :=
    closedBall_sdiff_ball.symm
  rw [hs, image_sdiff hW₀i, image_sdiff Θ.injective, image_sdiff hWi, h,
    image_image_closedBall_of_image_image_ball Θ hW₀ hW h]

end Discs

/-- The four axis points lie on the unit circle. -/
theorem axisPoints_mem_sphere (i : Fin 4) :
    axisPoints i ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  fin_cases i <;> simp [axisPoints]

/-- The two ends of the horizontal diameter are different. -/
theorem axisPoints_zero_ne_two : axisPoints 0 ≠ axisPoints 2 := by
  intro h
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp [axisPoints] at h'
  norm_num at h'

/-- **Transport of a chord system, with its arcs.**  Let `W₀ k` and `W k` be open embeddings
of the plane into Hausdorff spaces `S₀` and `S`, and `Θ : S₀ ≃ₜ S` a homeomorphism that carries
the image of the open unit disc under `W₀ k` onto its image under `W k`, for every `k`.  If arcs
`ca₀ k`, `cb₀ k` form a chord system for the charts `W₀ k` with the four axis points, then there
are points `P k 0, …, P k 3` of the unit circle, pairwise different, such that the chords from
`P k 0` to `P k 2` and from `P k 1` to `P k 3` cross in an interior point of both, and arcs
`ca k`, `cb k` that form a chord system for the charts `W k` with the points `P k i` and run
through the images of the given arcs under `Θ`.  (The points are those with
`W k (P k i) = Θ (W₀ k (axisPoints i))`.) -/
theorem IsChordSystem.exists_of_homeomorph_arcs {S₀ S : Type*} [TopologicalSpace S₀]
    [TopologicalSpace S] [T2Space S₀] [T2Space S] {g : ℕ}
    {W₀ : Fin g → EuclideanSpace ℝ (Fin 2) → S₀} {W : Fin g → EuclideanSpace ℝ (Fin 2) → S}
    (hW₀ : ∀ k, Topology.IsOpenEmbedding (W₀ k)) (hW : ∀ k, Topology.IsOpenEmbedding (W k))
    (Θ : S₀ ≃ₜ S) (hΘ : ∀ k, Θ '' (W₀ k '' ball 0 1) = W k '' ball 0 1)
    {ca₀ : ∀ k, Path (W₀ k (axisPoints 2)) (W₀ k (axisPoints 0))}
    {cb₀ : ∀ k, Path (W₀ k (axisPoints 3)) (W₀ k (axisPoints 1))}
    (h : IsChordSystem W₀ (fun k => (hW₀ k).continuous) (fun _ => axisPoints) ca₀ cb₀) :
    ∃ P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ k i, ‖P k i‖ = 1) ∧ (∀ k, Function.Injective (P k)) ∧
      (∀ k, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (P k 0) (P k 2) s = AffineMap.lineMap (P k 1) (P k 3) t) ∧
      ∃ (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))),
        IsChordSystem W (fun k => (hW k).continuous) P ca cb ∧
        (∀ k t, ∃ t', ca k t = Θ (ca₀ k t')) ∧ (∀ k t, ∃ t', cb k t = Θ (cb₀ k t')) := by
  obtain ⟨⟨hpa, hpb, hda, hdb, hab, hne⟩, hgen⟩ := h
  -- the closed discs and the circles are matched
  have hcl : ∀ k, Θ '' (W₀ k '' closedBall 0 1) = W k '' closedBall 0 1 := fun k =>
    image_image_closedBall_of_image_image_ball Θ (hW₀ k).continuous (hW k).continuous (hΘ k)
  have hsph : ∀ k, Θ '' (W₀ k '' sphere 0 1) = W k '' sphere 0 1 := fun k =>
    image_image_sphere_of_image_image_ball Θ (hW₀ k).continuous (hW₀ k).injective
      (hW k).continuous (hW k).injective (hΘ k)
  -- the points of the circles
  have key : ∀ k, ∃ P : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ i, ‖P i‖ = 1) ∧
      Function.Injective P ∧ (∀ i, W k (P i) = Θ (W₀ k (axisPoints i))) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (P 0) (P 2) s = AffineMap.lineMap (P 1) (P 3) t := fun k =>
    exists_crossing_chords_of_image_sphere (hW₀ k).continuous (hW₀ k).injective
      (hW k).isEmbedding (Θ := Θ) Θ.continuous.continuousOn Θ.injective.injOn (hsph k)
      axisPoints_mem_sphere (by simp [axisPoints]) (by simp [axisPoints])
      axisPoints_zero_ne_two (by simp [axisPoints]) (by simp [axisPoints])
  choose P hP1 hPinj hPW hPcross using key
  refine ⟨P, hP1, hPinj, hPcross,
    fun k => ((ca₀ k).map Θ.continuous).cast (hPW k 2) (hPW k 0),
    fun k => ((cb₀ k).map Θ.continuous).cast (hPW k 3) (hPW k 1),
    ⟨⟨fun k t => (isPlanarAt_homeomorph_iff Θ).2 (hpa k t),
      fun k t => (isPlanarAt_homeomorph_iff Θ).2 (hpb k t), ?_, ?_,
      fun k l t t' e => hab k l t t' (Θ.injective e),
      fun k l hkl t t' => ⟨fun e => (hne k l hkl t t').1 (Θ.injective e),
        fun e => (hne k l hkl t t').2 (Θ.injective e)⟩⟩, ?_⟩,
    fun k t => ⟨t, rfl⟩, fun k t => ⟨t, rfl⟩⟩
  · intro k l t ht
    refine hda k l t ?_
    rw [← hcl l] at ht
    obtain ⟨y, hy, e⟩ := ht
    exact Θ.injective e ▸ hy
  · intro k l t ht
    refine hdb k l t ?_
    rw [← hcl l] at ht
    obtain ⟨y, hy, e⟩ := ht
    exact Θ.injective e ▸ hy
  · intro x₀ qa qb
    obtain ⟨x₀', rfl⟩ := Θ.surjective x₀
    -- the paths to the base point, read in `S₀`
    let qa₀ : ∀ k, Path x₀' (W₀ k (axisPoints 0)) := fun k =>
      ((qa k).map Θ.symm.continuous).cast (Θ.symm_apply_apply x₀').symm
        (by rw [hPW k 0, Θ.symm_apply_apply])
    let qb₀ : ∀ k, Path x₀' (W₀ k (axisPoints 1)) := fun k =>
      ((qb k).map Θ.symm.continuous).cast (Θ.symm_apply_apply x₀').symm
        (by rw [hPW k 1, Θ.symm_apply_apply])
    have h0 := hgen x₀' qa₀ qb₀
    -- the isomorphism of fundamental groups
    let e : FundamentalGroup S₀ x₀' ≃* FundamentalGroup S (Θ x₀') :=
      MulEquiv.ofBijective (FundamentalGroup.map (Θ : C(S₀, S)) x₀')
        (FundamentalGroup.map_homeomorph_bijective Θ x₀')
    -- the image of a chord is homotopic to a chord
    have hchord : ∀ (k : Fin g) (i j : Fin 4),
        (((chordPath (W₀ k) (hW₀ k).continuous (axisPoints i) (axisPoints j)).map
          Θ.continuous).cast (hPW k i) (hPW k j)).Homotopic
          (chordPath (W k) (hW k).continuous (P k i) (P k j)) := by
      intro k i j
      refine homotopic_chordPath_of_forall_mem_range (hW k).isEmbedding _ fun t => ?_
      have hmem : (AffineMap.lineMap (axisPoints i) (axisPoints j) (t : ℝ) :
          EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        (convex_closedBall 0 1).lineMap_mem (sphere_subset_closedBall (axisPoints_mem_sphere i))
          (sphere_subset_closedBall (axisPoints_mem_sphere j)) ⟨t.2.1, t.2.2⟩
      have : Θ (W₀ k (AffineMap.lineMap (axisPoints i) (axisPoints j) (t : ℝ))) ∈
          W k '' closedBall 0 1 :=
        hcl k ▸ mem_image_of_mem Θ (mem_image_of_mem (W₀ k) hmem)
      exact image_subset_range _ _ this
    have hA : ∀ k, e.abelianizationCongr (Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((qa₀ k).trans
          ((chordLoopA W₀ (fun k => (hW₀ k).continuous) (fun _ => axisPoints) ca₀ k).trans
            (qa₀ k).symm))))) =
        Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((qa k).trans
            ((chordLoopA W (fun k => (hW k).continuous) P
              (fun k => ((ca₀ k).map Θ.continuous).cast (hPW k 2) (hPW k 0)) k).trans
              (qa k).symm)))) := by
      intro k
      rw [abelianizationCongr_of]
      congr 1
      exact FundamentalGroup.map_fromPath_trans_trans_symm (Θ : C(S₀, S)) (hPW k 0) (hPW k 2)
        (qa₀ k) _ (ca₀ k) (qa k) _ _ (fun t => (Θ.apply_symm_apply _).symm) (hchord k 0 2)
        (fun t => rfl)
    have hB : ∀ k, e.abelianizationCongr (Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((qb₀ k).trans
          ((chordLoopB W₀ (fun k => (hW₀ k).continuous) (fun _ => axisPoints) cb₀ k).trans
            (qb₀ k).symm))))) =
        Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((qb k).trans
            ((chordLoopB W (fun k => (hW k).continuous) P
              (fun k => ((cb₀ k).map Θ.continuous).cast (hPW k 3) (hPW k 1)) k).trans
              (qb k).symm)))) := by
      intro k
      rw [abelianizationCongr_of]
      congr 1
      exact FundamentalGroup.map_fromPath_trans_trans_symm (Θ : C(S₀, S)) (hPW k 1) (hPW k 3)
        (qb₀ k) _ (cb₀ k) (qb k) _ _ (fun t => (Θ.apply_symm_apply _).symm) (hchord k 1 3)
        (fun t => rfl)
    have hmap := congrArg (Subgroup.map e.abelianizationCongr.toMonoidHom) h0
    have htop : Subgroup.map e.abelianizationCongr.toMonoidHom ⊤ = ⊤ :=
      Subgroup.map_top_of_surjective _ e.abelianizationCongr.surjective
    rw [MonoidHom.map_closure, image_union, ← range_comp, ← range_comp, htop] at hmap
    rw [← hmap]
    congr 3
    · funext k
      exact (hA k).symm
    · funext k
      exact (hB k).symm

/-- **Transport of a chord system.**  Let `W₀ k` and `W k` be open embeddings of the plane into
Hausdorff spaces `S₀` and `S`, and `Θ : S₀ ≃ₜ S` a homeomorphism that carries the image of the
open unit disc under `W₀ k` onto its image under `W k`, for every `k`.  If arcs `ca₀ k`, `cb₀ k`
form a chord system for the charts `W₀ k` with the four axis points, then there are points
`P k 0, …, P k 3` of the unit circle, pairwise different, such that the chords from `P k 0` to
`P k 2` and from `P k 1` to `P k 3` cross in an interior point of both, and arcs `ca k`, `cb k`
that form a chord system for the charts `W k` with the points `P k i`.  (The points are those
with `W k (P k i) = Θ (W₀ k (axisPoints i))` and the arcs are the images of the given arcs
under `Θ`.) -/
theorem IsChordSystem.exists_of_homeomorph {S₀ S : Type*} [TopologicalSpace S₀]
    [TopologicalSpace S] [T2Space S₀] [T2Space S] {g : ℕ}
    {W₀ : Fin g → EuclideanSpace ℝ (Fin 2) → S₀} {W : Fin g → EuclideanSpace ℝ (Fin 2) → S}
    (hW₀ : ∀ k, Topology.IsOpenEmbedding (W₀ k)) (hW : ∀ k, Topology.IsOpenEmbedding (W k))
    (Θ : S₀ ≃ₜ S) (hΘ : ∀ k, Θ '' (W₀ k '' ball 0 1) = W k '' ball 0 1)
    {ca₀ : ∀ k, Path (W₀ k (axisPoints 2)) (W₀ k (axisPoints 0))}
    {cb₀ : ∀ k, Path (W₀ k (axisPoints 3)) (W₀ k (axisPoints 1))}
    (h : IsChordSystem W₀ (fun k => (hW₀ k).continuous) (fun _ => axisPoints) ca₀ cb₀) :
    ∃ P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ k i, ‖P k i‖ = 1) ∧ (∀ k, Function.Injective (P k)) ∧
      (∀ k, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (P k 0) (P k 2) s = AffineMap.lineMap (P k 1) (P k 3) t) ∧
      ∃ (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))),
        IsChordSystem W (fun k => (hW k).continuous) P ca cb := by
  obtain ⟨P, h1, h2, h3, ca, cb, hsys, -, -⟩ := h.exists_of_homeomorph_arcs hW₀ hW Θ hΘ
  exact ⟨P, h1, h2, h3, ca, cb, hsys⟩

end Surface
