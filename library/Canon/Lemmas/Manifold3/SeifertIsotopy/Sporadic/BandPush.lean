/-
The push of the points of a band of heights in a slab to a level off the knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedDomain

/-!
# The push of a band

The points of the strip whose heights lie between two values, pushed into a solid torus glued
beside the band and projected along a flow that keeps the knot, go to a level off the knot. The
push is continuous and does not see periods and seams, so paths of the strip that keep their
heights in the slab give paths in the level, whichever levels they run through.

## Main definitions

* `Manifold3.SeifertIsotopy.bandDomain`
* `Manifold3.SeifertIsotopy.IsBandPushed`
* `Manifold3.SeifertIsotopy.IsBandPushed.push`, `Manifold3.SeifertIsotopy.IsBandPushed.germ`

## Main results

* `Manifold3.SeifertIsotopy.exists_isBandPushed`
* `Manifold3.SeifertIsotopy.IsBandPushed.isHomotopicOff_push`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M]

/-- The points of the strip of heights in `[c, d]`. -/
def bandDomain (g : ℝ × ℝ → ℝ) (c d : ℝ) : Set (ℝ × ℝ) :=
  strip ∩ g ⁻¹' Icc c d

theorem bandDomain_mono {g : ℝ × ℝ → ℝ} {c c' d d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) :
    bandDomain g c' d' ⊆ bandDomain g c d :=
  inter_subset_inter_right _ (preimage_mono (Icc_subset_Icc hc hd))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {a : ℝ × ℝ → M} {U : Set M} {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q t' : ℤ}
  {c c' d d' t : ℝ} {η : I}

/-- The points of the strip of heights in `[c', d']` are pushed by every part of the radius up to
`η` into the slab `[c, d]`, and off the knot, and project to the level `t`. -/
structure IsBandPushed (h : M → ℝ) (γ : ℝ → M) (Θ : ℝ → M → M) (a : ℝ × ℝ → M) (c d t : ℝ)
    (Φ : C(SolidTorus, M)) (ψ : C(ℝ × ℝ, Cover)) (c' d' : ℝ) (η : I) : Prop where
  continuous : Continuous h
  flow : IsKnotFlow h γ Θ c d
  level : t ∈ Icc c d
  pos : 0 < η
  off : ∀ x ∈ openSolidTorus, Φ x ∉ range γ
  lift : ∀ z ∈ strip, Φ (coverMap (ψ z)) = a z
  height : ∀ z ∈ bandDomain (h ∘ a) c' d', ψ z ∈ pushDomain h Φ c d η

/-- **A band is pushed.** Small pushes of the points of heights well inside the slab stay in the
slab. -/
theorem exists_isBandPushed (hh : Continuous h) (hΘ : IsKnotFlow h γ Θ c d) (ht : t ∈ Icc c d)
    (hS : IsStripSide a U Φ ψ δ q t') (hγ : Disjoint U (range γ)) (hc : c < c') (hd : d' < d) :
    ∀ᶠ η in 𝓝 (0 : I), 0 < η → IsBandPushed h γ Θ a c d t Φ ψ c' d' η := by
  obtain ⟨κ, hκ, hκc, hκd⟩ : ∃ κ > 0, c + κ ≤ c' ∧ d' ≤ d - κ :=
    ⟨min (c' - c) (d - d'), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (c' - c) (d - d')], by linarith [min_le_right (c' - c) (d - d')]⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (eventually_height_pushPoint hh Φ hκ)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds _ hε) fun η hη hpos => ⟨hh, hΘ, ht, hpos,
    fun x hx => disjoint_left.1 hγ (hS.image_eq ▸ mem_image_of_mem Φ hx), hS.lift,
    fun z hz η' hη' => ?_⟩
  have hη'ε : η' ∈ Metric.ball (0 : I) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg η'.2.1]
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg η.2.1] at hη
    exact lt_of_le_of_lt (show (η' : ℝ) ≤ η from hη') hη
  have h1 := abs_lt.1 (hball η' hη'ε (ψ z))
  rw [hS.lift z hz.1] at h1
  obtain ⟨h2, h3⟩ := hz.2
  simp only [comp_apply] at h2 h3
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

namespace IsBandPushed

variable (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
include hp

/-- The push of the domain to the level off the knot. -/
def push : C(↥(bandDomain (h ∘ a) c' d'), LevelOff h γ t) where
  toFun z := ⟨⟨pushProj h Θ t Φ η (ψ z),
      hp.flow.height_levelProj hp.level (hp.height z z.2 η le_rfl)⟩,
    fun hm => pushPoint_notMem hp.off hp.pos _
      ((hp.flow.levelProj_mem_range_iff hp.level (hp.height z z.2 η le_rfl)).1 hm)⟩
  continuous_toFun := (((hp.flow.continuous_levelProj hp.continuous).comp
      ((pushPoint Φ η).continuous.comp
        (ψ.continuous.comp continuous_subtype_val))).subtype_mk _).subtype_mk _

/-- The push is the same at translations by periods and at the two sides of the seam. -/
theorem push_congr {z z' : ↥(bandDomain (h ∘ a) c' d')}
    (he : coverMap (ψ z) = coverMap (ψ z')) : hp.push z = hp.push z' := by
  refine Subtype.ext (Subtype.ext ?_)
  show levelProj h Θ t (Φ (coverMap (shrinkCover η (ψ z)))) =
    levelProj h Θ t (Φ (coverMap (shrinkCover η (ψ z'))))
  obtain ⟨k, hk⟩ := coverMap_eq_iff.1 he
  rw [hk, shrinkCover_shift, coverMap_shift]

theorem height_foot (z : ↥(bandDomain (h ∘ a) c' d')) : h (levelProj h Θ t (a z)) = t := by
  rw [← hp.lift z z.2.1]
  refine hp.flow.height_levelProj hp.level ?_
  simpa [pushPoint, shrinkCover_zero] using hp.height z z.2 0 η.2.1

/-- The projection of a point of the band to the level. -/
def foot : C(↥(bandDomain (h ∘ a) c' d'), {y : M // h y = t}) where
  toFun z := ⟨levelProj h Θ t (a z), hp.height_foot z⟩
  continuous_toFun := by
    have he : (fun z : ↥(bandDomain (h ∘ a) c' d') => levelProj h Θ t (a z)) =
        fun z : ↥(bandDomain (h ∘ a) c' d') => levelProj h Θ t (Φ (coverMap (ψ z))) :=
      funext fun z => by rw [hp.lift z z.2.1]
    refine Continuous.subtype_mk ?_ _
    rw [he]
    exact (hp.flow.continuous_levelProj hp.continuous).comp
      (Φ.continuous.comp (coverMap.continuous.comp (ψ.continuous.comp continuous_subtype_val)))

/-- The path of pushes from the projection of a point of the band to its push. -/
def germ (z : ↥(bandDomain (h ∘ a) c' d')) :
    Path (hp.foot z) (hp.push z : {y : M // h y = t}) where
  toFun s := ⟨pushProj h Θ t Φ (s * η) (ψ z), hp.flow.height_levelProj hp.level
    (hp.height z z.2 _ (mul_le_of_le_one_left η.2.1 s.2.2))⟩
  continuous_toFun := by
    refine ((hp.flow.continuous_levelProj hp.continuous).comp (Φ.continuous.comp
      (coverMap.continuous.comp ?_))).subtype_mk _
    exact continuous_const.prodMk
      ((((continuous_const.sub (continuous_subtype_val.comp
        (continuous_id.mul continuous_const)))).smul continuous_const).subtype_mk _)
  source' := Subtype.ext (by
    show pushProj h Θ t Φ (0 * η) (ψ z) = _
    rw [zero_mul]
    show levelProj h Θ t (Φ (coverMap (shrinkCover 0 (ψ z)))) = levelProj h Θ t (a z)
    rw [shrinkCover_zero, hp.lift z z.2.1])
  target' := Subtype.ext (by
    show pushProj h Θ t Φ (1 * η) (ψ z) = _
    rw [one_mul]
    rfl)

/-- **Pushing less and less.** A path of the domain inside the band has a projection which is
homotopic off the knot to its push continued by the germs at its ends. -/
theorem isHomotopicOff_push {z z' : ↥(bandDomain (h ∘ a) c' d')} (Y : Path z z')
    (hY : ∀ s : I, 0 < s → s < 1 → a (Y s) ∉ range γ) :
    IsHomotopicOff {y : {y : M // h y = t} | (y : M) ∈ range γ}
      (((hp.germ z).trans ((Y.map hp.push.continuous).map continuous_subtype_val)).trans
        (hp.germ z').symm) (Y.map hp.foot.continuous) := by
  have hle : ∀ s : I, s * η ≤ η := fun s => mul_le_of_le_one_left η.2.1 s.2.2
  have hsh : Continuous fun x : I × Cover => shrinkCover (x.1 * η) x.2 := by
    show Continuous fun x : I × Cover => ((x.2.1, _) : Cover)
    refine continuous_snd.fst.prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  let G : C(I × I, {y : M // h y = t}) :=
    ⟨fun x => ⟨pushProj h Θ t Φ (x.1 * η) (ψ (Y x.2)),
      hp.flow.height_levelProj hp.level (hp.height _ (Y x.2).2 _ (hle x.1))⟩,
      (((hp.flow.continuous_levelProj hp.continuous).comp ((Φ.continuous.comp
        coverMap.continuous).comp (hsh.comp (f := fun x : I × I => (x.1, ψ (Y x.2)))
          (continuous_fst.prodMk (ψ.continuous.comp
            (continuous_subtype_val.comp (Y.continuous.comp continuous_snd)))))))).subtype_mk _⟩
  refine isHomotopicOff_of_square G (Y.map hp.foot.continuous) _ _ _
    (fun u => Subtype.ext ?_) (fun u => Subtype.ext ?_)
    (fun s => Subtype.ext ?_) (fun s => Subtype.ext ?_) fun s u hsu hm => ?_
  · show levelProj h Θ t (a (Y u)) = pushProj h Θ t Φ (0 * η) (ψ (Y u))
    rw [zero_mul, ← hp.lift _ (Y u).2.1]
    show _ = levelProj h Θ t (Φ (coverMap (shrinkCover 0 (ψ (Y u)))))
    rw [shrinkCover_zero]
  · show ((hp.push (Y u) : {y : M // h y = t}) : M) = pushProj h Θ t Φ (1 * η) (ψ (Y u))
    rw [one_mul]
    rfl
  · show pushProj h Θ t Φ (s * η) (ψ z) = pushProj h Θ t Φ (s * η) (ψ (Y 0))
    rw [Y.source]
  · show pushProj h Θ t Φ (s * η) (ψ z') = pushProj h Θ t Φ (s * η) (ψ (Y 1))
    rw [Y.target]
  · have hm' := (hp.flow.levelProj_mem_range_iff hp.level
      (hp.height _ (Y u).2 _ (hle s))).1 hm
    by_cases hs : 0 < s
    · exact pushPoint_notMem hp.off
        (mul_pos (show (0 : ℝ) < s from hs) (show (0 : ℝ) < η from hp.pos)) _ hm'
    · obtain rfl : s = 0 := le_antisymm (not_lt.1 hs) s.2.1
      obtain ⟨h0, h1⟩ := hsu.resolve_left hs
      rw [zero_mul] at hm'
      replace hm' : Φ (coverMap (shrinkCover 0 (ψ (Y u)))) ∈ range γ := hm'
      rw [shrinkCover_zero, hp.lift _ (Y u).2.1] at hm'
      exact hY u h0 h1 hm'

end IsBandPushed

end Manifold3.SeifertIsotopy

end
