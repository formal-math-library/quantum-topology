/-
The two strands over the crossing point of two crossing arches, under a change of heights.
-/
import Canon.Lemmas.Skein.TangleDiagram.ArchPair

/-!
# The strands of two crossing arches under a change of heights

Two vertical bands stand over the two crossing arches of the half-plane
(`Skein.ArchPair.curve`), with any continuous heights.  A continuous map of the thickened
half-plane that moves every point along its vertical line, and carries these bands into two such
bands with other heights, carries each strand over the crossing point into the band over the
same arch: away from the crossing point there is only one band over a point of an arch, and the
crossing point is a limit of such points.  So a map that is decreasing on the vertical line over
the crossing point exchanges the upper and the lower strand, and cannot carry the tangle of the
two crossing arches to itself.

## Main results

* `Skein.ArchPair.abs_sub_le_of_forall_exists`: each strand over the crossing point stays in
  the band over its arch.
* `Skein.ArchPair.not_image_tangle_subset_of_strictAnti`: no change of heights that is decreasing
  over the crossing point carries the tangle of the two crossing arches to itself.
* `Skein.ArchPair.mirror σ`: the stated tangle over the same two arches with the crossing
  switched; `Skein.ArchPair.mem_mirror_iff`, `Skein.ArchPair.fst_image_mirror`: its points and
  its projection.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.ArchPair

/-- A function that is continuous on an interval and at most `c` at all its points but one
interior point is at most `c` at this point, too. -/
theorem le_of_forall_ne_le {g : ℝ → ℝ} {a b t₀ c : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ t ∈ Icc a b, t ≠ t₀ → g t ≤ c) : g t₀ ≤ c := by
  have hat : ContinuousAt g t₀ := hg.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have htend : Tendsto g (𝓝[>] t₀) (𝓝 (g t₀)) := hat.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀.2] with t ht
  exact hle t ⟨(ht₀.1.trans ht.1).le, ht.2.le⟩ ht.1.ne'

/-- **Each strand over the crossing point stays over its arch.**  Let `η j` and `η' j` be
continuous heights for the two crossing arches, and let `f` be a continuous function on the
thickened half-plane such that, for every point `(curve j t, η j t)` of the middle line of a
band at the heights `η`, the point `(curve j t, f (curve j t, η j t))` lies in a band of
half-width `1 / 2` at the heights `η'`.  Then over the crossing point, which is the point
`curve 0 (5 / 8) = curve 1 (3 / 8)`, the image of the middle point of the band over each arch
lies in the band over the same arch. -/
theorem abs_sub_le_of_forall_exists {η η' : Fin 2 → ℝ → ℝ} (hη : ∀ j, Continuous (η j))
    (hη' : ∀ j, Continuous (η' j)) {f : EuclideanHalfSpace 2 × ℝ → ℝ} (hf : Continuous f)
    (h : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ j', ∃ t' ∈ Icc (0 : ℝ) 1,
      curve j t = curve j' t' ∧ |f (curve j t, η j t) - η' j' t'| ≤ 1 / 2) :
    |f (crossPoint, η 0 (5 / 8)) - η' 0 (5 / 8)| ≤ 1 / 2 ∧
      |f (crossPoint, η 1 (3 / 8)) - η' 1 (3 / 8)| ≤ 1 / 2 := by
  have hcont : ∀ j, ContinuousOn (fun t => |f (curve j t, η j t) - η' j t|) (Icc 0 1) :=
    fun j => ((hf.comp_continuousOn ((contMDiffOn_arch (contDiff_coord j)).continuousOn.prodMk
      (hη j).continuousOn)).sub (hη' j).continuousOn).abs
  constructor
  · refine le_of_forall_ne_le (g := fun t => |f (curve 0 t, η 0 t) - η' 0 t|)
      (⟨by norm_num, by norm_num⟩ : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1) (hcont 0) fun t ht hne => ?_
    obtain ⟨j', t', ht', e, hle⟩ := h 0 t ht
    rcases eq_or_of_curve_eq ht ht' e with ⟨rfl, rfl⟩ | ⟨-, -, h1, -⟩ | ⟨h1, -⟩
    · exact hle
    · exact absurd h1 hne
    · exact absurd h1 (by decide)
  · rw [← curve_one_eq_crossPoint]
    refine le_of_forall_ne_le (g := fun t => |f (curve 1 t, η 1 t) - η' 1 t|)
      (⟨by norm_num, by norm_num⟩ : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1) (hcont 1) fun t ht hne => ?_
    obtain ⟨j', t', ht', e, hle⟩ := h 1 t ht
    rcases eq_or_of_curve_eq ht ht' e with ⟨rfl, rfl⟩ | ⟨h1, -⟩ | ⟨-, -, h1, -⟩
    · exact hle
    · exact absurd h1 (by decide)
    · exact absurd h1 hne

/-- **No change of heights that reverses the vertical line over the crossing point carries the
tangle of the two crossing arches to itself.**  If a continuous map `(z, h) ↦ (z, f (z, h))`
carries the bands of the tangle into themselves, then `f` is not decreasing in the height over
the crossing point: it keeps the upper strand, around the height `7`, above the lower one,
around the height `5`. -/
theorem not_image_tangle_subset_of_strictAnti {L : Type*} (σ : Fin 2 → Bool → L)
    {f : EuclideanHalfSpace 2 × ℝ → ℝ} (hf : Continuous f)
    (hanti : StrictAnti fun t => f (crossPoint, t)) :
    ¬ (fun p : EuclideanHalfSpace 2 × ℝ => (p.1, f p)) '' (tangle σ).1.1 ⊆ (tangle σ).1.1 := by
  intro hsub
  have key := abs_sub_le_of_forall_exists (η := height) (η' := height)
    (fun j => by unfold height; fun_prop) (fun j => by unfold height; fun_prop) hf
    (fun j t ht => by
      have hmem : (curve j t, height j t) ∈ (tangle σ).1.1 :=
        (mem_tangle_iff σ _).2 ⟨j, t, ht, rfl, by simp⟩
      exact (mem_tangle_iff σ _).1 (hsub ⟨_, hmem, rfl⟩))
  have h7 : height 0 (5 / 8) = 7 := by norm_num [height]
  have h5 : height 1 (3 / 8) = 5 := by norm_num [height]
  rw [h7, h5] at key
  have hlt : f (crossPoint, 7) < f (crossPoint, 5) := hanti (by norm_num)
  have k1 := (abs_le.1 key.1).1
  have k2 := (abs_le.1 key.2).2
  linarith

/-! ### The two arches with the crossing switched -/

/-- The height of the `j`-th arch of the pair with the crossing switched: `38 - 32 t` for the
first arch and `32 - 32 t` for the second one. -/
def mirrorHeight (j : Fin 2) (t : ℝ) : ℝ :=
  38 - 6 * (j : ℝ) - 32 * t

/-- The vertical bands of half-width `1 / 2` over the two arches, at the heights of the pair
with the crossing switched. -/
def mirrorBands : Fin 2 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  fun j => verticalBand (curve j) (mirrorHeight j) (1 / 2)

/-- The vertical bands over the two arches at the switched heights parametrise a stated tangle
of the half-plane. -/
theorem isTangleParam_mirror (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c mirrorBands := by
  refine isTangleParam_verticalArcs (γ := curve) (η := mirrorHeight) (r := fun _ => 1 / 2)
    (isBandFamily_fin_zero _ c) ?_ (fun j => contMDiffOn_arch (contDiff_coord j)) ?_
    (fun j => by unfold mirrorHeight; fun_prop) (fun _ => by norm_num) ?_
    (fun j t ht => arch_mem_boundary_iff (coord j) ht) ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j t ht
    exact mfderivWithin_arch_ne_zero (contDiff_coord j) ht
      (Or.inr (by rw [deriv_coord]; exact one_ne_zero))
  · intro j j' t ht t' ht' e
    rcases eq_or_of_curve_eq ht ht' e with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      norm_num [mirrorHeight]
    · right
      norm_num [mirrorHeight]
  · intro j
    exact ⟨(arch_mem_boundary_iff (coord j) (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
      (arch_mem_boundary_iff (coord j) (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
  · rintro j j' t (rfl | rfl) t' (rfl | rfl) - <;>
      rcases cast_cases j with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
      rcases cast_cases j' with ⟨rfl, hj'⟩ | ⟨rfl, hj'⟩ <;>
      first
        | exact Or.inl ⟨rfl, rfl⟩
        | (right; norm_num [mirrorHeight])

/-- The stated tangle of the two crossing arches with the crossing switched: the bands stand
over the same two arches, the second arch passes over the first, and the ends carry the labels
`σ` as in `Skein.ArchPair.tangle`. -/
def mirror {L : Type*} (σ : Fin 2 → Bool → L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) mirrorBands, bandEnds mirrorBands σ),
    ⟨0, 2, fun i => i.elim0, mirrorBands, σ, isTangleParam_mirror _, rfl, rfl⟩⟩

/-- The points of the tangle with the crossing switched: those over a point of one of the
arches whose height differs from the switched height of the arch by at most `1 / 2`. -/
theorem mem_mirror_iff {L : Type*} (σ : Fin 2 → Bool → L) (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ (mirror σ).1.1 ↔
      ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, p.1 = curve j t ∧ |p.2 - mirrorHeight j t| ≤ 1 / 2 := by
  change p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) mirrorBands ↔ _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion]
  refine exists_congr fun j => ?_
  rw [mirrorBands, image_verticalBand_bandRect _ _ (by norm_num : (0 : ℝ) < 1 / 2)]
  rfl

/-- The tangle with the crossing switched has the same projection to the half-plane as the
tangle of the two crossing arches. -/
theorem fst_image_mirror {L : Type*} (σ : Fin 2 → Bool → L) :
    Prod.fst '' (mirror σ).1.1 = Prod.fst '' (tangle σ).1.1 := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, t, ht, e, -⟩ := (mem_mirror_iff σ p).1 hp
    exact ⟨(p.1, height j t), (mem_tangle_iff σ _).2 ⟨j, t, ht, e, by simp⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, t, ht, e, -⟩ := (mem_tangle_iff σ p).1 hp
    exact ⟨(p.1, mirrorHeight j t), (mem_mirror_iff σ _).2 ⟨j, t, ht, e, by simp⟩, rfl⟩

end Skein.ArchPair
