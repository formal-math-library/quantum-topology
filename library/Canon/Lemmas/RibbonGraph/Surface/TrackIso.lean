/-
The isomorphism traced by an isotopy of embeddings.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelMotion
import Canon.Lemmas.RibbonGraph.Surface.LevelStack

/-!
# The isomorphism traced by an isotopy of embeddings

An isotopy of embeddings traces an isomorphism of the category of ribbon diagrams on each object.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

open SkeinCat in
/-- The time that runs forwards and then backwards. -/
theorem isLevelChange_loop_zero :
    IsLevelChange (fun u => traced.time (2 * u) + traced.time (2 - 2 * u) - 1) id 0 0 where
  contDiff_time := ((traced.contDiff_time.comp (contDiff_const.mul contDiff_id)).add
    (traced.contDiff_time.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))).sub
      contDiff_const
  contDiff_height := contDiff_id
  time_mem u := by
    rcases le_total u (1 / 2) with h | h
    · rw [traced.time_of_ge (s := 2 - 2 * u) (by linarith), add_sub_cancel_right]
      exact traced.time_mem_Icc _
    · rw [traced.time_of_ge (s := 2 * u) (by linarith), add_sub_cancel_left]
      exact traced.time_mem_Icc _
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 6 by norm_num)).mono fun u hu => by
    rw [traced.time_of_ge (s := 2 - 2 * u) (by linarith),
      traced.time_of_le (s := 2 * u) (by linarith)]
    norm_num
  time_top := (eventually_gt_nhds (show (5 / 6 : ℝ) < 1 by norm_num)).mono fun u hu => by
    rw [traced.time_of_ge (s := 2 * u) (by linarith),
      traced.time_of_le (s := 2 - 2 * u) (by linarith)]
    norm_num

open SkeinCat in
/-- The time that runs backwards and then forwards. -/
theorem isLevelChange_loop_one :
    IsLevelChange (fun u => traced.time (1 - 2 * u) + traced.time (2 * u - 1)) id 1 1 where
  contDiff_time :=
    (traced.contDiff_time.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
      (traced.contDiff_time.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  contDiff_height := contDiff_id
  time_mem u := by
    rcases le_total u (1 / 2) with h | h
    · rw [traced.time_of_le (s := 2 * u - 1) (by linarith), add_zero]
      exact traced.time_mem_Icc _
    · rw [traced.time_of_le (s := 1 - 2 * u) (by linarith), zero_add]
      exact traced.time_mem_Icc _
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 6 by norm_num)).mono fun u hu => by
    rw [traced.time_of_ge (s := 1 - 2 * u) (by linarith),
      traced.time_of_le (s := 2 * u - 1) (by linarith)]
    norm_num
  time_top := (eventually_gt_nhds (show (5 / 6 : ℝ) < 1 by norm_num)).mono fun u hu => by
    rw [traced.time_of_ge (s := 2 * u - 1) (by linarith),
      traced.time_of_le (s := 1 - 2 * u) (by linarith)]
    norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [T2Space N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [CommRing k]
  {U : Opens M} {V : Opens N} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {f : ℝ → M → N}

namespace SurfaceRibbonCat

variable (hf : IsEmbeddingIsotopy f U V)

omit [T2Space N] in
/-- Strands that stand still are the identity. -/
theorem toHom_mapLevel_const_verticals {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ((SurfaceDiagram.verticals X).mapLevel hf (isLevelChange_const ht)).toHom k =
      𝟙 (of k (hf.image ht X)) := by
  refine toHom_eq_id k ?_
  show ((SurfaceDiagram.verticals X).mapLevel hf (isLevelChange_const ht)).figure = _
  rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.isVertical_verticals X]
  exact ((X.cylinder_map (f t) V (hf.mapsTo t ht) (hf.injOn t ht) _).trans
    (SurfaceFigure.map_eq_across _ fun p =>
      (hf.contMDiff_apply t).mdifferentiableAt (by simp))).symm

/-- Strands that run to a time and back again compose to the identity. -/
theorem toHom_comp_eq_id_of_loop {a b γ : ℝ → ℝ} {t₀ t₁ : ℝ} (ha : IsLevelChange a id t₀ t₁)
    (hb : IsLevelChange b id t₁ t₀) (hγ : IsLevelChange γ id t₀ t₀)
    (h₁ : ∀ s ∈ Icc (0 : ℝ) 1, a =ᶠ[𝓝 s] fun u => γ (u / 2))
    (h₂ : ∀ s ∈ Icc (0 : ℝ) 1, b =ᶠ[𝓝 s] fun u => γ ((1 + u) / 2))
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ((SurfaceDiagram.verticals X).mapLevel hf ha).toHom k ≫
        ((SurfaceDiagram.verticals X).mapLevel hf hb).toHom k =
      𝟙 (of k (hf.image ha.bottom_mem X)) :=
  ((toHom_comp_toHom k (SurfaceDiagram.isStack_mapLevel_verticals X hf ha hb hγ h₁ h₂)).trans
    (toHom_mapLevel_eq k _ hf hγ (isLevelChange_const hγ.bottom_mem) Filter.EventuallyEq.rfl
      Filter.EventuallyEq.rfl)).trans (toHom_mapLevel_const_verticals k hf hγ.bottom_mem X)

/-- The isomorphism of the category of ribbon diagrams that an isotopy of embeddings traces on an
object. -/
def trackIso (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    of k (hf.image (left_mem_Icc.2 zero_le_one) X) ≅
      of k (hf.image (right_mem_Icc.2 zero_le_one) X) where
  hom := ((SurfaceDiagram.verticals X).mapLevel hf isLevelChange_time).toHom k
  inv := ((SurfaceDiagram.verticals X).mapLevel hf isLevelChange_time_reverse).toHom k
  hom_inv_id := toHom_comp_eq_id_of_loop k hf isLevelChange_time
    isLevelChange_time_reverse isLevelChange_loop_zero
    (fun s hs => (eventually_lt_nhds (show s < 4 / 3 by linarith [hs.2])).mono fun u hu => by
      show _ = SkeinCat.traced.time (2 * (u / 2)) + SkeinCat.traced.time (2 - 2 * (u / 2)) - 1
      rw [SkeinCat.traced.time_of_ge (s := 2 - 2 * (u / 2)) (by linarith), add_sub_cancel_right,
        show 2 * (u / 2) = u by ring])
    (fun s hs => (eventually_gt_nhds (show -(1 / 3) < s by linarith [hs.1])).mono fun u hu => by
      show _ = SkeinCat.traced.time (2 * ((1 + u) / 2)) +
        SkeinCat.traced.time (2 - 2 * ((1 + u) / 2)) - 1
      rw [SkeinCat.traced.time_of_ge (s := 2 * ((1 + u) / 2)) (by linarith), add_sub_cancel_left,
        show 2 - 2 * ((1 + u) / 2) = 1 - u by ring]) X
  inv_hom_id := toHom_comp_eq_id_of_loop k hf isLevelChange_time_reverse
    isLevelChange_time isLevelChange_loop_one
    (fun s hs => (eventually_lt_nhds (show s < 4 / 3 by linarith [hs.2])).mono fun u hu => by
      show _ = SkeinCat.traced.time (1 - 2 * (u / 2)) + SkeinCat.traced.time (2 * (u / 2) - 1)
      rw [SkeinCat.traced.time_of_le (s := 2 * (u / 2) - 1) (by linarith), add_zero,
        show 1 - 2 * (u / 2) = 1 - u by ring])
    (fun s hs => (eventually_gt_nhds (show -(1 / 3) < s by linarith [hs.1])).mono fun u hu => by
      show _ = SkeinCat.traced.time (1 - 2 * ((1 + u) / 2)) +
        SkeinCat.traced.time (2 * ((1 + u) / 2) - 1)
      rw [SkeinCat.traced.time_of_le (s := 1 - 2 * ((1 + u) / 2)) (by linarith), zero_add,
        show 2 * ((1 + u) / 2) - 1 = u by ring]) X

/-- **The traced isomorphisms are natural.** The image of a diagram under the first embedding at
every level, then the strands over its top, is the strands over its bottom, then the image under
the last embedding at every level. -/
theorem toHom_mapLevel_comp_track (T : SurfaceDiagram U A B) :
    (T.mapLevel hf (isLevelChange_const (left_mem_Icc.2 zero_le_one))).toHom k ≫
        (trackIso k hf B).hom =
      (trackIso k hf A).hom ≫
        (T.mapLevel hf (isLevelChange_const (right_mem_Icc.2 zero_le_one))).toHom k := by
  obtain ⟨c, φ, hL, h0, h1, hS⟩ :=
    T.exists_isStack_mapLevel_top hf (isLevelChange_const (left_mem_Icc.2 zero_le_one))
  obtain ⟨c', φ', hL', h0', h1', hS'⟩ :=
    T.exists_isStack_mapLevel_bottom hf (isLevelChange_const (right_mem_Icc.2 zero_le_one))
  exact ((toHom_comp_toHom k hS).trans
    (toHom_mapLevel_eq k T hf hL hL' (h0.trans h0'.symm) (h1.trans h1'.symm))).trans
    (toHom_comp_toHom k hS').symm

end SurfaceRibbonCat

end RibbonGraphB

end
