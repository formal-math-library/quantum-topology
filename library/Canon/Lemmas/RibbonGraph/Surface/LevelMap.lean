/-
Images of ribbon diagrams over a surface under maps that move each level by a map of surfaces.
-/
import Canon.Lemmas.RibbonGraph.Surface.Traced
import Canon.Lemmas.RibbonGraph.Surface.Motion

/-!
# Level-preserving images of diagrams

Let `f t`, `t ∈ [0, 1]`, be a smooth family of orientation-preserving embeddings of an open set
`U` of a surface `M` into an open set `V` of a surface `N`. For a time `c` and an increasing
height `φ` the map `(p, h) ↦ (f (c h) p, φ h)` carries a diagram over `U` to a diagram over `V`.
With a constant time and the identity height this is the image of the diagram under an embedding
times the identity of the line; with the time of the traced tangle it makes vertical ribbons
into the strands traced by the family.

## Main definitions

* `RibbonGraphB.IsEmbeddingIsotopy`: a smooth family of embeddings of an open set of a surface.
* `RibbonGraphB.levelMap`: the map `(p, h) ↦ (f (c h) p, φ h)`.
* `RibbonGraphB.IsLevelChange`: the conditions on the time and the height.
* `RibbonGraphB.SurfaceDiagram.mapLevel`: the image of a diagram.

## Main statements

* `RibbonGraphB.spaceMapCLM_levelMap_horizontal`, `RibbonGraphB.det3_spaceMapCLM_levelMap`: the
  differential of the map.
* `RibbonGraphB.SurfaceDiagram.figure_mapLevel`: the figure of the image.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- The maps `f t`, `t ∈ [0, 1]`, form a smooth family of orientation-preserving embeddings of
the open set `U` into the open set `V`. -/
structure IsEmbeddingIsotopy (f : ℝ → M → N) (U : Opens M) (V : Opens N) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    (fun z : ℝ × M => f z.1 z.2)
  mapsTo : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, f t p ∈ V
  injOn : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (f t) U
  det_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det

/-- The image of a boundary over `U` under the embedding at the time `t`. -/
abbrev IsEmbeddingIsotopy.image {C : Type u} {f : ℝ → M → N} {U : Opens M} {V : Opens N}
    (hf : IsEmbeddingIsotopy f U V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C :=
  X.map (f t) V (hf.mapsTo t ht) (hf.injOn t ht)
    fun p hp => injective_of_det_pos (hf.det_pos t ht p hp)

/-- Each embedding of the family is smooth. -/
theorem IsEmbeddingIsotopy.contMDiff_apply {f : ℝ → M → N} {U : Opens M} {V : Opens N}
    (hf : IsEmbeddingIsotopy f U V) (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (f t) :=
  hf.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The map `(p, h) ↦ (f (c h) p, φ h)`: the level `h` is moved by `f (c h)` to the level
`φ h`. -/
def levelMap (f : ℝ → M → N) (c φ : ℝ → ℝ) (q : M × ℝ) : N × ℝ :=
  (f (c q.2) q.1, φ q.2)

/-- For a smooth family, time and height the map is smooth. -/
theorem contMDiff_levelMap {f : ℝ → M → N} {c φ : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hc : ContDiff ℝ ∞ c) (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (levelMap f c φ) :=
  (hf.comp ((hc.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
    (hφ.contMDiff.comp contMDiff_snd)

/-- The differential of the height of the map. -/
theorem spaceMapCLM_levelMap_height {f : ℝ → M → N} {c φ : ℝ → ℝ} {q : M × ℝ}
    (hφ : DifferentiableAt ℝ φ q.2) (v : ℝ × ℝ × ℝ) :
    (spaceMapCLM (levelMap f c φ) q v).2.2 = deriv φ q.2 * v.2.2 := by
  have h := HasMFDerivAt.comp (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) q
    hφ.hasDerivAt.hasFDerivAt.hasMFDerivAt (hasMFDerivAt_snd q)
  show (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (φ ∘ Prod.snd) q
    ((v.1, v.2.1), v.2.2) : ℝ) = _
  rw [h.mfderiv]
  show v.2.2 • deriv φ q.2 = _
  rw [smul_eq_mul, mul_comm]

/-- Horizontal vectors are moved by the differential of the embedding of their level. -/
theorem spaceMapCLM_levelMap_horizontal {f : ℝ → M → N} {c φ : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hc : ContDiff ℝ ∞ c) (hφ : ContDiff ℝ ∞ φ) (q : M × ℝ) (a b : ℝ) :
    spaceMapCLM (levelMap f c φ) q (a, b, 0) = mapDeriv (f (c q.2)) q.1 (a, b, 0) := by
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : M × ℝ => (levelMap f c φ y).1) q :=
    ((contMDiff_levelMap hf hc hφ).mdifferentiableAt (by simp)).fst
  have key := mfderiv_prod_eq_add_apply (v := (((a, b), (0 : ℝ)) : (ℝ × ℝ) × ℝ)) hd
  have h0 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ => (levelMap f c φ (q.1, z)).1) q.2)
      (0 : ℝ) = 0 := map_zero _
  have h1 := key.trans ((congrArg (_ + ·) h0).trans (add_zero _))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg (fun w : ℝ × ℝ => w.1) h1 :)
  · exact (congrArg (fun w : ℝ × ℝ => w.2) h1 :)
  · rw [spaceMapCLM_levelMap_height (hφ.differentiable (by simp) _)]
    exact mul_zero _

/-- The orientation of space is kept as much as those of the surface and of the line. -/
theorem det3_spaceMapCLM_levelMap {f : ℝ → M → N} {c φ : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hc : ContDiff ℝ ∞ c) (hφ : ContDiff ℝ ∞ φ) (q : M × ℝ) :
    det3 (spaceMapCLM (levelMap f c φ) q (1, 0, 0)) (spaceMapCLM (levelMap f c φ) q (0, 1, 0))
        (spaceMapCLM (levelMap f c φ) q (0, 0, 1)) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f (c q.2)) q.1 : ℝ × ℝ →L[ℝ] ℝ × ℝ).det *
        deriv φ q.2 := by
  have h3 := spaceMapCLM_levelMap_height (f := f) (c := c) (q := q)
    (hφ.differentiable (by simp) _) (0, 0, 1)
  have key : ∀ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (w : ℝ × ℝ × ℝ),
      det3 (liftPlane L (1, 0, 0)) (liftPlane L (0, 1, 0)) w = L.det * w.2.2 := by
    intro L w
    rw [det_plane]
    simp only [det3, liftPlane_apply]
    ring
  rw [spaceMapCLM_levelMap_horizontal hf hc hφ, spaceMapCLM_levelMap_horizontal hf hc hφ]
  exact (key _ _).trans (congrArg (_ * ·) (h3.trans (mul_one _)))

/-- The conditions on a time `c` and a height `φ` under which `(p, h) ↦ (f (c h) p, φ h)` carries
diagrams to diagrams: the height increases from `0` to `1`, the time lies in `[0, 1]`, and it is
`t₀` near the bottom and `t₁` near the top. -/
structure IsLevelChange (c φ : ℝ → ℝ) (t₀ t₁ : ℝ) : Prop where
  contDiff_time : ContDiff ℝ ∞ c
  contDiff_height : ContDiff ℝ ∞ φ
  time_mem : ∀ h, c h ∈ Icc (0 : ℝ) 1
  deriv_height_pos : ∀ h, 0 < deriv φ h
  height_zero : φ 0 = 0
  height_one : φ 1 = 1
  time_bottom : ∀ᶠ h in 𝓝 0, c h = t₀
  time_top : ∀ᶠ h in 𝓝 1, c h = t₁

namespace IsLevelChange

variable {c φ : ℝ → ℝ} {t₀ t₁ : ℝ} (hL : IsLevelChange c φ t₀ t₁)

include hL

theorem bottom_mem : t₀ ∈ Icc (0 : ℝ) 1 :=
  hL.time_bottom.self_of_nhds ▸ hL.time_mem 0

theorem top_mem : t₁ ∈ Icc (0 : ℝ) 1 :=
  hL.time_top.self_of_nhds ▸ hL.time_mem 1

theorem strictMono_height : StrictMono φ :=
  strictMono_of_deriv_pos hL.deriv_height_pos

theorem height_mem_Ioo {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : φ h ∈ Ioo (0 : ℝ) 1 :=
  ⟨hL.height_zero ▸ hL.strictMono_height hh.1, hL.height_one ▸ hL.strictMono_height hh.2⟩

theorem height_level (top : Bool) : φ (level top) = level top := by
  cases top
  · exact hL.height_zero
  · exact hL.height_one

end IsLevelChange

/-- The time stands still and so does the height. -/
theorem isLevelChange_const {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLevelChange (fun _ => t) id t t where
  contDiff_time := contDiff_const
  contDiff_height := contDiff_id
  time_mem _ := ht
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := Filter.Eventually.of_forall fun _ => rfl
  time_top := Filter.Eventually.of_forall fun _ => rfl

/-- The time of the traced tangle runs from `0` to `1`. -/
theorem isLevelChange_time : IsLevelChange SkeinCat.traced.time id 0 1 where
  contDiff_time := SkeinCat.traced.contDiff_time
  contDiff_height := contDiff_id
  time_mem := SkeinCat.traced.time_mem_Icc
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono
    fun h hh => SkeinCat.traced.time_of_le hh.le
  time_top := (eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono
    fun h hh => SkeinCat.traced.time_of_ge hh.le

/-- The time of the traced tangle, run backwards, runs from `1` to `0`. -/
theorem isLevelChange_time_reverse :
    IsLevelChange (fun h => SkeinCat.traced.time (1 - h)) id 1 0 where
  contDiff_time := SkeinCat.traced.contDiff_time.comp (contDiff_const.sub contDiff_id)
  contDiff_height := contDiff_id
  time_mem _ := SkeinCat.traced.time_mem_Icc _
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono
    fun h hh => SkeinCat.traced.time_of_ge (by linarith)
  time_top := (eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono
    fun h hh => SkeinCat.traced.time_of_le (by linarith)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] {U : Opens M} {V : Opens N} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] in
/-- The points of a diagram lie at heights in `[0, 1]`. -/
theorem snd_mem_Icc_of_mem_support (S : SurfaceDiagram U A B) {x : M × ℝ}
    (hx : x ∈ S.support) : x.2 ∈ Icc (0 : ℝ) 1 := by
  rcases S.mem_inside_or_mem_face hx with h | ⟨top, a, ha, rfl⟩
  · exact Ioo_subset_Icc_self h.2
  · exact level_mem_Icc top

variable {f : ℝ → M → N} {c φ : ℝ → ℝ} {t₀ t₁ : ℝ}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] in
/-- Over `U` the map is injective. -/
theorem injOn_levelMap (hf : IsEmbeddingIsotopy f U V) (hL : IsLevelChange c φ t₀ t₁) :
    InjOn (levelMap f c φ) ((U : Set M) ×ˢ univ) := by
  intro q hq q' hq' h
  have h2 : q.2 = q'.2 := hL.strictMono_height.injective (congrArg Prod.snd h :)
  have h1 : f (c q.2) q.1 = f (c q'.2) q'.1 := (congrArg Prod.fst h :)
  rw [← h2] at h1
  exact Prod.ext (hf.injOn _ (hL.time_mem _) hq.1 hq'.1 h1) h2

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] in
/-- Over `U` the map keeps the orientation of space. -/
theorem det3_levelMap_pos (hf : IsEmbeddingIsotopy f U V) (hL : IsLevelChange c φ t₀ t₁)
    {q : M × ℝ} (hq : q.1 ∈ U) :
    0 < det3 (spaceMapCLM (levelMap f c φ) q (1, 0, 0))
      (spaceMapCLM (levelMap f c φ) q (0, 1, 0)) (spaceMapCLM (levelMap f c φ) q (0, 0, 1)) := by
  rw [det3_spaceMapCLM_levelMap hf.contMDiff hL.contDiff_time hL.contDiff_height]
  exact mul_pos (hf.det_pos _ (hL.time_mem _) _ hq) (hL.deriv_height_pos _)

/-- The image of a diagram over `U` under `(p, h) ↦ (f (c h) p, φ h)`: a diagram over `V` from
the image of the bottom at the first time to the image of the top at the last. -/
def mapLevel (S : SurfaceDiagram U A B) (hf : IsEmbeddingIsotopy f U V)
    (hL : IsLevelChange c φ t₀ t₁) :
    SurfaceDiagram V (hf.image hL.bottom_mem A) (hf.image hL.top_mem B) :=
  S.mapAcross (hf.image hL.bottom_mem A) (hf.image hL.top_mem B)
    (contMDiff_levelMap hf.contMDiff hL.contDiff_time hL.contDiff_height)
    ((injOn_levelMap hf hL).mono fun q hq =>
      show q ∈ (U : Set M) ×ˢ (univ : Set ℝ) from ⟨S.fst_mem_of_mem_support hq, mem_univ _⟩)
    (fun q _ h1 h2 => ⟨hf.mapsTo _ (hL.time_mem _) _ h1, hL.height_mem_Ioo h2⟩)
    (by
      have key : ∀ top, ∀ a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool,
          ∀ t, (∀ᶠ h in 𝓝 (level top), c h = t) →
          levelMap f c φ (a.1.proj, level top) =
              ((tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) a.1).proj, level top) ∧
            ∀ᶠ h in 𝓝 (level top), (levelMap f c φ (a.1.proj, h)).1 =
                (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) a.1).proj ∧
              spaceMapCLM (levelMap f c φ) (a.1.proj, h)
                  ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) =
                (((tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) a.1).snd : ℝ × ℝ).1,
                  ((tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) a.1).snd : ℝ × ℝ).2, 0) := by
        intro top a t ht
        refine ⟨Prod.ext ?_ (hL.height_level top), ?_⟩
        · show f (c (level top)) a.1.proj = f t a.1.proj
          rw [ht.self_of_nhds]
        · filter_upwards [ht] with h hh
          refine ⟨?_, ?_⟩
          · show f (c h) a.1.proj = f t a.1.proj
            rw [hh]
          · rw [spaceMapCLM_levelMap_horizontal hf.contMDiff hL.contDiff_time hL.contDiff_height]
            show mapDeriv (f (c h)) a.1.proj _ = _
            rw [hh]
            rfl
      intro top a ha
      cases top
      · exact ⟨_, ⟨a, ha, rfl⟩, rfl, key false a t₀ hL.time_bottom⟩
      · exact ⟨_, ⟨a, ha, rfl⟩, rfl, key true a t₁ hL.time_top⟩)
    (by
      intro top a' ha'
      cases top
      · obtain ⟨a, ha, rfl⟩ := ha'
        refine ⟨a, ha, Prod.ext ?_ hL.height_zero⟩
        show f (c 0) a.1.proj = f t₀ a.1.proj
        rw [hL.time_bottom.self_of_nhds]
      · obtain ⟨a, ha, rfl⟩ := ha'
        refine ⟨a, ha, Prod.ext ?_ hL.height_one⟩
        show f (c 1) a.1.proj = f t₁ a.1.proj
        rw [hL.time_top.self_of_nhds])
    (fun q hq => injective_of_det3_pos _ (det3_levelMap_pos hf hL (S.fst_mem_of_mem_support hq)))
    (fun c₀ q hq => det3_levelMap_pos hf hL (S.plaque_mem c₀ q hq).1)
    (fun c₀ q hq => by
      rw [spaceMapCLM_levelMap_height (hL.contDiff_height.differentiable (by simp) _)]
      exact mul_pos (hL.deriv_height_pos _) (S.plaque_upward c₀ q hq))

/-- The figure of the image is the image of the figure. -/
theorem figure_mapLevel (S : SurfaceDiagram U A B) (hf : IsEmbeddingIsotopy f U V)
    (hL : IsLevelChange c φ t₀ t₁) :
    (S.mapLevel hf hL).figure = S.figure.across (levelMap f c φ) :=
  S.figure_mapAcross _

end SurfaceDiagram

end RibbonGraphB

end
