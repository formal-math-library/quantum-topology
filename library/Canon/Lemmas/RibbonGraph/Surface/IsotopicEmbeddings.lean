/-
Isotopic embeddings of surfaces induce isomorphic functors of skein categories, as in Cooke,
Excision of skein categories and factorisation homology, Section 2.
-/
import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Lemmas.RibbonGraph.Surface.LevelMotion
import Canon.Lemmas.RibbonGraph.Surface.LevelStack

/-!
# Isotopic embeddings induce isomorphic functors

For a smooth isotopy `f t`, `t ∈ [0, 1]`, of orientation-preserving embeddings of an open set
`U` of a surface into an open set `V`, the strands traced on the points of an object form an
isomorphism from its image under `f 0` to its image under `f 1`. It is natural: the image of a
diagram under `f 0`, then the strands over its top, is isotopic to the strands over its bottom,
then the image under `f 1`. So the functors induced by `f 0` and `f 1` are isomorphic.

## Main definitions

* `RibbonGraphB.SurfaceRibbonCat.trackIso`, `RibbonGraphB.SkeinCat.trackIso`: the isomorphisms
  traced on an object.
* `RibbonGraphB.SkeinCat.inducedIsoOfIsotopy`: the natural isomorphism of the induced functors.

## Main statements

* `RibbonGraphB.SurfaceRibbonCat.toHom_mapLevel_comp_track`,
  `RibbonGraphB.SkeinCat.homMk_map_comp_track`: naturality on diagrams.
* `RibbonGraphB.SkeinCat.inducedIsoOfIsotopy_hom_app`: the components are the traced strands.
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

variable [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hf : IsEmbeddingIsotopy f U V)

namespace SkeinCat

/-- The image of a diagram under the map that moves every level by one embedding gives the
morphism of its image under the embedding. -/
theorem homMk_mapLevel_const {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (T : SurfaceDiagram U A B) :
    homMk k θ (T.mapLevel hf (isLevelChange_const ht)) =
      homMk k θ (T.map (f t) V (hf.contMDiff_apply t) (hf.mapsTo t ht) (hf.injOn t ht)
        (hf.det_pos t ht)) := by
  refine (homMk_eq_of_figure_eq k θ ?_).symm
  rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.figure_map,
    SurfaceFigure.map_eq_across _ fun p => (hf.contMDiff_apply t).mdifferentiableAt (by simp)]

omit [T2Space N] in
/-- Strands that stand still are the identity. -/
theorem homMk_mapLevel_const_verticals {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    homMk k θ ((SurfaceDiagram.verticals X).mapLevel hf (isLevelChange_const ht)) =
      𝟙 (obj k θ (hf.image ht X)) :=
  (congrArg (proj k θ V).map
    (SurfaceRibbonCat.toHom_mapLevel_const_verticals k hf ht X)).trans ((proj k θ V).map_id _)

/-- The isomorphism that an isotopy of embeddings traces on an object, from its image under the
first embedding to its image under the last. -/
def trackIso (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    obj k θ (hf.image (left_mem_Icc.2 zero_le_one) X) ≅
      obj k θ (hf.image (right_mem_Icc.2 zero_le_one) X) where
  hom := homMk k θ ((SurfaceDiagram.verticals X).mapLevel hf isLevelChange_time)
  inv := homMk k θ ((SurfaceDiagram.verticals X).mapLevel hf isLevelChange_time_reverse)
  hom_inv_id := ((proj k θ V).mapIso (SurfaceRibbonCat.trackIso k hf X)).hom_inv_id
  inv_hom_id := ((proj k θ V).mapIso (SurfaceRibbonCat.trackIso k hf X)).inv_hom_id

/-- **The traced isomorphisms are natural.** The image of a diagram under the first embedding,
then the strands over its top, is the strands over its bottom, then the image of the diagram
under the last embedding. -/
theorem homMk_map_comp_track (T : SurfaceDiagram U A B) :
    homMk k θ (T.map (f 0) V (hf.contMDiff_apply 0) (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one))
        (hf.injOn 0 (left_mem_Icc.2 zero_le_one)) (hf.det_pos 0 (left_mem_Icc.2 zero_le_one))) ≫
      (trackIso k θ hf B).hom =
    (trackIso k θ hf A).hom ≫
      homMk k θ (T.map (f 1) V (hf.contMDiff_apply 1) (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one))
        (hf.injOn 1 (right_mem_Icc.2 zero_le_one))
        (hf.det_pos 1 (right_mem_Icc.2 zero_le_one))) := by
  rw [← homMk_mapLevel_const k θ hf (left_mem_Icc.2 zero_le_one),
    ← homMk_mapLevel_const k θ hf (right_mem_Icc.2 zero_le_one)]
  exact ((proj k θ V).map_comp _ _).symm.trans ((congrArg (proj k θ V).map
    (SurfaceRibbonCat.toHom_mapLevel_comp_track k hf T)).trans ((proj k θ V).map_comp _ _))

variable (hinj₀ : Function.Injective (f 0)) (hinj₁ : Function.Injective (f 1))
  (hdet₀ : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f 0) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
  (hdet₁ : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f 1) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

/-- The component at an object of the isomorphism of the functors induced by the ends of an
isotopy: the traced isomorphism between the images of the object. -/
def inducedIsoApp (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (induced k θ (f 0) (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one)) hinj₀.injOn
        fun p _ => hdet₀ p).obj (obj k θ X) ≅
      (induced k θ (f 1) (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one)) hinj₁.injOn
        fun p _ => hdet₁ p).obj (obj k θ X) :=
  eqToIso (induced_obj k θ (f 0) (hf.contMDiff_apply 0) hinj₀ hdet₀
      (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one)) X) ≪≫ trackIso k θ hf X ≪≫
    eqToIso (induced_obj k θ (f 1) (hf.contMDiff_apply 1) hinj₁ hdet₁
      (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one)) X).symm

/-- The components are natural on the morphisms of diagrams. -/
theorem inducedIsoApp_naturality (T : SurfaceDiagram U A B) :
    (induced k θ (f 0) (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one)) hinj₀.injOn
        fun p _ => hdet₀ p).map (homMk k θ T) ≫
      (inducedIsoApp k θ hf hinj₀ hinj₁ hdet₀ hdet₁ B).hom =
    (inducedIsoApp k θ hf hinj₀ hinj₁ hdet₀ hdet₁ A).hom ≫
      (induced k θ (f 1) (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one)) hinj₁.injOn
        fun p _ => hdet₁ p).map (homMk k θ T) := by
  rw [(conj_eqToHom_iff_heq _ _
      (induced_obj k θ (f 0) (hf.contMDiff_apply 0) hinj₀ hdet₀ _ A)
      (induced_obj k θ (f 0) (hf.contMDiff_apply 0) hinj₀ hdet₀ _ B)).2
      (induced_map_homMk k θ (f 0) (hf.contMDiff_apply 0) hinj₀ hdet₀ _ T),
    (conj_eqToHom_iff_heq _ _
      (induced_obj k θ (f 1) (hf.contMDiff_apply 1) hinj₁ hdet₁ _ A)
      (induced_obj k θ (f 1) (hf.contMDiff_apply 1) hinj₁ hdet₁ _ B)).2
      (induced_map_homMk k θ (f 1) (hf.contMDiff_apply 1) hinj₁ hdet₁ _ T)]
  simp only [inducedIsoApp, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  refine congrArg (CategoryStruct.comp _) ?_
  exact (reassoc_of% homMk_map_comp_track k θ hf T) _

/-- **Isotopic embeddings induce isomorphic functors of skein categories.** -/
def inducedIsoOfIsotopy :
    induced k θ (C := C) (f 0) (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one)) hinj₀.injOn
        (fun p _ => hdet₀ p) ≅
      induced k θ (f 1) (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one)) hinj₁.injOn
        fun p _ => hdet₁ p :=
  NatIso.ofComponents (fun P => inducedIsoApp k θ hf hinj₀ hinj₁ hdet₀ hdet₁ P.as.as)
    fun {P Q} g => by
      have := induced_additive k θ (f 0) (C := C) (hf.contMDiff_apply 0) hinj₀ hdet₀
        (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one))
      have := induced_additive k θ (f 1) (C := C) (hf.contMDiff_apply 1) hinj₁ hdet₁
        (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one))
      induction g using hom_induction with
      | id P => simp
      | comp_homMk g T ih =>
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← reassoc_of% ih]
        refine congrArg (CategoryStruct.comp _) ?_
        exact inducedIsoApp_naturality k θ hf hinj₀ hinj₁ hdet₀ hdet₁ T
      | zero P Q => simp
      | add g g' hg hg' =>
        simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hg, hg']
      | smul a g hg =>
        rw [induced_map_smul k θ (f 0) (hf.contMDiff_apply 0) hinj₀ hdet₀
            (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one)),
          induced_map_smul k θ (f 1) (hf.contMDiff_apply 1) hinj₁ hdet₁
            (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one)), Linear.smul_comp, hg, Linear.comp_smul]

/-- The components of the isomorphism are the traced isomorphisms. -/
theorem inducedIsoOfIsotopy_hom_app (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (inducedIsoOfIsotopy k θ hf hinj₀ hinj₁ hdet₀ hdet₁).hom.app (obj k θ X) =
      eqToHom (induced_obj k θ (f 0) (hf.contMDiff_apply 0) hinj₀ hdet₀
          (hf.mapsTo 0 (left_mem_Icc.2 zero_le_one)) X) ≫ (trackIso k θ hf X).hom ≫
        eqToHom (induced_obj k θ (f 1) (hf.contMDiff_apply 1) hinj₁ hdet₁
          (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one)) X).symm :=
  rfl

end SkeinCat

end RibbonGraphB

end
