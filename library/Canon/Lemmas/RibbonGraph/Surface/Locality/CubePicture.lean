/-
Families of diagrams with given parts in a cube and one part outside it, for the locality of skein
categories in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.CubeMap
import Canon.Lemmas.RibbonGraph.Surface.Motion
import Canon.Lemmas.RibbonGraph.Surface.Slicing.SlabCurves
import Canon.Lemmas.RibbonGraph.Surface.Generic.Push
import Canon.Lemmas.RibbonGraph.Surface.StackSupport

/-!
# Pictures in a cube

A family of diagrams is pictured in a cube by figures in space when each diagram meets the cube in
the image of its figure and all the diagrams agree outside the cube. Injective maps of space and
cuts to larger bands keep this shape, with the cube moved along.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.IsCubePicture`

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.of_figure`
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.plaque_cases`
* `RibbonGraphB.SurfaceDiagram.exists_isomorphic_of_compactMotion`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {U W : Opens M}

section Figures

variable [Category.{v} C]

/-- An injective map commutes with taking the part of a figure in a set. -/
theorem SurfaceFigure.inside_mapSpace {Θ : M × ℝ → M × ℝ} (hΘ : Injective Θ)
    (T : SurfaceFigure M C) (K : Set (M × ℝ)) :
    (T.mapSpace Θ).inside (Θ '' K) = (T.inside K).mapSpace Θ := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, hi⟩
      exact ⟨x, ⟨hx, hΘ.mem_set_image.1 hi⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hi⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, mem_image_of_mem Θ hi⟩
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, hi⟩
      exact ⟨x, ⟨hx, _, ⟨q, rfl⟩, hΘ.mem_set_image.1 hi⟩, rfl⟩
    · rintro ⟨x, ⟨hx, _, ⟨q, rfl⟩, hi⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, mem_image_of_mem Θ hi⟩

/-- An injective map commutes with taking the part of a figure away from a set. -/
theorem SurfaceFigure.outside_mapSpace {Θ : M × ℝ → M × ℝ} (hΘ : Injective Θ)
    (T : SurfaceFigure M C) (K : Set (M × ℝ)) :
    (T.mapSpace Θ).outside (Θ '' K) = (T.outside K).mapSpace Θ := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, hi⟩
      exact ⟨x, ⟨hx, fun h => hi (mem_image_of_mem Θ h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hi⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h => hi (hΘ.mem_set_image.1 h)⟩
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, hi⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [range_comp, disjoint_image_iff hΘ] at hi
      exact hi
    · rintro ⟨x, ⟨hx, hi⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rw [range_comp, disjoint_image_iff hΘ]
      exact hi

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- Taking the part in a set and then in a smaller one is taking the part in the smaller one. -/
theorem SurfaceFigure.inside_inside_of_subset (T : SurfaceFigure M C)
    {K L : Set (M × ℝ)} (h : K ⊆ L) : (T.inside L).inside K = T.inside K :=
  Prod.ext (Set.ext fun _ => ⟨fun z => ⟨z.1.1, z.2⟩, fun z => ⟨⟨z.1, h z.2⟩, z.2⟩⟩)
    (Set.ext fun _ => ⟨fun w => ⟨w.1.1, w.2⟩,
      fun w => ⟨⟨w.1, w.2.mono (inter_subset_inter_right _ h)⟩, w.2⟩⟩)

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- Taking the part in one set commutes with taking the part away from another. -/
theorem SurfaceFigure.outside_inside (T : SurfaceFigure M C) (K L : Set (M × ℝ)) :
    (T.inside L).outside K = (T.outside K).inside L :=
  Prod.ext (Set.ext fun _ => ⟨fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩, fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩⟩)
    (Set.ext fun _ => ⟨fun w => ⟨⟨w.1.1, w.2⟩, w.1.2⟩, fun w => ⟨⟨w.1.1, w.2⟩, w.1.2⟩⟩)

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- The whole space takes the whole figure. -/
theorem SurfaceFigure.inside_univ (T : SurfaceFigure M C) : T.inside univ = T :=
  Prod.ext (sep_eq_self_iff_mem_true.2 fun _ _ => mem_univ _)
    (sep_eq_self_iff_mem_true.2 fun _ _ =>
      ⟨_, ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, rfl⟩, mem_univ _⟩)

/-- The image of a pushed figure is pushed by the composite. -/
theorem Figure.mapSpace_push {ε : ℝ × ℝ × ℝ → M × ℝ} {Θ : M × ℝ → M × ℝ}
    (hε : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ε)
    (hΘ : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ)
    (F : Figure C) : (F.push ε).mapSpace Θ = F.push (Θ ∘ ε) := by
  have hd : ∀ x v, spaceDeriv (Θ ∘ ε) x v = spaceMapDeriv Θ (ε x) (spaceDeriv ε x v) :=
    fun x v => spaceDeriv_comp_space (hΘ _) (hε x) v
  refine Prod.ext ?_ ?_
  · simp only [SurfaceFigure.mapSpace, Figure.push, image_image, hd, Function.comp_apply]
  · simp only [SurfaceFigure.mapSpace, Figure.push, image_image]
    rfl

end Figures

/-- An embedded cube moved by a map that is smooth, injective and orientation preserving on it. -/
theorem IsSurfaceCube.comp_space {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : IsSurfaceCube U ε) {Θ : M × ℝ → M × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : InjOn Θ (ε '' Icc 0 1))
    (hdet : ∀ y ∈ ε '' Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (spaceMapDeriv Θ y (1, 0, 0))
      (spaceMapDeriv Θ y (0, 1, 0)) (spaceMapDeriv Θ y (0, 0, 1)))
    (hmem : ∀ y ∈ ε '' Icc (0 : ℝ × ℝ × ℝ) 1, (Θ y).1 ∈ W ∧ (Θ y).2 ∈ Icc (0 : ℝ) 1) :
    IsSurfaceCube W (Θ ∘ ε) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (Θ ∘ ε) :=
    hΘ.comp hε.contMDiff
  refine ⟨contMDiff_fst.comp hs, contMDiff_iff_contDiff.1 (contMDiff_snd.comp hs),
    fun x hx y hy e => hε.2.2.1 hx hy (hinj (mem_image_of_mem ε hx) (mem_image_of_mem ε hy) e),
    fun x hx => ⟨(hmem _ (mem_image_of_mem ε hx)).1, (hmem _ (mem_image_of_mem ε hx)).2, ?_⟩⟩
  have hd : ∀ v, spaceDeriv (Θ ∘ ε) x v = spaceMapCLM Θ (ε x) (spaceDeriv ε x v) := fun v =>
    spaceDeriv_comp_space (hΘ.mdifferentiableAt (by simp))
      (hε.contMDiff.mdifferentiableAt (by simp)) v
  rw [hd, hd, hd, det3_map]
  exact mul_pos (hdet _ (mem_image_of_mem ε hx)) (hε.2.2.2 x hx).2.2

namespace SurfaceDiagram

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ}

/-- The diagrams `T i` are pictured in the cube `ε` by the figures `F i`: each meets the cube in
the image of its figure, and they agree outside the cube. -/
structure IsCubePicture (ε : ℝ × ℝ × ℝ → M × ℝ) (F : Fin n → Figure C)
    (T : Fin n → SurfaceDiagram U X Y) : Prop where
  cube : IsSurfaceCube U ε
  inside_eq : ∀ i, (T i).figure.inside (ε '' Icc 0 1) = (F i).push ε
  outside_eq : ∀ i j,
    (T i).figure.outside (ε '' Icc 0 1) = (T j).figure.outside (ε '' Icc 0 1)

variable {ε : ℝ × ℝ × ℝ → M × ℝ} {F : Fin n → Figure C} {T : Fin n → SurfaceDiagram U X Y}

/-- **Moving a picture.** Diagrams with the figures of the images of the parts in a set around
the cube under an injective map are pictured in the moved cube. -/
theorem IsCubePicture.of_figure (h : IsCubePicture ε F T) {Θ : M × ℝ → M × ℝ}
    (hΘ : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ)
    (hinj : Injective Θ) {L : Set (M × ℝ)} (hL : ε '' Icc 0 1 ⊆ L)
    (hcube : IsSurfaceCube W (Θ ∘ ε)) {X' Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
    {T' : Fin n → SurfaceDiagram W X' Y'}
    (hT' : ∀ i, (T' i).figure = ((T i).figure.inside L).mapSpace Θ) :
    IsCubePicture (Θ ∘ ε) F T' where
  cube := hcube
  inside_eq i := by
    rw [hT' i, image_comp, SurfaceFigure.inside_mapSpace hinj,
      SurfaceFigure.inside_inside_of_subset _ hL, h.inside_eq i]
    exact Figure.mapSpace_push (h.cube.contMDiff.mdifferentiable (by simp)) hΘ (F i)
  outside_eq i j := by
    rw [hT' i, hT' j, image_comp, SurfaceFigure.outside_mapSpace hinj,
      SurfaceFigure.outside_mapSpace hinj, SurfaceFigure.outside_inside,
      SurfaceFigure.outside_inside, h.outside_eq i j]

/-- A square of a picture lies in the open cube or misses the cube, and in the second case it is
a square of each of the diagrams. -/
theorem IsCubePicture.plaque_cases (h : IsCubePicture ε F T)
    (hF : ∀ i, ∀ w ∈ (F i).2, ∀ q, w.1 q ∈ openCube) (i : Fin n)
    (c : Fin (T i).graph.coupons) :
    (∀ q ∈ unitSquare, (T i).plaque c q ∈ ε '' openCube) ∨
      ((unitSquare.domRestrict ((T i).plaque c), Arrow.mk ((T i).colouring.coupon c)) ∈
          ((T i).figure.outside (ε '' Icc 0 1)).2 ∧
        ∀ q ∈ unitSquare, (T i).plaque c q ∉ ε '' Icc 0 1) := by
  set w : (unitSquare → M × ℝ) × Arrow C :=
    (unitSquare.domRestrict ((T i).plaque c), Arrow.mk ((T i).colouring.coupon c)) with hw
  have hwT : w ∈ (T i).figure.2 := ⟨c, rfl⟩
  by_cases hm : (range w.1 ∩ ε '' Icc 0 1).Nonempty
  · have hin : w ∈ ((T i).figure.inside (ε '' Icc 0 1)).2 := ⟨hwT, hm⟩
    rw [h.inside_eq i] at hin
    obtain ⟨v, hv, hve⟩ := hin
    refine Or.inl fun q hq => ⟨v.1 ⟨q, hq⟩, hF i v hv _, ?_⟩
    exact congrFun (congrArg Prod.fst hve) ⟨q, hq⟩
  · exact Or.inr ⟨⟨hwT, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hm)⟩,
      fun q hq hqK => hm ⟨_, ⟨⟨q, hq⟩, rfl⟩, hqK⟩⟩

variable [T2Space M]

/-- A motion with compact support inside, injective, keeping the orientation and the coupons
upward, ends in an isomorphic diagram. -/
theorem exists_isomorphic_of_compactMotion (S : SurfaceDiagram U X Y) {G : ℝ → M × ℝ → M × ℝ}
    {K : Set (M × ℝ)}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => G z.1 z.2))
    (hKc : IsCompact K) (hK : K ⊆ (U : Set M) ×ˢ Ioo 0 1) (h0 : ∀ x, G 0 x = x)
    (hid : ∀ t, ∀ x ∉ K, G t x = x) (hinj : ∀ t, Injective (G t))
    (hdet : ∀ t x, 0 < det3 (spaceMapDeriv (G t) x (1, 0, 0)) (spaceMapDeriv (G t) x (0, 1, 0))
      (spaceMapDeriv (G t) x (0, 0, 1)))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (spaceMapDeriv (G t) (S.plaque c q) (spaceDeriv (S.plaque c) q (0, 1))).2.2) :
    ∃ E : SurfaceDiagram U X Y, S.SpaceIsotopic E ∧ E.figure = S.figure.mapSpace (G 1) := by
  refine S.exists_isomorphic_of_motion isOpen_univ (subset_univ _) hG.contMDiffOn
    (fun x _ => h0 x) (fun t _ => (hinj t).injOn) (fun t _ x _ => hdet t x) hup
    (fun t _ x _ h1 h2 => ?_) (fun top a _ => ?_)
  · by_cases hx : x ∈ K
    · exact hK (by_contra fun h => h ((hinj t (hid t _ h)).symm ▸ hx))
    · rw [hid t x hx]
      exact ⟨h1, h2⟩
  · refine (hKc.isClosed.isOpen_compl.eventually_mem fun h => ?_).mono fun x hx t => hid t x hx
    exact level_notMem_openUnit top (hK h).2

end SurfaceDiagram

end RibbonGraphB

end
