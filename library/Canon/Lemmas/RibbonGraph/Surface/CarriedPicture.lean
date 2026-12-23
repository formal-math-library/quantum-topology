/-
Pictures in a cube carried into a smaller cube by a map supported in the open cube, for Cooke,
Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.CubeValues
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture

/-!
# Carrying a picture into a smaller cube

Let a map of space, the identity outside a compact part of the open cube, agree on a picture in a
cube with a map `L` of the cube into itself, as far as the image under `L` of the cube is
concerned, and let the points of the picture that it leaves outside that image be shared by all
the parts. Carried by the cube, it moves the diagrams of the picture to diagrams with the same
picture in the cube composed with `L`, and the coupons outside stay.

## Main statements

* `RibbonGraphB.IsSurfaceCube.comp_model`: an embedded cube composed with a map of the cube.
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.of_carried`: the carried picture.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {U : Opens M} {ε : ℝ × ℝ × ℝ → M × ℝ}

/-- An embedded cube composed with a smooth injective orientation preserving map of the cube into
itself is an embedded cube. -/
theorem IsSurfaceCube.comp_model (hε : IsSurfaceCube U ε) {L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hLs : ContDiff ℝ ∞ L) (hinj : InjOn L (Icc 0 1)) (hL : MapsTo L (Icc 0 1) (Icc 0 1))
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ L x (1, 0, 0))
      (fderiv ℝ L x (0, 1, 0)) (fderiv ℝ L x (0, 0, 1))) :
    IsSurfaceCube U (ε ∘ L) := by
  refine ⟨hε.1.comp hLs.contMDiff, hε.2.1.comp hLs, hε.2.2.1.comp hinj hL, fun x hx =>
    ⟨(hε.2.2.2 _ (hL hx)).1, (hε.2.2.2 _ (hL hx)).2.1, ?_⟩⟩
  obtain ⟨D, hD⟩ : ∃ D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, ∀ v, spaceDeriv ε (L x) v = D v :=
    ⟨(ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ε (L x) :
          (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ),
      fun v => spaceDeriv_eq_mfderiv (hε.contMDiff.mdifferentiableAt (by simp)) v⟩
  have hlin : ∀ v, spaceDeriv (ε ∘ L) x v = D (fderiv ℝ L x v) := fun v => by
    rw [show ε ∘ L = fun p => ε (L p) from rfl,
      spaceDeriv_comp_model (hε.contMDiff.mdifferentiableAt (by simp))
        (hLs.differentiable (by simp) x), hD]
  rw [hlin, hlin, hlin, det3_map D (fderiv ℝ L x (1, 0, 0))]
  refine mul_pos ?_ (hdet x hx)
  rw [← hD, ← hD, ← hD]
  exact (hε.2.2.2 _ (hL hx)).2.2

/-- Pushing the image of a figure under a map of space is pushing by the composite. -/
theorem Figure.push_map_comp {T : Figure C} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hε : IsSurfaceCube U ε) (hg : Differentiable ℝ g) :
    (T.map g).push ε = T.push (ε ∘ g) := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' T.1) = _ '' T.1
    rw [image_image]
    refine image_congr fun z _ => ?_
    rw [show ε ∘ g = fun p => ε (g p) from rfl,
      spaceDeriv_comp_model (hε.contMDiff.mdifferentiableAt (by simp)) (hg z.1),
      spaceDeriv_comp_model (hε.contMDiff.mdifferentiableAt (by simp)) (hg z.1)]
  · show _ '' (_ '' T.2) = _ '' T.2
    rw [image_image]
    rfl

namespace SurfaceDiagram

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {A B : Boundary C} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ}
  {E : Fin n → Diagram A B} {T T' : Fin n → SurfaceDiagram U X Y}
  {g L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}

variable (h : IsCubePicture ε (fun i => (E i).figure) T)
  (hKo : K ⊆ openCube) (hgfix : ∀ x ∉ K, g x = x) (hL : MapsTo L (Icc 0 1) openCube)
  (hplaque : ∀ i c, ∀ q ∈ unitSquare, g ((E i).plaque c q) = L ((E i).plaque c q))
  (hT' : ∀ i, (T' i).figure = (T i).figure.mapSpace (cubeMap ε g))
include h hplaque

/-- The carried coupons in the cube are the coupons of the smaller cube. -/
theorem cubeMap_comp_plaque (i : Fin n) (c : Fin (E i).graph.coupons) :
    cubeMap ε g ∘ (ε ∘ unitSquare.domRestrict ((E i).plaque c)) =
      (ε ∘ L) ∘ unitSquare.domRestrict ((E i).plaque c) := funext fun q => by
  show cubeMap ε g (ε ((E i).plaque c q)) = ε (L ((E i).plaque c q))
  rw [h.cube.cubeMap_apply _ ((E i).plaque_mem_openCube c q q.2), hplaque i c q q.2]

include hKo hgfix hL hT'

/-- The coupons of a carried diagram outside the smaller cube are those outside the cube. -/
theorem outside_carried_squares (i : Fin n) :
    ((T' i).figure.outside ((ε ∘ L) '' Icc 0 1)).2 =
      ((T i).figure.outside (ε '' Icc 0 1)).2 := by
  have hsame : ∀ w : (unitSquare → M × ℝ) × Arrow C, Disjoint (range w.1) (ε '' Icc 0 1) →
      cubeMap ε g ∘ w.1 = w.1 := fun w hw => funext fun q =>
    cubeMap_eq_self (fun x _ hx => hgfix x hx) fun hL' =>
      disjoint_left.1 hw ⟨q, rfl⟩ (image_mono (hKo.trans openCube_subset_Icc) hL')
  rw [image_comp, hT' i]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨w, hw, rfl⟩, hwK⟩
    by_cases hwin : (range w.1 ∩ ε '' Icc 0 1).Nonempty
    · have hw' : w ∈ ((T i).figure.inside (ε '' Icc 0 1)).2 := ⟨hw, hwin⟩
      rw [h.inside_eq i] at hw'
      obtain ⟨v, ⟨c, rfl⟩, rfl⟩ := hw'
      have hcorner : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
        ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      refine absurd ?_ (disjoint_left.1 hwK ⟨⟨(0, 0), hcorner⟩, rfl⟩)
      show (cubeMap ε g ∘ (ε ∘ unitSquare.domRestrict ((E i).plaque c))) _ ∈ _
      rw [cubeMap_comp_plaque h hplaque i c]
      exact mem_image_of_mem ε (mem_image_of_mem _
        (openCube_subset_Icc ((E i).plaque_mem_openCube c _ hcorner)))
    · have hd := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hwin)
      show (cubeMap ε g ∘ w.1, w.2) ∈ ((T i).figure.outside (ε '' Icc 0 1)).2
      rw [hsame w hd]
      exact ⟨hw, hd⟩
  · rintro w ⟨hw, hd⟩
    exact ⟨⟨w, hw, Prod.ext (hsame w hd) rfl⟩,
      hd.mono_right (image_mono (hL.image_subset.trans openCube_subset_Icc))⟩

variable [T2Space M] (hKc : IsCompact K) (hgs : ContDiff ℝ ∞ g) (hginj : Function.Injective g)
  (hLs : ContDiff ℝ ∞ L)
  (hiff : ∀ i y, (∃ z ∈ (E i).figure.1, z.1 ∈ openCube ∧ g z.1 ∈ L '' Icc 0 1 ∧
      (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2) = y) ↔
    y ∈ ((E i).figure.map L).1)
include hKc hgs hginj hLs hiff

/-- A carried diagram meets the smaller cube in the picture. -/
theorem inside_carried (i : Fin n) :
    (T' i).figure.inside ((ε ∘ L) '' Icc 0 1) = (E i).figure.push (ε ∘ L) := by
  have hε := h.cube
  have hgfix' : ∀ x ∈ openCube, x ∉ K → g x = x := fun x _ hx => hgfix x hx
  have hgmaps : MapsTo g openCube openCube := fun x hx => by
    by_contra hout
    have e := hginj (hgfix (g x) fun hm => hout (hKo hm))
    rw [e] at hout
    exact hout hx
  have hback : ∀ p, cubeMap ε g p ∈ ε '' (L '' Icc 0 1) →
      ∃ x ∈ openCube, ε x = p ∧ g x ∈ L '' Icc 0 1 := by
    intro p hp
    by_cases hp' : p ∈ ε '' openCube
    · obtain ⟨x, hx, rfl⟩ := hp'
      rw [hε.cubeMap_apply g hx] at hp
      obtain ⟨_, ⟨x', hx', rfl⟩, e⟩ := hp
      exact ⟨x, hx, rfl, hε.2.2.1 (openCube_subset_Icc (hL hx'))
        (openCube_subset_Icc (hgmaps hx)) e ▸ mem_image_of_mem _ hx'⟩
    · rw [cubeMap_eq_self hgfix' fun hL' => hp' (image_mono hKo hL')] at hp
      obtain ⟨_, ⟨x', hx', rfl⟩, e⟩ := hp
      exact absurd ⟨_, hL hx', e⟩ hp'
  have hgsm : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => g z.2 := hgs.comp contDiff_snd
  have hmoved : ∀ {d : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}, d.1 ∈ openCube →
      ((cubeMap ε g (ε d.1), spaceMapDeriv (cubeMap ε g) (ε d.1) (spaceDeriv ε d.1 d.2.1),
        spaceMapDeriv (cubeMap ε g) (ε d.1) (spaceDeriv ε d.1 d.2.2.1), d.2.2.2) :
          (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
        (ε (g d.1), spaceDeriv ε (g d.1) (fderiv ℝ g d.1 d.2.1),
          spaceDeriv ε (g d.1) (fderiv ℝ g d.1 d.2.2.1), d.2.2.2) := fun {d} hd => by
    have e := hε.spaceMapDeriv_cubeMap (G := fun _ : ℝ => g) hgsm hKc hKo
      (fun _ x hx => hgfix' x hx) 0 hd
    rw [e, e, hε.cubeMap_apply g hd]
  rw [image_comp, hT' i, ← Figure.push_map_comp hε (hLs.differentiable (by simp))]
  refine Prod.ext (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
    obtain ⟨x, hx, hxe, hgx⟩ := hback _ hzK
    have hz' : z ∈ ((T i).figure.inside (ε '' Icc 0 1)).1 := ⟨hz, x, openCube_subset_Icc hx, hxe⟩
    rw [h.inside_eq i] at hz'
    obtain ⟨d, hd, rfl⟩ := hz'
    obtain rfl := hε.2.2.1 (openCube_subset_Icc hx) ((E i).mem_Icc_of_mem_figure.1 d hd) hxe
    exact ⟨_, (hiff i _).1 ⟨d, hd, hx, hgx, rfl⟩, (hmoved hx).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨d, hd, hdo, hgd, rfl⟩ := (hiff i y).2 hy
    have hz' : (ε d.1, spaceDeriv ε d.1 d.2.1, spaceDeriv ε d.1 d.2.2.1, d.2.2.2) ∈
        ((T i).figure.inside (ε '' Icc 0 1)).1 := by
      rw [h.inside_eq i]
      exact ⟨d, hd, rfl⟩
    exact ⟨⟨_, hz'.1, hmoved hdo⟩, mem_image_of_mem ε hgd⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, hq⟩
    obtain ⟨x, hx, hxe, -⟩ := hback _ hq
    have hw' : w ∈ ((T i).figure.inside (ε '' Icc 0 1)).2 :=
      ⟨hw, _, ⟨q, rfl⟩, x, openCube_subset_Icc hx, hxe⟩
    rw [h.inside_eq i] at hw'
    obtain ⟨v, ⟨c, rfl⟩, rfl⟩ := hw'
    exact ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, Prod.ext (cubeMap_comp_plaque h hplaque i c).symm rfl⟩
  · rintro _ ⟨_, ⟨v, ⟨c, rfl⟩, rfl⟩, rfl⟩
    have hw' : (ε ∘ unitSquare.domRestrict ((E i).plaque c),
        Arrow.mk ((E i).colouring.coupon c)) ∈ ((T i).figure.inside (ε '' Icc 0 1)).2 := by
      rw [h.inside_eq i]
      exact ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨⟨_, hw'.1, Prod.ext (cubeMap_comp_plaque h hplaque i c) rfl⟩, _,
      ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, rfl⟩, mem_image_of_mem ε
        (mem_image_of_mem _ (openCube_subset_Icc ((E i).plaque_mem_openCube c _
          ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)))⟩

/-- **A carried picture.** If the points of the parts are shared by all of them or end up in the
smaller cube, the carried diagrams are pictured in the smaller cube by the same parts. -/
theorem IsCubePicture.of_carried (hcube : IsSurfaceCube U (ε ∘ L))
    (hshared : ∀ i j, ∀ z ∈ (E i).figure.1,
      z ∈ (E j).figure.1 ∨ z.1 ∈ openCube ∧ g z.1 ∈ L '' Icc 0 1) :
    IsCubePicture (ε ∘ L) (fun i => (E i).figure) T' := by
  have key : ∀ i j, ((T' i).figure.outside ((ε ∘ L) '' Icc 0 1)).1 ⊆
      ((T' j).figure.outside ((ε ∘ L) '' Icc 0 1)).1 := fun i j => by
    rw [image_comp, hT' i, hT' j]
    rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
    refine ⟨⟨z, ?_, rfl⟩, hzK⟩
    by_cases hzin : z.1 ∈ ε '' Icc 0 1
    · have hz' : z ∈ ((T i).figure.inside (ε '' Icc 0 1)).1 := ⟨hz, hzin⟩
      rw [h.inside_eq i] at hz'
      obtain ⟨d, hd, rfl⟩ := hz'
      rcases hshared i j d hd with hdj | ⟨hdo, hgd⟩
      · have : (ε d.1, spaceDeriv ε d.1 d.2.1, spaceDeriv ε d.1 d.2.2.1, d.2.2.2) ∈
            ((T j).figure.inside (ε '' Icc 0 1)).1 := by
          rw [h.inside_eq j]
          exact ⟨d, hdj, rfl⟩
        exact this.1
      · refine absurd ?_ hzK
        show cubeMap ε g (ε d.1) ∈ _
        rw [h.cube.cubeMap_apply g hdo]
        exact mem_image_of_mem ε hgd
    · have hz' : z ∈ ((T i).figure.outside (ε '' Icc 0 1)).1 := ⟨hz, hzin⟩
      rw [h.outside_eq i j] at hz'
      exact hz'.1
  refine ⟨hcube, fun i => inside_carried h hKo hgfix hL hplaque hT' hKc hgs hginj hLs hiff i,
    fun i j => Prod.ext (Subset.antisymm (key i j) (key j i)) ?_⟩
  rw [outside_carried_squares h hKo hgfix hL hplaque hT' i,
    outside_carried_squares h hKo hgfix hL hplaque hT' j]
  exact congrArg Prod.snd (h.outside_eq i j)

end SurfaceDiagram

end RibbonGraphB

end
