/-
Images of ribbon diagrams over the square under maps that move each level, and the same diagrams
over a surface seen in a differently embedded cube, after Cooke, Excision of skein categories and
factorisation homology, Definition 1.9.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.RibbonGraph.Surface.CarriedPicture
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabTensor
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks

/-!
# Moving the levels of a cube

Diffeomorphisms of the plane supported in the open square move the levels of the cube, and with them
the ribbon diagrams over the square: their bottoms and tops change, and as morphisms the diagrams
are composed with the strands that the moving points trace.  Where diagrams over a surface show
diagrams of the square in an embedded cube, they show the moved diagrams in the same cube, embedded
differently.

* `RibbonGraphB.spaceLevelMap`: the map of space that moves the levels.
* `RibbonGraphB.Diagram.exists_moved`: diagrams with all their levels moved by one diffeomorphism.
* `RibbonGraphB.Diagram.exists_moved_top`: diagrams whose tops are moved.
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_moved`: the moved diagrams in the cube.
-/

open CategoryTheory MonoidalCategory Set Function Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

open Manifold (IsSupportedFamily)

/-- The map `(p, h) ↦ (f (c h) p, φ h)` of the plane times the line, read in space. -/
def spaceLevelMap (f : ℝ → ℝ × ℝ → ℝ × ℝ) (c φ : ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  spacePt (levelMap f c φ (surfacePt x))

/-- A smooth family of maps of the plane, as a smooth map between manifolds. -/
theorem contMDiff_uncurry {f : ℝ → ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × ℝ × ℝ => f z.1 z.2) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hf.contMDiff

variable {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} {c φ : ℝ → ℝ}

/-- The map is smooth. -/
theorem contDiff_spaceLevelMap (hΘ : ContDiff ℝ ∞ (uncurry Θ)) (hc : ContDiff ℝ ∞ c)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (spaceLevelMap Θ c φ) :=
  contDiff_spacePt.comp ((hΘ.comp ((hc.comp contDiff_snd).prodMk contDiff_fst)).prodMk
    (hφ.comp contDiff_snd) |>.comp contDiff_surfacePt)

variable (hΘ : IsSupportedFamily openSquare Θ) (hc : ContDiff ℝ ∞ c) (hφ : ContDiff ℝ ∞ φ)
  (hd : ∀ t, 0 < deriv φ t)

include hΘ hd in
/-- The map is injective. -/
theorem spaceLevelMap_injective : Function.Injective (spaceLevelMap Θ c φ) := by
  intro x y h
  have h' := spacePt_injective h
  have h2 : x.2.2 = y.2.2 := (strictMono_of_deriv_pos hd).injective (congrArg Prod.snd h' :)
  have h1 : Θ (c x.2.2) (x.1, x.2.1) = Θ (c y.2.2) (y.1, y.2.1) := (congrArg Prod.fst h' :)
  rw [h2] at h1
  obtain ⟨h3, h4⟩ := Prod.mk.inj ((hΘ.bijective _).1 h1)
  exact Prod.ext h3 (Prod.ext h4 h2)

include hΘ hc hφ hd in
/-- The map keeps the orientation of space. -/
theorem det3_spaceLevelMap_pos (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (spaceLevelMap Θ c φ) x (1, 0, 0))
      (fderiv ℝ (spaceLevelMap Θ c φ) x (0, 1, 0))
      (fderiv ℝ (spaceLevelMap Θ c φ) x (0, 0, 1)) := by
  have hs := (contDiff_spaceLevelMap hΘ.1 hc hφ).differentiable (by simp) x
  rw [← spaceMapDeriv_plane hs, ← spaceMapDeriv_plane hs, ← spaceMapDeriv_plane hs]
  refine lt_of_lt_of_eq (mul_pos (hΘ.det_fderiv_pos (c x.2.2) (x.1, x.2.1)) (hd x.2.2))
    ((congrArg (· * _) ?_).trans
      (det3_spaceMapCLM_levelMap (contMDiff_uncurry hΘ.1) hc hφ (surfacePt x)).symm)
  exact congrArg ContinuousLinearMap.det mfderiv_eq_fderiv.symm

/-- A family supported in the open square carries the closed square to itself. -/
theorem mem_Icc_of_isSupportedFamily (hΘ : IsSupportedFamily openSquare Θ) (t : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : Θ t p ∈ Icc (0 : ℝ × ℝ) 1 := by
  by_cases h : p ∈ openSquare
  · have h' := hΘ.mapsTo t h
    exact ⟨⟨h'.1.1.le, h'.2.1.le⟩, h'.1.2.le, h'.2.2.le⟩
  · rwa [hΘ.eq_of_notMem t h]

include hΘ hφ hd in
/-- The map carries the closed cube onto itself if it fixes the heights `0` and `1`. -/
theorem image_spaceLevelMap (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    spaceLevelMap Θ c φ '' Icc 0 1 = Icc 0 1 := by
  have hm := (strictMono_of_deriv_pos hd).monotone
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hp := mem_Icc_of_isSupportedFamily hΘ (c x.2.2) (p := (x.1, x.2.1))
      ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2.1, hx.2.2.1⟩
    exact ⟨⟨hp.1.1, hp.1.2, h0.symm.le.trans (hm hx.1.2.2)⟩, hp.2.1, hp.2.2,
      (hm hx.2.2.2).trans h1.le⟩
  · obtain ⟨Ξ, hΞ, hinv⟩ := hΘ.exists_inverse
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hφ.continuous.continuousOn
      (show y.2.2 ∈ Icc (φ 0) (φ 1) from ⟨h0.le.trans hy.1.2.2, hy.2.2.2.trans h1.symm.le⟩)
    have hp := mem_Icc_of_isSupportedFamily hΞ (c t) (p := (y.1, y.2.1))
      ⟨⟨hy.1.1, hy.1.2.1⟩, hy.2.1, hy.2.2.1⟩
    refine ⟨((Ξ (c t) (y.1, y.2.1)).1, (Ξ (c t) (y.1, y.2.1)).2, t),
      ⟨⟨hp.1.1, hp.1.2, ht.1⟩, hp.2.1, hp.2.2, ht.2⟩, ?_⟩
    show spacePt (Θ (c t) (Ξ (c t) (y.1, y.2.1)), φ t) = y
    rw [(hinv _ _).2, hty]
    rfl

include hΘ hc hφ hd in
/-- The map has an inverse of the same kind. -/
theorem exists_inverse_spaceLevelMap (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hs : Surjective φ) :
    ∃ L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ L ∧ (∀ x, L (spaceLevelMap Θ c φ x) = x) ∧
      Function.Injective L ∧ L '' Icc 0 1 = Icc 0 1 ∧ ∀ x, 0 < det3 (fderiv ℝ L x (1, 0, 0))
        (fderiv ℝ L x (0, 1, 0)) (fderiv ℝ L x (0, 0, 1)) := by
  obtain ⟨Ξ, hΞ, hinv⟩ := hΘ.exists_inverse
  let e : ℝ ≃ₜ ℝ := ((strictMono_of_deriv_pos hd).orderIsoOfSurjective φ hs).toHomeomorph
  have hd' : ∀ t, HasDerivAt φ (deriv φ t) t := fun t => (hφ.differentiable (by simp) t).hasDerivAt
  have he : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (fun t => (hd t).ne') hd' hφ
  have h2 : ∀ t, φ (e.symm t) = t := e.apply_symm_apply
  have h3 : ∀ t, e.symm (φ t) = t := e.symm_apply_apply
  have hpos : ∀ t, 0 < deriv e.symm t := fun t => by
    rw [(HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd' _) (hd _).ne'
      (Eventually.of_forall h2)).deriv]
    exact inv_pos.2 (hd _)
  refine ⟨spaceLevelMap Ξ (c ∘ e.symm) e.symm, contDiff_spaceLevelMap hΞ.1 (hc.comp he) he,
    fun x => ?_, spaceLevelMap_injective hΞ hpos, image_spaceLevelMap hΞ he hpos
      (by rw [← h0, h3, h0]) (by rw [← h1, h3, h1]), det3_spaceLevelMap_pos hΞ (hc.comp he) he hpos⟩
  show spacePt (Ξ (c (e.symm (φ x.2.2))) (Θ (c x.2.2) (x.1, x.2.1)), e.symm (φ x.2.2)) = x
  rw [h3, (hinv _ _).1]
  rfl

/-- A family supported in the open square, at smooth times, is an isotopy of embeddings of the open
square. -/
theorem isEmbeddingIsotopy_of_isSupportedFamily (hΘ : IsSupportedFamily openSquare Θ)
    (hc : ContDiff ℝ ∞ c) :
    IsEmbeddingIsotopy (fun t => Θ (c t)) openSquareOpens openSquareOpens where
  contMDiff := contMDiff_uncurry (f := fun t => Θ (c t))
    (hΘ.1.comp ((hc.comp contDiff_fst).prodMk contDiff_snd))
  mapsTo t _ _ hp := hΘ.mapsTo (c t) hp
  injOn t _ := (hΘ.bijective (c t)).1.injOn
  det_pos t _ p _ := by
    rw [mfderiv_eq_fderiv]
    exact hΘ.det_fderiv_pos (c t) p

/-- The bent height takes all values. -/
theorem surjective_bendHeight (a b : ℝ) : Surjective (bendHeight a b) := fun y => by
  refine mem_range_of_exists_le_of_exists_ge (contDiff_bendHeight a b).continuous
    ⟨2 * y - 1, ?_⟩ ⟨2 * y, ?_⟩ <;> unfold bendHeight
  · linarith [Real.smoothTransition.le_one ((2 * y - 1 - a) / b)]
  · linarith [Real.smoothTransition.nonneg ((2 * y - a) / b)]

/-- The height that is `h / 2` at the bottom and `(1 + h) / 2` at the top, with the time of the
traced strands. -/
theorem isLevelChange_bend :
    IsLevelChange SkeinCat.traced.time (bendHeight (1 / 3) (1 / 3)) 0 1 where
  contDiff_time := SkeinCat.traced.contDiff_time
  contDiff_height := contDiff_bendHeight _ _
  time_mem := SkeinCat.traced.time_mem_Icc
  deriv_height_pos := deriv_bendHeight_pos _ (by norm_num)
  height_zero := by rw [bendHeight_of_le (by norm_num) (by norm_num), zero_div]
  height_one := by rw [bendHeight_of_ge (by norm_num) (by norm_num)]; norm_num
  time_bottom := isLevelChange_time.time_bottom
  time_top := isLevelChange_time.time_top

section Strands

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [T2Space N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [CommRing k] {U : Opens M} {V : Opens N} {f : ℝ → M → N}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A diagram moved level by level from the first embedding at the bottom to the last at the top is
its image under the first, followed by the traced strands over its top. -/
theorem SurfaceRibbonCat.toHom_mapLevel_bend (hf : IsEmbeddingIsotopy f U V)
    (S : SurfaceDiagram U A B) : (S.mapLevel hf isLevelChange_bend).toHom k =
      (S.mapLevel hf (isLevelChange_const (left_mem_Icc.2 zero_le_one))).toHom k ≫
        (trackIso k hf B).hom := by
  obtain ⟨c, φ, hL, h0, h1, hS⟩ :=
    S.exists_isStack_mapLevel_top hf (isLevelChange_const (left_mem_Icc.2 zero_le_one))
  have b0 : bendHeight (1 / 3) (1 / 3) =ᶠ[𝓝 0] fun h => h / 2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono fun h hh =>
      bendHeight_of_le (by norm_num) hh
  have b1 : bendHeight (1 / 3) (1 / 3) =ᶠ[𝓝 1] fun h => (1 + h) / 2 :=
    (eventually_ge_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono fun h hh =>
      bendHeight_of_ge (by norm_num) (by linarith)
  exact (toHom_mapLevel_eq k S hf isLevelChange_bend hL (b0.trans h0.symm) (b1.trans h1.symm)).trans
    (toHom_comp_toHom k hS).symm

end Strands

section Square

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [CommRing k] {f : ℝ → ℝ × ℝ → ℝ × ℝ} {A B A' B' : Boundary C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of an object of the square under an embedding. -/
theorem IsEmbeddingIsotopy.image_toSurface
    (hf : IsEmbeddingIsotopy f openSquareOpens openSquareOpens) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : A'.pts = (fun a => (f t a.1, fderiv ℝ (f t) a.1 a.2.1, a.2.2)) '' A.pts) :
    hf.image ht A.toSurface = A'.toSurface := by
  refine SurfaceBoundary.ext_pts ?_
  show _ '' (_ '' A.pts) = _ '' A'.pts
  rw [h, image_image, image_image]
  refine image_congr fun a _ => Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L a.2.1) mfderiv_eq_fderiv

/-- A diagram over the open square of the plane between objects of the square is a diagram over the
square. -/
theorem SurfaceDiagram.exists_toSurface_figure_eq
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C} (S : SurfaceDiagram openSquareOpens X Y)
    (hX : X = A.toSurface) (hY : Y = B.toSurface) :
    ∃ D : Diagram A B, D.toSurface.figure = S.figure := by
  subst hX hY
  exact ⟨S.ofSurface, congrArg SurfaceDiagram.figure (Diagram.surfaceEquiv.right_inv S)⟩

/-- The image of a diagram of the square under a map that moves each level. -/
theorem Diagram.exists_mapLevel (P : Diagram A B) {t₀ t₁ : ℝ}
    (hf : IsEmbeddingIsotopy f openSquareOpens openSquareOpens) (hs : ContDiff ℝ ∞ (uncurry f))
    (hL : IsLevelChange c φ t₀ t₁)
    (hA : A'.pts = (fun a => (f t₀ a.1, fderiv ℝ (f t₀) a.1 a.2.1, a.2.2)) '' A.pts)
    (hB : B'.pts = (fun a => (f t₁ a.1, fderiv ℝ (f t₁) a.1 a.2.1, a.2.2)) '' B.pts) :
    ∃ P' : Diagram A' B', P'.toSurface.figure = (P.toSurface.mapLevel hf hL).figure ∧
      P'.figure = P.figure.map (spaceLevelMap f c φ) := by
  obtain ⟨P', hP'⟩ := (P.toSurface.mapLevel hf hL).exists_toSurface_figure_eq
    (hf.image_toSurface hL.bottom_mem hA) (hf.image_toSurface hL.top_mem hB)
  refine ⟨P', hP', Figure.toSurface_injective ?_⟩
  rw [← Diagram.figure_toSurface, hP', SurfaceDiagram.figure_mapLevel, Diagram.figure_toSurface,
    Figure.toSurface_map fun z _ => (contDiff_spaceLevelMap hs hL.contDiff_time
      hL.contDiff_height).differentiable (by simp) z.1]
  rfl

/-- **Moving all levels.** Let a family of diffeomorphisms of the plane, supported in the open
square, carry two objects to two others. The end of the family, at every level, carries diagrams
between the first two to diagrams between the others, and one pair of morphisms conjugates the
diagrams to these. -/
theorem Diagram.exists_moved (hΘ : IsSupportedFamily openSquare Θ)
    (hA : A'.pts = (fun a => (Θ 1 a.1, fderiv ℝ (Θ 1) a.1 a.2.1, a.2.2)) '' A.pts)
    (hB : B'.pts = (fun a => (Θ 1 a.1, fderiv ℝ (Θ 1) a.1 a.2.1, a.2.2)) '' B.pts) {n : ℕ}
    (P : Fin n → Diagram A B) :
    ∃ (P' : Fin n → Diagram A' B') (a : RibbonCat.Hom k A' A) (b : RibbonCat.Hom k B B'),
      (∀ i, (P' i).figure = (P i).figure.map (spaceLevelMap Θ (fun _ => 1) id)) ∧
      ∀ i, (P' i).toHom k = RibbonCat.stackHom k a (RibbonCat.stackHom k ((P i).toHom k) b) := by
  have hf := isEmbeddingIsotopy_of_isSupportedFamily hΘ (c := fun t => 1 - t)
    (contDiff_const.sub contDiff_id)
  have hs : ContDiff ℝ ∞ (uncurry fun t => Θ (1 - t)) :=
    hΘ.1.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have h0 : Θ (1 - 1) = id := by
    rw [sub_self]
    exact funext hΘ.2.1
  have h1 : Θ (1 - 0) = Θ 1 := by rw [sub_zero]
  choose P' hP' hfig using fun i => (P i).exists_mapLevel hf hs
    (isLevelChange_const (left_mem_Icc.2 zero_le_one)) (A' := A') (B' := B')
    (by simp only [h1, hA]) (by simp only [h1, hB])
  have hid : ∀ D : Boundary C, D.pts =
      (fun a => (Θ (1 - 1) a.1, fderiv ℝ (Θ (1 - 1)) a.1 a.2.1, a.2.2)) '' D.pts := fun D => by
    rw [h0]
    simp
  obtain ⟨a, b, hab⟩ := SurfaceRibbonCat.exists_conj_of_isEmbeddingIsotopy k hf
    (A' := A.toSurface) (B' := B.toSurface)
    (hf.image_toSurface (left_mem_Icc.2 zero_le_one) (A' := A') (by simp only [h1, hA]))
    (hf.image_toSurface (left_mem_Icc.2 zero_le_one) (A' := B') (by simp only [h1, hB]))
    (hf.image_toSurface (right_mem_Icc.2 zero_le_one) (hid A))
    (hf.image_toSurface (right_mem_Icc.2 zero_le_one) (hid B)) (fun i => (P i).toSurface) P' P
    (fun i => by
      rw [← Diagram.figure_toSurface, hP', SurfaceDiagram.figure_mapLevel]
      exact (SurfaceFigure.map_eq_across _ fun p =>
        (hf.contMDiff_apply 0).mdifferentiableAt (by simp)).symm)
    fun i => by
      rw [← Diagram.figure_toSurface, h0, SurfaceFigure.map_id]
  refine ⟨P', a, b, fun i => (hfig i).trans (congrArg (fun g => (P i).figure.map g) ?_), hab⟩
  exact funext fun x => by simp only [spaceLevelMap, levelMap, h1]

/-- **Moving the top.** Let a family of diffeomorphisms of the plane, supported in the open square,
carry an object to another. The family, run from the bottom to the top, carries diagrams with the
first object as top to diagrams with the other as top, and one morphism composed with the diagrams
gives these. -/
theorem Diagram.exists_moved_top (hΘ : IsSupportedFamily openSquare Θ)
    (hB : B'.pts = (fun a => (Θ 1 a.1, fderiv ℝ (Θ 1) a.1 a.2.1, a.2.2)) '' B.pts) {n : ℕ}
    (P : Fin n → Diagram A B) :
    ∃ (P' : Fin n → Diagram A B') (b : RibbonCat.Hom k B B'),
      (∀ i, (P' i).figure = (P i).figure.map
        (spaceLevelMap Θ SkeinCat.traced.time (bendHeight (1 / 3) (1 / 3)))) ∧
      ∀ i, (P' i).toHom k = RibbonCat.stackHom k ((P i).toHom k) b := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => t) := contDiff_id
  have hf := isEmbeddingIsotopy_of_isSupportedFamily hΘ hc
  have h0 : Θ 0 = id := funext hΘ.2.1
  have hid : ∀ D : Boundary C, D.pts =
      (fun a => (Θ 0 a.1, fderiv ℝ (Θ 0) a.1 a.2.1, a.2.2)) '' D.pts := fun D => by
    simp [h0]
  choose P' hP' hfig using fun i => (P i).exists_mapLevel hf hΘ.1 isLevelChange_bend (hid A) hB
  have eA := hf.image_toSurface (left_mem_Icc.2 zero_le_one) (hid A)
  have eB := hf.image_toSurface (left_mem_Icc.2 zero_le_one) (hid B)
  have eB' := hf.image_toSurface (right_mem_Icc.2 zero_le_one) hB
  refine ⟨P', squareHom k (eqToHom (congrArg (SurfaceRibbonCat.of k) eB.symm) ≫
    (SurfaceRibbonCat.trackIso k hf B.toSurface).hom ≫
      eqToHom (congrArg (SurfaceRibbonCat.of k) eB')), hfig, fun i => ?_⟩
  rw [← squareHom_toHom, ← squareHom_toHom, ← squareHom_comp,
    SurfaceRibbonCat.toHom_eq_eqToHom_comp k eA.symm eB' _ _ (hP' i).symm,
    SurfaceRibbonCat.toHom_mapLevel_bend,
    SurfaceRibbonCat.toHom_eq_eqToHom_comp k eA eB.symm (P i).toSurface
      ((P i).toSurface.mapLevel hf (isLevelChange_const (left_mem_Icc.2 zero_le_one))) ?_]
  · simp
  · rw [SurfaceDiagram.figure_mapLevel]
    refine ((SurfaceFigure.map_id _).symm.trans ?_).trans (SurfaceFigure.map_eq_across _ fun p =>
        (hf.contMDiff_apply 0).mdifferentiableAt (by simp))
    rw [h0]

end Square

section Picture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ}
  {ε : ℝ × ℝ × ℝ → M × ℝ} {T : Fin n → SurfaceDiagram U X Y} {A B A' B' : Boundary C}

/-- **Changing the embedding of a cube.** Diagrams that show given parts in a cube show the parts
moved by a map of the levels, in the same cube embedded differently. -/
theorem SurfaceDiagram.IsCubePicture.exists_moved {P : Fin n → Diagram A B}
    {P' : Fin n → Diagram A' B'} (h : IsCubePicture ε (fun i => (P i).figure) T)
    (hΘ : IsSupportedFamily openSquare Θ) (hc : ContDiff ℝ ∞ c) (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hs : Surjective φ)
    (hP' : ∀ i, (P' i).figure = (P i).figure.map (spaceLevelMap Θ c φ)) :
    ∃ ε', IsCubePicture ε' (fun i => (P' i).figure) T := by
  obtain ⟨L, hL, hinv, hinj, himg, hdet⟩ := exists_inverse_spaceLevelMap hΘ hc hφ hd h0 h1 hs
  have e : (ε ∘ L) '' Icc 0 1 = ε '' Icc 0 1 := by rw [image_comp, himg]
  refine ⟨ε ∘ L, h.cube.comp_model hL hinj.injOn (fun x hx => himg ▸ mem_image_of_mem L hx)
    fun x _ => hdet x, fun i => ?_, fun i j => by rw [e, h.outside_eq i j]⟩
  rw [e, h.inside_eq, ← Figure.push_map_comp h.cube (hL.differentiable (by simp)), hP',
    Figure.map_map ((contDiff_spaceLevelMap hΘ.1 hc hφ).differentiable (by simp))
      (hL.differentiable (by simp)), show L ∘ spaceLevelMap Θ c φ = id from funext hinv,
    Figure.map_id]

end Picture

end RibbonGraphB

end
