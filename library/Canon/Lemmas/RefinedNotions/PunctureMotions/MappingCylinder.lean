/-
Marked points that move in a disc of a surface, drawn in the cylinder.
-/
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.Supplements.CollarDrawings.Gluing
import Canon.Lemmas.Supplements.CollarDrawings.Identity
import Canon.Lemmas.Manifold.CarriedIsotopy
import Canon.Lemmas.RefinedNotions.PunctureMotions.Flow

/-!
# Drawn motions are mapping cylinders

Marked points of a surface move in a disc.  An isotopy of the surface follows them, and the cylinder
over the surface with the ribbons along their ways is the mapping cylinder of its end.

## Main results

* `RefinedNotions.PunctureMotions.exists_isMappingCylinder`
-/

universe v u

open AlgebraicTopology BordismB CategoryTheory DGGPR Filter Function Supplements Manifold
  MonoidalCategory RibbonGraphB Set
open CGP (cylinderPoint)
open scoped ContDiff Manifold Topology

noncomputable section

namespace RefinedNotions.PunctureMotions

section Isotopy

variable {F : ClosedOrientedManifold 2}

/-- The coordinates of a disc are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coord (d : PlaneDisc F) (z : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ d.coord z :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun q => d.contMDiff_coord q) ⟨d.mfderiv_coord_injective z,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ((show (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) d.coord z) : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
        (by simp)).1 (d.mfderiv_coord_injective z)⟩

/-- A path of blocks in a disc of a surface is followed by an isotopy of the surface. -/
theorem exists_surface_isotopy (d : PlaneDisc F) {κ : Type*} [Fintype κ] {P : ℝ → κ → Block}
    (hP : Block.IsPath P) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ openSquare) :
    ∃ (χ : ℝ → (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ))
      (Φ : ℝ → F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => χ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × F.carrier => Φ p.1 p.2) ∧
      (∃ δ > 0, (∀ t < δ, ∀ x, Φ t x = x) ∧ ∀ t, 1 - δ < t → ∀ x, Φ t x = Φ 1 x) ∧
      (∀ t z, Φ t (d.coord z) = d.coord (χ t z)) ∧
      ∀ j t, ∀ x ∈ K, χ t ((P 0 j).app x) = (P t j).app x := by
  obtain ⟨χ, hχ, ⟨δ, hδ, h0, h1⟩, hP'⟩ := exists_isotopy_following hP hK hKs
  obtain ⟨Φ, hΦ, hΦc, hΦ0⟩ := hχ.exists_carried (M := F.carrier) (I := 𝓡 2) (q := d.coord)
    isOpen_univ (fun z _ => isLocalDiffeomorphAt_coord d z) d.injective_coord.injOn isClosed_univ
    subset_rfl fun t z hz => absurd (mem_univ z) hz
  refine ⟨χ, Φ, (hχ.1.comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2))
    (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff)).contDiff, hΦ.1,
    ⟨δ, hδ, fun t ht x => hΦ0 t x fun z _ _ => h0 t ht z, fun t ht x => ?_⟩,
    fun t z => hΦc t z (mem_univ z), hP'⟩
  by_cases hx : ∃ z, d.coord z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [hΦc t z (mem_univ z), hΦc 1 z (mem_univ z), h1 t ht]
  · rw [hΦ0 t x fun z _ hz => absurd ⟨z, hz⟩ hx, hΦ0 1 x fun z _ hz => absurd ⟨z, hz⟩ hx]

/-- The track of an isotopy in the cylinder, read from the upper end. -/
theorem exists_track {Φ : ℝ → F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F.carrier => Φ p.1 p.2) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {a : ℝ} (ha : a < 1) (h1 : ∀ t, a < t → ∀ x, Φ (β t) x = Φ 1 x) :
    ∃ J : (Icc (0 : ℝ) 1 × F.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
        (Icc (0 : ℝ) 1 × F.carrier),
      (∀ p, J p = (p.1, Φ 1 ((Φ (β p.1)).symm p.2))) ∧
      (∀ p, J.symm p = (p.1, Φ (β p.1) ((Φ 1).symm p.2))) ∧
      ((Manifold.Orientation.icc 0 1).prod F.orientation).Preserves
        ((Manifold.Orientation.icc 0 1).prod F.orientation) J := by
  obtain ⟨G, hG, hGs⟩ := exists_trackDiffeomorph Φ hΦ
  have hι : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun p : Icc (0 : ℝ) 1 × F.carrier => β p.1 :=
    (hβ.contMDiff.comp contMDiff_subtypeVal_Icc).comp contMDiff_fst
  let J : (Icc (0 : ℝ) 1 × F.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × F.carrier) :=
    { toFun := fun p => (p.1, Φ 1 ((Φ (β p.1)).symm p.2))
      invFun := fun p => (p.1, Φ (β p.1) ((Φ 1).symm p.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := contMDiff_fst.prodMk ((Φ 1).contMDiff.comp
        (((contMDiff_snd.comp G.symm.contMDiff).comp (hι.prodMk contMDiff_snd)).congr fun p =>
          (congrArg Prod.snd (hGs (β p.1, p.2))).symm))
      contMDiff_invFun := contMDiff_fst.prodMk
        (hΦ.comp (hι.prodMk ((Φ 1).symm.contMDiff.comp contMDiff_snd))) }
  refine ⟨J, fun _ => rfl, fun _ => rfl, CGP.preserves_prod_of_eq_self_near_one F J ha
    fun p hp => Prod.ext rfl ?_⟩
  exact (h1 p.1 hp _).symm.trans ((Φ (β p.1)).apply_symm_apply p.2)

end Isotopy


section Marks

variable {F : ClosedOrientedManifold 2} {C : Type u}

/-- The derivative of a block. -/
theorem hasFDerivAt_app (m : Block) (x : ℝ × ℝ) :
    HasFDerivAt m.app ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight m.2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight m.2.2) x :=
  (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).smul_const m.2.1).const_add m.1).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).smul_const m.2.2)

/-- A diffeomorphism that carries one block of a disc to another carries the marked points. -/
theorem map_mark (d : PlaneDisc F) {f : F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier} {c c' : Block}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : ∀ᶠ x in 𝓝 a.1, f (d.coord (c.app x)) = d.coord (c'.app x))
    (h₀ : (Boundary.movePt c a).2.1 ≠ 0) (h₁ : (Boundary.movePt c' a).2.1 ≠ 0) :
    MarkedPoint.map f (d.mark (Boundary.movePt c a) h₀) = d.mark (Boundary.movePt c' a) h₁ := by
  have hd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) d.coord q := fun q =>
    d.contMDiff_coord.mdifferentiableAt (by simp)
  have hc : ∀ m : Block, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) m.app a.1 := fun m =>
    (hasFDerivAt_app m a.1).differentiableAt.mdifferentiableAt
  have key : ∀ m : Block, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (d.coord ∘ m.app) a.1 a.2.1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) d.coord (m.app a.1) (m.lin a.2.1) := fun m => by
    rw [mfderiv_comp a.1 (hd _) (hc m), mfderiv_eq_fderiv, (hasFDerivAt_app m a.1).fderiv]
    rfl
  refine MarkedPoint.ext_of h.self_of_nhds rfl ?_ rfl
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (f ∘ d.coord ∘ c.app) a.1 a.2.1 =
      mfderiv (𝓡 2) (𝓡 2) f (d.coord (c.app a.1))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) d.coord (c.app a.1) (c.lin a.2.1)) := by
    rw [mfderiv_comp a.1 (f.mdifferentiable (by simp) _) ((hd _).comp _ (hc c)), ← key c]
    rfl
  have h2 := EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2)
    (f₁ := f ∘ d.coord ∘ c.app) (f := d.coord ∘ c'.app) h
  exact h1.symm.trans ((congrArg (fun M : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => M a.2.1)
    h2).trans (key c'))

end Marks

section Cylinder

variable {C : Type u} [Category.{v} C]

/-- The isotopy moves the vertical ribbons over the ends to the tubes of the blocks. -/
theorem map_cylinder_eq_iSup {κ : Type*} [Fintype κ] {P : ℝ → κ → Block} (hP : Block.IsPath P)
    (A : κ → Boundary C) {Y : Boundary C} (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    {K : Set (ℝ × ℝ)} (hK : ∀ j, ∀ a ∈ (A j).pts, K ∈ 𝓝 a.1) {s : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hs : ∀ j t, ∀ x ∈ K, s (((P 1 j).app x).1, ((P 1 j).app x).2, t) =
      (((P t j).app x).1, ((P t j).app x).2, t)) :
    Y.cylinder.map s = ⨆ j, (A j).tubeFigure fun t => P t j := by
  have hPj : ∀ j, ContDiff ℝ ∞ fun t => P t j := contDiff_pi.1 hP.contDiff
  have hdet : ∀ j, (P 1 j).det ≠ 0 := fun j => ((hP.isConfig 1).1 j).ne'
  rw [Boundary.cylinder_eq_iSup A (P 1) hY, Figure.map_iSup]
  refine iSup_congr fun j => Boundary.tubeFigure_map contDiff_const (hPj j) (fun _ => hdet j) s
    fun a ha t _ => ?_
  have hc : Continuous fun p : ℝ × ℝ × ℝ => (P 1 j).inv.app (p.1, p.2.1) := by
    unfold Block.app
    fun_prop
  have hx : (P 1 j).inv.app ((P 1 j).app a.1) = a.1 := Block.app_inv_app (hdet j) a.1
  filter_upwards [hc.continuousAt.preimage_mem_nhds (x := Block.tube (fun _ => P 1 j)
    (a.1.1, a.1.2, t)) (hx.symm ▸ hK j a ha)] with p hp
  have h := hs j p.2.2 _ hp
  rw [Block.app_app_inv (hdet j)] at h
  exact h

end Cylinder

section Main

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (L : ExtendedSurface) (d : PlaneDisc L.surface) {β : ℝ → ℝ}

/-- **Drawn motions are mapping cylinders.**  If the marked points move in a disc of the surface,
the ribbons over their ways, drawn in the cylinder, make it the mapping cylinder of the end of an
isotopy of the surface that follows them. -/
theorem exists_isMappingCylinder (hβ : IsCylinderReparam β) {κ : Type*} [Fintype κ]
    {P : ℝ → κ → Block} (hP : Block.IsPath P) (A : κ → Boundary C) {X Y : Boundary C}
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts) (D : Diagram X Y)
    (hD : D.figure = ⨆ j, (A j).tubeFigure fun t => P t j) :
    ∃ f : SurfaceIso (PlaneDisc.surface L d X) (PlaneDisc.surface L d Y),
      DecoratedCobordism.IsMappingCylinder (S := PlaneDisc.surface L d X)
        (S' := PlaneDisc.surface L d Y) f.toDiffeomorph
        ⟨BordismB.cylinder L.surface, PlaneDisc.cylinderGraph L d hβ D, 0⟩ := by
  -- the isotopy
  have hfin : (⋃ j, Prod.fst '' (A j).pts).Finite :=
    finite_iUnion fun j => (A j).finite.image _
  obtain ⟨K, hK, hAK, hKs⟩ := exists_compact_between hfin.isCompact
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare)
    (iUnion_subset fun j => image_subset_iff.2 fun a ha => (A j).mem_openSquare a ha)
  have hAK' : ∀ j, ∀ a ∈ (A j).pts, K ∈ 𝓝 a.1 := fun j a ha =>
    mem_interior_iff_mem_nhds.1 (hAK (mem_iUnion.2 ⟨j, a, ha, rfl⟩))
  obtain ⟨χ, Φ, hχ, hΦ, ⟨δ, hδ, hΦ0, hΦ1⟩, hΦχ, hχP⟩ := exists_surface_isotopy d hP hK hKs
  have hχ1 : ∀ j t, ∀ x ∈ K, χ t ((χ 1).symm ((P 1 j).app x)) = (P t j).app x := fun j t x hx => by
    rw [← hχP j 1 x hx, (χ 1).symm_apply_apply, hχP j t x hx]
  -- its track
  have hmono : StrictMono β := strictMono_of_deriv_pos hβ.deriv_pos
  obtain ⟨a, ha⟩ := hβ.surjective (1 - δ)
  obtain ⟨b, hb⟩ := hβ.surjective δ
  have ha1 : a < 1 := hmono.lt_iff_lt.1 (by rw [ha, hβ.apply_one]; linarith)
  have hb0 : 0 < b := hmono.lt_iff_lt.1 (by rw [hb, hβ.apply_zero]; exact hδ)
  obtain ⟨J, hJ, hJs, hJo⟩ := exists_track hΦ hβ.contDiff ha1 fun t ht x =>
    hΦ1 (β t) (by rw [← ha]; exact hmono ht) x
  obtain ⟨ho, ε, hε, hin, hout⟩ := CGP.isCylinderMap_cylinder L.surface
  have hu : ∀ q : EuclideanHalfSpace 1, q.1 0 / (1 + 2 * q.1 0) ≤ q.1 0 := fun q =>
    div_le_self q.2 (le_add_of_nonneg_right (mul_nonneg zero_le_two q.2))
  have hψ : CGP.IsCylinderMap (BordismB.cylinder L.surface) (Φ 1)
      ((cylinderDiffeomorph L.surface).trans J) := by
    refine ⟨Manifold.Orientation.Preserves.diffeomorph_trans ho hJo, min ε (min b (1 - a)),
      lt_min hε (lt_min hb0 (sub_pos.2 ha1)), fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨h1, h2⟩ := hin p (hp.trans_le (min_le_left _ _))
      have h3 : ((cylinderDiffeomorph L.surface
          ((BordismB.cylinder L.surface).inCollar p)).1 : ℝ) < b :=
        h1.trans_lt ((hu p.1).trans_lt (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      rw [show ((cylinderDiffeomorph L.surface).trans J) ((BordismB.cylinder L.surface).inCollar p)
        = _ from hJ _]
      refine ⟨h1, congrArg (Φ 1) (((Φ _).toEquiv.symm_apply_eq).2 ?_)⟩
      exact h2.trans (hΦ0 _ (by rw [← hb]; exact hmono h3) _).symm
    · obtain ⟨h1, h2⟩ := hout p (hp.trans_le (min_le_left _ _))
      have h3 : a < ((cylinderDiffeomorph L.surface
          ((BordismB.cylinder L.surface).outCollar p)).1 : ℝ) := by
        linarith [hu p.1, hp.trans_le ((min_le_right _ _).trans (min_le_right b (1 - a)))]
      rw [show ((cylinderDiffeomorph L.surface).trans J) ((BordismB.cylinder L.surface).outCollar p)
        = _ from hJ _]
      refine ⟨h1, Eq.trans ?_ h2⟩
      exact (hΦ1 _ (by rw [← ha]; exact hmono h3) _).symm.trans ((Φ _).apply_symm_apply _)
  -- the ribbons
  let g := ((cylinderDiffeomorph L.surface).trans J.symm).trans (cylinderDiffeomorph L.surface).symm
  let s : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    ((χ p.2.2 ((χ 1).symm (p.1, p.2.1))).1, (χ p.2.2 ((χ 1).symm (p.1, p.2.1))).2, p.2.2)
  have hs : ContDiff ℝ ∞ s := by
    have h := hχ.comp (contDiff_snd.snd.prodMk ((χ 1).symm.contMDiff.contDiff.comp
      (contDiff_fst.prodMk contDiff_snd.fst)) :
        ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.2, (χ 1).symm (p.1, p.2.1)))
    exact h.fst.prodMk (h.snd.prodMk contDiff_snd.snd)
  have hg : ∀ t x, g (cylinderPoint L.surface t x) =
      ((cylinderDiffeomorph L.surface).trans J).symm (projIcc (0 : ℝ) 1 zero_le_one t, x) :=
    fun t x => congrArg (fun q => (cylinderDiffeomorph L.surface).symm (J.symm q))
      (CGP.cylinderDiffeomorph_cylinderPoint _ t x)
  have hinv := invFun_isCylinderReparam hβ
  have hgs : ∀ p ∈ layer, g (d.cylinderChart (invFun β) p) = d.cylinderChart (invFun β) (s p) :=
    fun p hp => by
    have h1 : (Φ 1).symm (d.coord (p.1, p.2.1)) = d.coord ((χ 1).symm (p.1, p.2.1)) :=
      (Φ 1).toEquiv.symm_apply_eq.2 ((hΦχ _ _).trans
        (congrArg d.coord ((χ 1).apply_symm_apply _))).symm
    have h2 : ((projIcc (0 : ℝ) 1 zero_le_one (invFun β p.2.2) : Icc (0 : ℝ) 1) : ℝ) =
        invFun β p.2.2 := by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self (hinv.2.2 hp))]
    refine (hg _ _).trans (congrArg (cylinderDiffeomorph L.surface).symm ((hJs _).trans
      (Prod.ext rfl ?_)))
    show Φ (β (projIcc (0 : ℝ) 1 zero_le_one (invFun β p.2.2) : Icc (0 : ℝ) 1)) _ = d.coord _
    rw [h2, rightInverse_invFun hβ.surjective, h1, hΦχ]
  obtain ⟨V, hV⟩ := exists_diagram_cylinder Y
  have hVs : V.figure.map s = D.figure := by
    rw [hV, hD]
    exact map_cylinder_eq_iSup hP A hY hAK' fun j t x hx => by simp only [s, hχ1 j t x hx]
  have hopen : openPart D.figure = (openPart V.figure).map s := by
    have hiff : ∀ w ∈ V.figure.1, s w.1 ∈ openCube ↔ w.1 ∈ openCube := fun w hw =>
      have h1 := V.mem_openSquare_and_mem_Icc_of_mem_support (V.fst_mem_support_of_mem_figure hw)
      have h2 := D.mem_openSquare_and_mem_Icc_of_mem_support (D.fst_mem_support_of_mem_figure
        (hVs.le.1 ⟨w, hw, rfl⟩))
      ⟨fun h => ⟨h1.1, h.2⟩, fun h => ⟨h2.1, h.2⟩⟩
    rw [← hVs]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      exact ⟨w, ⟨hw, (hiff w hw).1 hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (hiff w hw).2 hz⟩
  have hfig : (PlaneDisc.cylinderGraph L d hβ D).figure =
      verticalFigure (PlaneDisc.surface L d Y) fun t x =>
        ((cylinderDiffeomorph L.surface).trans J).symm (projIcc (0 : ℝ) 1 zero_le_one t, x) := by
    have hc := PlaneDisc.isLayerChart_cylinder L d hβ
    have hcyl : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1))
        (fun q : ℝ × L.surface.carrier => cylinderPoint L.surface q.1 q.2) (t, x) :=
      fun t ht x => ((CGP.contMDiffOn_cylinderPoint L.surface).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt (by simp)
    have e1 := verticalFigure_map (PlaneDisc.surface L d Y) (cylinderPoint L.surface) g
      (fun _ _ _ _ => g.mdifferentiable (by simp) _) hcyl
      fun t ht x => (g.mdifferentiable (by simp) _).comp _ (hcyl t ht x)
    have e2 := map_image_openPart hc (c' := d.cylinderChart (invFun β)) (j := g) (s := s)
      (fun _ _ => g.mdifferentiable (by simp) _)
      (fun p hp => (hc.contMDiffOn.contMDiffAt (isOpen_layer.mem_nhds
        (show s p ∈ layer from hp))).mdifferentiableAt (by simp)) (hs.differentiable (by simp)) hgs
      V.figure fun w hw q => openCube_subset_layer (V.figure_subset_cube.2 w hw q)
    rw [PlaneDisc.figure_cylinderGraph, hopen, ← e2, ← PlaneDisc.figure_cylinderGraph L d hβ,
      PlaneDisc.figure_vertical L d hβ hV]
    exact e1.trans (congrArg (verticalFigure _) (funext₂ hg))
  -- the diffeomorphism
  refine ⟨⟨Φ 1, hψ.preserves, ?_, ?_⟩, _, hψ, hfig, rfl⟩
  · have key : ∀ j, ∀ a ∈ (A j).pts, ∀ h₀ h₁,
        MarkedPoint.map (Φ 1) (d.mark (Boundary.movePt (P 0 j) a) h₀) =
          d.mark (Boundary.movePt (P 1 j) a) h₁ := fun j a ha => map_mark d (by
      filter_upwards [hAK' j a ha] with x hx
      rw [hΦχ, hχP j 1 x hx])
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨b, hb⟩, rfl⟩, rfl⟩
      obtain ⟨j, a, ha, rfl⟩ := mem_iUnion.1 (hX.le hb)
      exact ⟨⟨_, hY.ge (mem_iUnion.2 ⟨j, a, ha, rfl⟩)⟩, (key j a ha _ _).symm⟩
    · rintro _ ⟨⟨b, hb⟩, rfl⟩
      obtain ⟨j, a, ha, rfl⟩ := mem_iUnion.1 (hY.le hb)
      exact ⟨_, ⟨⟨_, hX.ge (mem_iUnion.2 ⟨j, a, ha, rfl⟩)⟩, rfl⟩, key j a ha _ _⟩
  · have hh : (ContinuousMap.id L.surface.carrier).Homotopic ⟨Φ 1, (Φ 1).continuous⟩ :=
      ⟨{ toFun := fun p => Φ p.1 p.2
         continuous_toFun := hΦ.continuous.comp (by fun_prop :
           Continuous fun p : unitInterval × L.surface.carrier => ((p.1 : ℝ), p.2))
         map_zero_left := fun x => hΦ0 0 hδ x
         map_one_left := fun _ => rfl }⟩
    show L.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨Φ 1, _⟩) = L.lagrangian
    rw [← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hh, singularCohomologyB.map_id,
      Submodule.comap_id]

end Main

end RefinedNotions.PunctureMotions

end
