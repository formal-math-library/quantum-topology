/-
The pieces of which the space of a handle is made.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleDiscs
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The pieces of the space of a handle

The space of a handle over a surface `S` with glued surface `S'` is made of a collar of each
surface, of the slab `(0, 1) × S` and of the tube `(0, 2) × B`, `B` the open unit disc, all
charted over the half space.  The collars are squeezed to short ones.

## Main definitions

* `FarTopology.ConformalBlocks.HandlePieces.slab`, `tube`, `Pieces`: the pieces.
* `slabVal`, `tubeVal`, `collarPush`: their points in products with the line.
* `pieceOrientation`: their orientation, the collar of `S'` reversed.
-/

open BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open BordismB.BicollarCut (Collar collarDiffeo)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.HandlePieces

/-- A product with the line, charted over the half space. -/
abbrev Line (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P] : Type :=
  Manifold.RealProdOverHalfSpace 2 (ℝ × P)

/-- The product as charted over the half space. -/
def toLine (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P]
    [IsManifold (𝓡 2) ∞ P] :
    (ℝ × P) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓡∂ (2 + 1)⟯ Line P :=
  Manifold.RealProdOverHalfSpace.diffeomorph 2 (ℝ × P) ∞

variable (S : MarkedSurface)

/-- The slab `(0, 1) × S`. -/
def slab : TopologicalSpace.Opens (Line S.surface.carrier) :=
  ⟨(toLine S.surface.carrier).symm ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ),
    (isOpen_Ioo.prod isOpen_univ).preimage (toLine _).symm.continuous⟩

variable {S}

/-- A point of the slab in the product. -/
def slabVal (u : slab S) : ℝ × S.surface.carrier :=
  (toLine S.surface.carrier).symm (u : Line S.surface.carrier)

/-- Its height. -/
theorem slabVal_mem (u : slab S) : slabVal u ∈ Ioo (0 : ℝ) 1 ×ˢ univ := u.2

/-- Points of the slab are given by the product. -/
theorem injective_slabVal : Injective (slabVal (S := S)) :=
  (toLine S.surface.carrier).symm.injective.comp Subtype.val_injective

/-- Every such point of the product is one of the slab. -/
theorem exists_slabVal_eq {v : ℝ × S.surface.carrier} (hv : v.1 ∈ Ioo (0 : ℝ) 1) :
    ∃ u : slab S, slabVal u = v :=
  ⟨⟨toLine _ v, by
    show (toLine S.surface.carrier).symm (toLine _ v) ∈ Ioo (0 : ℝ) 1 ×ˢ univ
    rw [Diffeomorph.symm_apply_apply]
    exact ⟨hv, trivial⟩⟩, (toLine _).symm_apply_apply v⟩

/-- The slab lies regularly in the product. -/
theorem regular_slabVal (u : slab S) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ slabVal u :=
  IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) _ (Manifold.isLocalDiffeomorph_subtype_val _ u)
    ((toLine S.surface.carrier).symm.isLocalDiffeomorph _)

variable (S) in
/-- The orientation of the slab, from the product. -/
def slabOrientation : Manifold.Orientation (𝓡∂ (2 + 1)) (slab S) :=
  (Manifold.lineOrientation.prod S.surface.orientation).comap slabVal
    (fun u => (regular_slabVal u).contMDiffAt.of_le (by simp))
    fun u => (regular_slabVal u).bijective_mfderiv (by simp)

/-- The coordinates of the tube. -/
def tubeRead : (ℝ × EuclideanSpace ℝ (Fin 2))
    ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ) :=
  Diffeomorph.mk ((Equiv.refl ℝ).prodCongr SeamDiscsExist.toPlane.symm.toLinearEquiv.toEquiv)
    (contMDiff_fst.prodMk
      (SeamDiscsExist.toPlane.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_snd))
    (contMDiff_fst.prodMk
      (SeamDiscsExist.toPlane.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_snd))

/-- The tube `(0, 2) × B`. -/
def tube : TopologicalSpace.Opens (Line (EuclideanSpace ℝ (Fin 2))) :=
  ⟨(fun w => tubeRead ((toLine (EuclideanSpace ℝ (Fin 2))).symm w)) ⁻¹'
      (Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1),
    (isOpen_Ioo.prod isOpen_ball).preimage
      (tubeRead.continuous.comp (toLine _).symm.continuous)⟩

/-- A point of the tube in the product. -/
def tubeVal (u : tube) : ℝ × ℂ :=
  tubeRead ((toLine (EuclideanSpace ℝ (Fin 2))).symm (u : Line (EuclideanSpace ℝ (Fin 2))))

/-- Its coordinates. -/
theorem tubeVal_mem (u : tube) : tubeVal u ∈ Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1 := u.2

/-- Points of the tube are given by the coordinates. -/
theorem injective_tubeVal : Injective tubeVal :=
  tubeRead.injective.comp ((toLine _).symm.injective.comp Subtype.val_injective)

/-- All such coordinates are those of points of the tube. -/
theorem exists_tubeVal_eq {v : ℝ × ℂ} (hv : v ∈ Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1) :
    ∃ u : tube, tubeVal u = v :=
  ⟨⟨toLine _ (tubeRead.symm v), by
    show tubeRead ((toLine (EuclideanSpace ℝ (Fin 2))).symm (toLine _ (tubeRead.symm v))) ∈
      Ioo (0 : ℝ) 2 ×ˢ ball (0 : ℂ) 1
    rwa [Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]⟩, by
    show tubeRead ((toLine (EuclideanSpace ℝ (Fin 2))).symm (toLine _ (tubeRead.symm v))) = v
    rw [Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]⟩

/-- The tube lies regularly in the product. -/
theorem regular_tubeVal (u : tube) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ tubeVal u :=
  IsLocalDiffeomorphAt.comp (g := tubeRead) _ _
    (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) _
      (Manifold.isLocalDiffeomorph_subtype_val _ u)
      ((toLine (EuclideanSpace ℝ (Fin 2))).symm.isLocalDiffeomorph _))
    (tubeRead.isLocalDiffeomorph _)

/-- The orientation of the tube, from the product. -/
def tubeOrientation : Manifold.Orientation (𝓡∂ (2 + 1)) tube :=
  (Manifold.lineOrientation.prod planeOrientation).comap tubeVal
    (fun u => (regular_tubeVal u).contMDiffAt.of_le (by simp))
    fun u => (regular_tubeVal u).bijective_mfderiv (by simp)

/-- A profile squeezing the half line under `c`. -/
def squeezeTo (c : ℝ) (hc : 0 < c) : ℝ → ℝ :=
  (Manifold.exists_contDiff_squeeze hc).choose

/-- It is smooth, increasing, the identity near `0` and less than `c`. -/
theorem squeezeTo_spec (c : ℝ) (hc : 0 < c) :
    ContDiff ℝ ∞ (squeezeTo c hc) ∧ (∀ t, 0 < deriv (squeezeTo c hc) t) ∧
      (∀ t, t ≤ c / 4 → squeezeTo c hc t = t) ∧ ∀ t, squeezeTo c hc t < c :=
  (Manifold.exists_contDiff_squeeze hc).choose_spec

variable {L : ClosedOrientedManifold 2}

/-- A point of a collar in the product, at the squeezed height. -/
def collarPush (c : ℝ) (hc : 0 < c) (u : Collar L) : ℝ × L.carrier :=
  (squeezeTo c hc (Manifold.halfLineCoord ((collarDiffeo L).symm u).1),
    ((collarDiffeo L).symm u).2)

variable {c : ℝ} {hc : 0 < c}

/-- Near the edge the height is kept. -/
theorem collarPush_collarDiffeo {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ c / 4) (x : L.carrier) :
    collarPush c hc (collarDiffeo L (Manifold.halfLineMk t, x)) = (t, x) := by
  rw [collarPush, Diffeomorph.symm_apply_apply]
  show (squeezeTo c hc (Manifold.halfLineCoord (Manifold.halfLineMk t)), x) = _
  rw [Manifold.halfLineCoord_mk_of_nonneg h0, (squeezeTo_spec c hc).2.2.1 t h]

/-- The squeezed height. -/
theorem fst_collarPush_mem (u : Collar L) : (collarPush c hc u).1 ∈ Ico 0 c := by
  refine ⟨?_, (squeezeTo_spec c hc).2.2.2 _⟩
  show 0 ≤ squeezeTo c hc _
  rw [← (squeezeTo_spec c hc).2.2.1 0 (by linarith)]
  exact (strictMono_of_deriv_pos (squeezeTo_spec c hc).2.1).monotone
    (Manifold.halfLineCoord_nonneg _)

/-- The height vanishes exactly on the edge. -/
theorem fst_collarPush_eq_zero {u : Collar L} :
    (collarPush c hc u).1 = 0 ↔ Manifold.halfLineCoord ((collarDiffeo L).symm u).1 = 0 := by
  have h0 := (squeezeTo_spec c hc).2.2.1 0 (by linarith)
  refine ⟨fun h => (strictMono_of_deriv_pos (squeezeTo_spec c hc).2.1).injective (h.trans h0.symm),
    fun h => ?_⟩
  show squeezeTo c hc _ = 0
  rw [h, h0]

/-- A point of the edge is given by its place in the surface. -/
theorem collarDiffeo_eq_of_edge {u : Collar L} (h : (collarPush c hc u).1 = 0) :
    collarDiffeo L (Manifold.halfLineMk 0, (collarPush c hc u).2) = u := by
  rw [← fst_collarPush_eq_zero.1 h, Manifold.halfLineMk_coord]
  exact (collarDiffeo L).apply_symm_apply u

/-- Points of a collar are given by the product. -/
theorem injective_collarPush : Injective (collarPush (L := L) c hc) := by
  intro u v h
  have h2 : ((collarDiffeo L).symm u).2 = ((collarDiffeo L).symm v).2 := (Prod.mk.inj h).2
  refine (collarDiffeo L).symm.injective (Prod.ext (Manifold.halfLine_ext ?_) h2)
  exact (strictMono_of_deriv_pos (squeezeTo_spec c hc).2.1).injective (Prod.mk.inj h).1

/-- The collar goes continuously into the product. -/
theorem continuous_collarPush : Continuous (collarPush (L := L) c hc) :=
  (((squeezeTo_spec c hc).1.continuous.comp Manifold.continuous_halfLineCoord).comp
      (continuous_fst.comp (collarDiffeo L).symm.continuous)).prodMk
    (continuous_snd.comp (collarDiffeo L).symm.continuous)

/-- Off the edge the collar goes regularly into the product. -/
theorem regular_collarPush {u : Collar L} (hu : 0 < (collarPush c hc u).1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (collarPush c hc) u ∧
      (Manifold.ProdOverHalfSpace.orientation 2 (halfLine.prod L.orientation)).PreservesAt
        (Manifold.lineOrientation.prod L.orientation) (collarPush c hc) u := by
  obtain ⟨hκ, hd, -, -⟩ := squeezeTo_spec c hc
  set a := (collarDiffeo L).symm u
  have ha : 0 < Manifold.halfLineCoord a.1 :=
    (Manifold.halfLineCoord_nonneg a.1).lt_of_ne fun h => hu.ne'
      (fst_collarPush_eq_zero.2 h.symm)
  have hg : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : EuclideanHalfSpace 1 × L.carrier =>
        (squeezeTo c hc (Manifold.halfLineCoord p.1), p.2)) a :=
    Manifold.isLocalDiffeomorphAt_prod_comp_halfLineCoord hκ hd ha
  have hp : (halfLine.prod L.orientation).PreservesAt
      (Manifold.lineOrientation.prod L.orientation)
      (fun p : EuclideanHalfSpace 1 × L.carrier =>
        (squeezeTo c hc (Manifold.halfLineCoord p.1), p.2)) a := by
    have hder := (hκ.differentiable (by simp) (Manifold.halfLineCoord a.1)).hasDerivAt
    exact ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hder (hd _) _).comp
      (Manifold.preservesAt_halfLineCoord a.1) hder.differentiableAt.mdifferentiableAt
      (Manifold.hasMFDerivAt_halfLineCoord a.1).mdifferentiableAt).prodMap
        (Manifold.Orientation.preservesAt_id _ a.2)
        (hder.differentiableAt.mdifferentiableAt.comp _
          (Manifold.hasMFDerivAt_halfLineCoord a.1).mdifferentiableAt) mdifferentiableAt_id
  refine ⟨IsLocalDiffeomorphAt.comp _ _ ((collarDiffeo L).symm.isLocalDiffeomorph u) hg, ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (f := (collarDiffeo L).symm) hp
    (Manifold.ModelChange.preserves_equiv_symm _ _ _ u) (hg.mdifferentiableAt (by simp))
    (((collarDiffeo L).symm.contMDiff u).mdifferentiableAt (by simp))

variable (S) (S' : MarkedSurface)

/-- The pieces. -/
abbrev Pieces : Type :=
  (Collar S.surface ⊕ Collar S'.surface) ⊕ (slab S ⊕ tube)

/-- The orientation of the pieces. -/
def pieceOrientation : Manifold.Orientation (𝓡∂ (2 + 1)) (Pieces S S') :=
  ((Manifold.ProdOverHalfSpace.orientation 2 (halfLine.prod S.surface.orientation)).sum
    (-Manifold.ProdOverHalfSpace.orientation 2 (halfLine.prod S'.surface.orientation))).sum
    ((slabOrientation S).sum tubeOrientation)

end FarTopology.ConformalBlocks.HandlePieces

end
