import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.OrientedCells
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoubleDiscs
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.VertexDisc

/-!
# The discs along which a double and the sphere are glued exist

Where a placement preserves orientation below height `1/2`, read through the first of two copies
of a cut-off complex in a double, the cells of the vertices which are not ideal and those of the
tetrahedra are discs with the orientations that the gluing of the double and the sphere asks for.

## Main results

* `Canon.TruncatedGluing.nonempty_doubleDiscs`: such discs.
-/

open Set Metric Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TruncatedGluing

open ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {L : SpatialFramedLink}
  {P : Placement T L} {D : ClosedOrientedManifold 3}

/-- A disc reversing orientation in a manifold where the placement preserves it is placed in space
reversing orientation. -/
theorem isTopologicallyOrientationPreserving_cellMap_neg {h : ChainMail.Space T → D.carrier}
    {g : D.carrier → ChainMail.Space T} {d : E → ChainMail.Space T} (hd : IsOpenEmbedding d)
    (hlow : ∀ z, d z ∈ lowSet T (2 / 3)) (hg : ∀ z, g (h (d z)) = d z)
    (he : IsOpenEmbedding (h ∘ d))
    (hrev : IsTopologicallyOrientationPreserving (standardOrientation 3) (-D.orientation) (h ∘ d))
    (hpres : ∀ z, IsTopologicallyOrientationPreservingAt D.orientation
      (ManifoldOrientation.sphere 3) (sphereMap P ∘ g) (h (d z))) :
    IsTopologicallyOrientationPreserving (standardOrientation 3) (-standardOrientation 3)
      (P.cellMap d hlow) := by
  -- the map back is continuous and injective on the image of the disc
  have hgd : ∀ y ∈ range (h ∘ d), g y = d (invFun (h ∘ d) y) := by
    rintro _ ⟨z, rfl⟩
    rw [leftInverse_invFun he.injective z]
    exact hg z
  have hgc : ContinuousOn g (range (h ∘ d)) := (hd.continuous.comp_continuousOn
    (he.isOpenMap.continuousOn_range_of_leftInverse (leftInverse_invFun he.injective))).congr hgd
  have hgm : MapsTo g (range (h ∘ d)) (lowSet T (2 / 3)) := fun y hy => hgd y hy ▸ hlow _
  have hgi : InjOn g (range (h ∘ d)) := by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ e
    rw [comp_apply, comp_apply, hg, hg] at e
    exact congrArg h e
  -- in the sphere the placed disc reverses orientation
  set F := P.cellMap d hlow
  have hF : IsOpenEmbedding F := P.isOpenEmbedding_cellMap hlow hd
  have hneg : ∀ z, IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (-ManifoldOrientation.sphere 3) (toSphereThree ∘ F) z := fun z =>
    ((isTopologicallyOrientationPreservingAt_comp_iff (g := sphereMap P ∘ g) isOpen_univ
      (mem_univ z) he.continuous.continuousOn he.injective.injOn he.isOpen_range
      (mem_range_self z) (continuousOn_sphereMap.comp hgc hgm) (injOn_sphereMap.comp hgi hgm)
      (hrev.at z)).2 (hpres z).neg).congr (Eventually.of_forall fun w => by
        show sphereMap P (g (h (d w))) = toSphereThree (P.map ⟨d w, hlow w⟩)
        rw [hg, sphereMap_of_mem (hlow w)])
  rcases isTopologicallyOrientationPreserving_or_neg (standardOrientation 3) hF with hp | hp
  · -- the stereographic projection does not reverse it
    have hS : Continuous (toSphereThree : E → SphereThree) :=
      contMDiff_toSphereThree.continuous
    have h0 := (isTopologicallyOrientationPreservingAt_comp_iff (g := toSphereThree) isOpen_univ
      (mem_univ (0 : E)) hF.continuous.continuousOn hF.injective.injOn isOpen_univ (mem_univ _)
      hS.continuousOn toSphereThree_injective.injOn (hp.at 0)).1 (hneg 0)
    have hall := isTopologicallyOrientationPreserving_of_at hS toSphereThree_injective h0
    have hpos : PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3)
      toSphereThree (F 0) := preservesOrientationAt_toSphereThree _
    refine absurd ?_ hpos.not_neg
    exact hall.preservesOrientation (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      hpos.bijective
  · have := hp.neg_orientations
    rwa [neg_neg] at this

/-- **Discs for the gluing of a double and the sphere.** If two copies of the complex cut off at
`I` make `D`, the cells of the vertices that are not ideal are discs off the ideal cells and the
placement preserves orientation in the first copy below height `1/2`, then the cells of the
vertices that are not ideal and of the tetrahedra are discs with the orientations of the
gluing. -/
theorem nonempty_doubleDiscs [Nontrivial (Fin n)] [ConnectedSpace D.carrier]
    (H : Smoothing.HandleStraightens 0) (P : Placement T L) {I : Set (Fin n)}
    {h h' : ChainMail.Space T → D.carrier} (hd : IsDoubleCopies T I D h h')
    (hvd : ∀ v ∉ I, ∃ d : E → ChainMail.Space T, IsOpenEmbedding d ∧
      d '' closedBall 0 1 = vertexCell T v ∧ ∀ z, d z ∈ offIdeal T I)
    {g : D.carrier → ChainMail.Space T}
    (hg : LeftInvOn g h (offIdeal T I))
    (hpres : ∀ x, height x < 1 / 2 → IsTopologicallyOrientationPreservingAt D.orientation
      (ManifoldOrientation.sphere 3) (sphereMap P ∘ g) (h x)) :
    Nonempty (DoubleDiscs P I D h) := by
  -- every disc off the ideal cells has both senses in the first copy
  have hiso : ∀ d : E → ChainMail.Space T, IsOpenEmbedding d → (∀ z, d z ∈ offIdeal T I) →
      ∃ R : Bool → E ≃ₗᵢ[ℝ] E,
        IsTopologicallyOrientationPreserving (standardOrientation 3) D.orientation
            (h ∘ d ∘ R true) ∧
          IsTopologicallyOrientationPreserving (standardOrientation 3) (-D.orientation)
            (h ∘ d ∘ R false) :=
    fun d hde hmem => exists_isometry_preserving_and_reversing H D.orientation
      (DoubleDiscs.isOpenEmbedding_left hd hde hmem)
  have himage : ∀ (d : E → ChainMail.Space T) (R : E ≃ₗᵢ[ℝ] E),
      (d ∘ R) '' closedBall 0 1 = d '' closedBall 0 1 := fun d R => by
    rw [image_comp, R.image_closedBall, map_zero]
  have hvert : ∀ v : {v : Fin n // v ∉ I}, ∃ d : E → ChainMail.Space T, IsOpenEmbedding d ∧
      d '' closedBall 0 1 = vertexCell T v.1 ∧ (∀ z, d z ∈ offIdeal T I) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) D.orientation (h ∘ d) := by
    intro v
    obtain ⟨d, hde, hcell, hoff⟩ := hvd v.1 v.2
    obtain ⟨R, hR, -⟩ := hiso d hde hoff
    exact ⟨d ∘ R true, hde.comp (R true).toHomeomorph.isOpenEmbedding,
      (himage d _).trans hcell, fun z => hoff _, hR⟩
  have htet : ∀ t : T.Simplex 3, ∃ d : E → ChainMail.Space T, IsOpenEmbedding d ∧
      d '' closedBall 0 1 = tetCell T t ∧ (∀ z, height (d z) < 1 / 2) ∧
      (∀ z, d z ∈ offIdeal T I) ∧ ∃ hlow : ∀ z, d z ∈ lowSet T (2 / 3),
        IsTopologicallyOrientationPreserving (standardOrientation 3) (-D.orientation) (h ∘ d) ∧
        IsTopologicallyOrientationPreserving (standardOrientation 3) (-standardOrientation 3)
          (P.cellMap d hlow) := by
    intro t
    obtain ⟨d, hde, hcell, -⟩ := exists_tetDisc t
    obtain ⟨d', hde', hcell', hrange⟩ := exists_disc_inside hde
      ((isOpen_lt continuous_height continuous_const).inter (isOpen_offIdeal (T := T) (I := I)))
      (O := {x | height x < 1 / 2} ∩ offIdeal T I) (hcell.trans_subset fun x hx =>
        ⟨((mem_lowSet_iff_cutHeight (by norm_num) x).1 hx.1).trans_lt (by norm_num),
          fun i _ hxi => disjoint_left.1 (disjoint_vertexCell_tetCell i t) hxi hx⟩)
    have hht : ∀ z, height (d' z) < 1 / 2 := fun z => (hrange (mem_range_self z)).1.1
    have hoff : ∀ z, d' z ∈ offIdeal T I := fun z => (hrange (mem_range_self z)).1.2
    obtain ⟨R, -, hR⟩ := hiso d' hde' hoff
    have hlow : ∀ z, (d' ∘ R false) z ∈ lowSet T (2 / 3) := fun z =>
      (mem_lowSet_iff_cutHeight (by norm_num) _).2 ((hht (R false z)).le.trans (by norm_num))
    have hde'' : IsOpenEmbedding (d' ∘ R false) :=
      hde'.comp (R false).toHomeomorph.isOpenEmbedding
    exact ⟨d' ∘ R false, hde'', (himage d' _).trans (hcell'.trans hcell), fun z => hht _,
      fun z => hoff _, hlow, hR, isTopologicallyOrientationPreserving_cellMap_neg hde'' hlow
        (fun z => hg (hoff _))
        (DoubleDiscs.isOpenEmbedding_left hd hde'' fun z => hoff _) hR
        fun z => hpres _ (hht _)⟩
  choose dv hdv hvc hvo hvp using hvert
  choose dt hdt htc _ hto htl htr hts using htet
  exact ⟨{
    vertex := dv
    tet := dt
    isOpenEmbedding_vertex := hdv
    isOpenEmbedding_tet := hdt
    image_vertex := hvc
    image_tet := htc
    vertex_mem := hvo
    tet_mem := htl
    tet_mem_offIdeal := hto
    vertex_preserving := hvp
    tet_reversing := htr
    tet_reversing_space := hts }⟩

end Canon.TruncatedGluing

end
