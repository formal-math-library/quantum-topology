/-
Braids of trees in string links are box moves of tangles in the slab.
-/
import Canon.Lemmas.Links5.Proofs.SlabTangle.SlabMap
import Canon.Lemmas.Links5.Proofs.StringLinks.MoveClasses
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusTracks

/-!
# Moves of string links as box moves of tangles

The tangles in the slab of a thickened punctured plane are moved by braids of trees put into
thickened discs. String links are moved by simple tree claspers, which are braids of trees in balls
of the thickened plane. A ball of the thickened plane is one of the slab, and a string link may be
isotoped so as to be a tangle in the slab, so a move of the second kind is one of the first.

## Main definitions

- `Links5.tangleLink`: the string link of a tangle in the slab.

## Main results

- `Links5.exists_equivalent_tangleLink`: each string link is ambient isotopic to that of a tangle;
- `Links5.exists_isBoxMove`: string links that differ by the braid of a tree with `N + 2` leaves are
  those of two tangles that differ by a box move of weight `2 * (N + 1)`.
-/

open Set Filter TopologicalSpace
open Canon (SlabTangle fixedLines slabDomain isOpen_slabDomain BraidWord)
open Canon.BraidWord (strand thinTangle thinBox)
open Canon.SlabTangle (slotBox slot IsInserted IsInsertion IsSlotArcs Crosses IsCongruent IsBoxMove)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {n h m N : ℕ}

/-- A ball in the thickened plane stays off the two faces. -/
theorem height_mem_of_isPositiveEmbedding {e : Space → planeOffLines n h × unitInterval}
    (he : Canon.Skein.IsPositiveEmbedding (spaceOrientation (planeOrientation n h)).toOther e)
    (p : Space) : ((e p).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hi : e p ∉ (Canon.surfaceCylinderModel (𝓡 2)).boundary _ := fun hb =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      ((he.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
        (he.bijective_mfderiv p).2 BoundarylessManifold.isInteriorPoint)
  rw [Clasper.boundary_surfaceCylinderModel, boundary_product] at hi
  exact ⟨(e p).2.2.1.lt_of_ne fun h0 => hi ⟨trivial, .inl (Subtype.ext h0.symm)⟩,
    (e p).2.2.2.lt_of_ne fun h1 => hi ⟨trivial, .inr (Subtype.ext h1)⟩⟩

/-- **A ball in the thickened plane is one in the slab.** -/
theorem isPositiveEmbedding_spacePoint {e : Space → planeOffLines n h × unitInterval}
    (he : Canon.Skein.IsPositiveEmbedding (spaceOrientation (planeOrientation n h)).toOther e) :
    Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3)
      fun p => spacePoint (e p).1 (e p).2 := by
  have hd : ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) ∞ e :=
    (spaceModel (𝓡 2) (planeOffLines n h)).symm.contMDiff.comp he.2.1
  have hs : ContDiff ℝ ∞ fun p => spacePoint (e p).1 (e p).2 :=
    contDiff_spacePoint_iff.2 ⟨(contMDiff_subtype_val.comp hd.fst).contDiff,
      (contMDiff_subtypeVal_Icc.comp hd.snd).contDiff⟩
  refine Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving hs.contMDiff
    (fun p q hpq => he.1.injective (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))) ?_
  · rw [← coord_spacePoint (e p).1 (e p).2, hpq, coord_spacePoint]
  · exact congrArg (fun v : Space => v 2) hpq
  rw [← Manifold.Orientation.toOther_euclidean]
  refine ((Manifold.Orientation.euclidean 3).preserves_toOther_iff _ _).2 fun p => ?_
  have hp : spacePoint (e p).1 (e p).2 ∈ slabDomain n h :=
    ⟨height_mem_of_isPositiveEmbedding he p, mem_planeOffLines_iff.1 (coord_spacePoint _ _ ▸
      (e p).1.2)⟩
  have hback : slabPoint n h ∘ (fun p => spacePoint (e p).1 (e p).2) = e :=
    funext fun p => (slabPoint_spacePoint _ _).trans (Prod.ext rfl (projIcc_val zero_le_one _))
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := slabPoint n h)
    (preservesAt_slabPoint hp) (hback.symm ▸ ?_) ((contMDiffOn_slabPoint.contMDiffAt
      ((isOpen_slabDomain n h).mem_nhds hp)).mdifferentiableAt (by simp))
    (hs.contMDiff.mdifferentiableAt (by simp))
  have h1 : (Manifold.Orientation.euclidean 3).Preserves
      (spaceOrientation (planeOrientation n h)) e :=
    ((Manifold.Orientation.euclidean 3).preserves_toOther_iff _ _).1
      (Manifold.Orientation.toOther_euclidean 3 ▸ he.isOrientationPreserving)
  exact Manifold.Orientation.PreservesAt.comp (f := e) (preserves_spaceModel_symm _ _) (h1 p)
    ((spaceModel (𝓡 2) (planeOffLines n h)).symm.mdifferentiable (by simp) _)
    (he.2.1.mdifferentiableAt (by simp))

/-- The link over the model on space of a tangle in the slab. -/
def tangleLink (X : SlabTangle n h) :
    Clasper.CylinderLink (𝓡 2) fun i => (feet n h i : planeOffLines n h) :=
  spaceLink (verticalEquiv n h X).toStringLink

/-- **Every string link is ambient isotopic to that of a tangle in the slab.** -/
theorem exists_equivalent_tangleLink
    (G : Clasper.CylinderLink (𝓡 2) fun i => (feet n h i : planeOffLines n h)) :
    ∃ X : SlabTangle n h, G.Equivalent (tangleLink X) := by
  obtain ⟨γ, hγ⟩ := exists_equivalent_toStringLink (x := feet n h)
    (G.mapDiffeomorph (spaceModel (𝓡 2) (planeOffLines n h)).symm fun _ => rfl)
  refine ⟨(verticalEquiv n h).symm γ, ?_⟩
  rw [tangleLink, Equiv.apply_symm_apply]
  exact Clasper.Link.Equivalent.mapDiffeomorph (spaceModel (𝓡 2) (planeOffLines n h))
    (fun _ => rfl) hγ

/-- A point of the thickened plane is determined by its place in the slab. -/
theorem injective_spacePoint : Function.Injective
    fun q : planeOffLines n h × unitInterval => spacePoint q.1 q.2 := fun q q' e =>
  Prod.ext (Subtype.ext ((coord_spacePoint q.1 q.2).symm.trans
    ((congrArg (fun v : Space => (!₂[v 0, v 1] : Plane)) e).trans (coord_spacePoint q'.1 q'.2))))
    (Subtype.ext (congrArg (fun v : Space => v 2) e))

/-- The arcs of the link of a tangle. -/
theorem arc_tangleLink (X : SlabTangle n h) (i : Fin n) (t : unitInterval) :
    (tangleLink X).arc i t = slabPoint n h (X.toFun i t) :=
  (congrArg ((tangleLink X).arc i) (projIcc_val zero_le_one t).symm).trans
    (isImage_surfaceLink X i t t.2)

/-- The points of the link of a tangle. -/
theorem carrier_tangleLink (X : SlabTangle n h) :
    (tangleLink X).carrier = {q | spacePoint q.1 q.2 ∈ X.image} := by
  ext q
  rw [Clasper.Link.mem_carrier, mem_ofPred_eq, SlabTangle.image, mem_iUnion]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, -⟩)
    · refine ⟨i, t, t.2, ?_⟩
      rw [arc_tangleLink, spacePoint_slabPoint (X.avoids i t t.2) (X.toFun_mem_slab i t.2)]
    · exact j.elim0
  · rintro ⟨i, t, ht, hq⟩
    refine .inl ⟨i, ⟨t, ht⟩, ?_⟩
    rw [arc_tangleLink, hq, slabPoint_spacePoint]
    exact Prod.ext rfl (projIcc_val zero_le_one q.2)

/-- A tangle in which a braid is inserted has what the first has off the box, and the braid. -/
theorem image_eq_of_isInserted {e : Space → Space} {A : Fin m → Set Space} {X Y : SlabTangle n h}
    (hI : IsInserted e ∅ A X Y) : Y.image = X.image \ e '' slotBox m ∪ e '' ⋃ p, A p := by
  obtain ⟨-, -, -, -, hY, hout⟩ := hI
  simp only [Finset.notMem_empty, not_false_eq_true, iUnion_true] at hY
  rw [← hY, SlabTangle.image, SlabTangle.image, iUnion_sdiff, iUnion_congr hout, ← iUnion_sdiff,
    sdiff_union_inter]

/-- The points of a link with the tangle of a braid in the slab of a chart, and those of the link
in the box of the braid. -/
theorem image_linkOf_thinTangle {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ Space H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M] {a c : ℕ}
    {o : Canon.ManifoldOrientation J M} {e : Space → M} {L : Canon.ProperLink J M c a}
    (hch : Canon.IsSlabChart o m e L) {w : BraidWord m}
    (hw : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1) :
    (hch.linkOf (thinTangle w hw)).image = L.image \ (e ∘ thinBox) '' slotBox m ∪
      (e ∘ thinBox) '' (⋃ p, strand w p '' Icc (-1) 2) ∧
    L.image ∩ (e ∘ thinBox) '' slotBox m = (e ∘ thinBox) '' ⋃ p : Fin m, slot p := by
  have he := hch.isPositiveEmbedding.1.injective
  have hI := BraidWord.isInserted_thinTangle w hw
  have hnil : (thinTangle ([] : BraidWord m) (by simp [Canon.BraidGroup.ofWord])).image =
      BraidWord.geometricBraid ([] : BraidWord m) := iUnion_congr fun p =>
    image_congr fun z _ => BraidWord.thinStrand_nil 1 p z
  have hsub : e '' (thinBox '' slotBox m) ⊆ e '' {p : Space | p 2 ∈ Icc (0 : ℝ) 1} := by
    refine image_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Ioo_subset_Icc_self (hI.2.1 x hx)
  constructor
  · rw [hch.linkOf_image_eq, image_eq_of_isInserted hI, hnil, image_union, image_sdiff he,
      ← hch.inter_slab, image_comp, image_comp, ← union_assoc]
    congr 1
    ext x
    have := @hsub x
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  · have hb := BraidWord.image_thinTangle_inter ([] : BraidWord m)
      (by simp [Canon.BraidGroup.ofWord])
    rw [image_comp e, image_comp e, show (⋃ p : Fin m, slot p) = ⋃ p, strand [] p '' Icc (-1) 2
      from rfl, ← hb, hnil, image_inter he, ← hch.inter_slab, inter_assoc,
      inter_eq_self_of_subset_right hsub]

/-- **A braid of a tree in a ball of a string link is a box move of tangles.** -/
theorem exists_isBoxMove {w : BraidWord (N + 2)} (hw : BraidWord.IsTreeWord N w)
    {g g' : Canon.ProperLink (Canon.surfaceCylinderModel (𝓡 2)) (planeOffLines n h × unitInterval)
      0 n}
    (hr : g.ReplacesBraid (spaceOrientation (planeOrientation n h)).toOther w g')
    (hg : ∀ i (b : Bool), g'.arc i (Clasper.fromEnd b 0) =
      ((feet n h i : planeOffLines n h), if b then 1 else 0)) :
    ∃ X Y : SlabTangle n h, IsBoxMove (2 * (N + 1)) X Y ∧
      g'.IsIsotopic (tangleLink X).toProperLink ∧ g.IsIsotopic (tangleLink Y).toProperLink := by
  have hp := hw.isPure
  obtain ⟨e, hch, hgY⟩ := hr.exists_isSlabChart hp
  obtain ⟨himg, hcross⟩ := image_linkOf_thinTangle hch hp
  set γ₀ := tangleLink (SlabTangle.straight n h)
  obtain ⟨X, hX⟩ := exists_equivalent_tangleLink (γ₀.ofProperLink g' hg)
  obtain ⟨ψ, hψ, hψ0, hψP, ha, -⟩ := id hX
  -- the ball moves along the ambient isotopy
  set j := ψ 1 ∘ e ∘ thinBox with hj
  have hjp : Canon.Skein.IsPositiveEmbedding (spaceOrientation (planeOrientation n h)).toOther j :=
    (BraidWord.isPositiveEmbedding_thinBox.comp hch.isPositiveEmbedding.2.1
      hch.isPositiveEmbedding.1.injective hch.isPositiveEmbedding.isOrientationPreserving).comp
      (ψ 1).contMDiff (ψ 1).injective ((Manifold.Orientation.preserves_toOther_iff _ _ _).2
        (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1))
  have hcar : (tangleLink X).carrier = ψ 1 '' g'.image := by
    rw [carrier_eq_image ha fun j => j.elim0, Clasper.Link.carrier_ofProperLink]
  set F : planeOffLines n h × unitInterval → Space := fun q => spacePoint q.1 q.2
  have hpre : ∀ Z : SlabTangle n h, (tangleLink Z).carrier = F ⁻¹' Z.image := carrier_tangleLink
  have hc : Crosses (fun p => spacePoint (j p).1 (j p).2) (∅ : Finset (Fin (N + 2))) X := by
    refine ⟨isPositiveEmbedding_spacePoint hjp, fun x _ => height_mem_of_isPositiveEmbedding hjp x,
      ?_, ?_⟩
    · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, image_empty]
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨hf, x, -, rfl⟩
      exact mem_planeOffLines_iff.1 (coord_spacePoint (j x).1 (j x).2 ▸ (j x).1.2) hf
    · simp only [Finset.notMem_empty, not_false_eq_true, iUnion_true]
      rw [show (fun p => spacePoint (j p).1 (j p).2) = F ∘ j from rfl, image_comp, image_comp,
        ← image_preimage_inter, ← hpre, hcar, hj, ← image_inter (f := ψ 1) (ψ 1).injective, hcross]
      simp only [image_comp]
  have hA : IsSlotArcs (∅ : Finset (Fin (N + 2))) (strand w) :=
    SlabTangle.isSlotArcs_map_strand (Φ := Diffeomorph.refl (𝓡 3) Space ∞) (fun _ _ => rfl) hp
      (by simp)
  have hI := hc.isInserted_insertArcs hA
  refine ⟨X, hc.insertArcs hA, ⟨N, w, ∅, _, _, .inl hw,
    fun h => Finset.notMem_empty 0 (h ▸ Finset.mem_univ 0), by simp; omega,
    ⟨w, Diffeomorph.refl (𝓡 3) Space ∞, rfl, fun _ _ => rfl, fun p => (image_id _).symm, by simp⟩,
    hI⟩, ?_, ?_⟩
  · exact .trans _ _ _ (.symm _ _ (Clasper.Link.isIsotopic_toProperLink_ofProperLink γ₀ g' hg))
      hX.isIsotopic_toProperLink
  · have hG := Clasper.Link.arc_end_linkOf (P := fun e : Fin n × Bool =>
      ((feet n h e.1 : planeOffLines n h), if e.2 then 1 else 0)) hch hg (thinTangle w hp)
    set G := γ₀.ofProperLink (hch.linkOf (thinTangle w hp)) hG
    have hGψ : G.Equivalent (G.mapDiffeomorph (ψ 1) (hψP 1)) :=
      ⟨ψ, hψ, hψ0, hψP, fun i => ⟨Diffeomorph.refl _ _ _, rfl, fun t => rfl⟩,
        fun i => i.elim0⟩
    refine .trans _ _ _ hgY (.trans _ _ _ (.symm _ _
      (Clasper.Link.isIsotopic_toProperLink_ofProperLink γ₀ _ hG)) (.trans _ _ _
        hGψ.isIsotopic_toProperLink (Canon.ProperLink.isIsotopic_of_image_eq ?_ ?_ ?_)))
    · have hpi : ∀ S : Set Space, F ⁻¹' ((fun p => spacePoint (j p).1 (j p).2) '' S) = j '' S :=
        fun S => (congrArg (F ⁻¹' ·) (image_comp F j S)).trans
          (preimage_image_eq _ injective_spacePoint)
      rw [Clasper.Link.image_toProperLink, Clasper.Link.image_toProperLink,
        Clasper.Link.carrier_mapDiffeomorph, Clasper.Link.carrier_ofProperLink, himg, hpre,
        image_eq_of_isInserted hI, preimage_union, preimage_sdiff, ← hpre, hcar, hpi, hpi,
        image_union, image_sdiff (f := ψ 1) (ψ 1).injective, ← image_comp, ← image_comp]
    · intro i
      simpa [G.arc_zero, (tangleLink _).arc_zero] using hψP 1 (i, false)
    · intro i
      simpa [G.arc_one, (tangleLink _).arc_one] using hψP 1 (i, true)

end Links5
