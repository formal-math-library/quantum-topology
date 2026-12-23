import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLift
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleInverse
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy.Orientation

/-!
# An ideal triangle is its face

The face map of a triangulation of an ideal triangle is a homeomorphism from the closed standard
triangle. An orientation preserving homeomorphism of the standard triangle less its corners
extends to the corners, so it turns the sides round.

## Main results

* `Canon.MarkedSurface.IsIdealTriangle.bijOn_face`
* `Canon.MarkedSurface.IsIdealTriangle.exists_face_inverse`
* `Canon.exists_rotation_of_truncatedTriangle`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace Canon

namespace MarkedSurface.IsIdealTriangle

variable {S : MarkedSurface}

/-- An ideal triangle has one face only. -/
lemma face_eq (h : S.IsIdealTriangle) (T : IdealTriangulation S) (f g : Fin T.numFaces) :
    f = g := by
  obtain ⟨hF, -⟩ := h.numFaces_eq_one_and_side_injective T
  exact Fin.ext (by omega)

/-- Every edge of an ideal triangle is a side of its face. -/
lemma exists_side (h : S.IsIdealTriangle) (T : IdealTriangulation S) (f : Fin T.numFaces)
    (i : Fin T.numEdges) : ∃ n, T.side f n = i := by
  obtain ⟨⟨g, n⟩, hn⟩ := T.exists_side_eq i
  exact ⟨n, h.face_eq T g f ▸ hn⟩

/-- The face map of a triangulation of an ideal triangle is a bijection from the closed standard
triangle to the surface. -/
theorem bijOn_face (h : S.IsIdealTriangle) (T : IdealTriangulation S) (f : Fin T.numFaces) :
    BijOn (T.face f) stdTriangle univ := by
  classical
  obtain ⟨-, hinj⟩ := h.numFaces_eq_one_and_side_injective T
  obtain ⟨e⟩ := h.1
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace S.carrier := e.contractibleSpace
  set K := T.face f '' stdTriangle
  have hsub : Kᶜ ⊆ (S.marked : Set S.carrier) := by
    refine fun x hx => by_contra fun hm => hx ?_
    rcases T.cover x with hx' | ⟨i, hi⟩ | ⟨g, v, hv, rfl⟩
    · exact absurd hx' hm
    · obtain ⟨n, rfl⟩ := h.exists_side T f i
      obtain ⟨z, hz, rfl⟩ := (T.face_side f n).surjOn hi
      exact mem_image_of_mem _ (stdTriangleSide_subset n hz)
    · exact h.face_eq T g f ▸ mem_image_of_mem _ (stdTriangleInterior_subset hv)
  have hK : K = univ := (isClopen_iff.1
    ⟨(isCompact_stdTriangle.image_of_continuousOn (T.face_continuousOn f)).isClosed,
      isClosed_compl_iff.1 (S.marked.finite_toSet.subset hsub).isClosed⟩).resolve_left
        (Nonempty.image _ ⟨_, stdTriangleVertex_mem 0⟩).ne_empty
  have hvi : Function.Injective fun n => T.face f (stdTriangleVertex n) := by
    have him : (S.marked : Set S.carrier) ⊆ range fun n => T.face f (stdTriangleVertex n) := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ : x ∈ K := hK ▸ mem_univ x
      obtain ⟨n, rfl⟩ := (T.face_mem_marked_iff hz).1 hx
      exact mem_range_self n
    have hc : 3 ≤ (Finset.univ.image fun n => T.face f (stdTriangleVertex n)).card :=
      h.2.2.symm.le.trans (Finset.card_le_card fun x hx => by simpa using him hx)
    have hcard : (Finset.univ.image fun n => T.face f (stdTriangleVertex n)).card =
        (Finset.univ : Finset (Fin 3)).card := le_antisymm Finset.card_image_le hc
    exact fun a b hab => Finset.card_image_iff.1 hcard (by simp) (by simp) hab
  refine ⟨fun _ _ => mem_univ _, fun a ha b hb hab => ?_, fun x _ => (hK ▸ mem_univ x : x ∈ K)⟩
  by_cases hbi : b ∈ stdTriangleInterior
  · exact (T.eq_of_face_eq_interior ha hbi hab).2
  by_cases hai : a ∈ stdTriangleInterior
  · exact (T.eq_of_face_eq_interior hb hai hab.symm).2.symm
  rcases mem_stdTriangle_cases ha with h' | ⟨n, hn⟩ | ⟨n, hn⟩
  · exact absurd h' hai
  · rcases mem_stdTriangle_cases hb with h' | ⟨m, hm⟩ | ⟨m, hm⟩
    · exact absurd h' hbi
    · obtain rfl : n = m := hinj f <| by
        by_contra hne
        exact (T.edge_disjoint hne).notMem_of_mem_left ((T.face_side f n).mapsTo hn)
          (hab ▸ (T.face_side f m).mapsTo hm)
      exact (T.face_side f n).injOn hn hm hab
    · obtain ⟨t, ht, he⟩ := (T.face_side f n).mapsTo hn
      exact absurd ((T.face_mem_marked_iff hb).2 ⟨m, hm.symm⟩)
        (hab ▸ he ▸ (T.edge _).notMem_marked t ht)
  · rcases mem_stdTriangle_cases hb with h' | ⟨m, hm⟩ | ⟨m, hm⟩
    · exact absurd h' hbi
    · obtain ⟨t, ht, he⟩ := (T.face_side f m).mapsTo hm
      exact absurd (hab ▸ (T.face_mem_marked_iff ha).2 ⟨n, hn.symm⟩)
        (he ▸ (T.edge _).notMem_marked t ht)
    · subst hn hm
      exact congrArg stdTriangleVertex (hvi hab)

/-- In an ideal triangle the face map sends the triangle less its corners onto the punctured
triangle. -/
lemma bijOn_face_truncated (h : S.IsIdealTriangle) (T : IdealTriangulation S)
    (f : Fin T.numFaces) : BijOn (T.face f) truncatedTriangle S.punctured := by
  have hb := h.bijOn_face T f
  refine ⟨fun z hz => fun hm => hz.2 ((T.face_mem_marked_iff hz.1).1 hm),
    hb.injOn.mono fun z hz => hz.1, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
  exact ⟨z, ⟨hz, fun hv => hx ((T.face_mem_marked_iff hz).2 hv)⟩, rfl⟩

/-- In an ideal triangle the face map has a continuous inverse. -/
theorem exists_face_inverse (h : S.IsIdealTriangle) (T : IdealTriangulation S)
    (f : Fin T.numFaces) :
    ∃ e : S.carrier → EuclideanPlane, Continuous e ∧ MapsTo e S.punctured truncatedTriangle ∧
      LeftInvOn e (T.face f) stdTriangle ∧ ∀ x, T.face f (e x) = x := by
  have hb := h.bijOn_face T f
  have : CompactSpace stdTriangle := isCompact_iff_compactSpace.1 isCompact_stdTriangle
  let E : stdTriangle ≃ S.carrier := Equiv.ofBijective (fun z => T.face f z)
    ⟨fun a b e => Subtype.ext (hb.injOn a.2 b.2 e), fun x => by
      obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
      exact ⟨⟨z, hz⟩, rfl⟩⟩
  have hE : Continuous E := (T.face_continuousOn f).domRestrict
  refine ⟨fun x => (E.symm x : EuclideanPlane),
    continuous_subtype_val.comp hE.continuous_symm_of_equiv_compact_to_t2, fun x hx => ?_,
    fun z hz => congrArg Subtype.val (E.symm_apply_apply ⟨z, hz⟩), fun x => E.apply_symm_apply x⟩
  refine ⟨(E.symm x).2, fun hv => hx ?_⟩
  rw [show x = T.face f (E.symm x) from (E.apply_symm_apply x).symm]
  exact (T.face_mem_marked_iff (E.symm x).2).2 hv

end MarkedSurface.IsIdealTriangle

/-- The triangle less its corners is dense in the triangle. -/
lemma stdTriangle_subset_closure_truncated : stdTriangle ⊆ closure truncatedTriangle :=
  stdTriangle_subset_closure_interior.trans
    (closure_mono stdTriangleInterior_subset_truncatedTriangle)

/-- A self-map of the triangle less its corners with a continuous inverse has limits at the
corners, which are corners. -/
theorem exists_tendsto_of_truncatedTriangle {h h' : EuclideanPlane → EuclideanPlane}
    (hc : ContinuousOn h truncatedTriangle) (hc' : ContinuousOn h' truncatedTriangle)
    (hm : MapsTo h truncatedTriangle truncatedTriangle)
    (hm' : MapsTo h' truncatedTriangle truncatedTriangle)
    (hinv : ∀ z ∈ truncatedTriangle, h' (h z) = z) (n : Fin 3) :
    ∃ m, Tendsto h (𝓝[truncatedTriangle] stdTriangleVertex n) (𝓝 (stdTriangleVertex m)) := by
  set l := 𝓝[truncatedTriangle] stdTriangleVertex n
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (stdTriangle_subset_closure_truncated (stdTriangleVertex_mem n))
  have hT : ∀ᶠ z in l, h z ∈ truncatedTriangle := eventually_nhdsWithin_of_forall fun z hz => hm hz
  -- the values leave the compact parts
  have key : ∀ W : Set EuclideanPlane, IsOpen W → range stdTriangleVertex ⊆ W →
      ∀ᶠ z in l, h z ∈ W := by
    intro W hW hVW
    have hKs : stdTriangle \ W ⊆ truncatedTriangle := fun z hz => ⟨hz.1, fun hv => hz.2 (hVW hv)⟩
    have hK : IsClosed (h' '' (stdTriangle \ W)) :=
      ((isCompact_stdTriangle.diff hW).image_of_continuousOn (hc'.mono hKs)).isClosed
    have hv : stdTriangleVertex n ∉ h' '' (stdTriangle \ W) := fun ⟨z, hz, e⟩ =>
      (e ▸ hm' (hKs hz)).2 (mem_range_self n)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hv), hT,
      self_mem_nhdsWithin] with z hz hzT hz'
    exact by_contra fun hn => hz ⟨h z, ⟨hzT.1, hn⟩, hinv z hz'⟩
  obtain ⟨U, hU, hd⟩ := (finite_range stdTriangleVertex).t2_separation
  obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (key _ (isOpen_iUnion fun m => (hU (stdTriangleVertex m)).2)
      fun x ⟨m, hm⟩ => mem_iUnion.2 ⟨m, hm ▸ (hU x).1⟩))
  set C := ball (stdTriangleVertex n) r ∩ truncatedTriangle
  have hC : C ∈ l := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  obtain ⟨z₀, hz₀⟩ := Filter.nonempty_of_mem hC
  obtain ⟨m, hm₀⟩ := mem_iUnion.1 (hrU hz₀.1 hz₀.2)
  have hsub : h '' C ⊆ U (stdTriangleVertex m) ∪
      ⋃ j ∈ {j | stdTriangleVertex j ≠ stdTriangleVertex m}, U (stdTriangleVertex j) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hrU hz.1 hz.2)
    by_cases hjm : stdTriangleVertex j = stdTriangleVertex m
    · exact .inl (hjm ▸ hj)
    · exact .inr (mem_biUnion (x := j) hjm hj)
  have hdis : Disjoint (U (stdTriangleVertex m))
      (⋃ j ∈ {j | stdTriangleVertex j ≠ stdTriangleVertex m}, U (stdTriangleVertex j)) :=
    disjoint_iUnion₂_right.2 fun j hj => hd (mem_range_self m) (mem_range_self j) (Ne.symm hj)
  have hin : h '' C ⊆ U (stdTriangleVertex m) :=
    (((convex_ball _ r).inter convex_truncatedTriangle).isPreconnected.image h
      (hc.mono inter_subset_right)).subset_left_of_subset_union (hU _).2
        (isOpen_biUnion fun j _ => (hU _).2) hdis hsub ⟨h z₀, mem_image_of_mem h hz₀, hm₀⟩
  refine ⟨m, tendsto_nhds.2 fun W hW hmW => ?_⟩
  filter_upwards [hC, key _ (hW.union (isOpen_biUnion
    (s := {j | stdTriangleVertex j ≠ stdTriangleVertex m}) fun j _ => (hU (stdTriangleVertex j)).2))
    fun x ⟨j, hj⟩ => by
      by_cases hjm : stdTriangleVertex j = stdTriangleVertex m
      · exact .inl (hj ▸ hjm ▸ hmW)
      · exact .inr (mem_biUnion (x := j) hjm (hj ▸ (hU _).1))] with z hz hz'
  exact hz'.resolve_right (hdis.notMem_of_mem_left (hin (mem_image_of_mem h hz)))

/-- An orientation preserving homeomorphism of the triangle less its corners, interior to
interior, turns the sides round. -/
theorem exists_rotation_of_truncatedTriangle {h h' : EuclideanPlane → EuclideanPlane}
    (hc : ContinuousOn h truncatedTriangle) (hc' : ContinuousOn h' truncatedTriangle)
    (hm : MapsTo h truncatedTriangle truncatedTriangle)
    (hm' : MapsTo h' truncatedTriangle truncatedTriangle)
    (hinv : InvOn h' h truncatedTriangle truncatedTriangle)
    (hint : ∀ z ∈ truncatedTriangle, h z ∈ stdTriangleInterior ↔ z ∈ stdTriangleInterior)
    {c : EuclideanPlane} (hci : c ∈ stdTriangleInterior) (ho : IsOrientationPreservingAt h c) :
    ∃ d : Fin 3, ∀ k, ∀ z ∈ truncatedTriangle,
      h z ∈ stdTriangleSide (k + d) ↔ z ∈ stdTriangleSide k := by
  classical
  set H := extendFrom truncatedTriangle h
  set H' := extendFrom truncatedTriangle h'
  have hlim : ∀ {g g' : EuclideanPlane → EuclideanPlane}, ContinuousOn g truncatedTriangle →
      ContinuousOn g' truncatedTriangle → MapsTo g truncatedTriangle truncatedTriangle →
      MapsTo g' truncatedTriangle truncatedTriangle → (∀ z ∈ truncatedTriangle, g' (g z) = z) →
      ContinuousOn (extendFrom truncatedTriangle g) stdTriangle ∧
      (∀ z ∈ truncatedTriangle, extendFrom truncatedTriangle g z = g z) ∧
      ∀ n, extendFrom truncatedTriangle g (stdTriangleVertex n) ∈ range stdTriangleVertex := by
    intro g g' hg hg' hgm hgm' hgi
    have hl := exists_tendsto_of_truncatedTriangle hg hg' hgm hgm' hgi
    refine ⟨continuousOn_extendFrom stdTriangle_subset_closure_truncated fun z hz => ?_,
      extendFrom_extends hg, fun n => ?_⟩
    · by_cases hv : z ∈ range stdTriangleVertex
      · obtain ⟨n, rfl⟩ := hv
        exact ⟨_, (hl n).choose_spec⟩
      · exact ⟨g z, hg z ⟨hz, hv⟩⟩
    · obtain ⟨m, hm⟩ := hl n
      exact ⟨m, (extendFrom_eq (stdTriangle_subset_closure_truncated (stdTriangleVertex_mem n))
        hm).symm⟩
  obtain ⟨hHc, hHe, hHv⟩ := hlim hc hc' hm hm' hinv.1
  obtain ⟨hH'c, hH'e, hH'v⟩ := hlim hc' hc hm' hm hinv.2
  have hHm : MapsTo H stdTriangle stdTriangle := fun z hz => by
    by_cases hv : z ∈ range stdTriangleVertex
    · obtain ⟨n, rfl⟩ := hv
      obtain ⟨m, hm⟩ := hHv n
      show H (stdTriangleVertex n) ∈ stdTriangle
      rw [show H (stdTriangleVertex n) = stdTriangleVertex m from hm.symm]
      exact stdTriangleVertex_mem m
    · rw [show H z = h z from hHe z ⟨hz, hv⟩]
      exact (hm ⟨hz, hv⟩).1
  have hHinv : EqOn (H' ∘ H) id stdTriangle := by
    refine EqOn.of_subset_closure (s := truncatedTriangle) (fun z hz => ?_) (hH'c.comp hHc hHm)
      continuousOn_id (fun z hz => hz.1) stdTriangle_subset_closure_truncated
    show H' (H z) = z
    rw [show H z = h z from hHe z hz, show H' (h z) = h' (h z) from hH'e _ (hm hz)]
    exact hinv.1 hz
  have hHi : InjOn H stdTriangle := fun a ha b hb e =>
    (hHinv ha).symm.trans ((congrArg H' e).trans (hHinv hb))
  have hint' : MapsTo H stdTriangleInterior stdTriangleInterior := fun z hz => by
    have hz' := stdTriangleInterior_subset_truncatedTriangle hz
    rw [show H z = h z from hHe z hz']
    exact (hint z hz').2 hz
  have hfr : ∀ z ∈ frontier stdTriangle, z ∈ stdTriangle ∧ z ∉ stdTriangleInterior := fun z hz => by
    rwa [isCompact_stdTriangle.isClosed.frontier_eq, interior_stdTriangle] at hz
  have hHv' : ∀ z ∈ stdTriangle, H z ∈ range stdTriangleVertex ↔ z ∈ range stdTriangleVertex :=
    fun z hz => ⟨fun hv => by_contra fun hn => by
      rw [show H z = h z from hHe z ⟨hz, hn⟩] at hv
      exact (hm ⟨hz, hn⟩).2 hv, fun ⟨n, hn⟩ => hn ▸ hHv n⟩
  have hHf : MapsTo H (frontier stdTriangle) (frontier stdTriangle) := fun z hz => by
    obtain ⟨hz, hzi⟩ := hfr z hz
    rw [isCompact_stdTriangle.isClosed.frontier_eq, interior_stdTriangle]
    refine ⟨hHm hz, fun hi => ?_⟩
    by_cases hv : z ∈ range stdTriangleVertex
    · obtain ⟨m, hm⟩ := (hHv' z hz).2 hv
      exact (stdTriangleInterior_subset_truncatedTriangle hi).2 ⟨m, hm⟩
    · rw [show H z = h z from hHe z ⟨hz, hv⟩] at hi
      exact hzi ((hint z ⟨hz, hv⟩).1 hi)
  have hopen : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  have hoH : IsOrientationPreservingAt H c := by
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hopen c hci
    filter_upwards [ho, Ioo_mem_nhdsGT hε] with r ⟨F, hF, hFh⟩ hrε
    refine ⟨F, fun u => ?_, hFh⟩
    have hmem : c + r • (u : EuclideanPlane) ∈ truncatedTriangle := by
      refine stdTriangleInterior_subset_truncatedTriangle (hεs (mem_ball_iff_norm.2 ?_))
      rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
        Real.norm_eq_abs, abs_of_pos hrε.1]
      exact hrε.2
    rw [show H _ = h _ from hHe _ hmem,
      show H c = h c from hHe c (stdTriangleInterior_subset_truncatedTriangle hci)]
    exact hF u
  obtain ⟨d, hd⟩ := exists_rotation_of_isOrientationPreservingAt hHc hHi hint' hHf
    (fun z hz => hHv' z (hfr z hz).1) hci hoH
  refine ⟨d, fun k z hz => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · rcases mem_stdTriangle_cases hz.1 with hi | ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨i₀, i₁, i₂⟩ := (hint z hz).2 hi
      rcases stdTriangleSide_coord hk with ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩ <;>
        linarith [a.1, a.2.1, a.2.2]
    · have hj' := hd j hj
      rw [hHe z hz] at hj'
      obtain rfl : j = k := by
        by_contra hne
        exact (disjoint_stdTriangleSide fun e => hne (add_right_cancel e)).notMem_of_mem_left
          hj' hk
      exact hj
    · exact absurd ⟨j, hj.symm⟩ hz.2
  · rw [← show H z = h z from hHe z hz]
    exact hd k hk

end Canon

end
