/-
The polyhedron of a triangulated surface cut open.
-/
import Canon.Lemmas.PL.CutOpen.Proofs.ChainComplex
import Canon.Lemmas.PL.CutOpen.Proofs.Flags
import Canon.Lemmas.TopManifold.Basic.Basic

/-!
# Surfaces cut open are surfaces with boundary

Let `R` be an open set of simplices of a triangulated surface.  The surface cut open along the other
simplices is a surface, with what lies over their edges in its boundary.

## Main results

* `PL.IsOpenPart.isTopologicalManifold`: it is a surface.
* `PL.IsOpenPart.mem_boundary`: part of its boundary.
-/

open Set Topology Canon.TriangleSurface SpineModels

noncomputable section

namespace PL

/-- An embedding of an open part of `X` onto an open part of the half-space is a chart of `X`. -/
private theorem exists_chart {E : Type*} [TopologicalSpace E] {n : ℕ} [NeZero n] {X U : Set E}
    {f : E → Fin n → ℝ} (hU : IsOpen U) (hf : IsEmbedding ((X ∩ U).domRestrict f))
    (hW : ∃ W, IsOpen W ∧ f '' (X ∩ U) = W ∩ {y | 0 ≤ y 0}) {x : X} (hx : x.1 ∈ U) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ e.source := by
  obtain ⟨W, hW, hfW⟩ := hW
  let j : ↥(X ∩ U) → X := inclusion inter_subset_left
  have hj : IsOpenEmbedding j := by
    refine ⟨.inclusion _, ?_⟩
    have h : range j = Subtype.val ⁻¹' U := (range_inclusion _).trans (ext fun y => by simp)
    exact h ▸ hU.preimage continuous_subtype_val
  let h : EuclideanHalfSpace n → Fin n → ℝ := fun z => WithLp.ofLp z.1
  have hh : Continuous h := (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  let g : ↥(X ∩ U) → EuclideanHalfSpace n := fun y =>
    ⟨WithLp.toLp 2 (f y), (hfW.subset (mem_image_of_mem f y.2)).2⟩
  have hg : IsOpenEmbedding g := by
    refine ⟨.of_comp (((PiLp.continuous_toLp 2 _).comp hf.continuous).subtype_mk _) hh hf, ?_⟩
    have hr : range g = h ⁻¹' W := by
      refine ext fun z => ⟨?_, fun hz => ?_⟩
      · rintro ⟨y, rfl⟩
        exact (hfW.subset (mem_image_of_mem f y.2)).1
      · obtain ⟨y, hy, hyz⟩ := hfW.superset ⟨hz, z.2⟩
        exact ⟨⟨y, hy⟩, Subtype.ext (congrArg (WithLp.toLp 2) hyz)⟩
    exact hr ▸ hW.preimage hh
  have : Nonempty ↥(X ∩ U) := ⟨⟨x, x.2, hx⟩⟩
  refine ⟨hj.toOpenPartialHomeomorph.symm.trans hg.toOpenPartialHomeomorph, ?_, trivial⟩
  exact hj.toOpenPartialHomeomorph_target.superset ⟨⟨x, x.2, hx⟩, rfl⟩

variable {V : Type*} [DecidableEq V] {T : Finset (Finset V)} {R : Set (Finset V)} [Fintype (Side R)]
  {a b c : Side R}

omit [DecidableEq V] in
open Classical in
/-- The simplices of the complex of chains are the faces of the flags. -/
theorem IsOpenPart.mem_faces_iff (h : IsOpenPart T R) (h3 : ∀ t ∈ T, t.card = 3)
    {s : Finset (Side R → ℝ)} : s ∈ (chainComplex (Side R)).faces ↔
      s.Nonempty ∧ ∃ t ∈ (flags R).image (Finset.image corner), s ⊆ t := by
  constructor
  · intro hs
    obtain ⟨b, hb, rfl⟩ := mem_faces_realise_iff.1 hs
    obtain ⟨hne, hc⟩ := mem_faces_orderComplex_iff.1 hb
    obtain ⟨t, ht, hbt⟩ := h.exists_flag h3 hne fun x hx y hy _ => hc x hx y hy
    exact ⟨hne.image _, _, Finset.mem_image_of_mem _ ht, Finset.image_subset_image hbt⟩
  · rintro ⟨hne, _, hu, hst⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hbt, rfl⟩ := Finset.subset_image_iff.1 hst
    exact image_corner_mem_faces_iff.2 ⟨Finset.image_nonempty.1 hne, fun x hx y hy =>
      (h.sum_flag h3 ht).2.1.total (hbt hx) (hbt hy)⟩

open Classical in
/-- A surface cut open is a surface with boundary. -/
theorem IsOpenPart.isTopologicalManifold (h : IsOpenPart T R) (hT : IsSurface T) :
    TopManifold.IsTopologicalManifold 2 (chainComplex (Side R)).space := by
  have hK : (chainComplex (Side R)).toPreAbstractSimplicialComplex =
      Published2.Links.TriangleSurface.complex ((flags R).image (Finset.image corner)) :=
    PreAbstractSimplicialComplex.ext (Set.ext fun s => h.mem_faces_iff hT.card_eq)
  have hX : Canon.IsPLManifoldSet 2 (chainComplex (Side R)).space :=
    HandleCalculus.isPLManifoldSet_space
      ((Published2.Links.TriangleSurface.isCombinatorialManifoldWithBoundary_iff_isSurface
        (fun u hu => ?_) hK).2 ((h.isSurface_flags hT).image corner_injective.injOn))
  · have : ProperSpace (Side R → ℝ) := inferInstance
    refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
    obtain ⟨U, f, hf, hxU⟩ := hX x.1 x.2
    exact exists_chart hf.isOpen hf.isEmbedding hf.exists_isOpen hxU
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.card_image_of_injective _ corner_injective, (h.sum_flag hT.card_eq ht).1]

omit [DecidableEq V] [Fintype (Side R)] in
/-- A side of an edge outside `R` contains one triangle. -/
theorem IsOpenPart.eq_of_mem_side (h : IsOpenPart T R) (h3 : ∀ t ∈ T, t.card = 3)
    (ha : a.face ∉ R) (h2 : a.face.card = 2) {t u : Finset V} (ht : t ∈ a.side) (hu : u ∈ a.side) :
    t = u := by
  have hs : SameSide R a.face t u := (Side.side_eq ht).subset hu
  induction hs with
  | rel t u htu =>
    obtain ⟨htR, huR, hat, htu⟩ := htu
    obtain ⟨-, t', ht', hut'⟩ := h.nonempty_and u huR
    have h4 := Finset.card_lt_card (hat.ssubset_of_ne fun e => ha (e ▸ htR))
    have h5 := (Finset.card_le_card hut').trans_eq (h3 _ ht')
    exact Finset.eq_of_subset_of_card_le htu (by omega)
  | refl => rfl
  | symm _ _ _ ih => exact (ih hu ht).symm
  | trans _ _ _ h₁ _ ih ih' =>
    have hv := (Side.side_eq ht).symm.subset h₁
    exact (ih ht hv).trans (ih' hv hu)

omit [DecidableEq V] in
open Classical in
/-- The points over the edges outside `R` lie on the boundary. -/
theorem IsOpenPart.mem_boundary (h : IsOpenPart T R) (h3 : ∀ t ∈ T, t.card = 3)
    {y : Side R → ℝ} (hy : y ∈ cutSpace R) (hb : IsTop y b) (hba : b ≤ a) (ha : a.face ∉ R)
    (h2 : a.face.card = 2) : y ∈ ((chainComplex (Side R)).boundary 2).space := by
  obtain ⟨h0, h1, hc⟩ := mem_cutSpace.1 hy
  have hyK : y ∈ (chainComplex (Side R)).space := mem_space_chainComplex.2 ⟨h0, h1, hc⟩
  have hflag {t : Finset (Side R)} (ht : t ∈ flags R) (hat : a ∈ t) :
      ∃ d z, d < a ∧ a < z ∧ z.face ∈ a.side ∧ z.face ∈ R ∧ t = {d, a, z} := by
    obtain ⟨d, x, z, hdx, hxz, rfl⟩ := mem_flags.1 ht
    obtain ⟨hd, -, hz⟩ := h.card_face h3 hdx hxz
    have hax : a = x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hat
      rcases hat with rfl | rfl | rfl
      · omega
      · rfl
      · omega
    subst hax
    have hzR := (h.face_mem h3 hz).2
    exact ⟨d, z, hdx, hxz, hxz.le.2 (Side.face_mem_side hzR), hzR, rfl⟩
  let s : Finset (Side R) := Finset.univ.filter fun x => y x ≠ 0
  have hs {x : Side R} (hx : x ∈ s) : y x ≠ 0 := (Finset.mem_filter.1 hx).2
  have hsa {x : Side R} (hx : x ∈ s) : x ≤ a := (hb.2 x (hs hx)).trans hba
  obtain ⟨t, ht, hst⟩ := h.exists_flag h3 (Finset.insert_nonempty a s) (by
    rw [Finset.coe_insert]
    exact IsChain.insert (fun x hx x' hx' _ => hc x x' (hs hx) (hs hx')) fun x hx _ =>
      .inr (hsa hx))
  obtain ⟨hat, hst⟩ := Finset.insert_subset_iff.1 hst
  obtain ⟨d, z, hda, haz, hza, hzR, rfl⟩ := hflag ht hat
  have hsd : s ⊆ {d, a} := fun x hx => by
    have := hst hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    refine this.imp_right (Or.resolve_right · ?_)
    rintro rfl
    exact haz.not_ge (hsa hx)
  have hsne : s.Nonempty := ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, hb.1⟩⟩
  have hface {u : Finset (Side R)} (hu : u.Nonempty) (hut : u ⊆ {d, a, z}) :
      u.image corner ∈ (chainComplex (Side R)).faces := image_corner_mem_faces_iff.2
    ⟨hu, fun x hx x' hx' => (h.sum_flag h3 ht).2.1.total (hut hx) (hut hx')⟩
  have hdaz : ({d, a} : Finset (Side R)) ⊆ {d, a, z} :=
    Finset.insert_subset_insert d (by simp)
  refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨s.image corner, ⟨hface hsne hst,
    ({d, a} : Finset (Side R)).image corner, hface (Finset.insert_nonempty _ _) hdaz,
    Finset.image_subset_image hsd, ?_, ({d, a, z} : Finset (Side R)).image corner,
    ⟨hface (Finset.insert_nonempty _ _) subset_rfl, Finset.image_subset_image hdaz, ?_⟩, ?_⟩,
    Canon.openFace_subset_convexHull _ (mem_openFace_chainComplex hyK)⟩
  · rw [Finset.card_image_of_injective _ corner_injective, Finset.card_pair hda.ne]
  · rw [Finset.card_image_of_injective _ corner_injective, (h.sum_flag h3 ht).1]
  · rintro w ⟨hw, haw, hw3⟩
    obtain ⟨u, hu, rfl⟩ := mem_faces_realise_iff.1 hw
    obtain ⟨hne, hc⟩ := mem_faces_orderComplex_iff.1 hu
    rw [Finset.card_image_of_injective _ corner_injective] at hw3
    obtain ⟨t, ht', hut⟩ := h.exists_flag h3 hne fun x hx y hy _ => hc x hx y hy
    obtain rfl := Finset.eq_of_subset_of_card_le hut (by rw [hw3, (h.sum_flag h3 ht').1])
    rw [Finset.image_subset_image_iff corner_injective, Finset.insert_subset_iff,
      Finset.singleton_subset_iff] at haw
    obtain ⟨d', z', hda', haz', hza', -, rfl⟩ := hflag ht' haw.2
    have hdd : d = d' := by
      have := haw.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | e
      · exact e
      · exact absurd e hda.ne
      · exact absurd (e ▸ hda) haz'.not_gt
    rw [hdd, Side.eq_of_mem hzR (h.eq_of_mem_side h3 ha h2 hza hza')]

omit [Fintype (Side R)] in
/-- A side of a vertex on an edge outside `R` lies below a side of such an edge. -/
theorem IsOpenPart.exists_edge_ge (h : IsOpenPart T R) (hT : IsSurface T) {v : V}
    (ha : a.face = {v}) {e : Finset V} (he : e ∈ edges T) (hve : v ∈ e) (heR : e ∉ R) :
    ∃ b, a ≤ b ∧ b.face ∉ R ∧ b.face.card = 2 := by
  have key {t e : Finset V} (ht : t ∈ a.side) (het : e ⊆ t) (hve : v ∈ e) (heR : e ∉ R)
      (he : e ∈ edges T) : ∃ b, a ≤ b ∧ b.face ∉ R ∧ b.face.card = 2 :=
    ⟨Side.of (Side.mem_and_subset ht).1 het ⟨v, hve⟩, (Side.le_iff ht (Side.mem_side_of _ _ _)).2
      (ha.subset.trans (Finset.singleton_subset_iff.2 hve)), heR, (mem_edges.1 he).1⟩
  obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
  obtain ⟨c, hac, hc⟩ := h.exists_ge a
  have hvc : v ∈ c.face := hac.1 (ha ▸ Finset.mem_singleton_self v)
  have hca := hac.2 (Side.face_mem_side (h.face_mem hT.card_eq (hT.card_eq _ hc)).2)
  suffices H : t ∈ a.side ∨ ∃ b, a ≤ b ∧ b.face ∉ R ∧ b.face.card = 2 from
    H.elim (key · het hve heR he) id
  have := hT.star_connected v c.face hc hvc t ht (het hve)
  clear het ht
  induction this with
  | refl => exact .inl hca
  | @tail t₁ t₂ _ h12 ih =>
    refine ih.elim (fun h1 => ?_) .inr
    obtain ⟨-, ht₂, d, hd, hvd, hd1, hd2⟩ := h12
    by_cases hdR : d ∈ R
    · have hR := (Side.mem_and_subset h1).1
      have had : a.face ⊆ d := ha ▸ Finset.singleton_subset_iff.2 hvd
      left
      rw [Side.side_eq h1]
      exact (SameSide.of_subset hdR hR had hd1).symm.trans
        (.of_subset hdR (h.mem_of_subset d hdR t₂ ht₂ t₂ subset_rfl hd2) had hd2)
    · exact .inr (key h1 hd1 hvd hdR hd)

end PL
