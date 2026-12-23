import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Bordism.Higher.VerticalSpace

/-!
# Moving families of manifolds in the directions in which they are not cut

A family `M ⊆ ℝ^a × ℝ^k × |Δ^l|_e` over a box of the last `k` directions, proper over the box and
cut submersively over its intervals, keeps these properties under a map `x ↦ (H x, x.2)` that is
injective on `M` and near each of its points smooth with derivative injective in the first `a`
directions.  Such families serve both for framed tangles, whose first directions carry intervals
that they do not meet, and for bordisms, whose first directions are bounded.

## Main results

* `HigherBord.IsFamily n J M`: such a family of `n`-dimensional manifolds.
* `HigherBord.IsFamily.image`, `HigherBord.IsFamily.verticalSpace_image`: its images.
* `HigherBord.IsFamily.toPBord`: a bounded family as a simplex of embedded bordisms.
-/

open Filter Topology
open scoped ContDiff

namespace HigherBord

variable {a b n k l : ℕ} {K : Fin k → ℕ}

/-- A family of `n`-dimensional manifolds in `ℝ^a` times the boxes of the intervals `J`: it lies
over the boxes, is compact over compact sets of them, submerses onto the simplex and is cut
submersively over the intervals. -/
structure IsFamily (n : ℕ) (J : ∀ i, IntSimplex (K i) l) (M : Set (Total a k l)) : Prop where
  subset_box : ∀ x ∈ M, x.2 ∈ boxFamily J
  proper : ∀ Q : Set ((Fin k → ℝ) × ExtSimplex l), Q ⊆ boxFamily J → IsCompact Q →
    IsCompact (M ∩ Prod.snd ⁻¹' Q)
  submersion : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj a k l)
    (simplexDirection l) x.toAmbient
  cut_submersive : ∀ i j, ∀ x ∈ M, (J i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (J i).b j x.2.2 →
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (cutProj a k l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient

/-- A simplex of embedded bordisms is a family. -/
theorem PBordSimplex.isFamily (σ : PBordSimplex a n k K l) : IsFamily n σ.I σ.M :=
  ⟨σ.subset_box, σ.proper, σ.submersion, σ.cut_submersive⟩

variable {J : ∀ i, IntSimplex (K i) l} {M : Set (Total a k l)}

/-- The boxes of intervals form an open set. -/
theorem isOpen_boxes (J : ∀ i, IntSimplex (K i) l) : IsOpen (boxFamily J) := by
  simp only [boxFamily, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt (((J i).continuous_a 0).comp continuous_snd)
    ((continuous_apply i).comp continuous_fst)).inter
    (isOpen_lt ((continuous_apply i).comp continuous_fst)
      (((J i).continuous_b _).comp continuous_snd))

/-- The extended simplex is locally compact. -/
theorem ExtSimplex.isLocallyCompactSpace (l : ℕ) : LocallyCompactSpace (ExtSimplex l) :=
  (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- A family is closed over the boxes. -/
theorem IsFamily.mem_of_mem_closure (h : IsFamily n J M) {x : Total a k l} (hx : x ∈ closure M)
    (hbox : x.2 ∈ boxFamily J) : x ∈ M :=
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxes J) h.proper hx hbox

/-- A bounded family is a simplex of embedded bordisms. -/
def IsFamily.toPBord (h : IsFamily n J M) (hb : Bornology.IsBounded (Prod.fst '' M)) :
    PBordSimplex a n k K l where
  I := J
  M := M
  subset_box := h.subset_box
  isBounded := hb
  isClosed _ hx hbox := h.mem_of_mem_closure hx hbox
  proper := h.proper
  submersion := h.submersion
  cut_submersive := h.cut_submersive

/-- A property that holds near a point of the total space holds near it in the ambient space, read
at the points of the total space. -/
theorem Total.eventually_forall_toAmbient_eq {P : Total a k l → Prop} {x : Total a k l}
    (h : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ e in 𝓝 x.toAmbient, ∀ z : Total a k l, z.toAmbient = e → P z := by
  rw [Total.isInducing_toAmbient.nhds_eq_comap] at h
  exact eventually_comap.1 h

section Image

variable (h : IsFamily n J M) (H : Total a k l → Fin b → ℝ)
  (hloc : ∀ x ∈ M, ∃ G : Ambient a k l → Fin b → ℝ, ContDiff ℝ ∞ G ∧
    (∀ u, fderiv ℝ G x.toAmbient (u, 0, 0) = 0 → u = 0) ∧
    ∀ᶠ z in 𝓝[M] x, H z = G z.toAmbient)
  (hinj : Set.InjOn (fun x : Total a k l => ((H x, x.2) : Total b k l)) M)

include hloc in
/-- The moving map is continuous on the family. -/
theorem continuousOn_move :
    ContinuousOn (fun x : Total a k l => ((H x, x.2) : Total b k l)) M := by
  intro x hx
  obtain ⟨G, hG, -, heq⟩ := hloc x hx
  exact (((hG.continuous.comp Total.continuous_toAmbient).continuousWithinAt).congr_of_eventuallyEq
    heq (heq.self_of_nhdsWithin hx)).prodMk continuous_snd.continuousWithinAt

/-- The derivative of a moving map: the derivative of the moved coordinates and the identity. -/
theorem fderiv_move {G : Ambient a k l → Fin b → ℝ} (hG : ContDiff ℝ ∞ G) (e v : Ambient a k l) :
    fderiv ℝ (fun z : Ambient a k l => ((G z, z.2) : Ambient b k l)) e v =
      (fderiv ℝ G e v, v.2) := by
  have hd : HasFDerivAt (fun z : Ambient a k l => ((G z, z.2) : Ambient b k l))
      ((fderiv ℝ G e).prod (ContinuousLinearMap.snd ℝ (Fin a → ℝ) _)) e :=
    (hG.differentiable (by simp) e).hasFDerivAt.prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  rfl

include h hloc hinj

/-- Near the image of a point of the family, the image comes from near that point. -/
theorem IsFamily.eventually_mem_image_move {x : Total a k l} (hx : x ∈ M) {W : Set (Total a k l)}
    (hW : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 ((H x, x.2) : Total b k l), y ∈ (fun x => (H x, x.2)) '' M →
      y ∈ (fun x => (H x, x.2)) '' (M ∩ W) := by
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨Q, hQ, hxQ, hQJ⟩ := exists_compact_subset (isOpen_boxes J) (h.subset_box x hx)
  have hC : IsCompact ((M ∩ Prod.snd ⁻¹' Q) \ interior W) :=
    (h.proper Q hQJ hQ).diff isOpen_interior
  have hcl :=
    (hC.image_of_continuousOn ((continuousOn_move H hloc).mono fun z hz => hz.1.1)).isClosed
  have hnot : ((H x, x.2) : Total b k l) ∉
      (fun x => (H x, x.2)) '' ((M ∩ Prod.snd ⁻¹' Q) \ interior W) := by
    rintro ⟨z, ⟨⟨hzM, -⟩, hzW⟩, hz⟩
    exact hzW (hinj hzM hx hz ▸ mem_interior_iff_mem_nhds.2 hW)
  filter_upwards [hcl.isOpen_compl.mem_nhds hnot,
    (isOpen_interior.preimage continuous_snd).mem_nhds
      (show ((H x, x.2) : Total b k l) ∈ Prod.snd ⁻¹' interior Q from hxQ)] with y hy hyQ
  rintro ⟨z, hz, rfl⟩
  by_cases hzW : z ∈ W
  · exact ⟨z, ⟨hz, hzW⟩, rfl⟩
  · exact absurd ⟨z, ⟨⟨hz, interior_subset (s := Q) hyQ⟩, fun h' => hzW (interior_subset h')⟩,
      rfl⟩ hy

/-- The hypotheses of the local equation of an image at a point of the family. -/
theorem IsFamily.exists_move {x : Total a k l} (hx : x ∈ M) {G : Ambient a k l → Fin b → ℝ}
    (hG : ContDiff ℝ ∞ G) (hGinj : ∀ u, fderiv ℝ G x.toAmbient (u, 0, 0) = 0 → u = 0)
    (heq : ∀ᶠ z in 𝓝[M] x, H z = G z.toAmbient) :
    ContDiff ℝ ∞ (fun z : Ambient a k l => ((G z, z.2) : Ambient b k l)) ∧
      Function.Injective
        (fderiv ℝ (fun z : Ambient a k l => ((G z, z.2) : Ambient b k l)) x.toAmbient) ∧
      ((G x.toAmbient, x.toAmbient.2) : Ambient b k l) = Total.toAmbient (H x, x.2) ∧
      (∀ᶠ e in 𝓝 x.toAmbient, e ∈ Total.toAmbient '' M →
        ((G e, e.2) : Ambient b k l) ∈ Total.toAmbient '' ((fun x => (H x, x.2)) '' M)) ∧
      ∀ W ∈ 𝓝 x.toAmbient, ∀ᶠ e in 𝓝 ((G x.toAmbient, x.toAmbient.2) : Ambient b k l),
        e ∈ Total.toAmbient '' ((fun x => (H x, x.2)) '' M) →
        e ∈ (fun z : Ambient a k l => ((G z, z.2) : Ambient b k l)) ''
          (Total.toAmbient '' M ∩ W) := by
  have hx0 : H x = G x.toAmbient := heq.self_of_nhdsWithin hx
  have heq' := eventually_nhdsWithin_iff.1 heq
  refine ⟨hG.prodMk contDiff_snd, ?_, ?_, ?_, fun W hW => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    rw [fderiv_move hG] at hv
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    have hv' : v = (v.1, 0, 0) := Prod.ext rfl hv2
    refine Prod.ext (hGinj v.1 ?_) hv2
    rw [← hv']
    exact hv1
  · rw [← hx0]
    rfl
  · filter_upwards [Total.eventually_forall_toAmbient_eq heq'] with e he
    rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, Prod.ext (he z rfl hz) rfl⟩
  · have hW' : Total.toAmbient ⁻¹' W ∩ {z | z ∈ M → H z = G z.toAmbient} ∈ 𝓝 x :=
      inter_mem (Total.continuous_toAmbient.continuousAt.preimage_mem_nhds hW) heq'
    have h2 := Total.eventually_forall_toAmbient_eq
      (h.eventually_mem_image_move H hloc hinj hx hW')
    rw [show ((G x.toAmbient, x.toAmbient.2) : Ambient b k l) =
      Total.toAmbient ((H x, x.2) : Total b k l) by rw [← hx0]; rfl]
    filter_upwards [h2] with e he
    rintro ⟨y, hy, rfl⟩
    obtain ⟨z, ⟨hz, hzW, hzeq⟩, hzy⟩ := he y rfl hy
    exact ⟨z.toAmbient, ⟨⟨z, hz, rfl⟩, hzW⟩, by rw [← hzy]; exact Prod.ext (hzeq hz).symm rfl⟩

/-- **Families move to families.** -/
theorem IsFamily.image : IsFamily n J ((fun x : Total a k l => ((H x, x.2) : Total b k l)) '' M)
    where
  subset_box := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.subset_box x hx
  proper Q hQJ hQ := by
    rw [← Set.image_inter_preimage]
    exact (h.proper Q hQJ hQ).image_of_continuousOn
      ((continuousOn_move H hloc).mono Set.inter_subset_left)
  submersion := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨G, hG, hGinj, heq⟩ := hloc x hx
    obtain ⟨hΦ, hΦinj, hΦx, h1, h2⟩ := h.exists_move H hloc hinj hx hG hGinj heq
    rw [← hΦx]
    exact (h.submersion x hx).image hΦ hΦinj h1 h2 fun e => by rw [fderiv_move hG]; rfl
  cut_submersive i j := by
    rintro _ ⟨x, hx, rfl⟩ hja hjb
    obtain ⟨G, hG, hGinj, heq⟩ := hloc x hx
    obtain ⟨hΦ, hΦinj, hΦx, h1, h2⟩ := h.exists_move H hloc hinj hx hG hGinj heq
    rw [← hΦx]
    exact (h.cut_submersive i j x hx hja hjb).image hΦ hΦinj h1 h2 fun e => by
      rw [fderiv_move hG]; rfl

/-- The vertical spaces of the image of a family are the images of the vertical spaces under the
derivative in the moved coordinates and the identity in the others. -/
theorem IsFamily.verticalSpace_image {x : Total a k l} (hx : x ∈ M)
    {G : Ambient a k l → Fin b → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGinj : ∀ u, fderiv ℝ G x.toAmbient (u, 0, 0) = 0 → u = 0)
    (heq : ∀ᶠ z in 𝓝[M] x, H z = G z.toAmbient) (u : (Fin b → ℝ) × (Fin k → ℝ)) :
    u ∈ verticalSpace ((fun x : Total a k l => ((H x, x.2) : Total b k l)) '' M) (H x, x.2) ↔
      ∃ v ∈ verticalSpace M x, fderiv ℝ G x.toAmbient (v.1, v.2, 0) = u.1 ∧ v.2 = u.2 := by
  obtain ⟨-, c, F, -, hF, -⟩ := h.submersion x hx
  obtain ⟨hΦ, hΦinj, hΦx, h1, h2⟩ := h.exists_move H hloc hinj hx hG hGinj heq
  rw [verticalSpace, Submodule.mem_comap, ← hΦx,
    tangentSpace_image hF ⟨x, hx, rfl⟩ hΦ hΦinj h1 h2, Submodule.mem_map]
  constructor
  · rintro ⟨e, he, heu⟩
    have heu' : ((fderiv ℝ G x.toAmbient e, e.2) : Ambient b k l) = (u.1, u.2, 0) :=
      (fderiv_move hG _ e).symm.trans heu
    obtain ⟨e1, e2, e3⟩ := e
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 heu'
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
    obtain rfl : e3 = 0 := h6
    exact ⟨(e1, e2), Submodule.mem_comap.2 he, h3, h5⟩
  · rintro ⟨v, hv, h3, h4⟩
    refine ⟨(v.1, v.2, 0), Submodule.mem_comap.1 hv, ?_⟩
    refine (fderiv_move hG _ _).trans ?_
    rw [h3, h4]
    rfl

end Image

end HigherBord
