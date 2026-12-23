/-
Half-spaces attached along an open part of the boundary.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Manifold3.ColourCover.HalfSpace.Slide
import Canon.Lemmas.Manifold3.ColourCover.HalfSpace.Stationary

/-!
# Attaching a half-space does not change the interior

If a space is a manifold with boundary and a product of that boundary with a half-line, glued
along the boundary, then the interior of the manifold is homeomorphic to the whole space, by a
map fixed on any given compact set: the slides along collars of compact parts of the boundary
move the interior over every compact set.

## Main results

* `Manifold3.exists_homeomorph_of_attached`.
-/

noncomputable section

open Set Topology Function Port Port.OpenCollarExtension

namespace Manifold3

variable {n : ℕ} [NeZero n]

/-- The interior of a manifold with an attached open collar engulfs every compact set of the
extension, keeping any compact part of itself fixed, so that it is homeomorphic to the
extension. -/
theorem exists_homeomorph_interior_extension {M : Type*} [TopologicalSpace M]
    (h : IsTopologicalManifoldWithBoundary n M) {K : Set M} (hK : IsCompact K)
    (hKb : Disjoint K (manifoldBoundary n M)) :
    ∃ e : ↥(manifoldBoundary n M)ᶜ ≃ₜ OpenCollarExtension n M,
      ∀ x : ↥(manifoldBoundary n M)ᶜ, x.1 ∈ K → e x = incl n M x.1 := by
  have := h.t2Space
  have := h.secondCountable
  have := h.locallyCompactSpace
  have hb : IsClosed (manifoldBoundary n M) := isClosed_manifoldBoundary
  have hN : IsClosed {p : M × ℝ | p.2 = 0 ∨ p.1 ∈ manifoldBoundary n M ∧ 0 ≤ p.2} :=
    (isClosed_eq continuous_snd continuous_const).union
      ((hb.preimage continuous_fst).inter (isClosed_le continuous_const continuous_snd))
  have : LocallyCompactSpace (OpenCollarExtension n M) :=
    hN.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (OpenCollarExtension n M) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  have hπ : Continuous fun z : OpenCollarExtension n M => z.1.1 :=
    continuous_fst.comp continuous_subtype_val
  set U₀ := (fun z : OpenCollarExtension n M => z.1.1) ⁻¹' (manifoldBoundary n M)ᶜ with hU₀
  have hlevel : ∀ z ∈ U₀, z.1.2 = 0 := fun z hz => z.2.resolve_right fun hz' => hz hz'.1
  obtain ⟨e, he⟩ := exists_homeomorph_of_engulfing (hb.isOpen_compl.preimage hπ)
    (fun K' hK' hK'c L hL => by
      obtain ⟨k, hk, hLk⟩ := exists_compact_superset (hL.image hπ)
      obtain ⟨f, hf1, hf0, -, hf01⟩ := exists_continuous_one_zero_of_isCompact (hL.image hπ)
        isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hLk)
      obtain ⟨R, hR⟩ := hL.bddAbove_image (continuous_snd.comp continuous_subtype_val).continuousOn
      obtain ⟨a, ha, hslide⟩ := exists_slide h (hk.inter_right hb) inter_subset_right
        (hK'c.image hπ).isClosed (disjoint_left.2 fun x hx hxZ => by
          obtain ⟨z, hz, rfl⟩ := hx
          exact hK' hz hxZ.2)
      obtain ⟨G, hGK, hin, hout⟩ := hslide (fun x => -(max R 0 + 1) * f x)
        (f.continuous.const_mul _)
        (fun x hx hxZ => by simp [hf0 fun h' => hxZ ⟨interior_subset h', hx⟩])
        fun x _ => lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
          (by linarith [le_max_right R 0]) (hf01 x).1) ha
      refine ⟨G, fun z hz => ?_, fun z hz => ⟨G.symm z, ?_, G.apply_symm_apply z⟩⟩
      · have hz' : z = incl n M z.1.1 := Subtype.ext (Prod.ext rfl (hlevel z (hK' hz)))
        rw [hz']
        exact hGK _ (mem_image_of_mem _ hz)
      · show (G.symm z).1.1 ∉ manifoldBoundary n M
        by_cases hzb : z.1.1 ∈ manifoldBoundary n M
        · refine (hout z hzb ?_ _ (G.apply_symm_apply z)).2
          rw [hf1 (mem_image_of_mem _ hz), Pi.one_apply, mul_one]
          have h1 : z.1.2 ≤ R := hR (mem_image_of_mem _ hz)
          linarith [le_max_left R 0]
        · exact (hin z hzb _ (G.apply_symm_apply z) fun x _ => mul_nonpos_of_nonpos_of_nonneg
            (by linarith [le_max_right R 0]) (hf01 x).1).2)
    (hK.image (incl n M).continuous) (image_subset_iff.2 fun x hx => disjoint_left.1 hKb hx)
  let j : ↥(manifoldBoundary n M)ᶜ ≃ₜ U₀ :=
    { toFun := fun x => ⟨incl n M x.1, x.2⟩
      invFun := fun z => ⟨z.1.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl (hlevel z.1 z.2).symm))
      continuous_toFun := ((incl n M).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hπ.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨j.trans e, fun x hx => he (j x) (mem_image_of_mem _ hx)⟩

/-- **Attaching half-spaces.**  If a space is the union of a closed manifold `M` and a closed
product `A` of its boundary `E` with a half-line, glued along `E`, the interior of `M` is
homeomorphic to the whole space by a map fixed on a given compact subset of it. -/
theorem exists_homeomorph_of_attached {X : Type*} [TopologicalSpace X] {M A E : Set X}
    (hM : TopManifold.IsTopologicalManifold n M)
    (hE : TopManifold.boundary n M = Subtype.val ⁻¹' E) (hMc : IsClosed M) (hAc : IsClosed A)
    (hMA : M ∩ A = E) (huniv : M ∪ A = univ) (H : E × Ici (0 : ℝ) ≃ₜ A)
    (hH : ∀ x : E, (H (x, ⟨0, self_mem_Ici⟩) : X) = x) {K : Set X} (hK : IsCompact K)
    (hKM : K ⊆ M \ E) :
    ∃ e : ↥(M \ E) ≃ₜ X, ∀ x : ↥(M \ E), (x : X) ∈ K → e x = x := by
  classical
  have hbd : manifoldBoundary n M = Subtype.val ⁻¹' E := by
    refine Eq.trans (Set.ext fun x => ⟨fun hx => ?_, fun hx ⟨φ, hφ⟩ =>
      TopManifold.notMem_boundary_of_mem_source φ hφ hx⟩) hE
    obtain ⟨φ, hφ⟩ | ⟨_, Φ, hΦ, h0⟩ := hM.2.2 x
    exacts [absurd ⟨φ, hφ⟩ hx, ⟨Φ, hΦ, h0⟩]
  obtain ⟨e, he⟩ := exists_homeomorph_interior_extension
    ⟨hM.t2Space, hM.secondCountableTopology, hM.exists_halfSpace_chart⟩
    (K := Subtype.val ⁻¹' K)
    (IsInducing.subtypeVal.isCompact_preimage' hK
      (by rw [Subtype.range_coe]; exact hKM.trans sdiff_subset))
    (disjoint_left.2 fun x hx hxb => (hKM hx).2 (by rwa [hbd] at hxb))
  have hEb : ∀ {z : OpenCollarExtension n M}, z.1.1 ∈ manifoldBoundary n M → (z.1.1 : X) ∈ E :=
    fun {z} hz => (Set.ext_iff.1 hbd _).1 hz
  -- the extension is the whole space
  let F : OpenCollarExtension n M → X := fun z =>
    if hz : z.1.1 ∈ manifoldBoundary n M then
      H (⟨z.1.1, hEb hz⟩, ⟨max z.1.2 0, mem_Ici.2 (le_max_right _ _)⟩)
    else z.1.1
  have hF0 : ∀ z : OpenCollarExtension n M, z.1.2 = 0 → F z = z.1.1 := fun z hz => by
    by_cases hzb : z.1.1 ∈ manifoldBoundary n M
    · show dite _ _ _ = _
      rw [dif_pos hzb]
      refine Eq.trans ?_ (hH ⟨z.1.1, hEb hzb⟩)
      simp [hz]
    · exact dif_neg hzb
  have hFb : ∀ (z : OpenCollarExtension n M) (hz : z.1.1 ∈ manifoldBoundary n M),
      F z = H (⟨z.1.1, hEb hz⟩, ⟨max z.1.2 0, mem_Ici.2 (le_max_right _ _)⟩) :=
    fun z hz => dif_pos hz
  have hπ : Continuous fun z : OpenCollarExtension n M => z.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hFc : Continuous F := by
    refine continuousOn_univ.1 ?_
    rw [← (eq_univ_of_forall fun z : OpenCollarExtension n M =>
      (z.2.imp id And.left : z ∈ {z : OpenCollarExtension n M | z.1.2 = 0} ∪
        {z : OpenCollarExtension n M | z.1.1 ∈ manifoldBoundary n M}))]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
      (isClosed_manifoldBoundary.preimage hπ)
    · exact (continuous_subtype_val.comp hπ).continuousOn.congr fun z hz => hF0 z hz
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (H.continuous.comp ?_)).congr fun z => (hFb z.1 z.2).symm
      exact (((continuous_subtype_val.comp hπ).comp continuous_subtype_val).subtype_mk _).prodMk
        ((((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).max
          continuous_const).subtype_mk _)
  have hMA' : ∀ x : X, x ∉ M → x ∈ A := fun x hx => (huniv.symm.subset (mem_univ x)).resolve_left hx
  have hmem : ∀ (x : A), ((H.symm x).1 : X) ∈ M := fun x =>
    (hMA.symm.subset (H.symm x).1.2).1
  let G : X → OpenCollarExtension n M := fun x =>
    if hx : x ∈ M then ⟨(⟨x, hx⟩, 0), Or.inl rfl⟩
    else ⟨(⟨(H.symm ⟨x, hMA' x hx⟩).1, hmem _⟩, (H.symm ⟨x, hMA' x hx⟩).2), Or.inr
      ⟨(Set.ext_iff.1 hbd _).2 (H.symm ⟨x, hMA' x hx⟩).1.2, (H.symm ⟨x, hMA' x hx⟩).2.2⟩⟩
  have hGA : ∀ (x : X) (hx : x ∈ A), (G x).1 =
      (⟨(H.symm ⟨x, hx⟩).1, hmem _⟩, ((H.symm ⟨x, hx⟩).2 : ℝ)) := fun x hx => by
    by_cases hxM : x ∈ M
    · have hxE : x ∈ E := hMA.subset ⟨hxM, hx⟩
      have e0 : H.symm ⟨x, hx⟩ = (⟨x, hxE⟩, ⟨0, self_mem_Ici⟩) :=
        H.symm_apply_eq.2 (Subtype.ext (hH ⟨x, hxE⟩).symm)
      simp only [G, dif_pos hxM, e0]
    · simp only [G, dif_neg hxM]
  have hGc : Continuous G := by
    refine continuous_induced_rng.2 (continuousOn_univ.1 ?_)
    rw [← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hMc hAc
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).congr fun x => by simp [G, x.2]
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ?_ fun x => (hGA x.1 x.2).symm
      exact ((continuous_subtype_val.comp (continuous_fst.comp H.symm.continuous)).subtype_mk
        _).prodMk (continuous_subtype_val.comp (continuous_snd.comp H.symm.continuous))
  have hGF : ∀ z, G (F z) = z := fun z => by
    rcases z.2 with hz | ⟨hzb, hz⟩
    · rw [hF0 z hz]
      exact Subtype.ext (by simp [G, z.1.1.2, ← hz])
    · refine Subtype.ext ?_
      rw [hFb z hzb, hGA _ (Subtype.prop _)]
      simp [hz]
  have hFG : ∀ x, F (G x) = x := fun x => by
    by_cases hx : x ∈ M
    · rw [hF0 _ (by simp [G, hx])]
      simp [G, hx]
    · have hb : (G x).1.1 ∈ manifoldBoundary n M := by
        rw [hGA x (hMA' x hx)]
        exact (Set.ext_iff.1 hbd _).2 (H.symm ⟨x, hMA' x hx⟩).1.2
      have e2 : max ((H.symm ⟨x, hMA' x hx⟩).2 : ℝ) 0 = (H.symm ⟨x, hMA' x hx⟩).2 :=
        max_eq_left (H.symm ⟨x, hMA' x hx⟩).2.2
      rw [hFb _ hb]
      simp [hGA x (hMA' x hx), e2]
  let j : ↥(M \ E) ≃ₜ ↥(manifoldBoundary n M)ᶜ :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun hb => x.2.2 ((Set.ext_iff.1 hbd _).1 hb)⟩
      invFun := fun z => ⟨z.1.1, z.1.2, fun hE' => z.2 ((Set.ext_iff.1 hbd _).2 hE')⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨(j.trans e).trans ⟨⟨F, G, hGF, hFG⟩, hFc, hGc⟩, fun x hx => ?_⟩
  show F (e (j x)) = x
  rw [he (j x) hx, hF0 _ rfl]
  rfl

end Manifold3
