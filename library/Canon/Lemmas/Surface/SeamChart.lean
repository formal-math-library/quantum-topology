/-
A chart along the seam of two half-planes in a surface.
-/
import Canon.Lemmas.Manifold.HalfPlaneCollar
import Canon.Lemmas.Manifold.Seam.Smoothing
import Canon.Lemmas.Surface.EdgeGluingExists

/-!
# A chart along the seam

Two half-planes in a surface, glued along their boundary lines, form a plane.  Its inclusion is
smooth on both sides of the line, but in general not across it.  Near the line it can be changed to
a local diffeomorphism.

## Main result

* `Surface.HalfPlanes.exists_seamChart`
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Surface.HalfPlanes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- A map that factors over the half-plane is smooth with bijective differentials within a set. -/
theorem contMDiffOn_bijective_comp {f : EuclideanHalfSpace 2 → M}
    (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hf' : ∀ p, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p))
    (L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) {A : Set (ℝ × ℝ)} (hA : UniqueDiffOn ℝ A)
    {m : ℝ × ℝ → EuclideanHalfSpace 2} (hm : ∀ p ∈ A, (m p).1 = L p) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (f ∘ m) A ∧
      ∀ p ∈ A, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (f ∘ m) A p) := by
  have hms : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ m A :=
    Manifold.HalfPlaneCollar.contMDiffOn_halfPlane_of_eqOn L.contDiff.contMDiff.contMDiffOn hm
  refine ⟨hf.comp_contMDiffOn hms, fun p hp => ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) A p := (hA p hp).uniqueMDiffWithinAt
  have hmd := (hms p hp).mdifferentiableWithinAt (by simp)
  rw [mfderiv_comp_mfderivWithin p (hf.mdifferentiable (by simp) _) hmd hu]
  have h1 := mfderiv_comp_mfderivWithin p (g := incl 2)
    ((contMDiff_incl 2).mdifferentiable (by simp) (m p)) hmd hu
  rw [(hasMFDerivAt_incl 2 (m p)).mfderiv] at h1
  have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (incl 2 ∘ m) A p =
      (L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (mfderivWithin_congr (f₁ := incl 2 ∘ m) (f := L) hm (hm p hp)).trans
      (mfderivWithin_eq_fderivWithin.trans (L.hasFDerivWithinAt.fderivWithin (hA p hp)))
  have h3 : ⇑(mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) m A p) = L := funext fun v =>
    (DFunLike.congr_fun (h1.symm.trans h2) v)
  exact (hf' (m p)).comp (h3 ▸ L.bijective)

/-- **A chart along the seam.**  Let two half-planes in a surface be glued along their boundary
lines to an embedded plane, the line being in the interior of the surface.  If they are smooth with
bijective differentials, the plane agrees off a strip around the line with an embedded plane that is
smooth everywhere. -/
theorem exists_seamChart [IsManifold (𝓡∂ 2) ∞ M] {q : EuclideanSpace ℝ (Fin 2) → M}
    (hq : IsOpenEmbedding q) (hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (q ∘ glue))
    (hb : ∀ p, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (q ∘ glue) p))
    (hint : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 = 0 → (𝓡∂ 2).IsInteriorPoint (q z)) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → M, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ χ ∧ Injective χ ∧
      range χ = range q ∧ ∀ z, 1 ≤ |z 0| → χ z = q z := by
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm
  have he0 : ∀ p, e p 0 = p.2 := fun p => by simp [e]
  have hqe : IsOpenEmbedding (q ∘ e) := hq.comp e.toHomeomorph.isOpenEmbedding
  let Q := hqe.toOpenPartialHomeomorph (q ∘ e)
  -- the two sides
  have hside : ∀ (L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (j : EuclideanHalfSpace 2 →
      EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) {A : Set (ℝ × ℝ)}, UniqueDiffOn ℝ A →
      (∀ p ∈ A, 0 ≤ L p 0) → (∀ p, ∀ x : EuclideanHalfSpace 2, x.1 = L p → glue (j x) = e p) →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ((q ∘ glue) ∘ j) →
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ((q ∘ glue) ∘ j) x)) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Q A ∧
        ∀ p ∈ A, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Q A p) := by
    intro L j A hA hL hj hjs hjb
    classical
    let m : ℝ × ℝ → EuclideanHalfSpace 2 := fun p => if h : 0 ≤ L p 0 then ⟨L p, h⟩ else origin
    have hm : ∀ p ∈ A, (m p).1 = L p := fun p hp => congrArg Subtype.val (dif_pos (hL p hp))
    obtain ⟨h1, h2⟩ := contMDiffOn_bijective_comp hjs hjb L hA hm
    have h3 : ∀ p ∈ A, Q p = (((q ∘ glue) ∘ j) ∘ m) p := fun p hp =>
      (congrArg q (hj p _ (hm p hp))).symm
    refine ⟨h1.congr h3, fun p hp => ?_⟩
    have h4 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 2) h3 (h3 p hp)
    exact h4 ▸ h2 p hp
  have hup := hside e Sum.inl (A := Q.source ∩ {p | 0 ≤ p.2}) (by
      rw [inter_comm]
      exact (uniqueDiffOn_convex Manifold.Seam.convex_setOf_snd_nonneg ⟨((0 : ℝ), (1 : ℝ)),
        mem_interior.2 ⟨{p | 0 < p.2}, fun p (hp : 0 < p.2) => hp.le, isOpen_lt continuous_const
          continuous_snd, show (0 : ℝ) < 1 from one_pos⟩⟩).inter Q.open_source)
    (fun p hp => (he0 p).symm ▸ hp.2) (fun p x hx => hx) (hs.comp ContMDiff.inl)
    fun x => by rw [Manifold.mfderiv_comp_inl]; exact hb _
  have hlow := hside (e.trans (ContinuousLinearEquiv.neg ℝ)) Sum.inr
    (A := Q.source ∩ {p | p.2 ≤ 0}) (by
      rw [inter_comm]
      exact Manifold.Seam.uniqueDiffOn_setOf_snd_nonpos.inter Q.open_source)
    (fun p hp => by simpa [he0] using hp.2) (fun p x hx => by simp [glue_inr, hx])
    (hs.comp ContMDiff.inr)
    fun x => by rw [Manifold.mfderiv_comp_inr]; exact hb _
  obtain ⟨H, hH, hH', hHV, hHs, hHl, hHd⟩ := Manifold.Seam.exists_homeomorph_isLocalDiffeomorphAt Q
    (V := {p | |p.2| < 1}) (fun _ => mem_univ _) hlow.1 hup.1 (fun p hp h => hlow.2 p ⟨hp, h⟩)
    (fun s => hup.2 _ ⟨mem_univ _, show (0 : ℝ) ≤ 0 from le_rfl⟩) (fun s => hint _ (he0 _))
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const) fun s => by simp
  -- off the line the plane is smooth
  have hoff : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 ≠ 0 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ q z := by
    intro z hz
    obtain ⟨p, rfl⟩ := surjective_glue z
    have hp : p ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) := fun h => by
      rw [ModelWithCorners.boundary_disjointUnion] at h
      rcases h with h | h
      · exact hz (image_glue_inl_boundary.subset (mem_image_of_mem glue h))
      · exact hz (image_glue_inr_boundary.subset (mem_image_of_mem glue h))
    exact (isLocalDiffeomorphAt_glue hp).of_comp_right
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 hp) (.of_forall hs) (hb p))
  have hoffe : ∀ p : ℝ × ℝ, p.2 ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Q p :=
    fun p hp => (e.toDiffeomorph.isLocalDiffeomorph p).comp (hg := hoff _ ((he0 p).symm ▸ hp))
  -- the correction
  let HD : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    ⟨H.toEquiv, hH.contMDiff, hH'.contMDiff⟩
  have hsg : ∀ p, SignType.sign (H.symm p).2 = SignType.sign p.2 := fun p => by
    rw [← hHs, H.apply_symm_apply]
  let K : ℝ × ℝ → ℝ × ℝ := fun p => if 0 ≤ p.2 then H.symm p else p
  have hK0 : ∀ p, 0 ≤ (K p).2 ↔ 0 ≤ p.2 := fun p => by
    by_cases h : 0 ≤ p.2
    · rw [show K p = H.symm p from if_pos h, ← sign_nonneg_iff, hsg, sign_nonneg_iff]
    · rw [show K p = p from if_neg h]
  have hK : Bijective K := by
    refine ⟨fun p r h => ?_, fun r => ?_⟩
    · by_cases hp : 0 ≤ p.2
      · have hr : 0 ≤ r.2 := (hK0 r).1 (h ▸ (hK0 p).2 hp)
        exact H.symm.injective ((if_pos hp).symm.trans (h.trans (if_pos hr)))
      · have hr : ¬ 0 ≤ r.2 := fun hr => hp ((hK0 p).1 (h ▸ (hK0 r).2 hr))
        exact (if_neg hp).symm.trans (h.trans (if_neg hr))
    · by_cases hr : 0 ≤ r.2
      · refine ⟨H r, (if_pos ?_).trans (H.symm_apply_apply r)⟩
        rw [← sign_nonneg_iff, hHs, sign_nonneg_iff]
        exact hr
      · exact ⟨r, if_neg hr⟩
  have hF : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (Q ∘ K) := fun p => by
    rcases lt_trichotomy p.2 0 with h | h | h
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hoffe p h.ne) ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with r hr
      exact (congrArg Q (if_neg (not_le.2 hr))).symm
    · have h1 := hHd p.1
      rw [show (p.1, (0 : ℝ)) = p from Prod.ext rfl h.symm] at h1
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1
        (.of_forall fun r => (apply_ite Q _ _ _).symm)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((HD.symm.isLocalDiffeomorph p).comp (hg := hoffe (H.symm p) ?_)) ?_
      · have h1 := (hsg p).trans (sign_pos h)
        exact (sign_eq_one_iff.1 h1).ne'
      · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with r hr
        exact (congrArg Q (if_pos (le_of_lt hr))).symm
  refine ⟨(Q ∘ K) ∘ e.symm, fun z => (e.symm.toDiffeomorph.isLocalDiffeomorph z).comp (hg := hF _),
    (hqe.injective.comp hK.1).comp e.symm.injective, ?_, fun z hz => ?_⟩
  · rw [e.symm.surjective.range_comp, hK.2.range_comp]
    exact e.surjective.range_comp q
  · obtain ⟨p, rfl⟩ := e.surjective z
    rw [he0] at hz
    have h1 : K p = p := by
      by_cases h : 0 ≤ p.2
      · exact (if_pos h).trans ((H.symm_apply_eq).2 (hHV p (not_lt.2 hz)).symm)
      · exact if_neg h
    exact (congrArg (Q ∘ K) (e.symm_apply_apply p)).trans (congrArg Q h1)

end Surface.HalfPlanes
