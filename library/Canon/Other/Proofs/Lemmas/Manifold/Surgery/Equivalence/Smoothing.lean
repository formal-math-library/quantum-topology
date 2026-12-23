import Canon.Other.Proofs.Lemmas.Manifold.BallExtension
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic

/-!
# Homeomorphisms off finitely many points give diffeomorphisms

A homeomorphism of closed oriented three-manifolds which is an orientation-preserving local
diffeomorphism off finitely many points is changed in a small ball about each of these points to
an orientation-preserving diffeomorphism.

## Main results

* `Canon.exists_positive_modelSpace_embedding`
* `Canon.IsHomeomorphicOffPoints.exists_diffeomorph`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- On space a map preserves the standard orientation exactly where the determinant of its
derivative is positive. -/
private theorem preservesOrientationAt_space_iff {f : E3 → E3} {x : E3} :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) f x ↔
      0 < (fderiv ℝ f x).det := by
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) f x).toLinearMap _ _ ↔ _
  rw [show differential (𝓡 3) (𝓡 3) f x = fderiv ℝ f x from mfderiv_eq_fderiv]
  exact preservesOrientation_self_iff_det_pos _ _

/-- An open set about a point of an oriented three-manifold contains a copy of space centred at
the point, parametrised compatibly with the orientation. -/
theorem exists_positive_modelSpace_embedding (M : ClosedOrientedManifold 3) {U : Set M.carrier}
    (hU : IsOpen U) {x : M.carrier} (hx : x ∈ U) :
    ∃ c : E3 → M.carrier, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ c ∧ IsOpenEmbedding c ∧ range c ⊆ U ∧
      c 0 = x ∧ ∀ y, PreservesOrientationAt (standardOrientation 3) M.orientation c y := by
  have key : ∀ c : E3 → M.carrier, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ c →
      PreservesOrientationAt (standardOrientation 3) M.orientation c 0 →
      ∀ y, PreservesOrientationAt (standardOrientation 3) M.orientation c y := fun c hc h y =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => (hc z).contMDiffAt.of_le (by simp))
      (fun z _ => bijective_differential (hc z) (by simp)) (mem_univ _) h (mem_univ y)
  obtain ⟨c, hc, hemb, hcU, hc0⟩ := exists_modelSpace_embedding_subset (E := E3) hU hx
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := M.orientation)
    (bijective_differential (hc 0) (by simp)) with h | h
  · exact ⟨c, hc, hemb, hcU, hc0, key c hc h⟩
  let R : E3 ≃ₘ[ℝ] E3 := (ContinuousLinearEquiv.neg ℝ (M := E3)).toDiffeomorph
  have hcR : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (c ∘ R) := fun y =>
    (R.isLocalDiffeomorph y).comp _ _ (hc _)
  have hR0 : R 0 = 0 := neg_zero
  refine ⟨c ∘ R, hcR, hemb.comp R.toHomeomorph.isOpenEmbedding,
    (range_comp_subset_range _ _).trans hcU, by rw [comp_apply, hR0, hc0], key _ hcR ?_⟩
  refine (preservesOrientationAt_or_neg (bijective_differential (hcR 0) (by simp))).resolve_right
    fun hn => ?_
  have hd : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) R 0 :=
    (show PreservesOrientationAt (standardOrientation 3) (-M.orientation) c (R 0) by
      rwa [hR0]).of_comp_left hn ((hc _).mdifferentiableAt (by simp))
        (R.contMDiff.mdifferentiableAt (by simp))
  rw [preservesOrientationAt_space_iff] at hd
  have hfd : fderiv ℝ R 0 = -ContinuousLinearMap.id ℝ E3 :=
    (ContinuousLinearEquiv.neg ℝ (M := E3)).fderiv.trans (ContinuousLinearMap.ext fun v => rfl)
  rw [hfd, ContinuousLinearMap.det, show ((-ContinuousLinearMap.id ℝ E3 : E3 →L[ℝ] E3) :
      E3 →ₗ[ℝ] E3) = (-1 : ℝ) • LinearMap.id by ext; simp,
    LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin] at hd
  norm_num at hd

variable {M N : ClosedOrientedManifold 3}

/-- One of the exceptional points is removed. -/
private theorem exists_fewer_points (h : M.carrier ≃ₜ N.carrier) {P : Set M.carrier}
    (hP : P.Finite) {p : M.carrier}
    (hd : ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x ∧
      PreservesOrientationAt M.orientation N.orientation h x) :
    ∃ h' : M.carrier ≃ₜ N.carrier, ∀ x ∉ P \ {p}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h' x ∧
      PreservesOrientationAt M.orientation N.orientation h' x := by
  obtain ⟨d, hdl, hde, -, hd0, hdo⟩ :=
    exists_positive_modelSpace_embedding N isOpen_univ (mem_univ (h p))
  obtain ⟨c, hcl, hce, hcU, hc0, hco⟩ := exists_positive_modelSpace_embedding M
    (((hP.sdiff (t := {p})).isClosed.isOpen_compl).inter
      (hde.isOpen_range.preimage h.continuous))
    (show p ∈ (P \ {p})ᶜ ∩ h ⁻¹' range d from ⟨fun hm => hm.2 rfl, 0, hd0⟩)
  have hin : ∀ x, h (c x) ∈ range d := fun x => (hcU (mem_range_self x)).2
  choose f hf using hin
  have hfc : Continuous f := by
    rw [hde.isInducing.continuous_iff, show d ∘ f = h ∘ c from funext hf]
    exact h.continuous.comp hce.continuous
  have hfi : Injective f := fun a b e =>
    hce.injective (h.injective (by rw [← hf, ← hf, e]))
  have hPc : ∀ x : E3, x ≠ 0 → c x ∉ P := fun x hx hm =>
    (hcU (mem_range_self x)).1 ⟨hm, fun e => hx (hce.injective (e.trans hc0.symm))⟩
  have hfl : ∀ x : E3, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧
      0 < (fderiv ℝ f x).det := fun x hx => by
    obtain ⟨hl, ho⟩ := hd (c x) (hPc x hx)
    have hhc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (h ∘ c) x := (hcl x).comp _ _ hl
    have hdf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (d ∘ f) x :=
      hhc.congr_of_eventuallyEq (.of_forall hf)
    have hfl := (hdl (f x)).of_comp hfc.continuousAt hdf
    refine ⟨hfl, preservesOrientationAt_space_iff.1 ?_⟩
    refine (hdo (f x)).of_comp_left ?_ ((hdl (f x)).mdifferentiableAt (by simp))
      (hfl.mdifferentiableAt (by simp))
    rw [show d ∘ f = h ∘ c from funext hf]
    exact (show PreservesOrientationAt M.orientation N.orientation h (c x) from ho).comp (hco x)
      (hl.mdifferentiableAt (by simp)) ((hcl x).mdifferentiableAt (by simp))
  obtain ⟨g, hg, hgd, hgi, hgb, hgf⟩ := exists_smooth_eqOn_compl_unitBall hfc hfi fun x hx =>
    ⟨contMDiffAt_iff_contDiffAt.1 (hfl x hx).1.contMDiffAt, (hfl x hx).2⟩
  classical
  let B : Set M.carrier := c '' ball 0 1
  let h' : M.carrier → N.carrier := fun x => if hx : x ∈ B then d (g hx.choose) else h x
  have h'c : ∀ x, h' (c x) = d (g x) := fun x => by
    by_cases hx : c x ∈ B
    · simp only [h', dif_pos hx]
      exact congrArg (fun y => d (g y)) (hce.injective hx.choose_spec.2)
    · simp only [h', dif_neg hx]
      rw [hgf fun hm => hx (mem_image_of_mem c hm), hf]
  have h'out : ∀ x ∉ B, h' x = h x := fun x hx => dif_neg hx
  have himg : ∀ x ∈ B, ∃ y ∈ B, h' x = h y := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hze⟩ := hgb.le (mem_image_of_mem g hx)
    exact ⟨c z, mem_image_of_mem c hz, by rw [h'c, ← hze, hf]⟩
  have hinj : Injective h' := fun a b e => by
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
    · obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, rfl⟩ := hb
      rw [h'c, h'c] at e
      rw [hgi (hde.injective e)]
    · obtain ⟨z, hz, hze⟩ := himg a ha
      rw [e, h'out b hb] at hze
      exact absurd (h.injective hze ▸ hz) hb
    · obtain ⟨z, hz, hze⟩ := himg b hb
      rw [← e, h'out a ha] at hze
      exact absurd (h.injective hze ▸ hz) ha
    · rw [h'out a ha, h'out b hb] at e
      exact h.injective e
  have hsurj : Surjective h' := fun y => by
    by_cases hy : h.symm y ∈ B
    · obtain ⟨z, hz, hze⟩ := hy
      obtain ⟨x, -, hx⟩ := hgb.ge (mem_image_of_mem f hz)
      exact ⟨c x, by rw [h'c, hx, hf, hze, h.apply_symm_apply]⟩
    · exact ⟨h.symm y, by rw [h'out _ hy, h.apply_symm_apply]⟩
  have hK : IsClosed (c '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hce.continuous).isClosed
  have hnear : ∀ x ∉ c '' closedBall (0 : E3) 1, h' =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact h'out y fun ⟨z, hz, hzy⟩ => hy ⟨z, ball_subset_closedBall hz, hzy⟩
  have hgl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hg.contMDiff.contMDiffOn hgi.injOn (fun y _ => by
      rw [mfderiv_eq_fderiv]
      exact (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (fderiv ℝ g y)
        (hgd y).ne').bijective) (mem_univ x)
  have hcg : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h' (c x) ∧
      PreservesOrientationAt M.orientation N.orientation h' (c x) := fun x => by
    have hdg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (d ∘ g) x := (hgl x).comp _ _ (hdl _)
    have e : h' ∘ c = d ∘ g := funext h'c
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h' (c x) :=
      (hcl x).of_comp_right (e ▸ hdg)
    refine ⟨hl, (hco x).of_comp_right ?_ (hl.mdifferentiableAt (by simp))
      ((hcl x).mdifferentiableAt (by simp))⟩
    rw [e]
    exact (hdo (g x)).comp (preservesOrientationAt_space_iff.2 (hgd x))
      ((hdl _).mdifferentiableAt (by simp)) ((hgl x).mdifferentiableAt (by simp))
  have hcont : Continuous h' := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨y, rfl⟩ := hx
      exact (hcg y).1.contMDiffAt.continuousAt
    · exact h.continuous.continuousAt.congr
        (hnear x fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩).symm
  refine ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h' ⟨hinj, hsurj⟩), fun x hx => ?_⟩
  by_cases hxc : x ∈ range c
  · obtain ⟨y, rfl⟩ := hxc
    exact hcg y
  have hxp : x ∉ P := fun hm => hx ⟨hm, fun e => hxc ⟨0, hc0.trans e.symm⟩⟩
  have e := hnear x fun ⟨z, _, hz⟩ => hxc ⟨z, hz⟩
  exact ⟨(hd x hxp).1.congr_of_eventuallyEq e, (hd x hxp).2.congr e⟩

/-- A homeomorphism off finitely many points gives an orientation-preserving diffeomorphism. -/
theorem IsHomeomorphicOffPoints.exists_diffeomorph (h : IsHomeomorphicOffPoints M N) :
    ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier,
      IsOrientationPreserving M.orientation N.orientation φ := by
  obtain ⟨e, P, hP, -, hd⟩ := h
  suffices ∀ P : Set M.carrier, P.Finite → ∀ e : M.carrier ≃ₜ N.carrier,
      (∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x ∧
        PreservesOrientationAt M.orientation N.orientation e x) →
      ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier,
        IsOrientationPreserving M.orientation N.orientation φ from this P hP e hd
  intro P hP
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    intro e he
    have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := fun x => (he x (notMem_empty x)).1
    exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective hl e.bijective,
      fun x => (he x (notMem_empty x)).2⟩
  | @insert p S hpS hS ih =>
    intro e he
    obtain ⟨e', he'⟩ := exists_fewer_points e (hS.insert p) (p := p) he
    exact ih e' fun x hx => he' x fun hm => hx (hm.1.resolve_left hm.2)

end Canon

end
