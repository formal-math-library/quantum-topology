/-
Every Ricci flow with surgery is that of a history.
-/
import Canon.Lemmas.Links3.Proofs.RicciFlow.SurgeryStage
import Canon.Lemmas.Links3.Proofs.RicciFlow.WithSurgery
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Ricci flows with surgery as histories

A history of the proofs whose identifications are smooth isometries is a Ricci flow with surgery,
`Published3.Links.WithSurgery.ofHistory`. Conversely every Ricci flow with surgery arises in this
way as long as its manifolds are orientable and not empty. The values of an identification outside
the surviving part play no role.

## Main results

* `Published3.Links.WithSurgery.identification`: the identification at an official surgery.
* `Published3.Links.WithSurgery.exists_ofHistory_eq`: every Ricci flow with surgery on non-empty
  orientable manifolds is that of a history.
-/

open scoped Manifold ContDiff
open Bundle Set Riemannian.Surgery

noncomputable section

set_option maxSynthPendingDepth 3

namespace Published3.Links.WithSurgery

universe u

/-- The inverse of an isometry is an isometry. -/
theorem inner_mfderiv_symm {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : N => TangentSpace (𝓡 3) x)}
    {e : OpenPartialHomeomorph M N} (hd : e.MDifferentiable (𝓡 3) (𝓡 3))
    (he : ∀ x ∈ e.source, ∀ v w, h.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
      (mfderiv (𝓡 3) (𝓡 3) e x w) = g.inner x v w) {y : N} (hy : y ∈ e.target)
    (v w : TangentSpace (𝓡 3) y) :
    g.inner (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) (mfderiv (𝓡 3) (𝓡 3) e.symm y w) =
      h.inner y v w := by
  have hv (v : TangentSpace (𝓡 3) y) : mfderiv (𝓡 3) (𝓡 3) e (e.symm y)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y v) = v := DFunLike.congr_fun (hd.comp_symm_deriv hy) v
  have hp (p q : N) (hpq : p = q) (v w : EuclideanSpace ℝ (Fin 3)) :
      h.inner p v w = h.inner q v w := by rw [hpq]
  rw [← he _ (e.map_target hy), hv, hv]
  exact hp _ _ (e.right_inv hy) v w

section Identification

variable {P Q : RicciFlow.Stage.{u}} [Nonempty P.carrier] [Nonempty Q.carrier]
  (S : RicciFlow.Surgery P Q)

/-- The identification of the new manifold with the old one at an official surgery. -/
def identification : OpenPartialHomeomorph Q.carrier P.carrier where
  toFun := Function.extend S.embed Subtype.val fun _ => Classical.arbitrary _
  invFun := Function.extend Subtype.val S.embed fun _ => Classical.arbitrary _
  source := range S.embed
  target := S.kept
  map_source' := by
    rintro _ ⟨x, rfl⟩
    rw [S.isOpenEmbedding_embed.injective.extend_apply]
    exact x.2
  map_target' x hx := ⟨⟨x, hx⟩, (Subtype.val_injective.extend_apply S.embed _ ⟨x, hx⟩).symm⟩
  left_inv' := by
    rintro _ ⟨x, rfl⟩
    rw [S.isOpenEmbedding_embed.injective.extend_apply, Subtype.val_injective.extend_apply]
  right_inv' x hx := by
    rw [Subtype.val_injective.extend_apply S.embed _ ⟨x, hx⟩,
      S.isOpenEmbedding_embed.injective.extend_apply]
  open_source := S.isOpenEmbedding_embed.isOpen_range
  open_target := S.kept.isOpen
  continuousOn_toFun := by
    rintro _ ⟨x, rfl⟩
    refine (S.isOpenEmbedding_embed.continuousAt_iff.1 ?_).continuousWithinAt
    rw [Function.extend_comp S.isOpenEmbedding_embed.injective]
    exact continuous_subtype_val.continuousAt
  continuousOn_invFun x hx := by
    refine (S.kept.isOpenEmbedding'.continuousAt_iff (x := ⟨x, hx⟩).1 ?_).continuousWithinAt
    rw [Function.extend_comp Subtype.val_injective]
    exact S.contMDiff_embed.continuous.continuousAt

/-- The inverse of the identification is the position of the surviving part. -/
theorem identification_symm_apply (x : S.kept) :
    (identification S).symm x = S.embed x :=
  Subtype.val_injective.extend_apply S.embed (fun _ => Classical.arbitrary _) x

/-- The identification is a smooth isometry. -/
theorem isometry_identification :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (identification S) (identification S).source ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (identification S).symm (identification S).target ∧
    ∀ x ∈ (identification S).source, ∀ v w, (P.metric P.finish).inner (identification S x)
      (mfderiv (𝓡 3) (𝓡 3) (identification S) x v) (mfderiv (𝓡 3) (𝓡 3) (identification S) x w) =
        (Q.metric Q.start).inner x v w := by
  let e : OpenPartialHomeomorph P.carrier Q.carrier := (identification S).symm
  have hcoe (x : S.kept) : e x = S.embed x := identification_symm_apply S x
  have hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source := fun x hx => by
    refine (contMDiffAt_subtype_iff (U := S.kept) (x := ⟨x, hx⟩).1 ?_).contMDiffWithinAt
    exact (funext hcoe : (fun x : S.kept => e x) = S.embed) ▸ S.contMDiff_embed ⟨x, hx⟩
  have hi : ∀ x ∈ e.source, ∀ v w, (Q.metric Q.start).inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
      (mfderiv (𝓡 3) (𝓡 3) e x w) = (P.metric P.finish).inner x v w := fun x hx v w => by
    have h1 : ∀ f : S.kept → Q.carrier, f = S.embed →
        (Q.metric Q.start).inner (f ⟨x, hx⟩) (mfderiv (𝓡 3) (𝓡 3) f ⟨x, hx⟩ v)
          (mfderiv (𝓡 3) (𝓡 3) f ⟨x, hx⟩ w) = (P.metric P.finish).inner x v w := by
      rintro _ rfl
      have h := S.inner_embed ⟨x, hx⟩ v w
      rw [Manifold.mfderiv_opens_subtype_val] at h
      exact h
    have h2 := h1 (fun x => e x) (funext hcoe)
    have h3 : mfderiv (𝓡 3) (𝓡 3) (fun x : S.kept => e x) ⟨x, hx⟩ =
        (mfderiv (𝓡 3) (𝓡 3) e x).comp (mfderiv (𝓡 3) (𝓡 3) Subtype.val (⟨x, hx⟩ : S.kept)) :=
      mfderiv_comp (⟨x, hx⟩ : S.kept)
        ((hs.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    rw [h3, Manifold.mfderiv_opens_subtype_val] at h2
    exact h2
  have hb (x) (hx : x ∈ e.source) : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e x) := by
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓡 3) (𝓡 3) e x).toLinearMap
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      by_contra hne
      refine ((P.metric P.finish).pos x v hne).ne ?_
      rw [← hi x hx v v, show mfderiv (𝓡 3) (𝓡 3) e x v = 0 from hv]
      simp
    exact ⟨hL, (LinearMap.injective_iff_surjective (f := L)).1 hL⟩
  have hs' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target := fun y hy =>
    (e.contMDiffAt_symm_of_bijective_mfderiv hy (by simp)
      (hs.contMDiffAt (e.open_source.mem_nhds (e.map_target hy)))
      (hb _ (e.map_target hy))).contMDiffWithinAt
  exact ⟨hs', hs, fun y hy v w => inner_mfderiv_symm
    ⟨hs.mdifferentiableOn (by simp), hs'.mdifferentiableOn (by simp)⟩ hi hy v w⟩

end Identification

variable {A B : Stage.{u}} [Nonempty (ofStage A).carrier] [Nonempty (ofStage B).carrier]
  (S : RicciFlow.Surgery (ofStage A) (ofStage B))

/-- The identification is one of the proofs. -/
theorem isIsometry_identification : IsIsometry A B (identification S) :=
  have h := isometry_identification S
  ⟨S.finish_eq_start.symm, h.1, h.2.1, h.2.2⟩

/-- An official surgery is the one of its identification. -/
theorem ofSurgery_identification :
    ofSurgery _ (isIsometry_identification S) = S := by
  have h : (fun x : S.kept => (identification S).symm x) = S.embed :=
    funext (identification_symm_apply S)
  obtain ⟨h1, K, f, h2, h3, h4⟩ := S
  dsimp only at h
  simp only [ofSurgery]
  congr 1

/-- **Every Ricci flow with surgery on non-empty orientable manifolds is that of a history.** -/
theorem exists_ofHistory_eq {P : RicciFlow.Stage.{u}} (F : RicciFlow.WithSurgery P)
    (hF : ∀ G ∈ F.parts, Nonempty G.1.carrier ∧
      Nonempty (Manifold.Orientation (𝓡 3) G.1.carrier)) :
    ∃ (S : Stage.{u}) (H : History S) (h : IsHistory H),
      (⟨ofStage S, ofHistory H h⟩ : Σ P, RicciFlow.WithSurgery P) = ⟨P, F⟩ := by
  induction F with
  | smooth P =>
    have hP := hF _ (List.mem_singleton_self _)
    exact ⟨SurgeryStage.stageEquiv.symm ⟨P, hP.2⟩, .start _, trivial, rfl⟩
  | @surgery P Q F S ih =>
    have hQ := hF _ List.mem_cons_self
    obtain ⟨A, H, h, e⟩ := ih fun R hR => hF R (List.mem_cons_of_mem _ hR)
    cases e
    have hA : ⟨ofStage A, ofHistory H h⟩ ∈ (ofHistory H h).parts := by
      cases H <;> exact List.mem_cons_self
    have : Nonempty (ofStage A).carrier := (hF _ (List.mem_cons_of_mem _ hA)).1
    let B : Stage.{u} := SurgeryStage.stageEquiv.symm ⟨Q, hQ.2⟩
    have : Nonempty (ofStage B).carrier := hQ.1
    let S' : RicciFlow.Surgery (ofStage A) (ofStage B) := S
    exact ⟨B, .surgery H B (identification S'), ⟨h, isIsometry_identification S'⟩,
      congrArg (fun T : RicciFlow.Surgery (ofStage A) (ofStage B) =>
        (⟨ofStage B, .surgery (ofHistory H h) T⟩ : Σ P, RicciFlow.WithSurgery P))
          (ofSurgery_identification S')⟩

end Published3.Links.WithSurgery
