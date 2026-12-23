/-
Embeddings of open sets of space with positive Jacobian.
-/
import Canon.Bridge.Proofs.Clasper.Model.Triangular
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Squeeze

/-!
# Embeddings with positive Jacobian

Smooth injective maps of open sets of space with positive Jacobian can be composed, glued along a
plane and inverted.

## Main definitions and results

* `Links5.CutEdge.IsPosEmbedding`: smooth embeddings with positive Jacobian.
* `Links5.CutEdge.IsPosEmbedding.comp`, `Links5.CutEdge.IsPosEmbedding.glue`,
  `Links5.CutEdge.IsPosEmbedding.invFun`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V)
open Clasper.ModelBridge (PosDerivAt)

/-- An immersion of space whose Jacobian is positive at one point has positive Jacobian. -/
theorem posDerivAt_of_injective {f : V → V} (hf : ContDiff ℝ ∞ f)
    (hi : ∀ p, Injective (fderiv ℝ f p)) {p₀ : V} (h : PosDerivAt f p₀) (p : V) :
    PosDerivAt f p := by
  have hd : ∀ p, HasFDerivAt f (fderiv ℝ f p) p := fun p =>
    (hf.differentiable (by simp) p).hasFDerivAt
  refine ⟨_, hd p, not_le.1 fun hp => ?_⟩
  obtain ⟨L, hL, h0⟩ := h
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge
    (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))) ⟨p, hp⟩
    ⟨p₀, by rw [comp_apply, hL.fderiv]; exact h0.le⟩
  have hb : LinearMap.ker (fderiv ℝ f q).toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 (hi q)
  exact (LinearMap.bot_lt_ker_of_det_eq_zero hq).ne' hb

/-- The map embeds the set `U` smoothly in space, with positive Jacobian. -/
structure IsPosEmbedding (U : Set V) (f : V → V) : Prop where
  contDiffAt : ∀ p ∈ U, ContDiffAt ℝ ∞ f p
  posDerivAt : ∀ p ∈ U, PosDerivAt f p
  injOn : InjOn f U

namespace IsPosEmbedding

variable {U T : Set V} {f g : V → V}

theorem mono (hf : IsPosEmbedding T f) (h : U ⊆ T) : IsPosEmbedding U f :=
  ⟨fun p hp => hf.contDiffAt p (h hp), fun p hp => hf.posDerivAt p (h hp), hf.injOn.mono h⟩

theorem comp (hg : IsPosEmbedding T g) (hf : IsPosEmbedding U f) (h : MapsTo f U T) :
    IsPosEmbedding U (g ∘ f) :=
  ⟨fun p hp => (hg.contDiffAt _ (h hp)).comp p (hf.contDiffAt p hp),
    fun p hp => (hg.posDerivAt _ (h hp)).comp (hf.posDerivAt p hp), hg.injOn.comp hf.injOn h⟩

/-- Two embeddings that agree near a plane make up one embedding, if the images of the two sides
are disjoint. -/
theorem glue {a b c : ℝ} (hac : a < c) (hcb : c < b) (hf : IsPosEmbedding {p | p 0 < b} f)
    (hg : IsPosEmbedding {p | a < p 0} g) (hfg : ∀ p : V, a < p 0 → p 0 < b → f p = g p)
    (hsep : ∀ p q : V, p 0 ≤ c → c < q 0 → f p ≠ g q) :
    IsPosEmbedding univ fun p => if p 0 ≤ c then f p else g p := by
  have hc : Continuous fun p : V => p 0 := (Canon.UnknotTube.contDiff_coord 0).continuous
  have h1 : ∀ p : V, p 0 < b → (fun p : V => if p 0 ≤ c then f p else g p) =ᶠ[𝓝 p] f := by
    intro p hp
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hp] with q (hq : q 0 < b)
    split_ifs with h
    exacts [rfl, (hfg q (hac.trans (not_le.1 h)) hq).symm]
  have h2 : ∀ p : V, a < p 0 → (fun p : V => if p 0 ≤ c then f p else g p) =ᶠ[𝓝 p] g := by
    intro p hp
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hp] with q (hq : a < q 0)
    split_ifs with h
    exacts [hfg q hq (h.trans_lt hcb), rfl]
  refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ q _ h => ?_⟩
  · rcases le_or_gt (p 0) c with h | h
    · exact (hf.contDiffAt p (h.trans_lt hcb)).congr_of_eventuallyEq (h1 p (h.trans_lt hcb))
    · exact (hg.contDiffAt p (hac.trans h)).congr_of_eventuallyEq (h2 p (hac.trans h))
  · rcases le_or_gt (p 0) c with h | h
    · exact (hf.posDerivAt p (h.trans_lt hcb)).congr (h1 p (h.trans_lt hcb))
    · exact (hg.posDerivAt p (hac.trans h)).congr (h2 p (hac.trans h))
  · dsimp only at h
    split_ifs at h with hp hq hq
    · exact hf.injOn (hp.trans_lt hcb) (hq.trans_lt hcb) h
    · exact absurd h (hsep p q hp (not_le.1 hq))
    · exact absurd h.symm (hsep q p hq (not_le.1 hp))
    · exact hg.injOn (hac.trans (not_le.1 hp)) (hac.trans (not_le.1 hq)) h

/-- The inverse of an embedding of space is an embedding of its image. -/
theorem invFun (hf : IsPosEmbedding univ f) : IsPosEmbedding (range f) (invFun f) := by
  have hi : Injective f := injOn_univ.1 hf.injOn
  have hl : LeftInverse (Function.invFun f) f := leftInverse_invFun hi
  have key : ∀ p, ContDiffAt ℝ ∞ (Function.invFun f) (f p) ∧
      PosDerivAt (Function.invFun f) (f p) := by
    intro p
    obtain ⟨L, hL, hd⟩ := hf.posDerivAt p trivial
    set e : V ≃L[ℝ] V := (LinearMap.equivOfDetNeZero _ hd.ne').toContinuousLinearEquiv with he
    have heL : (e : V →L[ℝ] V) = L := by ext x; rfl
    have hs := hf.contDiffAt p trivial
    have hL' : HasFDerivAt f (e : V →L[ℝ] V) p := heL ▸ hL
    have hst : HasStrictFDerivAt f (e : V →L[ℝ] V) p := hs.hasStrictFDerivAt' hL' (by simp)
    have hev : Function.invFun f =ᶠ[𝓝 (f p)] hst.localInverse f e p := by
      filter_upwards [hst.eventually_right_inverse] with y hy
      rw [← hy, hl, hy]
    refine ⟨(hs.to_localInverse hL' (by simp)).congr_of_eventuallyEq hev,
      _, (hst.to_localInverse.hasFDerivAt).congr_of_eventuallyEq hev, ?_⟩
    have hmul : LinearMap.det (e.symm : V →L[ℝ] V).toLinearMap * LinearMap.det L.toLinearMap =
        1 := by
      rw [← LinearMap.det_comp, ← LinearMap.det_id (M := V) (A := ℝ)]
      refine congrArg _ (LinearMap.ext fun x => ?_)
      exact (congrArg e.symm (congrArg (fun A : V →L[ℝ] V => A x) heL).symm).trans
        (e.symm_apply_apply x)
    exact pos_of_mul_pos_left (hmul ▸ one_pos) hd.le
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (key p).1
  · rintro _ ⟨p, rfl⟩
    exact (key p).2
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    rw [hl, hl] at h
    rw [h]

theorem isPositiveEmbeddingOn (hf : IsPosEmbedding univ f) :
    Canon.Clasper.IsPositiveEmbeddingOn (Canon.standardOrientation 3) univ f :=
  Canon.Clasper.isPositiveEmbeddingOn_of_det_pos isOpen_univ
    (fun p hp => (hf.contDiffAt p hp).contDiffWithinAt) hf.injOn hf.posDerivAt

end IsPosEmbedding

end Links5.CutEdge
