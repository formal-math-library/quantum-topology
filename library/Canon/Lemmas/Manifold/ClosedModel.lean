/-
Compact parts of oriented manifolds in closed manifolds.
-/
import Canon.Lemmas.Checks.TwistOrder.Region
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation

/-!
# Compact parts of an oriented manifold in a closed manifold

Let a compact subset of an oriented manifold `M`, over any model and in any universe, be covered by
two open subsets that are manifolds over `ℝⁿ` with a countable basis.  Glued along their overlap
they are a manifold, in which the compact subset lies in a compact region with smooth boundary; an
open part of the double of this region is embedded in `M` and covers the compact subset.

## Main results

* `Manifold.exists_closedModel`: the closed manifold and the embedding.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [T2Space M] {o : Orientation I M} {n : ℕ}
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] [SecondCountableTopology A] [Nonempty A] {oA : Orientation (𝓡 n) A}
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B] [SecondCountableTopology B] [Nonempty B] {oB : Orientation (𝓡 n) B}

/-- **A compact part of an oriented manifold lies in a closed oriented manifold** of the lowest
universe, when it is covered by two oriented open submanifolds `f : A → M` and `g : B → M` over
`ℝⁿ` with a countable basis. -/
theorem exists_closedModel {f : A → M} (hf : IsLocalDiffeomorph (𝓡 n) I ∞ f) (hfi : Injective f)
    (hfo : oA.Preserves o f) {g : B → M} (hg : IsLocalDiffeomorph (𝓡 n) I ∞ g)
    (hgi : Injective g) (hgo : oB.Preserves o g) {K : Set M} (hK : IsCompact K)
    (hKfg : K ⊆ range f ∪ range g) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X) (_ : IsManifold (𝓡 n) ∞ X)
      (oX : Orientation (𝓡 n) X) (G : Set X) (ι : X → M), IsOpen G ∧
        (∀ x ∈ G, IsLocalDiffeomorphAt (𝓡 n) I ∞ ι x) ∧ InjOn ι G ∧
        (∀ x ∈ G, oX.PreservesAt o ι x) ∧ K ⊆ ι '' G := by
  classical
  -- the two pieces are glued along their overlap
  let U : TopologicalSpace.Opens A :=
    ⟨f ⁻¹' range g, hg.isOpen_range.preimage hf.contMDiff.continuous⟩
  have hσ : ∀ x ∈ U, g (invFun g (f x)) = f x := fun x hx => invFun_eq hx
  obtain ⟨D, hDU, -, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt (I := 𝓡 n) (n := ∞) U
    (fun x => invFun g (f x))
    (fun x hx y hy e => hfi (by rw [← hσ x hx, ← hσ y hy]; exact congrArg g e)) fun x hx =>
      isLocalDiffeomorphAt_of_comp_left hgi (hg _)
        (isLocalDiffeomorphAt_congr_of_eventuallyEq (hf x) (by
          filter_upwards [U.2.mem_nhds hx] with z hz using (hσ z hz).symm))
  have hfg : ∀ x ∈ D.U, f x = g (D.σ x) := fun x hx => by
    rw [hDσ]
    exact (hσ x (hDU ▸ hx)).symm
  have hD1 : D.IsSmooth (𝓡 n) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have hm : IsManifold (𝓡 n) ∞ D.Space := OpenGluing.isManifold hD
  have hm1 : IsManifold (𝓡 n) 1 D.Space := .of_le (n := ∞) (by simp)
  have hind : ∀ {P : D.Space → Prop}, (∀ a, P (D.inl a)) → (∀ b, P (D.inr b)) → ∀ p, P p :=
    fun hl hr p => by
      obtain ⟨a | b, rfl⟩ := D.surjective_proj p
      exacts [hl a, hr b]
  have hinl := OpenGluing.isLocalDiffeomorphAt_inl hD
  have hinr := OpenGluing.isLocalDiffeomorphAt_inr hD
  set ι := D.desc f g
  have hιr : ∀ b, ι (D.inr b) = g b := D.desc_inr hfg
  have hιd : IsLocalDiffeomorph (𝓡 n) I ∞ ι :=
    hind (fun a => isLocalDiffeomorphAt_of_comp_right (hinl a) (hf a)) fun b =>
      isLocalDiffeomorphAt_of_eventually_comp_eq (hinr b) (hg b) (.of_forall hιr)
  have hιi : Injective ι := D.injective_desc hfg hfi hgi fun x y e => by
    have hx : x ∈ U := ⟨y, e.symm⟩
    exact ⟨hDU ▸ hx, by rw [hDσ]; exact hgi ((hσ x hx).trans e)⟩
  obtain ⟨oS, hl, hr⟩ := OpenGluing.exists_orientation hD1 oA oB fun x hx =>
    (hgo (D.σ x)).of_comp_left ((hfo x).congr_of_eventuallyEq (by
      filter_upwards [D.U.2.mem_nhds hx] with z hz using hfg z hz))
      ((hg _).mdifferentiableAt (by simp)) ((hD.1 x hx).mdifferentiableAt (by simp))
  have hιo : oS.Preserves o ι :=
    hind (fun a => (hl a).of_comp_right (hfo a) ((hιd _).mdifferentiableAt (by simp))
      ((hinl a).mdifferentiableAt (by simp))) fun b => (hr b).of_comp_right
        ((hgo b).congr_of_eventuallyEq (.of_forall fun y => (hιr y).symm))
        ((hιd _).mdifferentiableAt (by simp)) ((hinr b).mdifferentiableAt (by simp))
  have : T2Space D.Space := .of_injective_continuous hιi hιd.contMDiff.continuous
  have : SecondCountableTopology D.Space := D.secondCountableTopology
  have : LocallyCompactSpace D.Space := locallyCompact_of_finiteDimensional (𝓡 n)
  -- the double of a region round the compact set
  have hKι : K ⊆ range ι := fun x hx => (hKfg hx).elim (fun ⟨a, ha⟩ => ⟨D.inl a, ha⟩)
    fun ⟨b, hb⟩ => ⟨D.inr b, (hιr b).trans hb⟩
  have hK' : IsCompact (ι ⁻¹' K) :=
    (hιd.isLocalHomeomorph.isOpenEmbedding_of_injective hιi).isInducing.isCompact_preimage' hK hKι
  obtain ⟨u, h, hc, h1, -⟩ := Checks.TwistOrder.exists_regularZero (n := n) hK' isOpen_univ
    (subset_univ _)
  obtain ⟨R, hR, -⟩ := h.exists_orientation oS
  refine ⟨h.Double, inferInstance, inferInstance, h.compactSpace hc, inferInstance, inferInstance,
    R, h.upperSheet, ι ∘ h.proj, h.upperSheet.2, fun y hy => ?_, fun y hy y' hy' e => ?_,
    fun y hy => ?_, fun x hx => ?_⟩
  · exact (h.isLocalDiffeomorphAt_proj (ne_of_gt hy)).comp I M (hιd _)
  · exact h.injOn_proj_upperSheet hy hy' (hιi e)
  · exact (hιo _).comp (hR y hy) ((hιd _).mdifferentiableAt (by simp))
      (h.contMDiff_proj.mdifferentiable (by simp) y)
  · obtain ⟨p, rfl⟩ := hKι hx
    obtain ⟨y, hy, rfl⟩ := h.image_proj_upperSheet.symm.subset
      (show p ∈ h.posRegion from one_pos.trans_eq (h1.self_of_nhdsSet p hx).symm)
    exact ⟨y, hy, rfl⟩

end Manifold
