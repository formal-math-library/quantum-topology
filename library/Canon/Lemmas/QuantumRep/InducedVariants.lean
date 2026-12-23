/-
Unique linear automorphisms of the operator space with a prescribed effect on the classes of
framed links: two variants of the action of a mapping class.
-/
import Canon.Lemmas.QuantumRep.InducedAlgebra

/-!
# Variants of the action of a mapping class on the operator space

A mapping class `φ` of a marked surface that preserves the colours of the marked points acts on
the operator space by the unique linear automorphism sending the class of every framed link to
the class of its image under `f × id`, for every representative `f` of `φ`
(`QuantumRep.existsUnique_linearEquiv_operatorSpace`).  Two other requirements on a linear
automorphism also have exactly one solution:

* `QuantumRep.existsUnique_linearEquiv_operatorSpace_preimage`: the class of the image of a link
  is sent to the class of the link (the solution is the action of `φ⁻¹`);
* `QuantumRep.existsUnique_linearEquiv_operatorSpace_neg`: the class of a link is sent to the
  opposite of the class of its image (the solution is the opposite of the action of `φ`).
-/

open Set
open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- There is exactly one linear automorphism of the operator space which, for every
representative `f` of a mapping class `φ` preserving the colours, sends the class of the image
of a framed link under `f × id` to the class of the link: the action of `φ⁻¹`. -/
theorem existsUnique_linearEquiv_operatorSpace_preimage (o : Manifold.Orientation I S)
    (P : Set S) (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    ∃! T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d,
      ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
        ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          shadow L = Prod.map (f : S ≃ₜ S) id '' shadow L' →
          T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L' := by
  -- the image under `f⁻¹ × id` undoes the image under `f × id`
  have himage : ∀ (f : Surface.diffeoGroup o P) (s t : Set (S × ℝ)),
      s = Prod.map (f : S ≃ₜ S) id '' t →
        t = Prod.map ((f⁻¹ : Surface.diffeoGroup o P) : S ≃ₜ S) id '' s := by
    intro f s t h
    rw [h, ← image_comp]
    refine ((image_congr fun q _ => ?_).trans (image_id _)).symm
    exact Prod.ext ((f : S ≃ₜ S).symm_apply_apply q.1) rfl
  -- the requirement says that the automorphism is induced by `φ⁻¹`
  have key : ∀ T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d,
      (∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
        ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          shadow L = Prod.map (f : S ≃ₜ S) id '' shadow L' →
          T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L') ↔
        IsInducedBy φ⁻¹ T := by
    intro T
    constructor
    · intro h k hk L L' hL'
      have h1 : (QuotientGroup.mk k⁻¹ : Surface.Mod o P) = φ := by
        rw [QuotientGroup.mk_inv, hk, inv_inv]
      exact h k⁻¹ h1 L L' (himage k _ _ hL')
    · intro h f hf L L' hL
      have h1 : (QuotientGroup.mk f⁻¹ : Surface.Mod o P) = φ⁻¹ := by
        rw [QuotientGroup.mk_inv, hf]
      exact h f⁻¹ h1 L L' (himage f _ _ hL)
  obtain ⟨T, hT⟩ := exists_isInducedBy (A := A) (c := c) (PreservesColours.inv hφ)
  exact ⟨T, (key T).2 hT, fun T' hT' => ((key T').1 hT').eq hT⟩

/-- There is exactly one linear automorphism of the operator space which, for every
representative `f` of a mapping class `φ` preserving the colours, sends the class of a framed
link to the opposite of the class of its image under `f × id`: the opposite of the action of
`φ`. -/
theorem existsUnique_linearEquiv_operatorSpace_neg (o : Manifold.Orientation I S)
    (P : Set S) (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    ∃! T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d,
      ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
        ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
          T (OperatorSpace.mk o P A c d L) = -OperatorSpace.mk o P A c d L' := by
  obtain ⟨T₀, hT₀, hu⟩ := existsUnique_linearEquiv_operatorSpace o P A c d φ hφ
  refine ⟨T₀.trans (LinearEquiv.neg ℂ), fun f hf L L' hL => ?_, fun T' hT' => ?_⟩
  · rw [LinearEquiv.trans_apply, hT₀ f hf L L' hL, LinearEquiv.neg_apply]
  · have h2 : T'.trans (LinearEquiv.neg ℂ) = T₀ := hu _ fun f hf L L' hL => by
      rw [LinearEquiv.trans_apply, hT' f hf L L' hL, LinearEquiv.neg_apply, neg_neg]
    refine LinearEquiv.ext fun x => ?_
    rw [← h2, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.neg_apply,
      LinearEquiv.neg_apply, neg_neg]

end QuantumRep
