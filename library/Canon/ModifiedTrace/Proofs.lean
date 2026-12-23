import Canon.ModifiedTrace.Statements
import Canon.Lemmas.ModifiedTrace.Ambidextrous

/-!
# Proof: the modified trace of an ambidextrous object

The trace on the ideal of the retracts of the objects `J ⊗ X` is the extension
`RightPartialTraceSystem.extTrace` of the scalar of an endomorphism of `J`, taken in the
partial-trace system `ModifiedTrace.ribbonSystem` of the ribbon category; it is constructed in
`ModifiedTrace.exists_isRightTrace_rightIdealOf`, and
`ModifiedTrace.IsRightTrace.eq_smul_of_isAmbidextrous` compares it with the other right traces.
-/

universe w v u

namespace ModifiedTrace

open CategoryTheory MonoidalCategory BraidedCategory

/-- A simple ambidextrous object `J` of a `k`-linear ribbon category gives a nonzero right
trace on the ideal of the retracts of the objects `J ⊗ X`, which extends the scalar of an
endomorphism of `J`, is the only right trace that does so, and is unique up to a nonzero scalar.

Route: Geer–Patureau-Mirand–Virelizier, Theorem 10 in its right-handed form (extension of an
ambidextrous trace on `{J}` to the right ideal of `J`) with Remark 9 (the ribbon form of
ambidexterity). The trace is that of `exists_isRightTrace_rightIdealOf`, and
`IsRightTrace.eq_smul_of_isAmbidextrous` compares it with any other right trace on the
ideal: the trace of an endomorphism `a` of a retract `U` of
`J ⊗ Z`, with inclusion `i` and retraction `r`, is the scalar of the right partial trace over
`Z` of `r ≫ a ≫ i` (`RightPartialTraceSystem.extTrace`);
`RightPartialTraceSystem.extTrace_cyclic`, `RightPartialTraceSystem.extTrace_tensor`,
`RightPartialTraceSystem.extTrace_self_id` and `RightPartialTraceSystem.eq_mul_extTrace` give
cyclicity, the partial trace property, the values on the endomorphisms of `J` and the formula
`t' = t' (𝟙 J) • t` for every right trace `t'` on the ideal, from which non-vanishing and the
two forms of uniqueness follow here. All of them rest on the
identity `tr_r^Z (f ≫ g) = tr_r^{Z'} (g ≫ f)` for `f : J ⊗ Z ⟶ J ⊗ Z'` and
`g : J ⊗ Z' ⟶ J ⊗ Z`. Departure: the source gets this identity from the isomorphism
`End (J ⊗ J) ≅ End (Jᘁ ⊗ J)` of Remark 9 and the pivotal structure; here it is
`PartialTraceSystem.ptr_comp_comm` (used through `ribbonSystem_ptr_comp_comm`), obtained by
applying ambidexterity to the endomorphism of
`J ⊗ J` that is the partial trace over `Z` of `J ◁ f`, `s ▷ Z'`, `J ◁ g` composed, with `s`
the braiding of `J` with itself, whose right partial trace is the twist of `J`
(`ModifiedTrace.rightPartialTrace_braiding`), an isomorphism and hence an invertible scalar. The
partial traces enter only through the laws of `ribbonSystem`: the balancing axiom gives the partial
trace over a tensor product (`TensorCat.matesAgree_twistedPairing_tensor`), naturality of the twist
gives cyclicity in the traced factor (`TensorCat.matesAgree_twistedPairing`), and the ribbon axiom
makes the coevaluation on the other side part of a duality (`ModifiedTrace.leftPartialTrace_eq`).
The class of retracts is an ideal by `isIdeal_rightIdealOf`. -/
theorem exists_trace_of_isAmbidextrous_proved {k : Type w} [CommRing k] [Nontrivial k]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : TensorCat.IsRibbon θ) (J : C) (hJ : IsAmbidextrous k θ J) :
    ∃ t : ∀ P : (rightIdealOf J).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      IsRightTrace θ (rightIdealOf J) t ∧
      (∃ h : rightIdealOf J J, ∀ a : k, t ⟨J, h⟩ (a • 𝟙 J) = a) ∧
      t ≠ 0 ∧
      (∀ t' : ∀ P : (rightIdealOf J).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
        IsRightTrace θ (rightIdealOf J) t' → t' ≠ 0 → ∃ c : k, c ≠ 0 ∧ t' = c • t) ∧
      ∀ t' : ∀ P : (rightIdealOf J).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
        IsRightTrace θ (rightIdealOf J) t' →
          (∃ h : rightIdealOf J J, ∀ a : k, t' ⟨J, h⟩ (a • 𝟙 J) = a) → t' = t := by
  obtain ⟨t, ht, hn⟩ := exists_isRightTrace_rightIdealOf θ hθ J hJ
  have h1 : t ⟨J, rightIdealOf_self J⟩ (𝟙 J) = 1 := by simpa using hn 1
  have key : ∀ t' : ∀ P : (rightIdealOf J).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      IsRightTrace θ (rightIdealOf J) t' → t' = t' ⟨J, rightIdealOf_self J⟩ (𝟙 J) • t :=
    fun t' ht' => ht.eq_smul_of_isAmbidextrous hJ h1 ht'
  refine ⟨t, ht, ⟨rightIdealOf_self J, hn⟩, ?_, ?_, ?_⟩
  · intro h0
    rw [h0] at h1
    exact zero_ne_one h1
  · intro t' ht' ht'0
    refine ⟨t' ⟨J, rightIdealOf_self J⟩ (𝟙 J), fun h0 => ht'0 ?_, key t' ht'⟩
    rw [key t' ht', h0]
    funext U
    exact zero_smul k (t U)
  · rintro t' ht' ⟨h, hn'⟩
    have h1' : t' ⟨J, rightIdealOf_self J⟩ (𝟙 J) = 1 := by simpa using hn' 1
    rw [key t' ht', h1']
    funext U
    exact one_smul k (t U)

end ModifiedTrace
