import Canon.Lemmas.TensorCat.CStar.Conjugate.Basic
import Canon.Lemmas.TensorCat.CStar.FPTrace

/-!
# Mates for exact pairings whose right trace is the Frobenius–Perron trace

Let `p` be an exact pairing of `a` with `b` and `q` an exact pairing of `c` with `d` in a
fusion category with a positive dagger. Morphisms `f : a ⟶ c` and `k : d ⟶ b` are mates when
`η_p ≫ f ▷ b = η_q ≫ c ◁ k`. When the right traces of `p` and `q` are the Frobenius–Perron
traces, the adjoints of mates are mates (`TensorCat.dagger_mate`): taking mates commutes with
the dagger. It follows that two such pairings of one object differ by a unitary isomorphism of
the duals (`TensorCat.comp_dagger_eq_id_of_rightTr_eq_fpTrace`): standard solutions of the
conjugate equations are unique up to a unitary.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory IsUnitaryFusion

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism out of the dual is determined by its composite with the coevaluation. -/
theorem eq_of_coevaluation_comp_whiskerLeft_eq {a b d : C} (p : ExactPairing a b)
    {k k' : b ⟶ d} (h : p.coevaluation' ≫ a ◁ k = p.coevaluation' ≫ a ◁ k') : k = k' := by
  let _ := p
  have h' := congrArg (tensorLeftHomEquiv (𝟙_ C) a b d).symm h
  change (tensorLeftHomEquiv (𝟙_ C) a b d).symm (η_ a b ≫ a ◁ k) =
    (tensorLeftHomEquiv (𝟙_ C) a b d).symm (η_ a b ≫ a ◁ k') at h'
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h'
  exact (cancel_epi _).mp h'

/-- A morphism out of an object with a dual is determined by its composite with the
coevaluation. -/
theorem eq_of_coevaluation_comp_whiskerRight_eq {a b c : C} (p : ExactPairing a b)
    {f f' : a ⟶ c} (h : p.coevaluation' ≫ f ▷ b = p.coevaluation' ≫ f' ▷ b) : f = f' := by
  let _ := p
  have h' := congrArg (tensorRightHomEquiv (𝟙_ C) a b c).symm h
  change (tensorRightHomEquiv (𝟙_ C) a b c).symm (η_ a b ≫ f ▷ b) =
    (tensorRightHomEquiv (𝟙_ C) a b c).symm (η_ a b ≫ f' ▷ b) at h'
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] at h'
  exact (cancel_epi _).mp h'

/-- Every morphism `𝟙 ⟶ c ⊗ b` is the coevaluation followed by a morphism on the left
factor. -/
theorem exists_coevaluation_comp_whiskerRight_eq {a b c : C} (p : ExactPairing a b)
    (e : 𝟙_ C ⟶ c ⊗ b) : ∃ f : a ⟶ c, p.coevaluation' ≫ f ▷ b = e := by
  let _ := p
  refine ⟨(λ_ a).inv ≫ (tensorRightHomEquiv (𝟙_ C) a b c).symm e, ?_⟩
  apply (tensorRightHomEquiv (𝟙_ C) a b c).symm.injective
  change (tensorRightHomEquiv (𝟙_ C) a b c).symm (η_ a b ≫ _ ▷ b) = _
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.hom_inv_id_assoc]

/-- Every morphism `𝟙 ⟶ a ⊗ d` is the coevaluation followed by a morphism on the right
factor. -/
theorem exists_coevaluation_comp_whiskerLeft_eq {a b d : C} (p : ExactPairing a b)
    (e : 𝟙_ C ⟶ a ⊗ d) : ∃ k : b ⟶ d, p.coevaluation' ≫ a ◁ k = e := by
  let _ := p
  refine ⟨(ρ_ b).inv ≫ (tensorLeftHomEquiv (𝟙_ C) a b d).symm e, ?_⟩
  apply (tensorLeftHomEquiv (𝟙_ C) a b d).symm.injective
  change (tensorLeftHomEquiv (𝟙_ C) a b d).symm (η_ a b ≫ a ◁ _) = _
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, Iso.hom_inv_id_assoc]

/-- Mates slide through the evaluations: if `η_p ≫ f ▷ b = η_q ≫ c ◁ k` then
`k ▷ a ≫ ε_p = d ◁ f ≫ ε_q`. -/
theorem whiskerRight_comp_evaluation_of_mate {a b c d : C} (p : ExactPairing a b)
    (q : ExactPairing c d) {f : a ⟶ c} {k : d ⟶ b}
    (h : p.coevaluation' ≫ f ▷ b = q.coevaluation' ≫ c ◁ k) :
    k ▷ a ≫ p.evaluation' = d ◁ f ≫ q.evaluation' := by
  have hk : k = @rightAdjointMate C _ _ a c ⟨b⟩ ⟨d⟩ f := by
    refine eq_of_coevaluation_comp_whiskerLeft_eq q ?_
    rw [← h]
    exact (@coevaluation_comp_rightAdjointMate C _ _ a c ⟨b⟩ ⟨d⟩ f).symm
  rw [hk]
  exact @rightAdjointMate_comp_evaluation C _ _ a c ⟨b⟩ ⟨d⟩ f

end Mate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- A morphism `m : c ⟶ a` whose composites with all morphisms `a ⟶ c` have Frobenius–Perron
trace zero is zero. -/
theorem eq_zero_of_forall_fpTrace_comp_eq_zero {a c : C} (m : c ⟶ a)
    (h : ∀ w : a ⟶ c, fpTrace c (m ≫ w) = 0) : m = 0 :=
  (fpTrace_comp_dagger_eq_zero_iff m).mp (h (dagger m))

/-- Two morphisms `c ⟶ a` whose composites with all morphisms `a ⟶ c` have the same
Frobenius–Perron trace are equal. -/
theorem eq_of_forall_fpTrace_comp_eq {a c : C} {g g' : c ⟶ a}
    (h : ∀ w : a ⟶ c, fpTrace c (g ≫ w) = fpTrace c (g' ≫ w)) : g = g' := by
  refine sub_eq_zero.mp (eq_zero_of_forall_fpTrace_comp_eq_zero (g - g') fun w => ?_)
  have h1 : (g - g') ≫ w = g ≫ w - g' ≫ w := Preadditive.sub_comp g g' w
  rw [h1]
  change fpTrace c ((g ≫ w : End c) - (g' ≫ w : End c)) = 0
  rw [map_sub, h w, sub_self]

/-- **Taking mates commutes with the dagger.** For exact pairings `p` of `a` with `b` and `q` of
`c` with `d` whose right traces are the Frobenius–Perron traces, the adjoints of mates
`f : a ⟶ c`, `k : d ⟶ b` are mates. -/
theorem dagger_mate {a b c d : C} (p : ExactPairing a b) (q : ExactPairing c d)
    (hp : rightTr p = fpTrace a) (hq : rightTr q = fpTrace c) {f : a ⟶ c} {k : d ⟶ b}
    (h : p.coevaluation' ≫ f ▷ b = q.coevaluation' ≫ c ◁ k) :
    q.coevaluation' ≫ dagger f ▷ d = p.coevaluation' ≫ a ◁ dagger k := by
  obtain ⟨g, hg⟩ := exists_coevaluation_comp_whiskerRight_eq q (p.coevaluation' ≫ a ◁ dagger k)
  have hgf : g = dagger f := by
    refine eq_of_forall_fpTrace_comp_eq fun w => ?_
    have h1 : c ◁ dagger k ≫ dagger q.coevaluation' = dagger f ▷ b ≫ dagger p.coevaluation' := by
      rw [← dagger_whiskerLeft, ← dagger_comp, ← h, dagger_comp, dagger_whiskerRight]
    have h2 : q.coevaluation' ≫ (g ≫ w) ▷ d ≫ dagger q.coevaluation' =
        p.coevaluation' ≫ (w ≫ dagger f) ▷ b ≫ dagger p.coevaluation' := by
      rw [comp_whiskerRight, Category.assoc, reassoc_of% hg, whisker_exchange_assoc, h1,
        comp_whiskerRight, Category.assoc]
    rw [← rightTr_smul_id, ← rightTr_smul_id, hq, hp] at h2
    have h3 := smul_id_injective ℂ (id_ne_zero_of_bijective_algebraMap
      (IsFusion.unit_end (k := ℂ) (C := C))) h2
    rw [h3]
    exact fpTrace_comp_comm w (dagger f)
  rw [← hgf, hg]

/-- **Standard solutions are unique up to a unitary.** If two exact pairings of `a` have the
Frobenius–Perron trace as right trace, a morphism `ψ` of the duals that carries the coevaluation
of the first to that of the second is unitary. -/
theorem comp_dagger_eq_id_of_rightTr_eq_fpTrace {a b₁ b₂ : C} (p₁ : ExactPairing a b₁)
    (p₂ : ExactPairing a b₂) (h₁ : rightTr p₁ = fpTrace a) (h₂ : rightTr p₂ = fpTrace a)
    {ψ : b₁ ⟶ b₂} (h : p₁.coevaluation' ≫ a ◁ ψ = p₂.coevaluation') :
    ψ ≫ dagger ψ = 𝟙 b₁ ∧ dagger ψ ≫ ψ = 𝟙 b₂ := by
  have h' : p₂.coevaluation' ≫ 𝟙 a ▷ b₂ = p₁.coevaluation' ≫ a ◁ ψ := by
    rw [id_whiskerRight, Category.comp_id, h]
  have hd := dagger_mate p₂ p₁ h₂ h₁ h'
  rw [dagger_id, id_whiskerRight, Category.comp_id] at hd
  constructor
  · refine eq_of_coevaluation_comp_whiskerLeft_eq p₁ ?_
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h, ← hd, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  · refine eq_of_coevaluation_comp_whiskerLeft_eq p₂ ?_
    rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hd, h, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]

end TensorCat
