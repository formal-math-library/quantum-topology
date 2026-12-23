import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Ribbon.TwistedPairing
import Canon.Other.Proofs.Lemmas.StateSum.CanonicalElement

/-!
# A strand taken apart and put together around an uncrossing

A line coloured `c` split into lines coloured `b` and `a`, the line `a` uncrossed with a further
line `a`, and put together again: the sum over a basis of the splittings and over the colours `b`
of a complete family, weighted by the dimension of `b`, is the inverse twist on the line `a`.

## Main results

* `Canon.StateSum.sum_qdim_smul_splitCrossing`
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u i

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

open RibbonCategory (twist)

/-- The evaluation is the pivotal evaluation of the dual after the pivotal isomorphism. -/
lemma whiskerLeft_pivotalIso_comp_pivotalEvaluation (W : C) :
    Wᘁ ◁ (PivotalCategory.pivotalIso W).hom ≫ pivotalEvaluation Wᘁ = ε_ W Wᘁ := by
  rw [pivotalEvaluation, pivotalIso_rightDual, rightAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Closing up an uncrossing gives the inverse twist. -/
lemma rightPartialTrace_braiding_inv (V : C) :
    rightPartialTrace V (β_ V V).inv = (twist V).inv := by
  rw [← RibbonCategory.curl_right_inv V Vᘁ, rightPartialTrace_eq,
    pivotalEvaluation_eq_leftEvaluation, RibbonCategory.leftEvaluation_eq]

namespace StateSum

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- A line `c` split into `b` and `a` by `δ`, the line `a` uncrossed with a further line `a`, and
put together again by `γ`. -/
def splitCrossing {a b c : C} (δ : c ⟶ b ⊗ a) (γ : b ⊗ a ⟶ c) : c ⊗ a ⟶ c ⊗ a :=
  δ ▷ a ≫ (α_ b a a).hom ≫ b ◁ (β_ a a).inv ≫ (α_ b a a).inv ≫ γ ▷ a

/-- The split crossing as a bilinear map. -/
def splitCrossingLinear (a b c : C) :
    (c ⟶ b ⊗ a) →ₗ[k] (b ⊗ a ⟶ c) →ₗ[k] (c ⊗ a ⟶ c ⊗ a) :=
  LinearMap.mk₂ k splitCrossing
    (fun _ _ _ => by simp [splitCrossing, MonoidalPreadditive.add_whiskerRight])
    (fun _ _ _ => by simp [splitCrossing])
    (fun _ _ _ => by simp [splitCrossing, MonoidalPreadditive.add_whiskerRight])
    (fun _ _ _ => by simp [splitCrossing])

/-- The inner part of a split crossing of bent morphisms depends on their composite only. -/
noncomputable def splitLoop (a : C) {X : C} (m : X ⊗ aᘁ ⟶ X ⊗ aᘁ) : X ⊗ a ⟶ X ⊗ a :=
  𝟙 _ ⊗≫ X ◁ pivotalCoevaluation a ▷ a ⊗≫ (X ⊗ aᘁ) ◁ (β_ a a).inv ⊗≫ m ▷ (a ⊗ a) ⊗≫
    X ◁ ε_ a aᘁ ▷ a ⊗≫ 𝟙 _

omit [Preadditive C] [MonoidalPreadditive C] in
theorem splitCrossing_bendR' {a b c : C} (γ : c ⊗ aᘁ ⟶ b) (δ : b ⟶ c ⊗ aᘁ) :
    splitCrossing (bendR' (PivotalCategory.pivotalIso a) γ)
        (bendR (PivotalCategory.pivotalIso a) δ) = splitLoop a (γ ≫ δ) := by
  rw [splitCrossing, splitLoop, bendR', bendR, cupR, capR,
    whiskerLeft_pivotalIso_comp_pivotalEvaluation]
  change _ = 𝟙 _ ⊗≫ c ◁ (η_ aᘁ (aᘁ)ᘁ ≫ aᘁ ◁ (PivotalCategory.pivotalIso a).inv) ▷ a ⊗≫ _
  calc
    _ = 𝟙 _ ⊗≫ c ◁ (η_ aᘁ (aᘁ)ᘁ ≫ aᘁ ◁ (PivotalCategory.pivotalIso a).inv) ▷ a ⊗≫
        (γ ▷ (a ⊗ a) ≫ b ◁ (β_ a a).inv) ⊗≫ δ ▷ a ▷ a ⊗≫ c ◁ ε_ a aᘁ ▷ a ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
theorem splitLoop_id (a X : C) : splitLoop a (𝟙 (X ⊗ aᘁ)) = X ◁ (twist a).inv := by
  calc
    _ = X ◁ leftPartialTrace a (β_ a a).inv := by
      rw [splitLoop, leftPartialTrace_eq]; monoidal
    _ = _ := by
      rw [leftPartialTrace_eq_rightPartialTrace, Iso.inv_hom_id, Category.comp_id,
        rightPartialTrace_braiding_inv]

/-- The loop in the composite, as a linear map. -/
noncomputable def splitLoopLinear (a X : C) : (X ⊗ aᘁ ⟶ X ⊗ aᘁ) →ₗ[k] (X ⊗ a ⟶ X ⊗ a) where
  toFun := splitLoop a
  map_add' _ _ := by
    simp [splitLoop, monoidalComp, MonoidalPreadditive.add_whiskerRight]
  map_smul' _ _ := by
    simp [splitLoop, monoidalComp]

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}

/-- **A slide at a crossing.** A line `c` split into a line of the family and `a`, over all the
family with its dimensions and over dual bases, the line `a` uncrossed with a further one and put
together again, is the inverse twist on the further line. -/
theorem sum_qdim_smul_splitCrossing (hJ : IsCompleteSimpleFamily k J) (a c : C) {μ : ι → Type*}
    [∀ s, Fintype (μ s)] [∀ s, DecidableEq (μ s)]
    (D : ∀ s, Module.Basis (μ s) k (c ⟶ J s ⊗ a)) :
    ∑ s, qdim k (J s) • ∑ j, splitCrossing (D s j) (traceDual (D s) j) =
      c ◁ (twist a).inv := by
  rw [← splitLoop_id]
  show _ = splitLoopLinear (k := k) a c (𝟙 _)
  rw [← hJ.sum_qdim_smul_dual_comp (c ⊗ aᘁ) fun s => Module.finBasis k (J s ⟶ c ⊗ aᘁ), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, map_sum]
  refine congrArg _ ?_
  refine (sum_apply_bendR'_traceDual (PivotalCategory.pivotalIso a)
    (splitCrossingLinear (k := k) a (J s) c) (Module.finBasis k (J s ⟶ c ⊗ aᘁ)) (D s)).symm.trans ?_
  exact Finset.sum_congr rfl fun j _ => splitCrossing_bendR' _ _

end StateSum

end Canon
