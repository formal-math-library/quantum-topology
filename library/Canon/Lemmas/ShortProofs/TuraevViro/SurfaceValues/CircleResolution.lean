/-
The resolution of a strand beside two loops into the three strands around an edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleVertex
import Canon.Lemmas.StringNet.LoopResolution
import Canon.Lemmas.StringNet.Project

/-!
# The resolution of the strand across a new edge

A strand coloured `K` between a loop `α` and a loop `β` ends in the two morphisms of a dual pair
for the trace pairing of `(αᘁ ⊗ K) ⊗ β` with `j`.  The loops are bent away from these morphisms,
and the sum over the classes of `K`, weighted by the dimensions, is the strand `α ⊗ (j ⊗ βᘁ)`,
the nested cup of the three strands.

## Main definitions

* `bendVertex`, `unbendVertex`: a morphism between strands with the two outer strands bent, and
  the morphism that bends them back.
* `nestCup`: the nested cup of three strands.

## Main results

* `whiskerLeft_bendVertex_whiskerRight_comp_unbendVertex`: bending back.
* `sum_scalarDim_smul_coevaluation_comp_bendVertex`: the resolution.
-/

universe w v u

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TensorCat TensorNetwork StateSum

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P Q S P₂ : C} [ExactPairing Q P]
  [ExactPairing S P₂]

/-- A morphism `θ : (P ⊗ K) ⊗ S ⟶ J` with its two outer strands bent away from it. -/
def bendVertex {K J : C} (θ : (P ⊗ K) ⊗ S ⟶ J) : K ⟶ Q ⊗ (J ⊗ P₂) :=
  ((λ_ K).inv ≫ η_ Q P ▷ K ≫ (α_ Q P K).hom) ≫
    Q ◁ (((ρ_ (P ⊗ K)).inv ≫ (P ⊗ K) ◁ η_ S P₂ ≫ (α_ (P ⊗ K) S P₂).inv) ≫ θ ▷ P₂)

/-- The two outer strands bent back: the evaluations on both sides of the strand `J`. -/
def unbendVertex (J : C) : (P ⊗ (Q ⊗ (J ⊗ P₂))) ⊗ S ⟶ J :=
  (α_ P Q (J ⊗ P₂)).inv ▷ S ≫ (ε_ Q P ▷ (J ⊗ P₂)) ▷ S ≫ (λ_ (J ⊗ P₂)).hom ▷ S ≫
    (α_ J P₂ S).hom ≫ J ◁ ε_ S P₂ ≫ (ρ_ J).hom

/-- A morphism with its outer strands bent and bent back is the morphism. -/
theorem whiskerLeft_bendVertex_whiskerRight_comp_unbendVertex {K J : C}
    (θ : (P ⊗ K) ⊗ S ⟶ J) :
    (P ◁ bendVertex (Q := Q) (P₂ := P₂) θ) ▷ S ≫ unbendVertex J = θ := by
  calc
    _ = 𝟙 _ ⊗≫ P ◁ η_ Q P ▷ (K ⊗ S) ⊗≫
          ((P ⊗ Q) ◁ (((P ⊗ K) ◁ η_ S P₂) ▷ S ⊗≫ θ ▷ (P₂ ⊗ S) ⊗≫ J ◁ (𝟙 (P₂ ⊗ S))) ≫
            ε_ Q P ▷ (J ⊗ (P₂ ⊗ S))) ⊗≫ J ◁ ε_ S P₂ ⊗≫ 𝟙 _ := by
      dsimp only [bendVertex, unbendVertex]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ η_ Q P ⊗≫ ε_ Q P ▷ P) ▷ (K ⊗ S) ⊗≫
          ((P ⊗ K) ◁ η_ S P₂) ▷ S ⊗≫ (θ ▷ (P₂ ⊗ S) ≫ J ◁ ε_ S P₂) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ K) ◁ (η_ S P₂ ▷ S ⊗≫ S ◁ ε_ S P₂) ⊗≫ θ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ExactPairing.coevaluation_evaluation'']
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- The nested cup of three strands: the cup `cupJ` inside the cup of `Q` and `P`, and the cup
`cl₂` inside `cupJ`. -/
def nestCup {J J' : C} (cupJ : 𝟙_ C ⟶ J ⊗ J') (cl₂ : 𝟙_ C ⟶ P₂ ⊗ S) :
    𝟙_ C ⟶ (Q ⊗ (J ⊗ P₂)) ⊗ (S ⊗ (J' ⊗ P)) :=
  η_ Q P ≫ Q ◁ ((λ_ P).inv ≫ (cupJ ≫ J ◁ insertCorner cl₂ J') ▷ P) ≫
    (𝟙 _ ⊗≫ 𝟙 _ : Q ⊗ ((J ⊗ (P₂ ⊗ (S ⊗ J'))) ⊗ P) ⟶ (Q ⊗ (J ⊗ P₂)) ⊗ (S ⊗ (J' ⊗ P)))

end Rigid

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The identification of a strand with the dual of the strand seen from the other side, followed
by the dual of `γ`, inserts `γ` on the strand seen from the other side. -/
theorem negConv_comp_rightAdjointMate (T Z H : C) {J : C}
    (γ : J ⟶ ((Hᘁ : C) ⊗ Z) ⊗ T) :
    negConv T Z H ≫ (γᘁ : ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) ⟶ (Jᘁ : C)) =
      (ρ_ (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H)).inv ≫
        (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) ◁ (η_ J (Jᘁ : C) ≫ γ ▷ (Jᘁ : C)) ≫
        (α_ _ _ _).inv ≫ negPairing T Z H ▷ (Jᘁ : C) ≫ (λ_ (Jᘁ : C)).hom := by
  rw [← coevaluation_comp_rightAdjointMate]
  calc
    _ = 𝟙 _ ⊗≫ (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) ◁
            η_ (((Hᘁ : C) ⊗ Z) ⊗ T) ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) ⊗≫
          (negPairing T Z H ▷ ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) ≫ (𝟙_ C) ◁ (γᘁ)) ⊗≫ 𝟙 _ := by
      dsimp only [negConv]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- The morphism `γ : j ⟶ (αᘁ ⊗ K) ⊗ β` with the two outer strands bent back by the evaluations
of the pivotal structure. -/
def unbendDual {a K b j : C} (γ : j ⟶ ((aᘁ : C) ⊗ K) ⊗ b) : a ⊗ (j ⊗ (bᘁ : C)) ⟶ K :=
  a ◁ (γ ▷ (bᘁ : C) ≫ cupRight b ((aᘁ : C) ⊗ K)) ≫ cupLeft a K

/-- A strand with a bent vertex of the other side on its second half is the nested cup with the
vertex on its first half. -/
theorem coevaluation_comp_whiskerLeft_bendVertex (a b K : C) {j : C}
    (γ : j ⟶ ((aᘁ : C) ⊗ K) ⊗ b) :
    η_ K (Kᘁ : C) ≫ K ◁ bendVertex (P := (bᘁ : C)) (Q := b) (S := a) (P₂ := (aᘁ : C))
        (negConv b K a ≫ (γᘁ : ((((aᘁ : C) ⊗ K) ⊗ b)ᘁ : C) ⟶ (jᘁ : C))) =
      nestCup (η_ j (jᘁ : C)) (pivotalCoevaluation b) ≫
        unbendDual γ ▷ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C))) := by
  let _ := PivotalCategoryB.leftDualPairing a
  let _ := PivotalCategoryB.leftDualPairing b
  rw [negConv_comp_rightAdjointMate]
  have hb : (bᘁ : C) ◁ η_ b (bᘁ : C) ⊗≫ ε_ b (bᘁ : C) ▷ (bᘁ : C) = ⊗𝟙.hom :=
    ExactPairing.coevaluation_evaluation'' b (bᘁ : C)
  have hb' : b ◁ pivotalCoevaluation b ⊗≫ pivotalEvaluation b ▷ b = ⊗𝟙.hom :=
    ExactPairing.coevaluation_evaluation'' (bᘁ : C) b
  calc
    _ = 𝟙 _ ⊗≫ η_ K (Kᘁ : C) ⊗≫ K ◁ ((η_ b (bᘁ : C) ▷ (Kᘁ : C)) ≫
          (b ⊗ (bᘁ : C)) ◁ (𝟙 _ ⊗≫ (Kᘁ : C) ◁ (η_ a (aᘁ : C) ⊗≫
            a ◁ (η_ j (jᘁ : C) ≫ γ ▷ (jᘁ : C)) ▷ (aᘁ : C) ⊗≫
            pivotalEvaluation a ▷ (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C)))) ⊗≫
            𝟙 (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C))))) ⊗≫
            ε_ K (Kᘁ : C) ▷ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C))) ⊗≫
            𝟙 (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C))))) ⊗≫
          K ◁ b ◁ ε_ b (bᘁ : C) ▷ ((jᘁ : C) ⊗ (aᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [bendVertex, negPairing]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ K (Kᘁ : C) ▷ (𝟙_ C) ≫ (K ⊗ (Kᘁ : C)) ◁ (η_ a (aᘁ : C) ⊗≫
            a ◁ (η_ j (jᘁ : C) ≫ γ ▷ (jᘁ : C)) ▷ (aᘁ : C) ⊗≫
            pivotalEvaluation a ▷ (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C)))) ⊗≫
            𝟙 (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C)))))) ⊗≫
          K ◁ ε_ K (Kᘁ : C) ▷ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C))) ⊗≫
          K ◁ (η_ b (bᘁ : C) ▷ b ⊗≫ b ◁ ε_ b (bᘁ : C)) ▷ ((jᘁ : C) ⊗ (aᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ a (aᘁ : C) ⊗≫
            a ◁ (η_ j (jᘁ : C) ≫ γ ▷ (jᘁ : C)) ▷ (aᘁ : C) ⊗≫
            pivotalEvaluation a ▷ (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C)))) ⊗≫
            𝟙 (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C))))) ⊗≫
          (η_ K (Kᘁ : C) ▷ K ⊗≫ K ◁ ε_ K (Kᘁ : C)) ▷ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C))) ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange, ExactPairing.evaluation_coevaluation'']
      monoidal
    _ = 𝟙 _ ⊗≫ η_ a (aᘁ : C) ⊗≫ a ◁ (η_ j (jᘁ : C) ≫ γ ▷ (jᘁ : C)) ▷ (aᘁ : C) ⊗≫
          pivotalEvaluation a ▷ (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C)))) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal
    _ = 𝟙 _ ⊗≫ η_ a (aᘁ : C) ⊗≫ a ◁ (η_ j (jᘁ : C) ≫ γ ▷ (jᘁ : C)) ▷ (aᘁ : C) ⊗≫
          ((a ⊗ ((aᘁ : C) ⊗ K)) ◁ (b ◁ pivotalCoevaluation b ⊗≫ pivotalEvaluation b ▷ b)) ▷
            ((jᘁ : C) ⊗ (aᘁ : C)) ⊗≫
          pivotalEvaluation a ▷ (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C)))) ⊗≫ 𝟙 _ := by
      rw [hb']
      monoidal
    _ = 𝟙 _ ⊗≫ η_ a (aᘁ : C) ⊗≫ (a ◁ η_ j (jᘁ : C)) ▷ (aᘁ : C) ⊗≫
          (a ◁ (γ ▷ (𝟙_ C) ≫ (((aᘁ : C) ⊗ K) ⊗ b) ◁ pivotalCoevaluation b)) ▷
            ((jᘁ : C) ⊗ (aᘁ : C)) ⊗≫
          ((a ⊗ ((aᘁ : C) ⊗ K)) ◁ pivotalEvaluation b ▷ b) ▷ ((jᘁ : C) ⊗ (aᘁ : C)) ⊗≫
          pivotalEvaluation a ▷ (K ⊗ (b ⊗ ((jᘁ : C) ⊗ (aᘁ : C)))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [nestCup, unbendDual, cupRight, cupLeft, insertCorner]
      monoidal

end Pivotal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

omit [IsAlgClosed k] [IsSpherical C] in
/-- The vertices bent by a cap and a cup on the left of a dual pair of vertices between `Jᘁ ⊗ W`
and `I` are a dual pair between `W` and `J ⊗ I`. -/
theorem isDualPair_capLeft_cupLeft (hC : IsFusion k C) {W I J : C} {ι : Type*} [Fintype ι]
    {c : ι → ((Jᘁ : C) ⊗ W ⟶ I)} {c' : ι → (I ⟶ (Jᘁ : C) ⊗ W)}
    (hc : IsDualPair (tracePairing (scalarTraceForm k) ((Jᘁ : C) ⊗ W) I) c c') :
    IsDualPair (tracePairing (scalarTraceForm k) W (J ⊗ I))
      (fun t => capLeft J W ≫ J ◁ c t) (fun t => J ◁ c' t ≫ cupLeft J W) := by
  let _ := PivotalCategoryB.leftDualPairing J
  have hunit := hC.unit_end
  let B := Semisimple.tensorLeftHomLinearEquiv (k := k) W J (Jᘁ : C) I
  let B' := (Semisimple.tensorLeftHomLinearEquiv (k := k) I (Jᘁ : C) J W).symm
  have hB : ∀ x, B x = capLeft J W ≫ J ◁ x := fun x => by
    simp [B, Semisimple.tensorLeftHomLinearEquiv, tensorLeftHomEquiv, capLeft]
  have hB' : ∀ y, B' y = J ◁ y ≫ cupLeft J W := fun y => by
    simp [B', Semisimple.tensorLeftHomLinearEquiv, tensorLeftHomEquiv, cupLeft]
    rfl
  have key := hc.map_flip (q := tracePairing (scalarTraceForm k) (J ⊗ I) W) B.toLinearMap
    B'.toLinearMap B.surjective B'.surjective fun x y => by
      simp only [LinearEquiv.coe_coe, tracePairing_apply, scalarTraceForm_apply k hunit, hB, hB']
      rw [PivotalCategoryB.scalarTrace_comp_comm]
      have e : (capLeft J W ≫ J ◁ x) ≫ J ◁ y ≫ cupLeft J W =
          @Pivotal.leftPartialTrace C _ _ (Jᘁ : C) J _ _ W W (x ≫ y) := by
        simp only [capLeft, cupLeft, Pivotal.leftPartialTrace, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        rfl
      rw [e, PivotalCategoryB.scalarTrace, PivotalCategoryB.scalarTrace,
        PivotalCategoryB.leftTrace_tensor (x ≫ y),
        @Pivotal.leftPartialTrace_eq_of_matesAgree C _ _ (Jᘁ : C) J ((Jᘁ : C)ᘁ : C) _ _ _
          (PivotalCategoryB.leftDualPairing (Jᘁ : C))
          (PivotalCategoryB.matesAgree_id_rightDual J)]
  simp only [LinearEquiv.coe_coe, hB, hB'] at key
  exact isDualPair_tracePairing_symm k key

/-- **The resolution of the strand across a new edge.** The sum over the classes of simple
objects `κ` of the dimension times the cups of `κ` with the bent vertices of a dual pair on its
halves is the nested cup of the three strands. -/
theorem sum_scalarDim_smul_coevaluation_comp_bendVertex (hC : IsFusion k C)
    [Fintype (SimpleClass C)] (a b j : C) {ι : SimpleClass C → Type*} [∀ κ, Fintype (ι κ)]
    (θ : ∀ κ, ι κ → (((aᘁ : C) ⊗ κ.out) ⊗ b ⟶ j))
    (γ : ∀ κ, ι κ → (j ⟶ ((aᘁ : C) ⊗ κ.out) ⊗ b))
    (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) (((aᘁ : C) ⊗ κ.out) ⊗ b) j)
      (θ κ) (γ κ)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        η_ κ.out ((κ.out)ᘁ : C) ≫
          (bendVertex (Q := a) (P₂ := (bᘁ : C)) (θ κ t) ⊗ₘ
            bendVertex (P := (bᘁ : C)) (Q := b) (S := a) (P₂ := (aᘁ : C))
              (negConv b κ.out a ≫
                ((γ κ t)ᘁ : ((((aᘁ : C) ⊗ κ.out) ⊗ b)ᘁ : C) ⟶ (jᘁ : C)))) =
      nestCup (η_ j (jᘁ : C)) (pivotalCoevaluation b) := by
  have hp : ∀ κ : SimpleClass C,
      IsDualPair (tracePairing (scalarTraceForm k) κ.out (a ⊗ (j ⊗ (bᘁ : C))))
        (fun t => bendVertex (Q := a) (P₂ := (bᘁ : C)) (θ κ t))
        (fun t => unbendDual (γ κ t)) := fun κ => by
    have h1 := isDualPair_capRight_cupRight k hC (Iso.refl (bᘁ : C)) (h κ)
    simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom_id, Category.comp_id,
      Category.id_comp] at h1
    exact isDualPair_capLeft_cupLeft k hC h1
  have hid : ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
      unbendDual (γ κ t) ≫ bendVertex (Q := a) (P₂ := (bᘁ : C)) (θ κ t) =
        𝟙 (a ⊗ (j ⊗ (bᘁ : C))) :=
    sum_scalarDim_smul_sum_comp k hC _ _ _ hp
  conv_rhs => rw [← Category.comp_id (nestCup _ _), ← id_whiskerRight, ← hid]
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
    Linear.comp_smul, comp_whiskerRight]
  refine Finset.sum_congr rfl fun κ _ => congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
  rw [tensorHom_def', ← Category.assoc, coevaluation_comp_whiskerLeft_bendVertex, Category.assoc]

end Fusion

end ShortProofs.TuraevViroExtended
