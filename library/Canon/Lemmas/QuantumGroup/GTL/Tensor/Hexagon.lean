/-
The hexagon identity of the twists.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrix
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TriplePair
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TwistTensor

/-!
# The hexagon identity

On a triple product the twists of a Drinfeld tensor product with the remaining factor are the
products of the twists of the pairs, which commute; hence the hexagon identity.

## Main results

* `QuantumGroup.GTL.eventually_twistOp_hexagon`
-/

noncomputable section

open CategoryTheory Filter Topology Finset
open scoped Matrix.Norms.Operator ModuleCat TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

omit [Fintype I] in
/-- Elements of two Cartan subalgebras commute when the generators do. -/
theorem RepPair.commute_coe {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {π π' : RepPair C ħ R}
    (h : ∀ b b' i j r r', Commute (xiSeq (π.rep b) i r) (xiSeq (π'.rep b') j r')) (a : π.cartan)
    (a' : π'.cartan) : Commute (a : R) a' := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute a'.2 ?_
  rintro _ ⟨⟨b', j, r'⟩, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 ?_).symm
  rintro _ ⟨⟨b, i, r⟩, rfl⟩
  exact (h b b' i j r r').symm

variable {U V W : ModuleCat.{v} (Yangian C ħ)}
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [Fintype I] in
/-- The series of the first two factors commute with those of the outer ones. -/
theorem commute_xiSeq_pair₁₂_pair₁₃ (b b' : Bool) (i j : I) (r r' : ℕ) :
    Commute (xiSeq ((pair₁₂ U V W).rep b) i r) (xiSeq ((pair₁₃ U V W).rep b') j r') := by
  cases b <;> cases b'
  · exact commute_pair₁₂_pair₁₃ _ _
  · rw [← pair₁₂_rep_true]
    exact ((pair₁₂ U V W).commute _ _).symm
  · rw [pair₁₂_rep_true]
    exact (pair₁₃ U V W).commute _ _
  · rw [pair₁₂_rep_true]
    exact xiSeq_commute _ i j r r'

omit [Fintype I] in
/-- The series of the first two factors commute with those of the last two. -/
theorem commute_xiSeq_pair₁₂_pair₂₃ (b b' : Bool) (i j : I) (r r' : ℕ) :
    Commute (xiSeq ((pair₁₂ U V W).rep b) i r) (xiSeq ((pair₂₃ U V W).rep b') j r') := by
  cases b <;> cases b'
  · rw [pair₁₂_rep_false]
    exact (pair₂₃ U V W).commute _ _
  · rw [pair₁₂_rep_false]
    exact xiSeq_commute _ i j r r'
  · rw [← pair₁₃_rep_false, pair₁₂_rep_true]
    exact (pair₁₃ U V W).commute _ _
  · rw [← pair₁₂_rep_false]
    exact (pair₁₂ U V W).commute _ _

/-- A twist next to an isomorphic space is the twist of the pair on the triple product. -/
theorem RepPair.twistElt_map_equiv {R R' : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [FiniteDimensional ℂ R] [NormedRing R'] [NormedAlgebra ℂ R'] [FiniteDimensional ℂ R']
    {π : RepPair C ħ R} {P : Bool → I → Finset ℂ} {K : ℕ}
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (e : R ≃ₐ[ℂ] R')
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) {F : Finset ℂ}
    (hF : IsStep ((π.map e.toAlgHom).step l c σ) ((π.map e.toAlgHom).stepVal l c σ)
      (sgn σ • (π.map e.toAlgHom).stepLog l c 2) F) {s : ℂ}
    (hs : s ∈ regStepSet F (stepShift ħ l σ)) :
    ((π.map e.toAlgHom).twistElt l c σ s : R') = e (π.twistElt l c σ s : R) := by
  rw [RepPair.twistElt_map (π := π.map e.toAlgHom) (π' := π) (fun b => (h b).comp _)
    e.symm.toAlgHom (fun b => AlgHom.ext fun y => e.symm_apply_apply _) hω hF hs]
  exact (e.apply_symm_apply _).symm

variable (U V W) in
/-- **The hexagon identity of the twists.** -/
theorem eventually_twistOp_hexagon (hħ : ħ ≠ 0) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ,
      ∀ (UV VW : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ UV] [FiniteDimensional ℂ VW]
        (e₁ : U ⊗[ℂ] V ≃ₗ[ℂ] UV) (e₂ : V ⊗[ℂ] W ≃ₗ[ℂ] VW),
        IsDrinfeldTensor C ħ s₁ e₁ → IsDrinfeldTensor C ħ s₂ e₂ →
        ∀ x : (U ⊗[ℂ] V) ⊗[ℂ] W,
          TensorProduct.assoc ℂ U V W
              ((TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)).symm (twistOp C ħ UV W l c σ s₂
                (TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)
                  (LinearMap.rTensor W (twistOp C ħ U V l c σ s₁) x)))) =
            (TensorProduct.congr (LinearEquiv.refl ℂ U) e₂).symm (twistOp C ħ U VW l c σ (s₁ + s₂)
              (TensorProduct.congr (LinearEquiv.refl ℂ U) e₂
                (LinearMap.lTensor U (twistOp C ħ V W l c σ s₂)
                  (TensorProduct.assoc ℂ U V W x)))) := by
  obtain ⟨P, Q, S, K, hU, hV, hW, -, -, -⟩ := exists_isPoleBound_triple U V W hħ
  obtain ⟨P₁₂, K₁₂, h₁₂⟩ := RepPair.exists_isPoleBound_ofModules C ħ U V
  obtain ⟨P₁₃, K₁₃, h₁₃⟩ := RepPair.exists_isPoleBound_ofModules C ħ U W
  obtain ⟨P₂₃, K₂₃, h₂₃⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F₁₂, hF₁₂⟩ := RepPair.exists_isStep (l := l) (c := c) h₁₂ σ
  obtain ⟨F₁₃, hF₁₃⟩ := RepPair.exists_isStep (l := l) (c := c) h₁₃ σ
  obtain ⟨F₂₃, hF₂₃⟩ := RepPair.exists_isStep (l := l) (c := c) h₂₃ σ
  filter_upwards [eventually_isGenericShift P Q, regStepSet_mem_codiscrete hω F₁₂]
    with s₁ hPQ hs₁₂
  filter_upwards [eventually_isGenericShift Q S, regStepSet_mem_codiscrete hω F₂₃,
    (tendsto_add_codiscrete s₁).eventually (regStepSet_mem_codiscrete hω F₁₃)]
    with s₂ hQS hs₂₃ hs₁₃
  intro A B _ _ t₁ t₂ ht₁ ht₂ x
  -- the twists of the three pairs on the triple product
  have k₁₂ : ∀ b, IsPoleBound ((pair₁₂ U V W).rep b) (P₁₂ b) K₁₂ := fun b => (h₁₂ b).comp _
  have k₁₃ : ∀ b, IsPoleBound ((pair₁₃ U V W).rep b) (P₁₃ b) K₁₃ := fun b => (h₁₃ b).comp _
  have k₂₃ : ∀ b, IsPoleBound ((pair₂₃ U V W).rep b) (P₂₃ b) K₂₃ := fun b => (h₂₃ b).comp _
  have g₁₂ : IsStep ((pair₁₂ U V W).step l c σ) ((pair₁₂ U V W).stepVal l c σ)
      (sgn σ • (pair₁₂ U V W).stepLog l c 2) F₁₂ :=
    RepPair.isStep_map h₁₂ _ (fun _ => rfl) hF₁₂
  have g₁₃ : IsStep ((pair₁₃ U V W).step l c σ) ((pair₁₃ U V W).stepVal l c σ)
      (sgn σ • (pair₁₃ U V W).stepLog l c 2) F₁₃ :=
    RepPair.isStep_map h₁₃ _ (fun _ => rfl) hF₁₃
  have g₂₃ : IsStep ((pair₂₃ U V W).step l c σ) ((pair₂₃ U V W).stepVal l c σ)
      (sgn σ • (pair₂₃ U V W).stepLog l c 2) F₂₃ :=
    RepPair.isStep_map h₂₃ _ (fun _ => rfl) hF₂₃
  have j₁₂ := RepPair.twistElt_map (π' := pair₁₂ U V W) h₁₂ _ (fun _ => rfl) hω hF₁₂ hs₁₂
  have j₂₃ := RepPair.twistElt_map (π' := pair₂₃ U V W) h₂₃ _ (fun _ => rfl) hω hF₂₃ hs₂₃
  -- the twists next to the two tensor products
  obtain ⟨PA, KA, hA⟩ := RepPair.exists_isPoleBound_ofModules C ħ A W
  obtain ⟨PB, KB, hB⟩ := RepPair.exists_isPoleBound_ofModules C ħ U B
  obtain ⟨gA, hAeq⟩ := RepPair.twistElt_tensor_left (π := leftPair W t₁)
    (π₁ := pair₁₃ U V W) (π₂ := pair₂₃ U V W) (leftPair_rep_false t₁).symm
    (pair₁₃_rep_false U V W ▸ (leftPair_rep_false t₁).symm) commute_pair₁₃_pair₂₃
    (xiSeq_leftPair hħ hU hV hPQ ht₁) (fun b => (hA b).comp _) k₁₃ k₂₃ hω g₁₃ g₂₃
  obtain ⟨gB, hBeq⟩ := RepPair.twistElt_tensor_right (π := rightPair U t₂)
    (π₁ := pair₁₂ U V W) (π₂ := pair₁₃ U V W) (rightPair_rep_true t₂).symm
    ((pair₁₂_rep_true U V W).symm.trans (rightPair_rep_true t₂).symm) commute_pair₁₂_pair₁₃
    (t := s₂) (fun i => (congrArg (fun ρ => xiSeq ρ i) (rightPair_rep_false hħ hV hW hQS ht₂
      ((isPoleBound_ofModules (P := fun b => if b then P else Q) hU hV false).comp _)
      ((isPoleBound_ofModules (P := fun b => if b then P else S) hU hW false).comp _))).trans
      (congrFun (tensorHom_xi hħ _ _ commute_pair₁₂_pair₁₃ hQS) i))
    (fun b => (hB b).comp _) k₁₂ k₁₃ hω g₁₂ g₁₃
  have hsA : s₂ ∈ regStepSet (F₁₃.image (fun p => p - s₁) ∪ F₂₃) (stepShift ħ l σ) :=
    fun n m hm => by
      rcases mem_union.1 hm with hm | hm
      exacts [add_mem_regStepSet_iff.1 hs₁₃ n m hm, hs₂₃ n m hm]
  have hsB : s₁ + s₂ ∈ regStepSet (F₁₂.image (fun p => p + s₂) ∪ F₁₃) (stepShift ħ l σ) :=
    fun n m hm => by
      rcases mem_union.1 hm with hm | hm
      · obtain ⟨p, hp, e⟩ := mem_image.1 hm
        refine hs₁₂ n m (?_ : s₁ + ((m : ℂ) + 1) + n * stepShift ħ l σ ∈ F₁₂)
        rwa [show s₁ + ((m : ℂ) + 1) + n * stepShift ħ l σ = p by linear_combination -e]
      · exact hs₁₃ n m (by rwa [add_comm s₂ s₁])
  have eA := hAeq s₂ (by rwa [add_comm s₂ s₁] at hs₁₃ ⊢) hs₂₃
  have eB := hBeq (s₁ + s₂) (by rwa [add_sub_cancel_right]) (by rwa [add_comm s₂ s₁] at hs₁₃)
  rw [add_sub_cancel_right] at eB
  rw [add_comm s₂ s₁] at eA
  -- both sides are the product of the three twists
  have key : leftEquiv W t₁ ((RepPair.ofModules C ħ A W).twistElt l c σ s₂ : Matrix _ _ ℂ) *
        ((pair₁₂ U V W).twistElt l c σ s₁ : TripleMatrix U V W) =
      rightEquiv U t₂ ((RepPair.ofModules C ħ U B).twistElt l c σ (s₁ + s₂) : Matrix _ _ ℂ) *
        ((pair₂₃ U V W).twistElt l c σ s₂ : TripleMatrix U V W) := by
    rw [← RepPair.twistElt_map_equiv hA (leftEquiv W t₁) hω gA hsA,
      ← RepPair.twistElt_map_equiv hB (rightEquiv U t₂) hω gB hsB]
    change ((leftPair W t₁).twistElt l c σ s₂ : TripleMatrix U V W) * _ =
      ((rightPair U t₂).twistElt l c σ (s₁ + s₂) : TripleMatrix U V W) * _
    rw [eA, eB]
    set a := ((pair₁₂ U V W).twistElt l c σ s₁ : TripleMatrix U V W)
    have h₁ : Commute a ((pair₁₃ U V W).twistElt l c σ (s₁ + s₂) : TripleMatrix U V W) :=
      RepPair.commute_coe commute_xiSeq_pair₁₂_pair₁₃ _ _
    have h₂ : Commute a ((pair₂₃ U V W).twistElt l c σ s₂ : TripleMatrix U V W) :=
      RepPair.commute_coe commute_xiSeq_pair₁₂_pair₂₃ _ _
    rw [(h₁.mul_right h₂).symm.eq, mul_assoc]
  rw [j₁₂, j₂₃] at key
  have hx := LinearMap.congr_fun (congrArg (tensorMatrix (U ⊗[ℂ] V) W).symm key) x
  simp only [leftEquiv, rightEquiv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
    map_mul, AlgEquiv.symm_apply_apply, Module.End.mul_apply, LinearEquiv.conjAlgEquiv_apply] at hx
  replace hx := congrArg (TensorProduct.assoc ℂ U V W) hx
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply] at hx
  exact hx

end QuantumGroup.GTL

end
