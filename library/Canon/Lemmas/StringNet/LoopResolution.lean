import Canon.Lemmas.StringNet.LoopPassing
import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# A loop beside a strand, resolved into pairs of simple strands

Let a loop coloured by the sum of the simple objects, weighted by their dimensions, run on the
right of a strand `W`. In a spherical fusion category it is the sum over pairs of simple objects
`i`, `j` of the products of their dimensions times a dual pair of vertices `W ⟶ i ⊗ j` and
`i ⊗ j ⟶ W`, up to morphisms that act on the two new strands separately and may be moved from
one end to the other.

## Main results

* `StringNet.isDualPair_capRight_cupRight`: the vertices bent by cap and cup of a dual pair are a
  dual pair.
* `StringNet.sum_scalarDim_smul_capRight_eq_sum_dualPair`: the resolution of the loop.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat TensorNetwork StateSum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The value of a bilinear map on a dual pair does not depend on the pair. -/
theorem sum_apply_eq_of_isDualPair {X Y N : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [AddCommGroup N] [Module k N] {p : X →ₗ[k] Y →ₗ[k] k} {ι κ : Type*} [Fintype ι]
    [Fintype κ] {b : ι → X} {b' : ι → Y} {c : κ → X} {c' : κ → Y} (hb : IsDualPair p b b')
    (hc : IsDualPair p c c') (B : X →ₗ[k] Y →ₗ[k] N) :
    ∑ t, B (b t) (b' t) = ∑ s, B (c s) (c' s) := by
  calc ∑ t, B (b t) (b' t) = ∑ t, ∑ s, p (b t) (c' s) • B (c s) (b' t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        conv_lhs => rw [← hc.1 (b t)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ s, B (c s) (∑ t, p (b t) (c' s) • b' t) := by
        rw [Finset.sum_comm]
        simp only [map_sum, map_smul]
    _ = _ := Finset.sum_congr rfl fun s _ => by rw [hb.2]

variable [IsSpherical C]

omit [IsAlgClosed k] in
/-- The vertices bent by a cap and a cup of a dual pair of vertices between `W ⊗ J` and `I`,
carried to `A ≅ Jᘁ`, are a dual pair between `W` and `I ⊗ A`. -/
theorem isDualPair_capRight_cupRight (hC : IsFusion k C) {W I J A : C} (ψ : (Jᘁ : C) ≅ A)
    {ι : Type*} [Fintype ι] {c : ι → (W ⊗ J ⟶ I)} {c' : ι → (I ⟶ W ⊗ J)}
    (hc : IsDualPair (tracePairing (scalarTraceForm k) (W ⊗ J) I) c c') :
    IsDualPair (tracePairing (scalarTraceForm k) W (I ⊗ A))
      (fun t => (capRight J W ≫ c t ▷ (Jᘁ : C)) ≫ (𝟙 I ⊗ₘ ψ.hom))
      (fun t => (𝟙 I ⊗ₘ ψ.inv) ≫ c' t ▷ (Jᘁ : C) ≫ cupRight J W) := by
  let _ := PivotalCategoryB.leftDualPairing J
  have hunit := hC.unit_end
  let B := (Semisimple.tensorRightHomLinearEquiv (k := k) W J (Jᘁ : C) I).trans
    (Linear.homCongr k (Iso.refl W) (whiskerLeftIso I ψ))
  let B' := (Semisimple.tensorRightHomLinearEquiv (k := k) I (Jᘁ : C) J W).symm.trans
    (Linear.homCongr k (whiskerLeftIso I ψ) (Iso.refl W))
  have hB : ∀ x, B x = (capRight J W ≫ x ▷ (Jᘁ : C)) ≫ (𝟙 I ⊗ₘ ψ.hom) := fun x => by
    simp [B, Linear.homCongr_apply, Semisimple.tensorRightHomLinearEquiv, tensorRightHomEquiv,
      capRight]
  have hB' : ∀ y, B' y = (𝟙 I ⊗ₘ ψ.inv) ≫ y ▷ (Jᘁ : C) ≫ cupRight J W := fun y => by
    simp [B', Linear.homCongr_apply, Semisimple.tensorRightHomLinearEquiv, tensorRightHomEquiv,
      cupRight]
    rfl
  have key := hc.map_flip (q := tracePairing (scalarTraceForm k) (I ⊗ A) W) B.toLinearMap
    B'.toLinearMap B.surjective B'.surjective fun x y => by
      simp only [LinearEquiv.coe_coe, tracePairing_apply, scalarTraceForm_apply k hunit, hB, hB']
      rw [PivotalCategoryB.scalarTrace_comp_comm]
      have e : ((capRight J W ≫ x ▷ (Jᘁ : C)) ≫ (𝟙 I ⊗ₘ ψ.hom)) ≫
          (𝟙 I ⊗ₘ ψ.inv) ≫ y ▷ (Jᘁ : C) ≫ cupRight J W =
          @Pivotal.rightPartialTrace C _ _ J (Jᘁ : C) _ _ W W (x ≫ y) := by
        rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.id_comp,
          id_tensorHom_id, Category.id_comp]
        simp only [capRight, cupRight, Pivotal.rightPartialTrace, comp_whiskerRight,
          Category.assoc]
        rfl
      rw [e, PivotalCategoryB.scalarTrace, PivotalCategoryB.scalarTrace,
        IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
        PivotalCategoryB.rightTrace_tensor]
  simp only [LinearEquiv.coe_coe, hB, hB'] at key
  exact isDualPair_tracePairing_symm k key

/-- **A loop on the right of a strand, resolved.** Let `Φ` be a family of bilinear maps on the
morphisms `W ⟶ Y₁ ⊗ Y₂` and `Y₁ ⊗ Y₂ ⟶ W` in which tensor products of two morphisms may be
moved from the first argument to the second. The sum over the simple objects `j` of the
dimension times the value at the loop coloured `j` on the right of `W` is the sum over pairs of
simple objects `i`, `a` of the products of the dimensions times the values at any dual pairs of
vertices `W ⟶ i ⊗ a` and `i ⊗ a ⟶ W`. -/
theorem sum_scalarDim_smul_capRight_eq_sum_dualPair (hC : IsFusion k C)
    [Fintype (SimpleClass C)] (W : C) {N : Type*} [AddCommGroup N] [Module k N]
    (Φ : ∀ Y₁ Y₂ : C, (W ⟶ Y₁ ⊗ Y₂) →ₗ[k] (Y₁ ⊗ Y₂ ⟶ W) →ₗ[k] N)
    (hΦ : ∀ {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) (ex : W ⟶ Y₁' ⊗ Y₂')
      (co : Y₁ ⊗ Y₂ ⟶ W), Φ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co = Φ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co))
    {ι : SimpleClass C → SimpleClass C → Type*} [∀ i a, Fintype (ι i a)]
    (b : ∀ i a, ι i a → (W ⟶ i.out ⊗ a.out)) (b' : ∀ i a, ι i a → (i.out ⊗ a.out ⟶ W))
    (hb : ∀ i a, IsDualPair (tracePairing (scalarTraceForm k) W (i.out ⊗ a.out)) (b i a) (b' i a)) :
    ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k j.out •
        Φ (W ⊗ j.out) ((j.out)ᘁ : C) (capRight j.out W) (cupRight j.out W) =
      ∑ i : SimpleClass C, ∑ a : SimpleClass C,
        (PivotalCategoryB.scalarDim k i.out * PivotalCategoryB.scalarDim k a.out) •
          ∑ t, Φ i.out a.out (b i a t) (b' i a t) := by
  have hunit := hC.unit_end
  choose c c' hc using fun i j : SimpleClass C =>
    exists_isDualPair_scalarTraceForm k hC (W ⊗ j.out) i.out
  let ψ : ∀ j : SimpleClass C, ((j.out)ᘁ : C) ≅ (SimpleClass.dual k j).out := fun j =>
    ((nonempty_out_iso_rightDual_out_dual k hC (SimpleClass.dual k j)).some ≪≫
      eqToIso (by rw [SimpleClass.dual_dual])).symm
  have hd : ∀ a : SimpleClass C, PivotalCategoryB.scalarDim k (SimpleClass.dual k a).out =
      PivotalCategoryB.scalarDim k a.out := fun a => by
    rw [← PivotalCategoryB.scalarDim_eq_of_iso k (ψ a),
      PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit]
  have hR : ∀ j : SimpleClass C,
      Φ (W ⊗ j.out) ((j.out)ᘁ : C) (capRight j.out W) (cupRight j.out W) =
        ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
          ∑ t, Φ i.out (SimpleClass.dual k j).out (b i (SimpleClass.dual k j) t)
            (b' i (SimpleClass.dual k j) t) := by
    intro j
    have h := sum_scalarDim_smul_sum_comp k hC (W ⊗ j.out) (fun i => c' i j) (fun i => c i j)
      (fun i => isDualPair_tracePairing_symm k (hc i j))
    conv_lhs => rw [← Category.comp_id (capRight j.out W), ← id_whiskerRight, ← h]
    simp only [CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [sum_apply_eq_of_isDualPair k (hb i (SimpleClass.dual k j))
      (isDualPair_capRight_cupRight k hC (ψ j) (hc i j))
      (Φ i.out (SimpleClass.dual k j).out)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [comp_whiskerRight, ← Category.assoc, ← tensorHom_id (c' i j t), hΦ]
    conv_lhs => rw [← apply_comp_tensorHom_iso Φ hΦ (Iso.refl i.out) (ψ j)]
    simp only [Iso.refl_hom, Iso.refl_inv, tensorHom_id]
  simp_rw [hR, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (SimpleClass.dual_involutive k (C := C)).toPerm
    (fun a => ∑ t : ι i a, (PivotalCategoryB.scalarDim k i.out *
      PivotalCategoryB.scalarDim k a.out) • Φ i.out a.out (b i a t) (b' i a t))]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = ∑ t : ι i (SimpleClass.dual k j), _
  exact Finset.sum_congr rfl fun t _ => (smul_smul _ _ _).trans
    (congrArg (fun z : k => z • Φ i.out (SimpleClass.dual k j).out (b i (SimpleClass.dual k j) t)
      (b' i (SimpleClass.dual k j) t))
      ((mul_comm _ _).trans (congrArg (PivotalCategoryB.scalarDim k i.out * ·) (hd j).symm)))

end StringNet
