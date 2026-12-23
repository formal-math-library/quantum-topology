import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Pairing
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Tensor

/-!
# The isomorphism with the fourth dual that exchanges the two traces

In a fusion category there is for every object `X` exactly one morphism `u : Xᘁᘁᘁᘁ ⟶ X` such that
the left trace of each `h : X ⟶ Xᘁᘁ` is the right trace of `u ≫ h`. It is invertible, natural and
monoidal, and compatible with duals.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

include k

/-- Morphisms into `Y` out of a fourth dual are told apart by right traces. -/
theorem eq_of_rightQuantumTrace {X Y : C} {v v' : (((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ Y}
    (h : ∀ c : Y ⟶ (Xᘁ)ᘁ, rightQuantumTrace (v ≫ c) = rightQuantumTrace (v' ≫ c)) : v = v' := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have := simple_unit k (C := C)
  by_contra hne
  obtain ⟨a, ha⟩ := exists_rightQuantumTrace_comp_ne_zero (sub_ne_zero.2 hne)
  refine ha ?_
  have hc := h (untranspose (untranspose a))
  rw [rightQuantumTrace_comp (untranspose (untranspose a)) v,
    rightQuantumTrace_comp (untranspose (untranspose a)) v', rightAdjointMate_untranspose,
    rightAdjointMate_untranspose] at hc
  rw [Preadditive.comp_sub, sub_eq_add_neg, ← neg_one_smul k (a ≫ v'), rightQuantumTrace_add,
    rightQuantumTrace_smul, hc, neg_one_smul, add_neg_cancel]

/-- There is exactly one morphism from the fourth dual which turns left traces into right
traces. -/
theorem existsUnique_fourthDual (X : C) :
    ∃! u : (((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ X,
      ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (u ≫ h) := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have := simple_unit k (C := C)
  let B : ((((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ X) →ₗ[k] (X ⟶ (Xᘁ)ᘁ) →ₗ[k] k :=
    LinearMap.mk₂ k (fun u h => endScalar k (rightQuantumTrace (u ≫ h)))
      (fun u u' h => by rw [Preadditive.add_comp, rightQuantumTrace_add, endScalar_add])
      (fun c u h => by rw [Linear.smul_comp, rightQuantumTrace_smul, endScalar_smul]; rfl)
      (fun u h h' => by rw [Preadditive.comp_add, rightQuantumTrace_add, endScalar_add])
      (fun c u h => by rw [Linear.comp_smul, rightQuantumTrace_smul, endScalar_smul]; rfl)
  have hzero : ∀ {f : End (𝟙_ C)}, endScalar k f = 0 → f = 0 := fun {f} hf => by
    rw [← endScalar_smul_id (k := k) f, hf, zero_smul]
  have h0 : rightQuantumTrace (0 : (((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ (Xᘁ)ᘁ) = 0 := by
    simpa using rightQuantumTrace_smul (0 : k) (0 : (((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ (Xᘁ)ᘁ)
  have hB : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun u hu => eq_of_rightQuantumTrace k fun c => ?_
    rw [hzero (LinearMap.congr_fun hu c), zero_comp, h0]
  have hB' : Function.Injective B.flip := by
    refine (injective_iff_map_eq_zero B.flip).2 fun h hh => ?_
    by_contra hne
    obtain ⟨a, ha⟩ := exists_rightQuantumTrace_comp_ne_zero hne
    exact ha (hzero (LinearMap.congr_fun hh a))
  have hdim : Module.finrank k ((((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ X) =
    Module.finrank k (Module.Dual k (X ⟶ (Xᘁ)ᘁ)) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hB
    have h2 := LinearMap.finrank_le_finrank_of_injective hB'
    rw [Subspace.dual_finrank_eq] at h1 h2 ⊢
    exact le_antisymm h1 h2
  let L : Module.Dual k (X ⟶ (Xᘁ)ᘁ) :=
    { toFun := fun h => endScalar k (leftQuantumTrace h)
      map_add' := fun h h' => by rw [leftQuantumTrace_add, endScalar_add]
      map_smul' := fun c h => by rw [leftQuantumTrace_smul, endScalar_smul]; rfl }
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hB L
  have hu' : ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (u ≫ h) := fun h => by
    rw [← endScalar_smul_id (k := k) (leftQuantumTrace h),
      ← endScalar_smul_id (k := k) (rightQuantumTrace (u ≫ h))]
    exact congrArg (fun c : k => c • 𝟙 (𝟙_ C)) (LinearMap.congr_fun hu h).symm
  exact ⟨u, hu', fun v hv => eq_of_rightQuantumTrace k fun c => (hv c).symm.trans (hu' c)⟩

/-- The morphisms from the fourth duals are natural. -/
theorem fourthDual_natural {X Y : C} {uX : (((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ X} {uY : (((Yᘁ)ᘁ)ᘁ)ᘁ ⟶ Y}
    (hX : ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (uX ≫ h))
    (hY : ∀ h : Y ⟶ (Yᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (uY ≫ h)) (f : X ⟶ Y) :
    (((fᘁ)ᘁ)ᘁ)ᘁ ≫ uY = uX ≫ f :=
  eq_of_rightQuantumTrace k fun c => by
    rw [Category.assoc, Category.assoc, ← hX, leftQuantumTrace_comp, hY, ← Category.assoc uY,
      rightQuantumTrace_comp ((fᘁ)ᘁ)]

/-- The morphisms from the fourth duals respect tensor products. -/
theorem fourthDual_tensor {X Y : C} {uX : (((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ X} {uY : (((Yᘁ)ᘁ)ᘁ)ᘁ ⟶ Y}
    {uXY : ((((X ⊗ Y)ᘁ)ᘁ)ᘁ)ᘁ ⟶ X ⊗ Y}
    (hX : ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (uX ≫ h))
    (hY : ∀ h : Y ⟶ (Yᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (uY ≫ h))
    (hXY : ∀ h : X ⊗ Y ⟶ ((X ⊗ Y)ᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (uXY ≫ h)) :
    uXY = (((doubleDualTensorIso X Y).homᘁ)ᘁ) ≫
      (doubleDualTensorIso (Xᘁ)ᘁ (Yᘁ)ᘁ).hom ≫ (uX ⊗ₘ uY) := by
  refine eq_of_rightQuantumTrace k fun c => ?_
  obtain ⟨w, rfl⟩ : ∃ w, c = w ≫ (doubleDualTensorIso X Y).inv :=
    ⟨c ≫ (doubleDualTensorIso X Y).hom, by simp⟩
  rw [← hXY, leftQuantumTrace_tensor, hX, comp_closeRight, rightQuantumTrace_closeRight, hY,
    comp_closeLeft, ← rightQuantumTrace_tensor, tensorHom_def']
  simp only [← Category.assoc]
  rw [rightQuantumTrace_comp (doubleDualTensorIso X Y).inv]
  simp only [← Category.assoc]
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id,
    rightAdjointMate_id, Category.id_comp]

/-- The morphism from the fourth dual of a dual is the transpose of the inverse one. -/
theorem fourthDual_rightDual {X : C} (e : X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ) {uX' : ((((Xᘁ)ᘁ)ᘁ)ᘁ)ᘁ ⟶ Xᘁ}
    (hX : ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (e.inv ≫ h))
    (hX' : ∀ h : Xᘁ ⟶ ((Xᘁ)ᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (uX' ≫ h)) :
    uX' = e.homᘁ :=
  eq_of_rightQuantumTrace k fun c => by
    obtain ⟨q, rfl⟩ : ∃ q : (Xᘁ)ᘁ ⟶ X, c = qᘁ := ⟨untranspose c,
      (rightAdjointMate_untranspose c).symm⟩
    rw [← hX', leftQuantumTrace_rightAdjointMate, ← comp_rightAdjointMate,
      rightQuantumTrace_rightAdjointMate,
      leftQuantumTrace_comp, hX, ← Category.assoc, e.inv_hom_id, Category.id_comp,
      rightQuantumTrace_doubleDual]

/-- The morphism from the fourth dual is invertible. -/
theorem isIso_fourthDual {X : C} {u : (((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ X}
    (hX : ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (u ≫ h)) : IsIso u := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have := simple_unit k (C := C)
  obtain ⟨n, T, p, s, hT, hsp, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  have hiso : ∀ i, ∃ w : ((((T i)ᘁ)ᘁ)ᘁ)ᘁ ⟶ T i,
      (∀ h, leftQuantumTrace h = rightQuantumTrace (w ≫ h)) ∧ IsIso w := fun i => by
    have := hT i
    obtain ⟨w, hw, -⟩ := existsUnique_fourthDual k (T i)
    refine ⟨w, hw, ?_⟩
    obtain ⟨e₁⟩ := nonempty_doubleDual_iso k (T i)
    have : Simple ((T i)ᘁ)ᘁ := Simple.of_iso e₁.symm
    have : Simple ((((T i)ᘁ)ᘁ)ᘁ)ᘁ := by
      obtain ⟨e₂⟩ := nonempty_doubleDual_iso k ((T i)ᘁ)ᘁ
      exact Simple.of_iso e₂.symm
    refine isIso_of_hom_simple fun h0 => ?_
    obtain ⟨a, ha⟩ := exists_leftQuantumTrace_comp_ne_zero (id_nonzero (T i))
    rw [Category.id_comp, hw, h0, zero_comp] at ha
    have h00 := rightQuantumTrace_smul (0 : k) (0 : ((((T i)ᘁ)ᘁ)ᘁ)ᘁ ⟶ ((T i)ᘁ)ᘁ)
    exact ha (by simpa using h00)
  choose w hw hw' using hiso
  have hmap : ((((∑ i, p i ≫ s i)ᘁ)ᘁ)ᘁ)ᘁ = ∑ i, ((((p i)ᘁ)ᘁ)ᘁ)ᘁ ≫ ((((s i)ᘁ)ᘁ)ᘁ)ᘁ := by
    let F : (X ⟶ X) →+ ((((Xᘁ)ᘁ)ᘁ)ᘁ ⟶ (((Xᘁ)ᘁ)ᘁ)ᘁ) :=
      AddMonoidHom.mk' (fun f => (((fᘁ)ᘁ)ᘁ)ᘁ) fun f f' => by simp only [rightAdjointMate_add]
    refine (map_sum F (fun i => p i ≫ s i) Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [F, AddMonoidHom.mk'_apply, comp_rightAdjointMate]
  refine ⟨⟨∑ i, p i ≫ inv (w i) ≫ ((((s i)ᘁ)ᘁ)ᘁ)ᘁ, ?_, ?_⟩⟩
  · calc
      _ = ∑ i, ((((p i)ᘁ)ᘁ)ᘁ)ᘁ ≫ ((((s i)ᘁ)ᘁ)ᘁ)ᘁ := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← reassoc_of% (fourthDual_natural k hX (hw i) (p i)), IsIso.hom_inv_id_assoc]
      _ = _ := by simp only [← hmap, htot, rightAdjointMate_id]
  · calc
      _ = ∑ i, p i ≫ s i := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Category.assoc]
        rw [fourthDual_natural k (hw i) hX (s i), IsIso.inv_hom_id_assoc]
      _ = _ := htot

/-- There is an isomorphism with the fourth dual which turns left traces into right traces. -/
theorem exists_fourthDual_iso (X : C) :
    ∃ e : X ≅ (((Xᘁ)ᘁ)ᘁ)ᘁ,
      ∀ h : X ⟶ (Xᘁ)ᘁ, leftQuantumTrace h = rightQuantumTrace (e.inv ≫ h) := by
  obtain ⟨u, hu, -⟩ := existsUnique_fourthDual k X
  have := isIso_fourthDual k hu
  exact ⟨(asIso u).symm, hu⟩

end Canon
