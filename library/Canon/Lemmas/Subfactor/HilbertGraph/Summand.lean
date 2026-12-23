import Canon.Lemmas.VonNeumann.NormalHom.Basic

/-!
# Closed sub-bimodules and irreducible bimodules

A closed subspace of a bimodule of von Neumann algebras that both actions keep is a bimodule. So
every idempotent of a bimodule splits, and a bimodule is irreducible, that is nonzero and without
proper closed sub-bimodules, exactly if it has no idempotents except zero and one, which differ.

## Main definitions

* `VonNeumannAlgebra.Bimodule.restrictTo`: the bimodule on a closed subspace.
* `VonNeumannAlgebra.Bimodule.IsIrreducible`: irreducible bimodules.

## Main results

* `VonNeumannAlgebra.Bimodule.exists_splitting`: idempotents split.
* `VonNeumannAlgebra.Bimodule.isIrreducible_iff`: irreducibility by idempotents.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} (Y : Bimodule M N)

/-- Both actions keep the subspace `W`. -/
def IsInvariant (W : Submodule ℂ Y.space) : Prop :=
  (∀ x, ∀ v ∈ W, Y.left x v ∈ W) ∧ ∀ y, ∀ v ∈ W, (Y.right y).unop v ∈ W

/-- A bimodule is irreducible if it is not zero and both actions together keep no closed subspaces
except zero and the whole space. -/
def IsIrreducible : Prop :=
  Nontrivial Y.space ∧ ∀ W : Submodule ℂ Y.space, IsClosed (W : Set Y.space) → Y.IsInvariant W →
    W = ⊥ ∨ W = ⊤

variable {Y}

section restrictTo

variable (W : Submodule ℂ Y.space) [CompleteSpace W]

/-- The operator `T` on the subspace `W` that it keeps. -/
def restrictOp (T : Y.space →L[ℂ] Y.space) : W →L[ℂ] W :=
  W.subtypeL.adjoint ∘L T ∘L W.subtypeL

variable {W}

/-- The operator on the subspace has the same values. -/
theorem coe_restrictOp_apply {T : Y.space →L[ℂ] Y.space} (hT : ∀ v ∈ W, T v ∈ W) (v : W) :
    (restrictOp W T v : Y.space) = T v := by
  show ((W.subtypeL.adjoint (T v) : W) : Y.space) = T v
  rw [Submodule.adjoint_subtypeL]
  exact congrArg Subtype.val (W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hT _ v.2⟩)

/-- The adjoint of the operator on the subspace. -/
theorem restrictOp_star (T : Y.space →L[ℂ] Y.space) :
    restrictOp W (star T) = star (restrictOp W T) := by
  simp only [restrictOp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- The identity on the subspace. -/
theorem restrictOp_one : restrictOp W 1 = 1 :=
  ContinuousLinearMap.ext fun v => Subtype.ext (coe_restrictOp_apply (fun _ hv => hv) v)

/-- Products of operators on the subspace. -/
theorem restrictOp_mul (S : Y.space →L[ℂ] Y.space) {T : Y.space →L[ℂ] Y.space}
    (hT : ∀ v ∈ W, T v ∈ W) : restrictOp W (S * T) = restrictOp W S * restrictOp W T :=
  ContinuousLinearMap.ext fun v =>
    congrArg (fun w => W.subtypeL.adjoint (S w)) (coe_restrictOp_apply hT v).symm

/-- The zero operator on the subspace. -/
theorem restrictOp_zero : restrictOp W 0 = 0 := by
  simp only [restrictOp, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- Sums of operators on the subspace. -/
theorem restrictOp_add (S T : Y.space →L[ℂ] Y.space) :
    restrictOp W (S + T) = restrictOp W S + restrictOp W T := by
  simp only [restrictOp, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- Multiples of operators on the subspace. -/
theorem restrictOp_smul (c : ℂ) (T : Y.space →L[ℂ] Y.space) :
    restrictOp W (c • T) = c • restrictOp W T := by
  simp only [restrictOp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- The bimodule on a closed subspace that both actions keep. -/
def restrictTo (hW : Y.IsInvariant W) : Bimodule M N where
  space := W
  left :=
    { toFun := fun x => restrictOp W (Y.left x)
      map_one' := by rw [map_one, restrictOp_one]
      map_mul' := fun x y => by rw [map_mul, restrictOp_mul _ (hW.1 y)]
      map_zero' := by rw [map_zero, restrictOp_zero]
      map_add' := fun x y => by rw [map_add, restrictOp_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, restrictOp_smul, restrictOp_one,
          Algebra.algebraMap_eq_smul_one]
      map_star' := fun x => by rw [map_star, restrictOp_star] }
  right :=
    { toFun := fun y => MulOpposite.op (restrictOp W (Y.right y).unop)
      map_one' := by rw [map_one, MulOpposite.unop_one, restrictOp_one, MulOpposite.op_one]
      map_mul' := fun x y => by
        rw [map_mul, MulOpposite.unop_mul, restrictOp_mul _ (hW.2 x), MulOpposite.op_mul]
      map_zero' := by rw [map_zero, MulOpposite.unop_zero, restrictOp_zero, MulOpposite.op_zero]
      map_add' := fun x y => by
        rw [map_add, MulOpposite.unop_add, restrictOp_add, MulOpposite.op_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, MulOpposite.unop_smul,
          MulOpposite.unop_one, restrictOp_smul, restrictOp_one, Algebra.algebraMap_eq_smul_one,
          MulOpposite.op_smul, MulOpposite.op_one]
      map_star' := fun x => by
        rw [map_star, MulOpposite.unop_star, restrictOp_star, MulOpposite.op_star] }
  left_normal := Y.left_normal.compress W.subtypeL (Submodule.norm_subtypeL_le W)
  right_normal := Y.right_normal.compress W.subtypeL (Submodule.norm_subtypeL_le W)
  left_right_comm x y := by
    show restrictOp W (Y.left x) * restrictOp W (Y.right y).unop =
      restrictOp W (Y.right y).unop * restrictOp W (Y.left x)
    rw [← restrictOp_mul _ (hW.2 y), ← restrictOp_mul _ (hW.1 x), Y.left_right_comm]

end restrictTo

/-- **Idempotents split.** An idempotent of a bimodule is the projection onto a direct summand. -/
theorem exists_splitting (e : Y ⟶ Y) (he : e ≫ e = e) :
    ∃ (Y₀ : Bimodule M N) (i : Y₀ ⟶ Y) (r : Y ⟶ Y₀), i ≫ r = 𝟙 Y₀ ∧ r ≫ i = e := by
  have hee : ∀ v, e.toCLM (e.toCLM v) = e.toCLM v := fun v =>
    DFunLike.congr_fun (congrArg Hom.toCLM he) v
  let W : Submodule ℂ Y.space := LinearMap.eqLocus e.toCLM.toLinearMap LinearMap.id
  have hmem : ∀ v, v ∈ W ↔ e.toCLM v = v := fun v => Iff.rfl
  have hc : IsClosed (W : Set Y.space) := isClosed_eq e.toCLM.continuous continuous_id
  have : CompleteSpace W := hc.completeSpace_coe
  have hW : Y.IsInvariant W := ⟨fun x v hv => by
    rw [hmem]
    exact (DFunLike.congr_fun (e.comp_left x) v).trans (congrArg (Y.left x) hv), fun y v hv => by
    rw [hmem]
    exact (DFunLike.congr_fun (e.comp_right y) v).trans (congrArg (Y.right y).unop hv)⟩
  refine ⟨restrictTo hW, ⟨W.subtypeL, fun x => ?_, fun y => ?_⟩,
    ⟨e.toCLM.codRestrict W hee, fun x => ?_, fun y => ?_⟩, ?_, ?_⟩
  · exact ContinuousLinearMap.ext fun v => coe_restrictOp_apply (hW.1 x) v
  · exact ContinuousLinearMap.ext fun v => coe_restrictOp_apply (hW.2 y) v
  · exact ContinuousLinearMap.ext fun v => Subtype.ext <|
      (DFunLike.congr_fun (e.comp_left x) v).trans
        (coe_restrictOp_apply (hW.1 x) ⟨e.toCLM v, hee v⟩).symm
  · exact ContinuousLinearMap.ext fun v => Subtype.ext <|
      (DFunLike.congr_fun (e.comp_right y) v).trans
        (coe_restrictOp_apply (hW.2 y) ⟨e.toCLM v, hee v⟩).symm
  · exact Hom.ext (ContinuousLinearMap.ext fun v => Subtype.ext v.2)
  · exact Hom.ext (ContinuousLinearMap.ext fun v => rfl)

/-- The projection onto a subspace that an operator and its adjoint keep commutes with it. -/
theorem starProjection_comp_eq {W : Submodule ℂ Y.space} [W.HasOrthogonalProjection]
    {T : Y.space →L[ℂ] Y.space} (h : ∀ v ∈ W, T v ∈ W) (h' : ∀ v ∈ W, star T v ∈ W) :
    W.starProjection ∘L T = T ∘L W.starProjection := by
  have key : ∀ a : Y.space →L[ℂ] Y.space, (∀ v ∈ W, a v ∈ W) →
      a * W.starProjection = W.starProjection * a * W.starProjection := fun a ha =>
    ContinuousLinearMap.ext fun v => (Submodule.starProjection_eq_self_iff.2
      (ha _ (Submodule.starProjection_apply_mem _ v))).symm
  have h1 := congrArg star (key _ h')
  simp only [star_mul, star_star, (isSelfAdjoint_starProjection W).star_eq] at h1
  exact h1.trans ((mul_assoc _ _ _).symm.trans (key _ h).symm)

/-- **Irreducibility by idempotents.** A bimodule is irreducible exactly if it is not zero and its
only idempotents are zero and one. -/
theorem isIrreducible_iff : Y.IsIrreducible ↔
    Nontrivial Y.space ∧ ∀ e : Y ⟶ Y, e ≫ e = e → e.toCLM = 0 ∨ e = 𝟙 Y := by
  refine and_congr_right fun _ => ⟨fun h e he => ?_, fun h W hW hi => ?_⟩
  · have hee : ∀ v, e.toCLM (e.toCLM v) = e.toCLM v := fun v =>
      DFunLike.congr_fun (congrArg Hom.toCLM he) v
    let W : Submodule ℂ Y.space := LinearMap.ker e.toCLM.toLinearMap
    have hi : Y.IsInvariant W := ⟨fun x v hv => (DFunLike.congr_fun (e.comp_left x) v).trans
      ((congrArg (Y.left x) (show e.toCLM v = 0 from hv)).trans (map_zero _)), fun y v hv =>
      (DFunLike.congr_fun (e.comp_right y) v).trans
        ((congrArg (Y.right y).unop (show e.toCLM v = 0 from hv)).trans (map_zero _))⟩
    rcases h W (isClosed_eq e.toCLM.continuous continuous_const) hi with h0 | h0
    · refine Or.inr (Hom.ext (ContinuousLinearMap.ext fun v => ?_))
      have hv : e.toCLM v - v ∈ W := by
        show e.toCLM (e.toCLM v - v) = 0
        rw [map_sub, hee, sub_self]
      rw [h0, Submodule.mem_bot, sub_eq_zero] at hv
      exact hv
    · refine Or.inl (ContinuousLinearMap.ext fun v => ?_)
      exact (h0 ▸ Submodule.mem_top : v ∈ W)
  · have : CompleteSpace W := hW.completeSpace_coe
    let e : Y ⟶ Y := ⟨W.starProjection,
      fun x => starProjection_comp_eq (hi.1 x) (by rw [← map_star]; exact hi.1 _),
      fun y => starProjection_comp_eq (hi.2 y) (by
        rw [← MulOpposite.unop_star, ← map_star]; exact hi.2 _)⟩
    rcases h e (Hom.ext isStarProjection_starProjection.isIdempotentElem) with h0 | h0
    · refine Or.inl ((Submodule.eq_bot_iff W).2 fun v hv => ?_)
      rw [← Submodule.starProjection_eq_self_iff.2 hv]
      exact DFunLike.congr_fun h0 v
    · refine Or.inr ((Submodule.eq_top_iff' (p := W)).2 fun v => ?_)
      exact Submodule.starProjection_eq_self_iff.1 (DFunLike.congr_fun (congrArg Hom.toCLM h0) v)

end VonNeumannAlgebra.Bimodule
