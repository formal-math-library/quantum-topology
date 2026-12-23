import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.MainEquivalence.Connected.Vertical

/-!
# Sections of the adjoint bundle in frames

A point of a torsor with values in an algebra `L` is a frame over `L`. In it a section of the
adjoint bundle, that is a vertical derivation of the torsor, is a tangent vector of the group with
values in `L`. Another frame gives a conjugate tangent vector.

## Main definitions

* `HopfAlgebra.AffineTorsor.adjointValue`: the value of a section of the adjoint bundle in a frame.

## Main results

* `HopfAlgebra.AffineTorsor.adjointValue_act`: change of frames.
* `HopfAlgebra.AffineTorsor.bijective_adjointValue`: frames over the base.
-/

noncomputable section

open TensorProduct RightComodule WithConv

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' L L' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing L] [Algebra k L] [CommRing L'] [Algebra k L']
  [Algebra.FiniteType k H] {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {ψ : B →ₐ[k] B'}

/-- **The value of a section of the adjoint bundle in a frame**, a point `s` of the torsor. -/
def adjointValue (s : P →ₐ[k] L) : P.rows (adjointCoeff e) →+ tangentSpace k H L where
  toFun v := ⟨s.toLinearMap ∘ₗ formOfRow e (v : Fin d → P), fun a b ↦ by
    have h := isPointedDerivation_formOfRow e (v : Fin d → P) a b
    simp only [LinearMap.comp_apply, h, map_add, AlgHom.toLinearMap_apply, map_smul]
    rw [Algebra.smul_def, Algebra.smul_def, mul_comm (s _)]⟩
  map_zero' := Subtype.ext (LinearMap.ext fun f ↦ by simp)
  map_add' v w := Subtype.ext (LinearMap.ext fun f ↦ by simp)

/-- The values of this tangent vector. -/
theorem adjointValue_apply (s : P →ₐ[k] L) (v : P.rows (adjointCoeff e)) (f : H) :
    (adjointValue e s v).1 f = s (formOfRow e (v : Fin d → P) f) :=
  rfl

/-- The value is linear over the base. -/
theorem adjointValue_smul (s : P →ₐ[k] L) (b : B) (v : P.rows (adjointCoeff e)) :
    adjointValue e s (b • v) = s (algebraMap B P b) • adjointValue e s v := by
  have h : formOfRow e ((b • v : P.rows (adjointCoeff e)) : Fin d → P) =
      algebraMap B P b • formOfRow e (v : Fin d → P) := by
    refine LinearMap.ext fun f ↦ ?_
    refine (formOfRow_apply e _ f).trans ?_
    refine Eq.trans ?_ (congrArg (algebraMap B P b * ·) (formOfRow_apply e _ f).symm)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (congrArg _ (Algebra.smul_def b _)).trans
      (mul_smul_comm _ _ _).symm
  refine Subtype.ext (LinearMap.ext fun f ↦ ?_)
  exact (congrArg s (LinearMap.congr_fun h f)).trans (map_mul s _ _)

/-- Values in larger algebras. -/
theorem adjointValue_comp (φ : L →ₐ[k] L') (s : P →ₐ[k] L) (v : P.rows (adjointCoeff e)) :
    adjointValue e (φ.comp s) v = tangentBaseChange φ (adjointValue e s v) :=
  rfl

/-- Values on a base change. -/
theorem adjointValue_mapRows (g : Hom ψ P P') (s : P' →ₐ[k] L) (v : P.rows (adjointCoeff e)) :
    adjointValue e s (g.mapRows v) = adjointValue e (s.comp g.toAlgHom) v :=
  Subtype.ext (congrArg (s.toLinearMap ∘ₗ ·) (comp_formOfRow e g.toAlgHom (v : Fin d → P)).symm)

/-- The frame moved by this tangent vector is the frame after the vertical derivation. -/
theorem act_tangentPoint_adjointValue (s : P →ₐ[k] L) (v : P.rows (adjointCoeff e)) (a : P) :
    P.isAlgebraCoaction.act ((inlAlgHom k L).comp s)
      (tangentPoint (adjointValue e s v) : WithConv (H →ₐ[k] DualNumber L)) a =
        .inl (s a) + .inr (s ((rowsEquivVertical e P v).1 a)) := by
  have h (z : P ⊗[k] H) : Algebra.TensorProduct.lift ((inlAlgHom k L).comp s)
      (tangentPoint (adjointValue e s v) : WithConv (H →ₐ[k] DualNumber L)).ofConv
        (fun _ _ ↦ Commute.all _ _) z =
      .inl (s (TensorProduct.rid k P ((Coalgebra.counit (R := k)).lTensor P z))) +
        .inr (s (IsAlgebraCoaction.formPairing (formOfRow e (v : Fin d → P)) z)) := by
    induction z with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
      abel
    | tmul x f =>
      have hf : (tangentPoint (adjointValue e s v) : WithConv (H →ₐ[k] DualNumber L)).ofConv f =
          tangentAlgHom (adjointValue e s v) f := rfl
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hf, Algebra.smul_def, mul_comm]
      · simp [hf, adjointValue_apply]
  rw [IsAlgebraCoaction.act_apply, h, P.coaction.rid_lTensor_counit_coact, rowsEquivVertical_apply]

/-- **Change of frames.** -/
theorem adjointValue_act (s : P →ₐ[k] L) (g : Points k H L) (v : P.rows (adjointCoeff e)) :
    tangentAdjoint g (adjointValue e (P.isAlgebraCoaction.act s (g : WithConv (H →ₐ[k] L))) v) =
      adjointValue e s v := by
  set D := adjointValue e s v
  set D' := adjointValue e (P.isAlgebraCoaction.act s (g : WithConv (H →ₐ[k] L))) v with hD'
  set κ := rowsEquivVertical e P v
  let i := inlAlgHom k L
  let G : Points k H (DualNumber L) := pointsMap k H i g
  have h₁ : P.isAlgebraCoaction.act (i.comp s) ((tangentPoint D * G : Points k H (DualNumber L)) :
      WithConv (H →ₐ[k] DualNumber L)) = P.isAlgebraCoaction.act (i.comp s)
        ((G * tangentPoint D' : Points k H (DualNumber L)) : WithConv (H →ₐ[k] DualNumber L)) := by
    rw [Units.val_mul, Units.val_mul, ← IsAlgebraCoaction.act_act, ← IsAlgebraCoaction.act_act]
    have h₃ : P.isAlgebraCoaction.act (i.comp s) (G : WithConv (H →ₐ[k] DualNumber L)) =
        i.comp (P.isAlgebraCoaction.act s (g : WithConv (H →ₐ[k] L))) :=
      (P.isAlgebraCoaction.comp_act i s _).symm
    rw [h₃]
    refine AlgHom.ext fun a ↦ ?_
    have hκ : P.coaction.coact (κ.1 a) =
        ((κ.1 : P →ₗ[B] P).restrictScalars k).rTensor H (P.coaction.coact a) := (κ.2.apply a).symm
    rw [act_tangentPoint_adjointValue, IsAlgebraCoaction.act_apply, IsAlgebraCoaction.act_apply,
      IsAlgebraCoaction.act_apply]
    change _ = _ + TrivSqZeroExt.inr
      ((Algebra.TensorProduct.lift s _ _) (P.coaction.coact (κ.1 a)))
    rw [hκ]
    induction P.coaction.coact a with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
      abel
    | tmul x f =>
      have hG : (G : WithConv (H →ₐ[k] DualNumber L)).ofConv f =
        .inl ((g : WithConv (H →ₐ[k] L)).ofConv f) := rfl
      rw [Algebra.TensorProduct.lift_tmul, act_tangentPoint_adjointValue, hG]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp [κ, mul_comm]
  have h₂ : tangentPoint D * G = G * tangentPoint D' :=
    Units.ext ((P.isTorsor.existsUnique_act_eq (i.comp s) _ fun b ↦
      (P.isAlgebraCoaction.act_apply_of_mem_invariants _ _
        (P.isTorsor.isInvariantOver b)).symm).unique h₁ rfl)
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentAdjoint, ← h₂, mul_inv_cancel_right]

omit [Algebra.FiniteType k H] in
/-- **Frames over the base** are coordinates for the sections of associated bundles. -/
theorem bijective_comp_rows {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    {s : P →ₐ[k] B} (hs : ∀ b, s (algebraMap B P b) = b) :
    Function.Bijective fun (v : P.rows c) j ↦ s ((v : Fin n → P) j) := by
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section P { s with commutes' := hs }
  let Λ : P ⊗[k] H →ₐ[k] P :=
    Algebra.TensorProduct.lift (P.baseMap.comp s) φ.toAlgHom fun _ _ ↦ Commute.all _ _
  have h₀ (a : P) : Λ (P.coaction.coact a) = a := DFunLike.congr_fun hφ a
  have h₁ : Points.ofAlgHom k H (s.comp φ.toAlgHom) = 1 := by
    refine (mul_eq_left (a := Points.ofAlgHom k H (s.comp φ.toAlgHom))).1 (Units.ext
      (WithConv.ofConv_injective (AlgHom.ext fun f ↦ ?_)))
    refine (AlgHom.convMul_apply _ _ _).trans (Eq.trans ?_ (congrArg s (h₀ (φ.toAlgHom f))))
    rw [show P.coaction.coact (φ.toAlgHom f) = _ from (φ.isEquivariant.apply f).symm]
    change _ = s (Λ (φ.toAlgHom.toLinearMap.rTensor H (Coalgebra.comul (R := k) f)))
    induction Coalgebra.comul (R := k) f with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [Λ, hs]
  have h₂ (v : P.rows c) (j : Fin n) : (v : Fin n → P) j =
      ∑ i, algebraMap B P (s ((v : Fin n → P) i)) * φ.toAlgHom (c i j) := by
    conv_lhs => rw [← h₀ ((v : Fin n → P) j)]
    rw [(IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Λ]
  refine ⟨fun v w h ↦ Subtype.ext (funext fun j ↦ ?_), fun w ↦ ?_⟩
  · rw [h₂, h₂]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun z ↦ algebraMap B P z * φ.toAlgHom (c i j)) (congrFun h i)
  · have h₃ (i) : (fun j ↦ φ.toAlgHom (c i j)) ∈ P.rows c := by
      refine (IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
      refine (φ.isEquivariant.apply (c i j)).symm.trans ?_
      have h : (RightComodule.self k H).coact (c i j) = ∑ l, c i l ⊗ₜ c l j := hc.1 i j
      rw [h]
      simp
    refine ⟨∑ i, w i • ⟨_, h₃ i⟩, funext fun j ↦ ?_⟩
    have h₄ (i) : s (φ.toAlgHom (c i j)) = if i = j then 1 else 0 := by
      refine (DFunLike.congr_fun (congrArg Points.toAlgHom h₁) (c i j)).trans ?_
      rw [Points.toAlgHom_one_apply, hc.2]
      split_ifs <;> simp
    simp [Algebra.smul_def, hs, h₄]

/-- **Frames over the base** are coordinates for the sections of the adjoint bundle. -/
theorem bijective_adjointValue {s : P →ₐ[k] B} (hs : ∀ b, s (algebraMap B P b) = b) :
    Function.Bijective (adjointValue e s) := by
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have h := bijective_comp_rows hc hs
  have h' (v : P.rows (adjointCoeff e)) :
      (adjointValue e s v).1 = formOfRow e fun j ↦ s ((v : Fin d → P) j) :=
    comp_formOfRow e s (v : Fin d → P)
  refine ⟨fun v w hvw ↦ h.1 (formOfRow_injective e ?_), fun D ↦ ?_⟩
  · exact (h' v).symm.trans ((congrArg Subtype.val hvw).trans (h' w))
  · obtain ⟨w, hw, -⟩ := exists_formOfRow_eq e (δ := D.1) fun a b ↦ by
      rw [D.2, Algebra.smul_def, Algebra.smul_def, mul_comm (D.1 a)]
    obtain ⟨v, rfl⟩ := h.2 w
    exact ⟨v, Subtype.ext ((h' v).trans hw)⟩

end HopfAlgebra.AffineTorsor
