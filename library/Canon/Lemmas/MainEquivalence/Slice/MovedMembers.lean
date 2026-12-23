import Canon.Lemmas.MainEquivalence.OpenCell.Minors
import Canon.Lemmas.MainEquivalence.Slice.MemberAtPoint
import Canon.MainEquivalence.CocharacterAction

/-!
# The cocharacter moves the members of a slice

The forms `A` and `B` of a slice have weights `1` and `-1`, so that the action of the cocharacter on
the bundle of the slice carries the connection `∇ + a A + b B` to `∇ + t a A + t⁻¹ b B`.

## Main results

* `MainEquivalence.SliceBundle.frame_move`: the rational point of a moved map.
* `MainEquivalence.SliceBundle.IsMember.move`: moved members are members.
-/

noncomputable section

open ClassicalLanglands.BunG HopfAlgebra PositiveGradedBialgebra TensorProduct TrivSqZeroExt
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open Multiplicative (ofAdd)

universe u

namespace MainEquivalence.SliceBundle

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ} {C : TwoChartCurve k}
  {E : C.CoordinateFields} {ψ : k ⊗[k] C.A →ₐ[k] F} {S : SliceBundle E ψ D V l} {B : Type u}
  [CommRing B] [Algebra k B] {U : TwoChartTorsor H C B}
  {φ : TwoChartTorsor.Hom (Algebra.ofId k B) S.torsor U} {K : FamilyConnection E U} {a b : B}

/-- The rational point of a moved map is a translate. -/
theorem frame_move {W : FamilyAction S.torsor (ULift.{u} ℤ)} (hW : ActsThrough S.reduction W)
    (t : Multiplicative (ULift ℤ) →* B) : S.frame (W.move t φ) =
    U.P.act (S.frame φ) (cocharacterValue P l
      (((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] F) : B →* B ⊗[k] F).comp t))⁻¹ := by
  set t' := ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] F) : B →* B ⊗[k] F).comp t
  set g := cocharacterValue P l t'
  refine (W.move t φ).homOverlap.algHom_ext (fun x => ?_) fun x => ?_
  · refine (DFunLike.congr_fun (S.frame_comp (W.move t φ)) x).trans ?_
    refine DFunLike.congr_fun (g := (U.P.act (S.frame φ) g⁻¹).comp (W.move t φ).map) ?_ x
    have h₁ : (U.P.act (S.frame φ) g⁻¹).comp (W.move t φ).map =
        S.torsor.P.act ((S.frame φ).comp (W.move t φ).map) g⁻¹ :=
      S.torsor.P.isAlgebraCoaction.act_comp_of_isEquivariant _ (W.move t φ).isEquivariant _ _
    have h₂ : (S.frame φ).comp (W.move t φ).map = S.torsor.P.act
        ((Algebra.TensorProduct.includeRight.comp S.point.eval).comp S.reduction.hom.toAlgHom)
          g := by
      refine (W.act.comp_act (S.frame φ) _ φ.map).trans ?_
      have h₃ := hW t' (Algebra.TensorProduct.includeRight.comp S.point.eval) 1
      rw [Units.val_one, mul_one, S.torsor.P.isAlgebraCoaction.act_one] at h₃
      refine Eq.trans ?_ h₃
      rw [S.frame_comp]
      congr 1
      ext x
      exact (S.frame_algebraMap φ _).trans (by simp [t', ← Algebra.TensorProduct.one_def])
    rw [h₁, h₂, ← S.torsor.P.act_mul, mul_inv_cancel, S.torsor.P.act_one]
    rfl
  · exact (S.frame_algebraMap _ x).trans
      ((S.frame_algebraMap φ x).symm.trans (U.P.act_algebraMap _ _ x).symm)

omit [IsAlgClosed k] in
/-- The second part of a tangent vector of the group is a derivation. -/
theorem snd_pointHom_mul {R : Type u} [CommRing R] [Algebra k R] {c : Points k H (DualNumber R)}
    (hc : ∀ a, fst (pointHom c a) = algebraMap k R (Coalgebra.counit a)) (x y : H) :
    snd (pointHom c (x * y)) = algebraMap k R (Coalgebra.counit x) * snd (pointHom c y) +
      algebraMap k R (Coalgebra.counit y) * snd (pointHom c x) := by
  rw [map_mul, snd_mul, hc, hc, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    mul_comm (snd _)]

variable (S) in
/-- The coefficients of the three connections of a slice have the weights `0`, `1` and `-1`. -/
theorem weight_elem (i j : Fin n) :
    (l (V.χ i) ≠ l (V.χ j) → snd (pointHom (S.elem 0) (V.c i j)) = 0) ∧
    (l (V.χ i) ≠ l (V.χ j) + 1 →
      snd (pointHom (S.elem 1) (V.c i j)) - snd (pointHom (S.elem 0) (V.c i j)) = 0) ∧
    (l (V.χ i) + 1 ≠ l (V.χ j) →
      snd (pointHom (S.elem (-1)) (V.c i j)) - snd (pointHom (S.elem 0) (V.c i j)) = 0) := by
  refine ⟨fun h => ?_, S.isSliceDatum.weight_A i j, S.isSliceDatum.weight_B i j⟩
  rw [S.isSliceDatum.mem_levi _ (Ideal.subset_span ⟨V.χ i - V.χ j, ?_, V.c_mem_grading i j⟩),
    snd_zero]
  rwa [map_sub, sub_ne_zero]

variable (hψ : Function.Injective ψ) (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))

include hψ hD

/-- **The cocharacter moves members to members.** -/
theorem IsMember.move (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {W : FamilyAction S.torsor (ULift.{u} ℤ)} (hW : ActsThrough S.reduction W)
    (hφ : S.IsMember φ K a b) (t : Multiplicative (ULift ℤ) →* B) :
    S.IsMember (W.move t φ) K (t (ofAdd ⟨1⟩) * a) (t (ofAdd ⟨-1⟩) * b) := by
  obtain ⟨c, hc, hc'⟩ := (isMember_iff hψ hD).1 hφ
  set t' := ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] F) : B →* B ⊗[k] F).comp t with ht'
  set g := cocharacterValue P l t' with hg
  have h₁ := frame_move (φ := φ) hW t
  rw [← ht', ← hg] at h₁
  have h₂ := hc.act K.isConnection.isEquivariant g⁻¹
  rw [map_inv, map_inv, inv_inv] at h₂
  refine (isMember_iff hψ hD).2 ⟨_, (congrArg (fun x => IsConnectionAt U.P.isAlgebraCoaction K.conn
    (baseDerivation B D) x _) h₁).mpr h₂, fun h => ?_⟩
  induction (hV ▸ Algebra.mem_top : h ∈ Algebra.adjoin k
      (Set.range fun p : Fin n × Fin n => V.c p.1 p.2)) using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    have h₃ : snd (V.mat (pointsMap k H (flow (baseDerivation B D)) g * c *
        (pointsMap k H (inlAlgHom k (B ⊗[k] F) (B ⊗[k] F)) g)⁻¹) i j) =
          (t (ofAdd ⟨l (V.χ i) - l (V.χ j)⟩) ⊗ₜ 1) * snd (pointHom c (V.c i j)) := by
      rw [V.mat_mul, V.mat_mul, hg, cocharacterValue, pointsMap_torusPoint, pointsMap_torusPoint,
        V.mat_torusPoint, V.mat_torusPoint_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have h₄ (x : B) : flow (baseDerivation B D) (x ⊗ₜ 1) = inl (x ⊗ₜ[k] (1 : F)) := by
        ext <;> simp
      have h₅ : (⟨l (V.χ i) - l (V.χ j)⟩ : ULift.{u} ℤ) = ⟨l (V.χ i)⟩ + ⟨l (-V.χ j)⟩ := by
        rw [map_neg, sub_eq_add_neg]
        rfl
      rw [h₅, ofAdd_add, map_mul]
      change snd (flow (baseDerivation B D) (t (ofAdd ⟨l (V.χ i)⟩) ⊗ₜ 1) * pointHom c (V.c i j) *
        inl (t (ofAdd ⟨l (-V.χ j)⟩) ⊗ₜ 1)) = _
      rw [h₄, mul_right_comm, ← inl_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp
    refine h₃.trans ?_
    rw [hc']
    obtain ⟨e₀, e₁, e₂⟩ := S.weight_elem i j
    generalize snd (pointHom (S.elem 1) (V.c i j)) - snd (pointHom (S.elem 0) (V.c i j)) = x at *
    generalize snd (pointHom (S.elem (-1)) (V.c i j)) - snd (pointHom (S.elem 0) (V.c i j)) = y at *
    generalize snd (pointHom (S.elem 0) (V.c i j)) = z at *
    simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    by_cases h₄ : l (V.χ i) = l (V.χ j)
    · rw [e₁ (by omega), e₂ (by omega), h₄, sub_self]
      simp [show (⟨0⟩ : ULift.{u} ℤ) = 0 from rfl]
    rw [e₀ h₄]
    by_cases h₅ : l (V.χ i) = l (V.χ j) + 1
    · rw [e₂ (by omega), h₅, add_sub_cancel_left]
      simp
    rw [e₁ h₅]
    by_cases h₆ : l (V.χ i) + 1 = l (V.χ j)
    · rw [← h₆, sub_add_cancel_left]
      simp
    · simp [e₂ h₆]
  | algebraMap r => simp [algebraMap_eq_inl']
  | add x y _ _ hx hy =>
    simp only [map_add, snd_add, hx, hy, TensorProduct.tmul_add, TensorProduct.tmul_sub]
    abel
  | mul x y _ _ hx hy =>
    have h₃ (r : k) : algebraMap k (B ⊗[k] F) r = 1 ⊗ₜ algebraMap k F r :=
      Algebra.TensorProduct.algebraMap_apply' r
    have h₄ (i) := (S.isConnectionAt i).fst_eq S.torsor.P.isTorsor
    simp only [snd_pointHom_mul (h₂.fst_eq U.P.isTorsor), hx, hy, snd_pointHom_mul (h₄ _), h₃,
      mul_add, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel

end MainEquivalence.SliceBundle

end
