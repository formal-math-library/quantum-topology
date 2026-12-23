/-
The boundary of the torus over a point of a maximal torus.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusMomentMap
import Canon.Lemmas.StatementNotions.SmallHopf.HandleAverage
import Canon.Lemmas.StatementNotions.SmallHopf.HandleFormula
import Canon.Lemmas.StatementNotions.TwistedTrace.FibreExists
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusRMatrix

/-!
# The boundary over a point of the torus

Let the point of the loop `b` be the operator `s` of a character of the weights.  Then the boundary
matrix of the punctured torus becomes `s X⁻¹ s⁻¹ X` over the algebra of the loop `a`, where `X` is
the matrix of `a`.

* `StatementNotions.TwistedTrace.IsFibre.exists_linearMap_momentMatrix`: the boundary.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf
open ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace StatementNotions.TwistedTrace

section Algebra

variable {k E F A S C : Type*} [Field k] [Ring E] [Algebra k E] [Ring F] [Algebra k F] [Ring A]
  [Algebra k A] [Ring S] [Algebra k S] [Ring C] [Algebra k C]

/-- A linear map `T` on the bilinear image of the matrices `B` and `x`, times the matrix `y`, when
`T` is multiplicative on the products of the entries of `B` and the elements of `S`. -/
theorem lTensor_map_lift_mul {T : A →ₗ[k] C} {ι : S →ₐ[k] A} {φ : S →ₐ[k] C} {B : E ⊗[k] A}
    {β : E} (h : ∀ s, (T ∘ₗ LinearMap.mulRight k (ι s)).lTensor E B = β ⊗ₜ[k] φ s)
    (d : E →ₗ[k] F →ₗ[k] F) (x y : F ⊗[k] S) :
    T.lTensor F (TensorProduct.map (TensorProduct.lift d) (LinearMap.mul' k A)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _
          (B ⊗ₜ[k] Algebra.TensorProduct.map (AlgHom.id k F) ι x)) *
            Algebra.TensorProduct.map (AlgHom.id k F) ι y) =
      (d β).rTensor C (Algebra.TensorProduct.map (AlgHom.id k F) φ x) *
        Algebra.TensorProduct.map (AlgHom.id k F) φ y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, TensorProduct.tmul_add, add_mul, hx, hx']
  | tmul f s =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul f' s' =>
      have key : ∀ B : E ⊗[k] A, T.lTensor F (TensorProduct.map (TensorProduct.lift d)
          (LinearMap.mul' k A) (TensorProduct.tensorTensorTensorComm k _ _ _ _
            (B ⊗ₜ[k] (f ⊗ₜ[k] ι s))) * f' ⊗ₜ[k] ι s') =
          (LinearMap.mulRight k f' ∘ₗ d.flip f).rTensor C
            ((T ∘ₗ LinearMap.mulRight k (ι (s * s'))).lTensor E B) := fun B => by
        induction B using TensorProduct.induction_on with
        | zero => simp
        | add b b' hb hb' => simp only [map_add, TensorProduct.add_tmul, add_mul, hb, hb']
        | tmul e a => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgHom.id_apply, key, h]
      simp [Algebra.TensorProduct.tmul_mul_tmul]

end Algebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

/-- The operators of a character are point-linear when they are the point of the loop `b`. -/
theorem isPointLinear_torusScale {s : Multiplicative Λ →* ℂˣ}
    (hs : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V],
      loopPoint hq.1 π 0 F = torusScale s (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : ℂ)) :
    IsPointLinear hq.1 ((Algebra.ofId ℂ C).comp π) 0 fun V => torusScale s V ⊗ₜ[ℂ] 1 where
  natural f := intertwines_sc (comp_torusScale s f)
  tensor F _ W := by
    have h : torusScale s (ModuliGenerators.tensorObj (pullFree hq.1 F) W) =
        (torusScale s (pullFree hq.1 F)).rTensor W.obj.V ∘ₗ
          (torusScale s W).lTensor (pullFree hq.1 F).obj.V :=
      (torusScale_tensorObj s _ _).trans (LinearMap.rTensor_comp_lTensor _ _ _).symm
    rw [loopPoint_comp, hs]
    refine (congrArg (· ⊗ₜ[ℂ] (1 : C)) h).trans ?_
    simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rfl

/-- **The boundary** over a point of the torus. -/
theorem IsFibre.exists_linearMap_momentMatrix (hX : IsFibre D π X) (hθ : IsDoubleBraidingTwist D)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
    (hFr : IsFrobeniusMap D 1 Fr) {s : Multiplicative Λ →* ℂˣ}
    (hs : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V],
      loopPoint hq.1 π 0 F = torusScale s (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : ℂ)) :
    ∃ E : moduliAlgebra D 1 →ₗ[ℂ] C, (∀ f a, E (Fr f * a) = π f • E a) ∧
      ∀ V, E.lTensor _ (momentMatrix D 1 V) =
        (torusScale s V ⊗ₜ[ℂ] 1) * Ring.inverse (X V) * (torusScale s⁻¹ V ⊗ₜ[ℂ] 1) * X V := by
  obtain ⟨T, hT, hT'⟩ := exists_linearMap_of_isPointLinear hq.1 hD hFr (B := C)
    (π := (Algebra.ofId ℂ C).comp π) (Z := Fin.cons _ (Fin.cons X fun i => i.elim0))
    (by rintro _ ⟨f, rfl⟩; exact Subalgebra.algebraMap_mem _ _)
    (Fin.forall_fin_two.2 ⟨isPointLinear_torusScale hs, hX.isPointLinear⟩)
  have hl : SurfaceLoop.a (0 : Fin 1) ∈ ModuliGenerators.positiveLoops 1 := ⟨0, .inl rfl⟩
  let S := loopSubalgebra D 1 (.a 0)
  have hS : Subalgebra.toSubmodule S = loopEntries D 1 (.a 0) := toSubmodule_loopSubalgebra hl
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isLoopFamily hl hX.isLoopFamily
  refine ⟨T, fun f a => (hT f a).trans (Algebra.smul_def _ _).symm, fun V => ?_⟩
  have : Module.Finite ℂ V.obj.V := V.property.1
  -- the matrices of `a` and of its inverse over the algebra of the loop, and their images
  obtain ⟨y, hy⟩ := exists_map_val_eq S (T := loopMatrix D 1 (.a 0) V) fun ξ =>
    Algebra.subset_adjoin ⟨V, ξ, rfl⟩
  obtain ⟨x, hx⟩ := exists_map_val_eq S (T := loopMatrix D 1 (.aInv 0) V) fun ξ =>
    hS.ge ((entrySpan_loopMatrix_inv_le hl V).trans (entrySpan_le_loopEntries _ _) ⟨ξ, rfl⟩)
  have hφy : Algebra.TensorProduct.map (AlgHom.id ℂ _) φ y = X V := eq_of_entriesOf fun ξ => by
    rw [entriesOf_map, ← hφ V ξ]
    exact congrArg φ (Subtype.ext ((entriesOf_map S.val y ξ).symm.trans
      (congrArg (fun z => entriesOf z ξ) hy)))
  have hφx : Algebra.TensorProduct.map (AlgHom.id ℂ _) φ x = Ring.inverse (X V) := by
    have h : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) S.val (x * y) =
        Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) S.val 1 := by
      rw [map_mul, map_one, hx, hy]
      exact loopMatrix_mul_loopMatrix_inv (.aInv 0) V
    have hxy : x * y = 1 := Module.Flat.lTensor_preserves_injective_linearMap
      (M := Module.End ℂ V.obj.V) S.val.toLinearMap Subtype.val_injective h
    have h' := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) φ) hxy
    rw [map_mul, map_one, hφy] at h'
    exact left_inv_eq_right_inv h'
      (Ring.mul_inverse_cancel _ (hX.isLoopFamily.isUnit (isRMatrixFamily_rFamily D) V))
  -- the values on an entry of `b` times an element of the algebra of `a`
  let W := ModuliGenerators.tensorObj (dualObj V) V
  have hB : ∀ a : S, (T ∘ₗ LinearMap.mulRight ℂ (S.val a)).lTensor _ (loopMatrix D 1 (.b 0) W) =
      torusScale s W ⊗ₜ[ℂ] φ a := by
    have : Module.Finite ℂ W.obj.V := W.property.1
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := Subalgebra.toSubmodule S) φ.toLinearMap
    refine fun a => eq_of_entriesOf fun ξ => ?_
    have h : loopEntries D 1 (.a 0) ≤ LinearMap.eqLocus (ξ (torusScale s W) • ψ)
        (T ∘ₗ LinearMap.mulLeft ℂ (entriesOf (loopMatrix D 1 (.b 0) W) ξ)) := by
      refine iSup_le fun U => ?_
      rintro _ ⟨η, rfl⟩
      have h1 := hT' ![W, U] (Fin.cons ξ (Fin.cons η fun i => i.elim0))
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h1
      refine Eq.trans ?_ h1.symm
      change _ = entriesOf (torusScale s W ⊗ₜ[ℂ] (1 : C)) ξ * entriesOf (X U) η
      rw [entriesOf_tmul, smul_one_mul, ← hφ U η]
      exact congrArg (ξ (torusScale s W) • ·)
        (LinearMap.congr_fun hψ ⟨_, Algebra.subset_adjoin ⟨U, η, rfl⟩⟩)
    rw [entriesOf_tmul, TorusMomentMap.entriesOf_lTensor]
    exact (h (hS.le a.2)).symm.trans
      (congrArg (ξ (torusScale s W) • ·) (LinearMap.congr_fun hψ a))
  simp only [momentMatrix, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [handleMatrix_eq D hθ, ← hx, ← hy, lTensor_map_lift_mul hB, hφx, hφy]
  refine congrArg (· * X V) ?_
  generalize Ring.inverse (X V) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, mul_add, add_mul, hz, hz']
  | tmul e c =>
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact congrArg (· ⊗ₜ[ℂ] c) (drag_degreeScale D V s e)

end StatementNotions.TwistedTrace

end
