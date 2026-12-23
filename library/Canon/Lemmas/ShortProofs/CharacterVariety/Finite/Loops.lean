/-
The entries of the matrices of one loop and their exchanges.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Entries
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.TransparentCover

/-!
# The entries of one loop

In the moduli algebra the products of the entries of a loop `a i` or `b i` are again entries of
it, since twisting by an R-matrix is bijective; the entries of the inverse loop on `V` are entries
of the loop on `V*`; and the products of the entries of two of these loops can be put in one
order.

* `ChainFactorization.entrySpan_loopMatrix_mul_le`: products of entries of one loop.
* `ChainFactorization.entrySpan_loopMatrix_inv_le`: the inverse loop.
* `ChainFactorization.entrySpan_handle_le`, `ChainFactorization.entrySpan_handles_le`: the
  exchanges.
-/

open CategoryTheory TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization

open ModuliGenerators

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The dual object of an object of finite rank. -/
abbrev dualFree (V : FreeLusztigRep G ℂ q) : FreeLusztigRep G ℂ q :=
  ⟨V.obj.dual, Module.dual_finite, Module.dual_free⟩

/-- The image of an object has no more entries than the object. -/
theorem entrySpan_loopMatrix_le_of_surjective (l : SurfaceLoop g) {V W : FreeLusztigRep G ℂ q}
    (f : V ⟶ W) (hf : Function.Surjective f.hom.1) :
    entrySpan (loopMatrix D g l W) ≤ entrySpan (loopMatrix D g l V) := by
  have : Module.Finite ℂ W.obj.V := W.property.1
  refine entrySpan_le_of_coef fun w φ => ?_
  obtain ⟨v, rfl⟩ := hf w
  rw [(intertwines_loopMatrix (D := D) l f).coef_eq]
  exact ⟨_, rfl⟩

/-- The quotient map takes constants to constants. -/
theorem map_mk_const {E : Type*} [Ring E] [Algebra ℂ E] (e : E) :
    Algebra.TensorProduct.map (AlgHom.id ℂ E) (moduliAlgebra.mk D g) (const g e) =
      e ⊗ₜ[ℂ] (1 : moduliAlgebra D g) := by
  rw [const, Algebra.TensorProduct.map_tmul, map_one]
  rfl

/-- The R-matrix is its element. -/
theorem endTensor_element (V W : FreeLusztigRep G ℂ q) :
    endTensor ℂ V.obj.V W.obj.V (IsRMatrixFamily.element (rFamily D) V W) = rMatrix D V W :=
  LinearEquiv.apply_symm_apply _ _

/-- Multiplying on the left by a constant does not enlarge the entries. -/
theorem entrySpan_const_mul_le {V A : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Ring A] [Algebra ℂ A] (e : Module.End ℂ V) (X : Module.End ℂ V ⊗[ℂ] A) :
    entrySpan (e ⊗ₜ[ℂ] (1 : A) * X) ≤ entrySpan X :=
  (entrySpan_mul_le _ _).trans (((mul_le_mul' (entrySpan_const_le e) le_rfl)).trans (one_mul _).le)

/-- Multiplying on the right by a constant does not enlarge the entries. -/
theorem entrySpan_mul_const_le {V A : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Ring A] [Algebra ℂ A] (e : Module.End ℂ V) (X : Module.End ℂ V ⊗[ℂ] A) :
    entrySpan (X * e ⊗ₜ[ℂ] (1 : A)) ≤ entrySpan X :=
  (entrySpan_mul_le _ _).trans (((mul_le_mul' le_rfl (entrySpan_const_le e))).trans (mul_one _).le)

/-- The entries of the two factors with the R-matrix between them contain the products of their
entries. -/
theorem entrySpan_mul_le_rMatrix (V W : FreeLusztigRep G ℂ q)
    (X : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)
    (Y : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g) :
    entrySpan X * entrySpan Y ≤
      entrySpan (leftFactor W.obj.V X * (rMatrix D V W ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) *
        rightFactor V.obj.V Y) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have h := entrySpan_mul_entrySpan_le_twisted
    ((isRMatrixFamily_rFamily D).twist_untwist V W).2 X Y
  rwa [endTensor_element] at h

/-- The relation of fusion in the moduli algebra. -/
theorem loopMatrix_fusion {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (V W : FreeLusztigRep G ℂ q) :
    (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g from
        loopMatrix D g l (ModuliGenerators.tensorObj V W)) =
      Ring.inverse (rMatrix D V W) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) *
        leftFactor W.obj.V (loopMatrix D g l V) * (rMatrix D V W ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) *
          rightFactor V.obj.V (loopMatrix D g l W) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have key := map_mk_eq (E := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
    fun ξ => Relator.fusion (D := D) l hl V W ξ
  simp only [map_mul, map_mk_const, map_leftFactor, map_rightFactor] at key
  exact key

/-- **The products of the entries of one generating loop are entries of it.** -/
theorem entrySpan_loopMatrix_mul_le {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (V W : FreeLusztigRep G ℂ q) :
    entrySpan (loopMatrix D g l V) * entrySpan (loopMatrix D g l W) ≤
      entrySpan (loopMatrix D g l (ModuliGenerators.tensorObj V W)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  refine (entrySpan_mul_le_rMatrix V W _ _).trans ?_
  have h := congrArg (fun X => rMatrix D V W ⊗ₜ[ℂ] (1 : moduliAlgebra D g) * X)
    (loopMatrix_fusion (D := D) hl V W)
  simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    Ring.mul_inverse_cancel _ (isUnit_rMatrix D V W), ← Algebra.TensorProduct.one_def,
    one_mul] at h
  rw [← h]
  exact entrySpan_const_mul_le _ _

/-- Twisting commutes with composition on the right by maps of the second factor. -/
theorem twist_comp_lTensor {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W]
    [Module ℂ W] (c : Module.End ℂ U ⊗[ℂ] Module.End ℂ W) (S : Module.End ℂ (U ⊗[ℂ] W))
    (f : W →ₗ[ℂ] W) :
    twist c (S ∘ₗ LinearMap.lTensor U f) = twist c S ∘ₗ LinearMap.lTensor U f := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [sandwich_tmul, LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  | add c d hc hd => simp only [map_add, LinearMap.add_apply, LinearMap.add_comp, hc, hd]

/-- A constant on the left of the twist of a matrix is the matrix under one map. -/
theorem const_mul_map {E A : Type*} [Ring E] [Algebra ℂ E] [Ring A] [Algebra ℂ A] (e : E)
    (T : E →ₗ[ℂ] E) (Z : E ⊗[ℂ] A) :
    e ⊗ₜ[ℂ] (1 : A) * TensorProduct.map T LinearMap.id Z =
      TensorProduct.map (LinearMap.mulLeft ℂ e ∘ₗ T) LinearMap.id Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul u a => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]

/-- An inverse loop has its entries among those of the loop on a dual object, when the matrix of
the loop on `V* ⊗ V` is the product of the two matrices followed by a map `F` that commutes with
the maps of the second factor. -/
theorem entrySpan_inv_le_of_fusion (l : SurfaceLoop g) (V V' : FreeLusztigRep G ℂ q)
    {T : FreeLusztigRep G ℂ q} (hT : loopMatrix D g l T = 1)
    (ev : ModuliGenerators.tensorObj V' V ⟶ T) (θ : Module.Dual ℂ T.obj.V)
    (hev : ∀ φ : Module.Dual ℂ V.obj.V, ∃ c : V'.obj.V, ∀ v, θ (ev.hom.1 (c ⊗ₜ[ℂ] v)) = φ v)
    (F : Module.End ℂ (V'.obj.V ⊗[ℂ] V.obj.V) →ₗ[ℂ] Module.End ℂ (V'.obj.V ⊗[ℂ] V.obj.V))
    (hF : ∀ S f, F (S ∘ₗ LinearMap.lTensor V'.obj.V f) = F S ∘ₗ LinearMap.lTensor V'.obj.V f)
    (h : (show Module.End ℂ (V'.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] moduliAlgebra D g from
        loopMatrix D g l (ModuliGenerators.tensorObj V' V)) =
      TensorProduct.map F LinearMap.id (leftFactor V.obj.V (loopMatrix D g l V') *
        rightFactor V'.obj.V (loopMatrix D g l V))) :
    entrySpan (loopMatrix D g l.inv V) ≤ entrySpan (loopMatrix D g l V') := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ V'.obj.V := V'.property.1
  refine entrySpan_of_contraction (θ ∘ₗ ev.hom.1) hev
    (loopMatrix_mul_loopMatrix_inv l V) (loopMatrix D g l V') F hF fun t => ?_
  rw [← h]
  have key := (intertwines_loopMatrix (D := D) l ev).coef_eq t θ
  rw [hT, coef_one] at key
  exact key.symm

variable (G q) in
/-- The unit object, as an object of finite rank. -/
abbrev trivialFree : FreeLusztigRep G ℂ q :=
  ⟨LusztigRep.trivial G ℂ q, inferInstanceAs (Module.Finite ℂ ℂ),
    inferInstanceAs (Module.Free ℂ ℂ)⟩

/-- The loops are `1` on the unit object. -/
theorem loopMatrix_trivialFree (l : SurfaceLoop g) : loopMatrix D g l (trivialFree G q) = 1 :=
  loopMatrix_of_trivial _ (fun a c => trivial_rho_apply a c) (singleDegree_self ℂ ℂ (0 : Λ))

/-- The evaluation pairs the dual object perfectly. -/
theorem exists_evaluation_eq (V : FreeLusztigRep G ℂ q) (φ : Module.Dual ℂ V.obj.V) :
    ∃ c : (dualFree V).obj.V, ∀ v : V.obj.V, LinearMap.id (R := ℂ) (M := ℂ)
      ((ObjectProperty.homMk (LusztigRep.evaluation V.obj) :
        ModuliGenerators.tensorObj (dualFree V) V ⟶ trivialFree G q).hom.1 (c ⊗ₜ[ℂ] v)) = φ v :=
  ⟨φ, fun v => contractLeft_apply φ v⟩

/-- **An inverse loop has its entries among those of the loop on the dual object.** -/
theorem entrySpan_loopMatrix_inv_le {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (V : FreeLusztigRep G ℂ q) :
    entrySpan (loopMatrix D g l.inv V) ≤ entrySpan (loopMatrix D g l (dualFree V)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ (dualFree V).obj.V := (dualFree V).property.1
  let c := IsRMatrixFamily.element (rFamily D) (dualFree V) V
  refine entrySpan_inv_le_of_fusion l V (dualFree V) (loopMatrix_trivialFree l) _ _
    (exists_evaluation_eq V)
    (LinearMap.mulLeft ℂ (Ring.inverse (rMatrix D (dualFree V) V)) ∘ₗ twist c) (fun S f => ?_) ?_
  · simp only [LinearMap.comp_apply, twist_comp_lTensor, LinearMap.mulLeft_apply,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]
  · have hc := leftFactor_const_rightFactor c (loopMatrix D g l (dualFree V))
      (loopMatrix D g l V)
    rw [endTensor_element] at hc
    rw [loopMatrix_fusion hl, mul_assoc, mul_assoc,
      ← mul_assoc (leftFactor V.obj.V (loopMatrix D g l (dualFree V))), hc, const_mul_map]

/-- **An inverse loop on a transparent object has its entries among those of the loop on the dual
object**, for every loop. -/
theorem entrySpan_loopMatrix_inv_le_of_transparent (hq : G.IsFrobeniusOrder q)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
    (hV : (dualFree V).obj.smallInvariants = ⊤) :
    entrySpan (loopMatrix D g l.inv V) ≤ entrySpan (loopMatrix D g l (dualFree V)) := by
  refine entrySpan_inv_le_of_fusion l V (dualFree V) (loopMatrix_trivialFree l) _ _
    (exists_evaluation_eq V) LinearMap.id (fun _ _ => rfl) ?_
  rw [loopMatrix_tensor hq hD l (dualFree V) V hV, TensorProduct.map_id, LinearMap.id_apply]

/-- **In one handle the entries of `a` can be moved to the right of those of `b`.** -/
theorem entrySpan_handle_le (i : Fin g) (V W : FreeLusztigRep G ℂ q) :
    entrySpan (loopMatrix D g (.a i) V) * entrySpan (loopMatrix D g (.b i) W) ≤
      entrySpan (loopMatrix D g (.b i) W) * entrySpan (loopMatrix D g (.a i) V) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have key := map_mk_eq (E := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
    fun ξ => Relator.handle (D := D) i V W ξ
  simp only [map_mul, map_mk_const, map_leftFactor, map_rightFactor] at key
  refine (entrySpan_mul_le_rMatrix V W _ _).trans ((congrArg entrySpan key).le.trans ?_)
  refine (entrySpan_mul_const_le _ _).trans ((entrySpan_mul_le _ _).trans ?_)
  exact mul_le_mul' ((entrySpan_mul_const_le _ _).trans
    ((entrySpan_const_mul_le _ _).trans (entrySpan_rightFactor_le _))) (entrySpan_leftFactor_le _)

/-- **The entries of a later handle can be moved to the right of those of an earlier one.** -/
theorem entrySpan_handles_le {l m : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (hm : m ∈ positiveLoops g) (h : l.handle < m.handle) (V W : FreeLusztigRep G ℂ q) :
    entrySpan (loopMatrix D g m V) * entrySpan (loopMatrix D g l W) ≤
      entrySpan (loopMatrix D g l W) * entrySpan (loopMatrix D g m V) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have key := map_mk_eq (E := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
    fun ξ => Relator.handles (D := D) l m hl hm h V W ξ
  simp only [map_mul, map_mk_const, map_leftFactor, map_rightFactor] at key
  replace key := congrArg (fun X => rMatrix D V W ⊗ₜ[ℂ] (1 : moduliAlgebra D g) * X) key
  simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    Ring.mul_inverse_cancel _ (isUnit_rMatrix D V W), ← Algebra.TensorProduct.one_def,
    one_mul] at key
  refine (entrySpan_mul_le_rMatrix V W _ _).trans ((congrArg entrySpan key).le.trans ?_)
  refine (entrySpan_mul_const_le _ _).trans ((entrySpan_mul_le _ _).trans ?_)
  exact mul_le_mul' ((entrySpan_mul_const_le _ _).trans
    ((entrySpan_const_mul_le _ _).trans (entrySpan_rightFactor_le _))) (entrySpan_leftFactor_le _)

end ChainFactorization

end
