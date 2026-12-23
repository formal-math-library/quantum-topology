/-
The algebra of quantum differential operators at the trivial R-matrix.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.NaturalFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion
import Canon.Lemmas.Hopf.AdLocallyFinite

/-!
# `D_q(U)` at `R = 1`

For a cocommutative Hopf algebra with `R = 1` the reflection and cross relations say that all
entries of `A_W`, `B_W` commute, so `D_q(U)` is commutative (`trivialCompletion_commute`).  Hence
it contains no copy of the locally finite part of a finite-dimensional `U` that is not commutative
(`trivialCompletion_not_exists_copy`): the copy in the action theorem needs a hypothesis on `U`.
-/

open TensorProduct

namespace Hopf.RibbonCompletion.EllipticDouble

variable {k U X : Type*} [Field k] [Ring U] [HopfAlgebra k U] [Ring X] [Algebra k X]

/-- Entries of two matrices commute when the matrices placed in different legs commute. -/
private theorem commute_entry_of_commute_legs {V W : FDRep k U}
    {s : Module.End k V.V ⊗[k] X} {t : Module.End k W.V ⊗[k] X}
    (h : Commute (firstLeg k V.V W.V X s) (secondLeg k V.V W.V X t))
    (φ : Module.Dual k (Module.End k V.V)) (ψ : Module.Dual k (Module.End k W.V)) :
    Commute (entry X φ s) (entry X ψ t) := by
  let Φ : Module.Dual k (Module.End k (V.V ⊗[k] W.V)) :=
    TensorProduct.lift ((LinearMap.mul k k).compl₁₂ φ ψ) ∘ₗ
      (homTensorHomEquiv k V.V W.V V.V W.V).symm.toLinearMap
  have hΦ : ∀ f g, Φ (TensorProduct.map f g) = φ f * ψ g := fun f g => by
    have e : (homTensorHomEquiv k V.V W.V V.V W.V).symm (TensorProduct.map f g) = f ⊗ₜ[k] g := by
      rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
    simp [Φ, e]
  have key : ∀ s t, entry X Φ (firstLeg k V.V W.V X s * secondLeg k V.V W.V X t) =
        entry X φ s * entry X ψ t ∧
      entry X Φ (secondLeg k V.V W.V X t * firstLeg k V.V W.V X s) =
        entry X ψ t * entry X φ s := fun s t => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, mul_add, hp.1, hp.2, hq.1, hq.2, and_self]
    | tmul f x =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, mul_add, hp.1, hp.2, hq.1, hq.2, and_self]
      | tmul g y =>
        have e₁ : LinearMap.rTensor W.V f * LinearMap.lTensor V.V g = TensorProduct.map f g :=
          TensorProduct.ext' fun v w => rfl
        have e₂ : LinearMap.lTensor V.V g * LinearMap.rTensor W.V f = TensorProduct.map f g :=
          TensorProduct.ext' fun v w => rfl
        simp [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, e₁, e₂, entry,
          hΦ, smul_smul, mul_comm (φ f)]
  exact (key s t).1.symm.trans ((congrArg (entry X Φ) h.eq).trans (key s t).2)

open Hopf.RibbonCompletion.Sanity

variable [Coalgebra.IsCocomm k U]

/-- A generator is the entry of a canonical matrix of its copy. -/
private theorem exists_entry (b : Bool) (c : (trivialCompletion k U).coefficientSpace) :
    ∃ (W : FDRep k U) (ω : Module.Dual k (Module.End k W.V)),
      proj _ (generator (trivialCompletion k U) b c) =
        entry _ ω (projMatrix _ W.V (generatorMatrix (trivialCompletion k U) b W trivial)) := by
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  refine ⟨W, ω, ?_⟩
  symm
  change TensorProduct.lid k _ (ω.rTensor _ ((proj (trivialCompletion k U)).toLinearMap.lTensor _
    ((generator (trivialCompletion k U) b).lTensor _
      ((trivialCompletion k U).canonicalElement W trivial)))) = _
  rw [lid_rTensor_lTensor]
  refine (congrArg _ (lid_rTensor_canonicalElement _ _ _ _ _)).trans ?_
  rfl

/-- For a cocommutative Hopf algebra with `R = 1` the algebra `D_q(U)` is commutative. -/
theorem trivialCompletion_commute (x y : (trivialCompletion k U).EllipticDouble) :
    Commute x y := by
  let 𝓡 := trivialCompletion k U
  let M : ∀ (_ : Bool) (W : FDRep k U), Module.End k W.V ⊗[k] 𝓡.EllipticDouble := fun b W =>
    projMatrix 𝓡 W.V (generatorMatrix 𝓡 b W trivial)
  have hv := fun V W : FDRep k U => trivialCompletion_values (k := k) V W
  have hinv : ∀ V W : FDRep k U,
      ((𝓡.rMatrixSwap V W trivial trivial)⁻¹ : (Module.End k (V.V ⊗[k] W.V))ˣ) = 1 := fun V W => by
    rw [show 𝓡.rMatrixSwap V W trivial trivial = 1 from Units.ext (hv V W).2.1, inv_one]
  have same : ∀ (b : Bool) (V W : FDRep k U),
      Commute (firstLeg k V.V W.V _ (M b V)) (secondLeg k V.V W.V _ (M b W)) := by
    intro b V W
    have h := (isFusionFamily_projMatrix 𝓡 b).reflection V W trivial trivial
    simp only [𝓡, (hv V W).1, (hv V W).2.1, ← Algebra.TensorProduct.one_def, one_mul,
      mul_one] at h
    exact h
  have cross : ∀ V W : FDRep k U,
      Commute (firstLeg k V.V W.V _ (M true V)) (secondLeg k V.V W.V _ (M false W)) := by
    intro V W
    have h := cross_matB_matA 𝓡 V W trivial trivial
    simp only [𝓡, hinv, (hv V W).1, (hv V W).2.1, Units.val_one,
      ← Algebra.TensorProduct.one_def, one_mul, mul_one] at h
    exact h
  have hgen : ∀ (b b' : Bool) (c d : 𝓡.coefficientSpace),
      Commute (proj 𝓡 (generator 𝓡 b c)) (proj 𝓡 (generator 𝓡 b' d)) := by
    intro b b' c d
    obtain ⟨V, φ, e₁⟩ := exists_entry b c
    obtain ⟨W, ψ, e₂⟩ := exists_entry b' d
    rw [e₁, e₂]
    cases b <;> cases b'
    · exact commute_entry_of_commute_legs (same false V W) φ ψ
    · exact (commute_entry_of_commute_legs (cross W V) ψ φ).symm
    · exact commute_entry_of_commute_legs (cross V W) φ ψ
    · exact commute_entry_of_commute_legs (same true V W) φ ψ
  have hι : ∀ p q : 𝓡.coefficientSpace × 𝓡.coefficientSpace,
      Commute (proj 𝓡 (TensorAlgebra.ι k p)) (proj 𝓡 (TensorAlgebra.ι k q)) := by
    have e : ∀ p : 𝓡.coefficientSpace × 𝓡.coefficientSpace, proj 𝓡 (TensorAlgebra.ι k p) =
        proj 𝓡 (generator 𝓡 false p.1) + proj 𝓡 (generator 𝓡 true p.2) := fun p => by
      rw [← map_add]
      change _ = proj 𝓡 (TensorAlgebra.ι k (p.1, 0) + TensorAlgebra.ι k (0, p.2))
      rw [← map_add (TensorAlgebra.ι k), Prod.mk_add_mk, add_zero, zero_add]
    intro p q
    rw [e, e]
    exact ((hgen _ _ _ _).add_right (hgen _ _ _ _)).add_left
      ((hgen _ _ _ _).add_right (hgen _ _ _ _))
  obtain ⟨x, rfl⟩ : ∃ z, proj 𝓡 z = x := RingQuot.mkAlgHom_surjective k (Rel 𝓡) x
  obtain ⟨y, rfl⟩ : ∃ z, proj 𝓡 z = y := RingQuot.mkAlgHom_surjective k (Rel 𝓡) y
  induction x using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
  | ι p =>
    induction y using TensorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | ι q => exact hι p q
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

/-- At `R = 1` there is no injective multiplicative map of the locally finite part of a
finite-dimensional non-commutative `U` into `D_q(U)`. -/
theorem trivialCompletion_not_exists_copy [Module.Finite k U] {a b : U} (hab : a * b ≠ b * a) :
    ¬ ∃ f : HopfAlgebra.adLocallyFinitePart k U →ₗ[k] (trivialCompletion k U).EllipticDouble,
      Function.Injective f ∧
        ∀ x y z : HopfAlgebra.adLocallyFinitePart k U, (z : U) = x * y → f z = f x * f y := by
  rintro ⟨f, hinj, hmul⟩
  have htop : ∀ x : U, x ∈ HopfAlgebra.adLocallyFinitePart k U := fun x =>
    HopfAlgebra.mem_adLocallyFinitePart_of_forall ⊤ (fun _ => Submodule.mem_top)
  refine hab (congrArg Subtype.val (hinj
    (?_ : f ⟨a * b, htop _⟩ = f ⟨b * a, htop _⟩)))
  rw [hmul ⟨a, htop a⟩ ⟨b, htop b⟩ ⟨a * b, htop _⟩ rfl,
    hmul ⟨b, htop b⟩ ⟨a, htop a⟩ ⟨b * a, htop _⟩ rfl]
  exact trivialCompletion_commute _ _

end Hopf.RibbonCompletion.EllipticDouble
