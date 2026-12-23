/-
The monodromy of the small quantum group as a loop family.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.FusionMap
import Canon.Lemmas.StatementNotions.SmallHopf.RMatrix

/-!
# The monodromy of the small quantum group

The R-matrix `R` of the small quantum group gives the monodromy `R₂₁ R`.  Its matrices on the
objects of `Rep_q(G)`, with the second leg in the small quantum group, are natural and have the
fusion of the matrices of a loop.  So the co-end algebra of `Rep_q(G)` maps to the small quantum
group.

* `QuantumGroup.ReflectionCoend.monodromyMatrix R V`: the matrix on `V`.
* `QuantumGroup.ReflectionCoend.isLoopFamily_monodromyMatrix`: they are a loop family.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace QuantumGroup.ReflectionCoend

section Hopf

variable {H V W : Type*} [Ring H] [HopfAlgebra ℂ H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] (ρ : H →ₐ[ℂ] Module.End ℂ V) (σ : H →ₐ[ℂ] Module.End ℂ W)

/-- The first two legs. -/
private theorem map_leg12 (X : H ⊗[ℂ] H) :
    Algebra.TensorProduct.map (pairRep ρ σ) (AlgHom.id ℂ H) (Hopf.leg12 ℂ X) =
      pairRep ρ σ X ⊗ₜ 1 := by
  simp [Hopf.leg12_apply]

/-- The outer two legs. -/
private theorem map_leg13 (X : H ⊗[ℂ] H) :
    Algebra.TensorProduct.map (pairRep ρ σ) (AlgHom.id ℂ H) (Hopf.leg13 ℂ X) =
      leftFactor W (Algebra.TensorProduct.map ρ (AlgHom.id ℂ H) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w c =>
    refine congrArg (· ⊗ₜ[ℂ] c) (TensorProduct.ext' fun u v => ?_)
    exact congrArg (ρ w u ⊗ₜ[ℂ] ·) (LinearMap.congr_fun (map_one σ) v)

/-- The last two legs. -/
private theorem map_leg23 (X : H ⊗[ℂ] H) :
    Algebra.TensorProduct.map (pairRep ρ σ) (AlgHom.id ℂ H) (Hopf.leg23 ℂ X) =
      rightFactor V (Algebra.TensorProduct.map σ (AlgHom.id ℂ H) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w c =>
    refine congrArg (· ⊗ₜ[ℂ] c) (TensorProduct.ext' fun u v => ?_)
    exact congrArg (· ⊗ₜ[ℂ] σ w v) (LinearMap.congr_fun (map_one ρ) u)

/-- The coproduct of the first leg. -/
private theorem map_comulFst (X : H ⊗[ℂ] H) :
    Algebra.TensorProduct.map (pairRep ρ σ) (AlgHom.id ℂ H) (Hopf.comulFst ℂ H X) =
      Algebra.TensorProduct.map (Hopf.tensorRep ρ σ) (AlgHom.id ℂ H) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul w c => rfl

variable {ρ σ} in
/-- The matrices of an element of `H ⊗ H` are natural. -/
theorem endIntertwines_map {f : V →ₗ[ℂ] W} (hf : ∀ a, f ∘ₗ ρ a = σ a ∘ₗ f) (X : H ⊗[ℂ] H) :
    EndIntertwines f (Algebra.TensorProduct.map ρ (AlgHom.id ℂ H) X)
      (Algebra.TensorProduct.map σ (AlgHom.id ℂ H) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [EndIntertwines]
  | add x y hx hy => rw [EndIntertwines, map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b => exact congrArg (· ⊗ₜ[ℂ] b) (hf a)

variable {R : H ⊗[ℂ] H} (hR : Hopf.IsUniversalRMatrix ℂ R)
include hR

variable {ρ} in
/-- The matrix of the monodromy on a trivial representation. -/
theorem map_monodromy_eq_one (hρ : ∀ a, ρ a = Coalgebra.counit (R := ℂ) a • 1) :
    Algebra.TensorProduct.map ρ (AlgHom.id ℂ H) (TensorProduct.comm ℂ H H R * R) = 1 := by
  have h (X : H ⊗[ℂ] H) : Algebra.TensorProduct.map ρ (AlgHom.id ℂ H) X =
      1 ⊗ₜ Hopf.counitLeft ℂ H X := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, tmul_add]
    | tmul a b => rw [Algebra.TensorProduct.map_tmul, hρ, Hopf.counitLeft_tmul, smul_tmul,
        AlgHom.id_apply]
  rw [h, map_mul, Hopf.counitLeft_comm, hR.counitRight_eq_one, hR.counitLeft_eq_one, mul_one,
    Algebra.TensorProduct.one_def]

/-- The matrix of the monodromy on a tensor product. -/
theorem map_tensorRep_monodromy :
    pairRep ρ σ R ⊗ₜ 1 * Algebra.TensorProduct.map (Hopf.tensorRep ρ σ) (AlgHom.id ℂ H)
        (TensorProduct.comm ℂ H H R * R) =
      leftFactor W (Algebra.TensorProduct.map ρ (AlgHom.id ℂ H)
        (TensorProduct.comm ℂ H H R * R)) * pairRep ρ σ R ⊗ₜ 1 *
      rightFactor V (Algebra.TensorProduct.map σ (AlgHom.id ℂ H)
        (TensorProduct.comm ℂ H H R * R)) := by
  have h := leg13_mul_leg12_mul_leg23 hR
  generalize TensorProduct.comm ℂ H H R * R = X at h ⊢
  have h := congrArg (Algebra.TensorProduct.map (pairRep ρ σ) (AlgHom.id ℂ H)) h
  rw [map_mul, map_mul, map_mul, map_leg13, map_leg23, map_leg12, map_comulFst] at h
  exact h.symm

end Hopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The matrix on `V` of the monodromy `R₂₁ R`, with its second leg in the small quantum group. -/
def monodromyMatrix (R : SmallHopf G q ⊗[ℂ] SmallHopf G q) (V : FreeLusztigRep G ℂ q) :
    Module.End ℂ V.obj.V ⊗[ℂ] SmallHopf G q :=
  Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ (SmallHopf G q))
    (TensorProduct.comm ℂ _ _ R * R)

/-- A morphism commutes with the small quantum group. -/
theorem hom_comp_rep {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) (a : SmallHopf G q) :
    f.hom.1 ∘ₗ rep V a = rep W a ∘ₗ f.hom.1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact f.hom.2.1 a

/-- The small quantum group acts on the unit object by the counit. -/
theorem rep_unit (a : SmallHopf G q) :
    rep (𝟙_ (FreeLusztigRep G ℂ q)) a = Coalgebra.counit (R := ℂ) a • 1 :=
  LinearMap.ext fun v =>
    rep_apply_of_mem_smallInvariants (V := 𝟙_ (FreeLusztigRep G ℂ q)) (v := v)
      (fun _ ha => SmallImage.trivial_rho_eq ha v) a

variable {R : SmallHopf G q ⊗[ℂ] SmallHopf G q} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The monodromy is a loop family** with values in the small quantum group. -/
theorem isLoopFamily_monodromyMatrix
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) :
    IsLoopFamily (rFamily D) (monodromyMatrix R) where
  natural f := endIntertwines_map (hom_comp_rep f) _
  unit := map_monodromy_eq_one (isUniversalRMatrix hR) rep_unit
  fusion V W := by
    have h := map_tensorRep_monodromy (rep V) (rep W) (isUniversalRMatrix hR)
    rw [show pairRep (rep V) (rep W) R = _ from hR V W, ← rep_tensorObj] at h
    exact h

end QuantumGroup.ReflectionCoend
