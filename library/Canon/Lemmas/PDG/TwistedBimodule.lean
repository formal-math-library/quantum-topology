import Canon.Algebra.PDG.Restrict
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Published3.PDG.BimoduleHomotopy

/-!
# The tensor functor of a twisted bimodule

Let `φ : B → A` be a morphism of p-DG algebras and `c` a twist of it. A twisted bimodule is a p-DG
bimodule over `B` and `A` that is free over `A` on a generator `g` of degree zero, with
`b g = g φ(b)` and `∂ g = g c`. Such a bimodule exists (`PDG.exists_twistedBimodule`), and its
tensor functor is the twisted restriction, by `m ↦ g ⊗ m` (`PDG.nonempty_tensorFunctor_iso`), on
the homotopy categories as well (`PDG.nonempty_homotopyTensor_iso`).
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace PDG

open Published3.PDG (Bimodule)

universe u

section Ring

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- A twisted bimodule exists: the algebra `A` with `B` acting through `φ` and the differential
`x ↦ ∂ x + c x`. -/
theorem exists_twistedBimodule (φ : AlgHom B A) {c : A.carrier} (hc : IsTwist φ c) :
    ∃ (X : Bimodule B A) (g : X.carrier), (Function.Bijective fun a : A.carrier => op a • g) ∧
      g ∈ X.grading 0 ∧ (∀ b : B.carrier, b • g = op (φ.toNonUnitalAlgHom b) • g) ∧
      X.d g = op c • g := by
  let _ : Module A.carrierᵐᵒᵖ ((Mod.regular A).twistedRestrict φ c hc).carrier :=
    inferInstanceAs (Module A.carrierᵐᵒᵖ A.carrier)
  let X : Bimodule B A :=
    { toMod := (Mod.regular A).twistedRestrict φ c hc
      isScalarTowerRight := inferInstanceAs (IsScalarTower k A.carrierᵐᵒᵖ A.carrier)
      smulCommClass := ⟨fun b a (x : A.carrier) =>
        (mul_assoc (φ.toNonUnitalAlgHom b) x (unop a)).symm⟩
      op_smul_mem := fun _ _ _ _ hx ha => A.isPDGAlgebra.graded.mul_mem hx ha
      leibniz_op := fun (x : A.carrier) a => by
        change A.d (x * a) + c * (x * a) = (A.d x + c * x) * a + x * A.d a
        rw [A.isPDGAlgebra.leibniz]
        noncomm_ring }
  have h (a : A.carrier) : (op a • (show X.carrier from (1 : A.carrier)) : X.carrier) = a :=
    one_mul a
  refine ⟨X, (1 : A.carrier), ?_, A.isPDGAlgebra.graded.one_mem, fun b => ?_, ?_⟩
  · simp only [h]
    exact Function.bijective_id
  · rw [h]
    exact mul_one (φ.toNonUnitalAlgHom b)
  · rw [h]
    change A.d 1 + c * 1 = c
    rw [show A.d 1 = 0 by simpa using A.isPDGAlgebra.leibniz 1 1, zero_add, mul_one]

end Ring

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  {φ : AlgHom B A} {c : A.carrier} (hc : IsTwist φ c) {X : Bimodule B A} {g : X.carrier}

/-- The vector `x ⊗ m` of `X ⊗_A M`, for a fixed `x`. -/
def tmulLeft (x : X.carrier) (M : Mod A) : M.carrier →ₗ[k] (X.tensor M).carrier :=
  ((X.relations M).mkQ.restrictScalars k).comp (TensorProduct.mk k X.carrier M.carrier x)

/-- The relation `x a ⊗ m = x ⊗ a m`. -/
theorem tmulLeft_smul (x : X.carrier) {M : Mod A} (a : A.carrier) (m : M.carrier) :
    tmulLeft x M (a • m) = tmulLeft (op a • x) M m :=
  ((Submodule.Quotient.eq _).2 (Bimodule.relation_mem x a m)).symm

variable (h0 : g ∈ X.grading 0) (hφ : ∀ b : B.carrier, b • g = op (φ.toNonUnitalAlgHom b) • g)
  (hd : X.d g = op c • g) (M : Mod A)

/-- The morphism `m ↦ g ⊗ m` from the twisted restriction to the tensor product. -/
def tmulGen : M.twistedRestrict φ c hc ⟶ X.tensor M where
  toLinearMap :=
    { toFun := tmulLeft g M
      map_add' := map_add (tmulLeft g M)
      map_smul' := fun b (m : M.carrier) =>
        (tmulLeft_smul g (φ.toNonUnitalAlgHom b) m).trans (by rw [← hφ]; rfl) }
  map_mem i m hm := ⟨_, by
    have := Submodule.tmul_mem_tensorGrading (k := k) h0 hm
    rwa [zero_add] at this, rfl⟩
  map_d (m : M.carrier) := by
    change tmulLeft g M (M.d m + c • m) = tmulLeft (X.d g) M m + tmulLeft g M (M.d m)
    rw [map_add, tmulLeft_smul, hd, add_comm]

/-- It is bijective if `g` is a free generator. -/
theorem bijective_tmulGen (hg : Function.Bijective fun a : A.carrier => op a • g) :
    Function.Bijective (tmulGen hc h0 hφ hd M).toLinearMap := by
  constructor
  · let e : A.carrier ≃ₗ[k] X.carrier := LinearEquiv.ofBijective
      { toFun := fun a => op a • g
        map_add' := fun a b => by rw [op_add, add_smul]
        map_smul' := fun r a => by rw [op_smul, smul_assoc, RingHom.id_apply] } hg
    have he : ∀ a x, e.symm (op a • x) = e.symm x * a := fun a x => e.injective <| by
      rw [e.apply_symm_apply]
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [e.symm_apply_apply]
      change op a • op y • g = op (y * a) • g
      rw [smul_smul, ← op_mul]
    let r : X.carrier ⊗[k] M.carrier →ₗ[k] M.carrier :=
      TensorProduct.lift ((Algebra.lsmul k k M.carrier).toLinearMap.comp e.symm.toLinearMap)
    have hr : (X.relations M).restrictScalars k ≤ LinearMap.ker r := Bimodule.relations_le
      fun x a m => by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        change e.symm (op a • x) • m = e.symm x • a • m
        rw [he, mul_smul]
    refine (injective_iff_map_eq_zero _).2 fun (m : M.carrier) hm => ?_
    have h : e.symm g • m = 0 := hr ((Submodule.Quotient.mk_eq_zero _).1 hm)
    rwa [show e.symm g = 1 from e.injective ((e.apply_symm_apply g).trans (one_smul _ g).symm),
      one_smul] at h
  · intro t
    obtain ⟨t, rfl⟩ := (X.relations M).mkQ_surjective t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
    | tmul x m =>
      obtain ⟨a, rfl⟩ := hg.2 x
      exact ⟨(a • m : M.carrier), tmulLeft_smul g a m⟩
    | add s t hs ht =>
      obtain ⟨m, hm⟩ := hs
      obtain ⟨n, hn⟩ := ht
      exact ⟨m + n, (map_add _ m n).trans ((congrArg₂ (· + ·) hm hn).trans (map_add _ s t).symm)⟩

include hc h0 hφ hd in
/-- **The tensor functor of a twisted bimodule is the twisted restriction.** -/
theorem nonempty_tensorFunctor_iso (hg : Function.Bijective fun a : A.carrier => op a • g) :
    Nonempty (twistedBimoduleTensor φ hc ≅ X.tensorFunctor) :=
  ⟨NatIso.ofComponents (fun M => @asIso _ _ _ _ (tmulGen hc h0 hφ hd M) <|
    Mod.isIso_of_bijective _ (bijective_tmulGen hc h0 hφ hd M hg)) fun _ => rfl⟩

include hc h0 hφ hd in
/-- The same on the homotopy categories. -/
theorem nonempty_homotopyTensor_iso (hg : Function.Bijective fun a : A.carrier => op a • g) :
    Nonempty (twistedBimoduleTensorHomotopy φ hc ≅ X.homotopyTensor) :=
  (nonempty_tensorFunctor_iso hc h0 hφ hd hg).map fun i =>
    Quotient.natIsoLift _ (Functor.isoWhiskerRight i (toHomotopy B))

end PDG
