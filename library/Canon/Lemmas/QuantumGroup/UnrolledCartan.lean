/-
The Cartan involution of the unrolled quantum group of `sl(2)` and the tensor structure that it
carries to the opposite coproduct.
-/
import Canon.QuantumGroup.Unrolled
import Canon.Hopf.FDRep
import Canon.CGP.Scalars
import Canon.Lemmas.QuantumGroup.UnrolledClosure
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Cartan involution of `U_q^H sl(2)` and the opposite coproduct

The Cartan involution `ω` of the unrolled quantum group exchanges `E` and `F`, `K` and `K⁻¹`,
and sends `H` to `-H`. It is a homomorphism of algebras of square the identity
(`UnrolledSl2.cartanInvolution_comp_self`).

Twisting a representation by `ω` is an equivalence of the category of finite-dimensional
representations with itself. For a full subcategory stable under the twist and under tensor
products, `UnrolledSl2.oppositeMonoidal` is the tensor structure carried along this
equivalence: the underlying spaces of `X ⊗ Y` are those of the usual tensor product, and `E` acts
as `K ⊗ E + E ⊗ 1`, as through the opposite coproduct, in place of `1 ⊗ E + E ⊗ K`
(`UnrolledSl2.oppositeMonoidal_tensorObj_rho_E`).

The weight modules at `q = exp (π i / r)` are stable under the twist
(`UnrolledSl2.cartanTwist_weight_conditions`).
-/

open CategoryTheory

namespace QuantumGroup

namespace UnrolledSl2

noncomputable section

variable (r : ℕ)

/-- The Cartan involution of the unrolled quantum group: the homomorphism of algebras that
exchanges `E` and `F`, exchanges `K` and `K⁻¹`, and sends `H` to `-H`. -/
def cartanInvolution : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] UnrolledSl2 ℂ (rootQ r) :=
  lift F E Kinv K (-H)
    (by rw [neg_mul, mul_neg, H_mul_Kinv])
    (by rw [neg_mul, mul_neg, H_mul_K])
    (by
      rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, H_mul_F_sub,
        ← neg_smul, neg_neg])
    (by
      rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, H_mul_E_sub,
        ← neg_smul])
    Kinv_mul_K K_mul_Kinv
    (by
      have h : (Kinv * F : UnrolledSl2 ℂ (rootQ r)) = ((rootQ r : ℂ) ^ 2) • (F * Kinv) := by
        rw [F_mul_Kinv, smul_smul, mul_comm, inv_sq_mul_sq, one_smul]
      rw [h, smul_mul_assoc, mul_assoc, Kinv_mul_K, mul_one])
    (by
      have h : (Kinv * E : UnrolledSl2 ℂ (rootQ r)) =
          ((rootQ r : ℂ)⁻¹ ^ 2) • (E * Kinv) := by
        rw [E_mul_Kinv, smul_smul, inv_sq_mul_sq, one_smul]
      rw [h, smul_mul_assoc, mul_assoc, Kinv_mul_K, mul_one])
    (by rw [← neg_sub, E_mul_F_sub, ← smul_neg, neg_sub])

/-- The Cartan involution sends `E` to `F`. -/
theorem cartanInvolution_E : cartanInvolution r E = F := by
  rw [cartanInvolution, lift_E]

/-- The Cartan involution sends `F` to `E`. -/
theorem cartanInvolution_F : cartanInvolution r F = E := by
  rw [cartanInvolution, lift_F]

/-- The Cartan involution sends `K` to `K⁻¹`. -/
theorem cartanInvolution_K : cartanInvolution r K = Kinv := by
  rw [cartanInvolution, lift_K]

/-- The Cartan involution sends `K⁻¹` to `K`. -/
theorem cartanInvolution_Kinv : cartanInvolution r Kinv = K := by
  rw [cartanInvolution, lift_Kinv]

/-- The Cartan involution sends `H` to `-H`. -/
theorem cartanInvolution_H : cartanInvolution r H = -H := by
  rw [cartanInvolution, lift_H]

/-- The Cartan involution is an involution. -/
theorem cartanInvolution_comp_self :
    (cartanInvolution r).comp (cartanInvolution r) = AlgHom.id ℂ (UnrolledSl2 ℂ (rootQ r)) := by
  refine hom_ext ?_ ?_ ?_ ?_ ?_
  · simp [cartanInvolution_E, cartanInvolution_F]
  · simp [cartanInvolution_E, cartanInvolution_F]
  · simp [cartanInvolution_K, cartanInvolution_Kinv]
  · simp [cartanInvolution_K, cartanInvolution_Kinv]
  · simp [cartanInvolution_H]

/-- The twist of a finite-dimensional representation by the Cartan involution: the same space,
on which `x` acts as its image under the involution did. -/
abbrev cartanTwist (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)) where
  V := M.V
  ρ := M.ρ.comp (cartanInvolution r)

/-- On the twisted representation `E` acts as `F` did. -/
theorem cartanTwist_E (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    (cartanTwist r M).ρ E = M.ρ F := by
  change M.ρ (cartanInvolution r E) = _
  rw [cartanInvolution_E]

/-- On the twisted representation `F` acts as `E` did. -/
theorem cartanTwist_F (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    (cartanTwist r M).ρ F = M.ρ E := by
  change M.ρ (cartanInvolution r F) = _
  rw [cartanInvolution_F]

/-- On the twisted representation `K` acts as `K⁻¹` did. -/
theorem cartanTwist_K (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    (cartanTwist r M).ρ K = M.ρ Kinv := by
  change M.ρ (cartanInvolution r K) = _
  rw [cartanInvolution_K]

/-- On the twisted representation `K⁻¹` acts as `K` did. -/
theorem cartanTwist_Kinv (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    (cartanTwist r M).ρ Kinv = M.ρ K := by
  change M.ρ (cartanInvolution r Kinv) = _
  rw [cartanInvolution_Kinv]

/-- On the twisted representation `H` acts as `-H` did. -/
theorem cartanTwist_H (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    (cartanTwist r M).ρ H = -M.ρ H := by
  change M.ρ (cartanInvolution r H) = _
  rw [cartanInvolution_H, map_neg]

variable {r} in
/-- The twist of a weight module at `q = exp (π i / r)` on which `E ^ r` and `F ^ r` vanish is
again one: `H` stays diagonalisable, with the opposite weights, `K` still acts as `q ^ H`, and
the powers `E ^ r` and `F ^ r` are exchanged. -/
theorem cartanTwist_weight_conditions (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)))
    (hM : (⨆ μ : ℂ, Module.End.eigenspace (M.ρ H) μ = ⊤) ∧
      (∀ (μ : ℂ) (v : M.V), M.ρ H v = μ • v → M.ρ K v = CGP.qPow r μ • v) ∧
      M.ρ E ^ r = 0 ∧ M.ρ F ^ r = 0) :
    (⨆ μ : ℂ, Module.End.eigenspace ((cartanTwist r M).ρ H) μ = ⊤) ∧
      (∀ (μ : ℂ) (v : M.V), (cartanTwist r M).ρ H v = μ • v →
        (cartanTwist r M).ρ K v = CGP.qPow r μ • v) ∧
      (cartanTwist r M).ρ E ^ r = 0 ∧ (cartanTwist r M).ρ F ^ r = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cartanTwist_H]
    have h1 : ∀ μ : ℂ,
        Module.End.eigenspace (-M.ρ H) μ = Module.End.eigenspace (M.ρ H) (-μ) := by
      intro μ
      ext v
      rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, LinearMap.neg_apply,
        neg_smul, neg_eq_iff_eq_neg]
    rw [iSup_congr h1]
    exact ((Equiv.neg ℂ).iSup_comp (g := fun μ => Module.End.eigenspace (M.ρ H) μ)).trans hM.1
  · intro μ v hv
    rw [cartanTwist_H, LinearMap.neg_apply, neg_eq_iff_eq_neg, ← neg_smul] at hv
    rw [cartanTwist_K]
    have hK := hM.2.1 (-μ) v hv
    have h1 : M.ρ Kinv (M.ρ K v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, Kinv_mul_K, map_one, Module.End.one_apply]
    rw [hK, map_smul] at h1
    calc M.ρ Kinv v = CGP.qPow r (- -μ) • (CGP.qPow r (-μ) • M.ρ Kinv v) := by
          rw [smul_smul, CGP.qPow_neg_mul_qPow, one_smul]
      _ = CGP.qPow r μ • v := by rw [h1, neg_neg]
  · rw [cartanTwist_E]
    exact hM.2.2.2
  · rw [cartanTwist_F]
    exact hM.2.2.1

/-- The twist by the Cartan involution, as a functor from the finite-dimensional
representations to themselves: it is the identity on the underlying linear maps. -/
def cartanFunctor : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)) ⥤
    Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)) where
  obj M := cartanTwist r M
  map f := ⟨f.1, fun a => f.2 (cartanInvolution r a)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {r} (P : ObjectProperty (Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))))
  (hP : ∀ M, P M → P (cartanTwist r M))

/-- The twist by the Cartan involution on a full subcategory of representations that is stable
under it. -/
def cartanSubFunctor : P.FullSubcategory ⥤ P.FullSubcategory :=
  P.lift (P.ι ⋙ cartanFunctor r) fun X => hP X.obj X.property

/-- A representation is isomorphic to its double twist, by the identity map. -/
def cartanSquareIso (X : P.FullSubcategory) :
    X ≅ (cartanSubFunctor P hP).obj ((cartanSubFunctor P hP).obj X) :=
  P.isoMk (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl ℂ X.obj.V) fun a => by
    change LinearMap.id ∘ₗ X.obj.ρ a =
      X.obj.ρ (((cartanInvolution r).comp (cartanInvolution r)) a) ∘ₗ LinearMap.id
    rw [cartanInvolution_comp_self]
    rfl)

/-- The twist by the Cartan involution is an equivalence of a stable full subcategory of
representations with itself, inverse to itself. -/
def cartanEquivalence : P.FullSubcategory ≌ P.FullSubcategory :=
  CategoryTheory.Equivalence.mk (cartanSubFunctor P hP) (cartanSubFunctor P hP)
    (NatIso.ofComponents (cartanSquareIso P hP) fun _ => rfl)
    (NatIso.ofComponents (fun X => (cartanSquareIso P hP X).symm) fun _ => rfl)

/-- The tensor structure through the opposite coproduct on a full subcategory of representations
that is stable under tensor products and under the twist by the Cartan involution: the structure
of the full subcategory carried along that twist. The tensor product of `X` and `Y` is the twist
of the tensor product of their twists; its space is the tensor product of the two spaces. -/
@[instance_reducible]
def oppositeMonoidal [P.IsMonoidal] : MonoidalCategory P.FullSubcategory :=
  @Monoidal.transport _ _ (ObjectProperty.fullMonoidalSubcategory P) _ _ (cartanEquivalence P hP)

/-- Through the opposite coproduct `E` acts on a tensor product as `K ⊗ E + E ⊗ 1`. -/
theorem oppositeMonoidal_tensorObj_rho_E [P.IsMonoidal] (X Y : P.FullSubcategory) :
    ((oppositeMonoidal P hP).tensorObj X Y).obj.ρ E =
      TensorProduct.map (X.obj.ρ K) (Y.obj.ρ E) + TensorProduct.map (X.obj.ρ E) LinearMap.id := by
  change Hopf.tensorRep (cartanTwist r X.obj).ρ (cartanTwist r Y.obj).ρ
    (cartanInvolution r E) = _
  rw [cartanInvolution_E, tensorRep_F, cartanTwist_Kinv, cartanTwist_F, cartanTwist_F]
  rfl

end

end UnrolledSl2

end QuantumGroup
