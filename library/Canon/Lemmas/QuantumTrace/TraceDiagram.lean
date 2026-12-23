/-
The quantum trace of a triangulated surface by its commutative diagram.
-/
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Skein.BalancedChekhovFock

/-!
# The diagram of the quantum trace

The Weil–Petersson form on the balanced weights of a triangulated surface counts passages from an
edge to another, along the boundary of a face or, with the opposite sign, about a vertex. The
quantum torus of the first form is the opposite of the balanced Chekhov–Fock algebra, which belongs
to the second. So a homomorphism from the opposite of the stated skein algebra to the balanced
Chekhov–Fock algebra is a morphism of algebras from the stated skein algebra to the first quantum
torus, which keeps the order of products. It is the quantum trace if and only if a diagram commutes:
cut into the faces of the triangulation it is the tensor power of the quantum trace of a triangle.

## Main definitions

* `Skein.PassageTorus side R w`: the quantum torus of passages along the boundaries of the faces.
* `Skein.torusEquiv side R w`: it is the opposite of the balanced Chekhov–Fock algebra.

## Main results

* `Skein.isStatedQuantumTrace_iff_diagram`: `Skein.IsStatedQuantumTrace` says that the diagram
  commutes.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Surface

noncomputable section

universe u v t

namespace Skein

section Torus

variable {F E : Type*} [Fintype F] (side : F → Fin 3 → E)

/-- The form `(weilPeterssonForm side).flip` is the sum, over all passages counterclockwise along
the boundary of a face from a side `e` to the next side `e'`, of `a e * b e' - a e' * b e`. -/
theorem weilPeterssonForm_flip_apply (a b : balancedExponents side) :
    (weilPeterssonForm side).flip a b = ∑ f, ∑ k : Fin 3,
      ((a : E → ℤ) (side f k) * (b : E → ℤ) (side f (k + 1)) -
        (a : E → ℤ) (side f (k + 1)) * (b : E → ℤ) (side f k)) := by
  refine (edgeForm_apply side (b : E → ℤ) (a : E → ℤ)).trans ?_
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => by ring

variable (R : Type*) [CommRing R] (w : Rˣ)

/-- The quantum torus of the balanced weights with the Weil–Petersson form that counts the passages
along the boundaries of the faces. -/
abbrev PassageTorus : Type _ :=
  QuantumTorus R w (weilPeterssonForm side).flip

/-- The quantum torus of these passages is the opposite of the balanced Chekhov–Fock algebra. Each
monomial goes to itself. -/
def torusEquiv : PassageTorus side R w ≃ₐ[R] (↥(ChekhovFock.balanced (R := R) w side))ᵐᵒᵖ :=
  let B := weilPeterssonForm side
  let f : PassageTorus side R w →ₐ[R] (QuantumTorus R w B)ᵐᵒᵖ :=
    QuantumTorus.mapOp (.id _) fun _ _ => rfl
  let L := (QuantumTorus.basis w B.flip).equiv (QuantumTorus.basis w B) (.refl _) ≪≫ₗ
    opLinearEquiv R
  have h : f.toLinearMap = L.toLinearMap := QuantumTorus.linearMap_ext fun k => by
    refine (QuantumTorus.mapOp_e _ _ k).trans (congrArg op ?_)
    have e := (QuantumTorus.basis (R := R) w B.flip).equiv_apply k (QuantumTorus.basis w B)
      (.refl _)
    rw [QuantumTorus.basis_apply, QuantumTorus.basis_apply] at e
    exact e.symm
  (AlgEquiv.ofBijective f (by
    change Function.Bijective f.toLinearMap
    rw [h]
    exact L.bijective)).trans (AlgEquiv.op (ChekhovFock.balancedEquiv w side))

theorem unop_torusEquiv_e (k : balancedExponents side) :
    unop (torusEquiv side R w (QuantumTorus.e w _ k)) =
      ⟨ChekhovFock.monomial w side (k : E → ℤ), ChekhovFock.monomial_mem_balanced w side k.2⟩ := by
  refine Subtype.ext (Eq.trans ?_ (ChekhovFock.coe_balancedEquiv_e w side k))
  exact congrArg (fun x => ((ChekhovFock.balancedEquiv w side (unop x) :
    ChekhovFock.balanced (R := R) w side) : ChekhovFock R w side)) (QuantumTorus.mapOp_e _ _ k)

end Torus

section Corner

variable {E : Type*} [DecidableEq E] {side : Unit → Fin 3 → E}

/-- The two states of an arc around a corner of a triangle are a balanced weight. -/
theorem corner_mem_balancedExponents (hs : Function.Injective (side ())) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    (Pi.single (side () (k + 1)) (ε₁ : ℤ) + Pi.single (side () k) (ε₂ : ℤ) : E → ℤ) ∈
      balancedExponents side := fun _ => by
  obtain rfl | rfl := Int.units_eq_one_or ε₁ <;> obtain rfl | rfl := Int.units_eq_one_or ε₂ <;>
    fin_cases k <;> simp [hs.eq_iff]

end Corner

section Cut

variable {R : Type*} [CommRing R] (w : Rˣ) {S D : Type*} [TopologicalSpace S] [TopologicalSpace D]
  {F E : Type*} [Fintype F] (lam : IdealTriangulation S F E)
  (τ : IdealTriangulation D Unit (Fin 3))

/-- The quantum tori of a triangulation and of its faces: a monomial is cut into the monomials of
its weights on the faces. -/
theorem exists_torusCut :
    ∃ θ : PassageTorus lam.side R w →ₐ[R] ⨂[R] _ : F, PassageTorus τ.side R w,
      ∀ k, θ (QuantumTorus.e w _ k) = PiTensorProduct.tprod R fun f =>
        QuantumTorus.e w _ (IsStatedQuantumTrace.faceWeight lam τ f k) := by
  refine ⟨QuantumTorus.lift _ (fun a b => ?_) ?_, QuantumTorus.lift_e _ _ _⟩
  · have h := sum_edgeForm_unit lam.side τ.side (IdealTriangulation.side_unit_injective τ)
      (b : E → ℤ) (a : E → ℤ)
    rw [PiTensorProduct.tprod_mul_tprod]
    refine (congrArg (PiTensorProduct.tprod R) (funext fun f => QuantumTorus.e_mul_e _ _)).trans ?_
    rw [MultilinearMap.map_smul_univ, ← Units.coe_prod, ChekhovFock.prod_zpow_eq_zpow_sum]
    exact congrArg₂ (fun n x => ((w ^ n : Rˣ) : R) • x) h
      (congrArg _ (funext fun f => congrArg _ (map_add _ a b).symm))
  · refine (congrArg (PiTensorProduct.tprod R) (funext fun f => ?_)).trans
      PiTensorProduct.one_def.symm
    rw [map_zero, QuantumTorus.e_zero, Pi.one_apply]

/-- Every such cut of the quantum torus is that of the balanced Chekhov–Fock algebra. -/
theorem congr_torusCut {θ : PassageTorus lam.side R w →ₐ[R] ⨂[R] _ : F, PassageTorus τ.side R w}
    (hθ : ∀ k, θ (QuantumTorus.e w _ k) = PiTensorProduct.tprod R fun f =>
      QuantumTorus.e w _ (IsStatedQuantumTrace.faceWeight lam τ f k))
    (y : PassageTorus lam.side R w) :
    PiTensorProduct.congr (fun _ : F => (torusEquiv τ.side R w).toLinearEquiv ≪≫ₗ
        (opLinearEquiv R).symm) (θ y) =
      IsStatedQuantumTrace.faceHom w lam τ (unop (torusEquiv lam.side R w y)) := by
  refine LinearMap.congr_fun (f := (PiTensorProduct.congr (fun _ : F =>
      (torusEquiv τ.side R w).toLinearEquiv ≪≫ₗ (opLinearEquiv R).symm)).toLinearMap ∘ₗ
        θ.toLinearMap)
    (g := (IsStatedQuantumTrace.faceHom w lam τ).toLinearMap ∘ₗ
      ((torusEquiv lam.side R w).toLinearEquiv ≪≫ₗ (opLinearEquiv R).symm).toLinearMap)
    (QuantumTorus.linearMap_ext fun k => ?_) y
  refine (congrArg (PiTensorProduct.congr _) (hθ k)).trans ((PiTensorProduct.congr_tprod _ _).trans
    (Eq.trans ?_ ((IsStatedQuantumTrace.faceHom_monomial w lam τ k.2).symm.trans
      (congrArg (IsStatedQuantumTrace.faceHom w lam τ) (unop_torusEquiv_e lam.side R w k).symm))))
  exact congrArg (PiTensorProduct.tprod R) (funext fun f => unop_torusEquiv_e τ.side R w _)

end Cut

section Trace

open Classical in
/-- **The quantum trace by its diagram**: let `Tr` be a morphism of algebras from the stated skein
algebra of the triangulated surface to the quantum torus of the balanced weights, in which the
Weil–Petersson form counts passages along the boundaries of the faces. Read on the opposite algebras
it satisfies `Skein.IsStatedQuantumTrace` if and only if the cuts `ρ` and `θ` of the two algebras
into the faces carry it to the tensor power of a morphism of algebras `trT` of the triangle. The
latter takes an arc around a corner, with states `ε₁` and `ε₂`, to the monomial with these
exponents, or to `0` if they are `-` and `+`. -/
theorem isStatedQuantumTrace_iff_diagram {R : Type*} [CommRing R] (w : Rˣ) {S D : Type u}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F : Type v}
    {E : Type t} [Fintype F] (lam : IdealTriangulation S F E)
    (τ : IdealTriangulation D Unit (Fin 3))
    (Tr : StatedSkein o R w⁻¹ →ₐ[R] PassageTorus lam.side R w) :
    IsStatedQuantumTrace w o' lam τ
        (AlgHom.opComm ((torusEquiv lam.side R w).toAlgHom.comp Tr)) ↔
      ∃ (ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹)
        (θ : PassageTorus lam.side R w →ₐ[R] ⨂[R] _ : F, PassageTorus τ.side R w)
        (trT : StatedSkein o' R w⁻¹ →ₐ[R] PassageTorus τ.side R w),
        IsTriangularDecomposition lam τ ρ ∧
        (∀ k, θ (QuantumTorus.e w _ k) = PiTensorProduct.tprod R fun f =>
          QuantumTorus.e w _ (IsStatedQuantumTrace.faceWeight lam τ f k)) ∧
        (∀ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3),
          K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
          p₂.1 ∈ τ.edgeSet (τ.side () k) → ∀ a : balancedExponents τ.side, (a : Fin 3 → ℤ) =
            Pi.single (τ.side () (k + 1)) (ε₁ : ℤ) + Pi.single (τ.side () k) (ε₂ : ℤ) →
          trT (.mk o' R w⁻¹ K) = if ε₁ = -1 ∧ ε₂ = 1 then 0 else QuantumTorus.e w _ a) ∧
        ∀ x, θ (Tr x) = PiTensorProduct.map (fun _ => trT.toLinearMap) (ρ x) := by
  let N := torusEquiv τ.side R w
  let L := N.toLinearEquiv ≪≫ₗ (opLinearEquiv R).symm
  let M := PiTensorProduct.congr fun _ : F => L
  have hM (f : StatedSkein o' R w⁻¹ →ₐ[R] PassageTorus τ.side R w)
      (z : ⨂[R] _ : F, StatedSkein o' R w⁻¹) :
      M (PiTensorProduct.map (fun _ => f.toLinearMap) z) = PiTensorProduct.map (fun _ =>
        (AlgHom.opComm (N.toAlgHom.comp f)).toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap) z :=
    (LinearMap.congr_fun (PiTensorProduct.map_comp (fun _ : F => L.toLinearMap)
      fun _ : F => f.toLinearMap) z).symm
  have hv (f : StatedSkein o' R w⁻¹ →ₐ[R] PassageTorus τ.side R w) (x) (k : Fin 3)
      (ε₁ ε₂ : ℤˣ) (a : balancedExponents τ.side) (ha : (a : Fin 3 → ℤ) =
        Pi.single (τ.side () (k + 1)) (ε₁ : ℤ) + Pi.single (τ.side () k) (ε₂ : ℤ)) :
      (AlgHom.opComm (N.toAlgHom.comp f) (op x) : ChekhovFock R w τ.side) =
        IsQuantumTrace.cornerValue w τ.side () k ε₁ ε₂ ↔
          f x = if ε₁ = -1 ∧ ε₂ = 1 then 0 else QuantumTorus.e w _ a := by
    have hN : Function.Injective fun y => (unop (N y)).1 :=
      Subtype.val_injective.comp (unop_injective.comp N.injective)
    rw [← hN.eq_iff, IsQuantumTrace.cornerValue]
    split_ifs with h
    · rw [map_zero]
      rfl
    · rw [(congrArg Subtype.val (unop_torusEquiv_e τ.side R w a)).trans
        (congrArg (ChekhovFock.monomial w τ.side) ha)]
      convert Iff.rfl
      rfl
  constructor
  · rintro ⟨ρ, t, hρ, hval, hsq⟩
    obtain ⟨θ, hθ⟩ := exists_torusCut w lam τ
    let trT := N.symm.toAlgHom.comp (AlgHom.opComm.symm t)
    have ht : AlgHom.opComm (N.toAlgHom.comp trT) = t :=
      (congrArg AlgHom.opComm (AlgHom.ext fun _ => N.apply_symm_apply _)).trans
        (AlgHom.opComm.apply_symm_apply t)
    refine ⟨ρ, θ, trT, hρ, hθ, fun K p₁ p₂ ε₁ ε₂ k hK h₁ h₂ a ha => (hv _ _ k ε₁ ε₂ a ha).1 ?_,
      fun x => M.injective ((congr_torusCut w lam τ hθ _).trans ((hsq x).trans ?_))⟩
    · rw [ht]
      exact hval K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
    · rw [hM, ht]
  · rintro ⟨ρ, θ, trT, hρ, hθ, hval, hsq⟩
    refine ⟨ρ, AlgHom.opComm (N.toAlgHom.comp trT), hρ, fun K p₁ p₂ ε₁ ε₂ k hK h₁ h₂ => ?_,
      fun x => (congr_torusCut w lam τ hθ _).symm.trans ((congrArg M (hsq x)).trans (hM _ _))⟩
    let a : balancedExponents τ.side :=
      ⟨_, corner_mem_balancedExponents (IdealTriangulation.side_unit_injective τ) k ε₁ ε₂⟩
    exact (hv _ _ k ε₁ ε₂ a rfl).2 (hval K p₁ p₂ ε₁ ε₂ k hK h₁ h₂ a rfl)

end Trace

end Skein
