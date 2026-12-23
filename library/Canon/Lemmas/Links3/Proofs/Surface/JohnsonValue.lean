import Canon.FiniteTypeFoundations.MoritaCore.Proofs.RationalExtension
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TorelliTensor

/-!
# Johnson's homomorphism on automorphisms that fix the surface word

In a frame of the fundamental group of a surface with one boundary circle, a mapping class acts by
an automorphism of a free group that fixes the surface word.  For a class in the Torelli group half
of the tensor of this automorphism is the value of Johnson's homomorphism, in the coordinates of the
frame and with the sign `k₀` of the intersection form.

## Main results

* `Published3.Links.SurfaceWord.tripleTensor`: an element of the third exterior power, in
  coordinates.
* `Published3.Links.SurfaceWord.johnsonValue_frameHom`: the agreement; the basis `B` of the frame
  exists by `exists_basis_frameClass`.
-/

open AlgebraicTopology Function Matrix
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Published3.Links.SurfaceWord

open FiniteTypeFoundations.MoritaCore FiniteTypeFoundations.JohnsonKernel
open Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

section Exterior

variable {A : Type*} [AddCommGroup A] [Module ℤ A] (B : Module.Basis (Fin g ⊕ Fin g) ℤ A)

/-- The entry of a sum of products of two vectors in two coordinates of a basis. -/
def pairEntry (p q : Fin g ⊕ Fin g) : ExteriorAlgebra ℤ A →ₗ[ℤ] ℤ :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ CliffordAlgebra.contractLeft (B.coord q) ∘ₗ
    CliffordAlgebra.contractLeft (B.coord p)

theorem pairEntry_ι_mul_ι (p q : Fin g ⊕ Fin g) (u v : A) :
    pairEntry B p q (ExteriorAlgebra.ι ℤ u * ExteriorAlgebra.ι ℤ v) =
      wedgeTensor (B.equivFun u) (B.equivFun v) p q := by
  rw [wedgeTensor_apply]
  exact ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft (B.coord p) (B.coord q) u v

/-- The alternating tensor of an element of the third exterior power, in the coordinates of a
basis. -/
def tripleTensor : ⋀[ℤ]^3 A →+ Tens g where
  toFun t r := of fun p q =>
    pairEntry B p q (CliffordAlgebra.contractLeft (B.coord r) (t : ExteriorAlgebra ℤ A))
  map_zero' := by ext; simp
  map_add' t t' := by ext; simp

/-- The tensor of a product of three vectors. -/
theorem tripleTensor_ιMulti (v : Fin 3 → A) :
    tripleTensor B (exteriorPower.ιMulti ℤ 3 v) =
      wedgeTriple (B.equivFun (v 0)) (B.equivFun (v 1)) (B.equivFun (v 2)) := by
  ext r p q
  have h : (exteriorPower.ιMulti ℤ 3 v : ExteriorAlgebra ℤ A) =
      ExteriorAlgebra.ι ℤ (v 0) * ExteriorAlgebra.ι ℤ (v 1) * ExteriorAlgebra.ι ℤ (v 2) := by
    simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, mul_assoc]
    rfl
  change pairEntry B p q (CliffordAlgebra.contractLeft (B.coord r) _) = _
  rw [h, ExteriorAlgebra.contractLeft_ι_mul_ι_mul_ι]
  simp [wedgeTriple, pairEntry_ι_mul_ι]
  ring

end Exterior

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
  [PathConnectedSpace S]
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} {k₀ : ℤ} (hk₀ : k₀ * k₀ = 1)
  (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = k₀ * omega u v)
  {B : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  (hB : ∀ a, B a = frameClass E (FreeGroup.of a))

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
include hk₀ hQv in
/-- The classes of the generators of a frame form a basis. -/
theorem exists_basis_frameClass :
    ∃ B : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
      ∀ a, B a = frameClass E (FreeGroup.of a) :=
  ⟨(Pi.basisFun ℤ (Fin g ⊕ Fin g)).map (LinearEquiv.ofBijective (frameVec E)
    ⟨frameVec_injective E hk₀ hQv, frameVec_surjective E⟩), fun a => by
      rw [← frameVec_single]
      simp
      rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [PathConnectedSpace S] in
include hB in
/-- The coordinates of a vector of the frame. -/
theorem equivFun_frameVec (u : Vec g) : B.equivFun (frameVec E u) = u := by
  rw [← LinearEquiv.eq_symm_apply, Module.Basis.equivFun_symm_apply]
  simp_rw [hB, ← frameVec_single, ← map_smul, ← map_sum]
  rw [← pi_eq_sum_univ']

include hk₀ hQv hB in
/-- **Half the tensor of a class of the Torelli group is Johnson's homomorphism.** -/
theorem halfTensor_frameHom
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    (φ : Surface.torelliGroup o) :
    halfTensor (frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) : Aut g) =
      k₀ • tripleTensor B (Multiplicative.toAdd (τ φ)) := by
  obtain ⟨Q', hQ', h⟩ := hτ
  rw [huniq Q' hQ'] at h
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective ((φ⁻¹ : Surface.torelliGroup o) :
    Surface.Mod o (∅ : Set S))
  set α := frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) with hα
  set t := Multiplicative.toAdd (τ φ) with ht
  have hf' : frameHom o hx₀ E γ hγ hE (QuotientGroup.mk f) = α⁻¹ := by
    rw [hf]
    exact map_inv (frameHom o hx₀ E γ hγ hE) (φ : Surface.Mod o (∅ : Set S))
  have hM : classMatrix (α : Aut g) = 1 :=
    (mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv _).1 φ.2
  have key : ∀ a, secondFun ((α : Aut g)⁻¹ (FreeGroup.of a)) = (2 : ℤ) • of fun p q =>
      pairEntry B p q (CliffordAlgebra.contractLeft (Q.flip (B a)) (t : ExteriorAlgebra ℤ _)) := by
    intro a
    obtain ⟨n, y, z, hy, hsum⟩ := h φ⁻¹ f hf (MulOpposite.op (E.symm (FreeGroup.of a))⁻¹)
    let e : (FundamentalGroup S x₀)ᵐᵒᵖ ≃* FreeGroup (Fin g ⊕ Fin g) :=
      (MulEquiv.inv' (FundamentalGroup S x₀)).symm.trans E
    have he : ∀ u, Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
        (Additive.ofMul u.unop) = -frameClass E (e u) := fun u => by
      simp [e, frameClass]
    have hea : e (MulOpposite.op (E.symm (FreeGroup.of a))⁻¹) = FreeGroup.of a := by simp [e]
    have hmem := Subgroup.map_mem_lowerCentralSeries e.toMonoidHom le_top hy
    rw [map_mul, map_mul, map_inv, map_inv, map_list_prod, List.map_ofFn] at hmem
    have hθ : e (MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
        (f.2.1.2 x₀ hx₀) (E.symm (FreeGroup.of a))⁻¹)) = (α : Aut g)⁻¹ (FreeGroup.of a) := by
      rw [← Subgroup.coe_inv, ← hf', frameHom_mk]
      simp [e]
    simp only [Function.comp_def, MulEquiv.coe_toMonoidHom, map_commutatorElement,
      MulOpposite.unop_op] at hmem
    rw [hθ, hea] at hmem
    have hs := secondFun_third_mul_prod hmem (fun i => e (y i)) (fun i => e (z i)) a
    rw [inv_mul_cancel_right, inv_mul_cancel_right] at hs
    rw [hs]
    have hτ' : Multiplicative.toAdd (τ φ⁻¹) = -t := by rw [map_inv, toAdd_inv]
    simp only [he, map_neg, neg_mul_neg, hea, hτ', ← hB] at hsum
    rw [LinearMap.neg_apply, NegMemClass.coe_neg, map_neg, neg_neg] at hsum
    congr 1
    ext p q
    rw [of_apply, ← hsum, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← frameVec_cl, ← frameVec_cl, pairEntry_ι_mul_ι, equivFun_frameVec E hB,
      equivFun_frameVec E hB]
  refine halfTensor_eq hM ?_
  rw [tensor_of_classMatrix_eq_one hM]
  funext r
  rcases r with i | i
  · have hd : Q.flip (B (.inr i)) = k₀ • B.coord (.inl i) := LinearMap.ext fun x => by
      obtain ⟨u, rfl⟩ := frameVec_surjective E x
      have := congrFun (equivFun_frameVec E hB u) (.inl i)
      simp [hB, ← frameVec_single, hQv, ← this]
    change (2 : ℤ) • k₀ • tripleTensor B t (.inl i) =
      secondFun ((α : Aut g)⁻¹ (FreeGroup.of (.inr i)))
    rw [key, hd]
    ext p q
    simp [tripleTensor]
  · have hd : Q.flip (B (.inl i)) = (-k₀) • B.coord (.inr i) := LinearMap.ext fun x => by
      obtain ⟨u, rfl⟩ := frameVec_surjective E x
      have := congrFun (equivFun_frameVec E hB u) (.inr i)
      simp [hB, ← frameVec_single, hQv, ← this]
    change (2 : ℤ) • k₀ • tripleTensor B t (.inr i) =
      -secondFun ((α : Aut g)⁻¹ (FreeGroup.of (.inl i)))
    rw [key, hd]
    ext p q
    simp [tripleTensor]

include hk₀ hQv hB in
/-- **The value of a class of the Torelli group** is the class of Johnson's homomorphism modulo the
products with the symplectic class. -/
theorem johnsonValue_frameHom
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    (φ : Surface.torelliGroup o) :
    ∃ h : frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) ∈ (homologyHom g).ker,
      johnsonValue ⟨_, h⟩ = Multiplicative.ofAdd
        (Submodule.Quotient.mk (k₀ • tripleTensor B (Multiplicative.toAdd (τ φ)))) :=
  ⟨mem_ker_of_classMatrix ((mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv _).1 φ.2), by
    rw [johnsonValue_apply, halfTensor_frameHom hx₀ E γ hγ hE hk₀ hQv hB hτ huniq]⟩

end Published3.Links.SurfaceWord
