/-
The intersection pairing of twisted relative cocycles is hermitian.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.CupOne
import Canon.Lemmas.TopologicalTheories.Rho.Closed.HermitianPairing
import Canon.Lemmas.TopologicalTheories.Rho.Pairing
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Linking

/-!
# The twisted intersection pairing is hermitian

Carried back to the vertex `0`, twisted cochains on the faces of one simplex are ordinary cochains
with values in the group algebra, paired by `(x, y) ↦ x̄ y`.  The cup-one product for this pairing
is a twisted cochain whose coboundary, on two twisted cocycles, is the difference of their product
and of the conjugate of the product in the other order.  It vanishes where one of the two does, so
on a chain with boundary there the intersection pairing is hermitian.

## Main results

* `FarTopology.Rho.equivariantPairing_symm`: the symmetry.
* `FarTopology.Rho.twistedCocycles`: the relative cocycles as a submodule, with the hermitian
  pairing `FarTopology.Rho.hermitianPairing_cocycles` on it.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Finset
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}

/-- The twisted cup-one product of two `2`-cochains. -/
def twistedCupOne (a : singularCochain X Γ 1) (φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    singularCochain X (MonoidAlgebra ℂ Γ) 3 := fun σ =>
  pairedCupOne (S := SSet.stdSimplex.{0}.obj ⦋3⦌) adjointPairing 2 2 3 (trivialised a σ φ)
    (trivialised a σ ψ) (SSet.stdSimplex.objEquiv.symm (𝟙 _))

/-- The twisted cup-one product on a face is the one of the trivialised cochains. -/
theorem twistedCupOne_map (ha : IsGroupCocycle a) {N : ℕ} (f : ⦋3⦌ ⟶ ⦋N⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌)
    (φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    pairedCupOne (S := SSet.stdSimplex.{0}.obj ⦋N⦌) adjointPairing 2 2 3 (trivialised a σ φ)
        (trivialised a σ ψ) (SSet.stdSimplex.objEquiv.symm f) =
      twistedCupOne a φ ψ ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) := by
  set τ := (TopCat.toSSet.obj (TopCat.of X)).map f.op σ with hτ
  set e := edgeFromZero a (f.toOrderHom 0) σ
  have he : adjointElement e * e = 1 := by simp [e, edgeFromZero, MonoidAlgebra.one_def]
  have hface : ∀ (θ : singularCochain X (MonoidAlgebra ℂ Γ) 2) (L : Finset (Fin (3 + 1))),
      cochainOnFace (S := SSet.stdSimplex.{0}.obj ⦋N⦌) (trivialised a σ θ) L
          (SSet.stdSimplex.objEquiv.symm f) =
        e * cochainOnFace (S := SSet.stdSimplex.{0}.obj ⦋3⦌) (trivialised a τ θ) L
          (SSet.stdSimplex.objEquiv.symm (𝟙 _)) := fun θ L => by
    unfold cochainOnFace
    split_ifs with h
    · simp only [trivialised, simplexFaceOn, op_comp, hτ, sset_map_map]
      rw [← mul_assoc]
      show edgeFromZero a (f.toOrderHom _) σ * _ = _
      rw [← edgeFromZero_map_mul ha f _ σ]
      simp only [SSet.stdSimplex.objEquiv, e]
      rfl
    · rw [mul_zero]
  refine Finset.sum_congr rfl fun J _ => congrArg _ ?_
  rw [hface, hface]
  simp only [adjointPairing, LinearMap.mk₂_apply, adjointElement_mul]
  rw [mul_assoc, ← mul_assoc (adjointElement e), he, one_mul]

/-- The twisted cup-one product of two cocycles has for coboundary the difference of the two
orders of the product. -/
theorem singularCoboundary_twistedCupOne (ha : IsGroupCocycle a)
    {φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hφ : equivariantCoboundary a φ = 0)
    (hψ : equivariantCoboundary a ψ = 0) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋4⦌) :
    singularCoboundary ℤ X (MonoidAlgebra ℂ Γ) 3 (twistedCupOne a φ ψ) σ =
      adjointElement (twistedCup a 2 2 4 ψ φ σ) - twistedCup a 2 2 4 φ ψ σ := by
  have hc : ∀ {θ : singularCochain X (MonoidAlgebra ℂ Γ) 2}, equivariantCoboundary a θ = 0 →
      ∀ t, ∑ i : Fin (2 + 2), (-1 : ℤ) ^ (i : ℕ) •
        trivialised a σ θ ((SSet.stdSimplex.{0}.obj ⦋4⦌).δ i t) = 0 := fun {θ} hθ t => by
    rw [sum_trivialised_δ ha, hθ]
    simp [trivialised]
  have key := sum_pairedCupOne_δ (S := SSet.stdSimplex.{0}.obj ⦋4⦌) (n := 3)
    (adjointPairing (Γ := Γ)) (hc hφ) (hc hψ) rfl (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have h1 := adjointPairing_trivialised ha σ (𝟙 _) φ ψ (p := 2) (q := 2)
  have h2 := adjointPairing_trivialised ha σ (𝟙 _) ψ φ (p := 2) (q := 2)
  rw [cochainCupAux_apply, op_id, CategoryTheory.Functor.map_id] at h1 h2
  have h2' := congrArg (adjointElement (Γ := Γ)) h2
  simp only [adjointPairing, LinearMap.mk₂_apply, adjointElement_mul,
    adjointElement_adjointElement, types_id_apply] at h1 h2'
  rw [singularCoboundary_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_) (key.trans ?_)
  · rw [SimplicialObject.δ_def, SimplicialObject.δ_def]
    have hδ : (SSet.stdSimplex.{0}.obj ⦋4⦌).map (SimplexCategory.δ j).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) := by
      refine SSet.stdSimplex.objEquiv.injective ?_
      rw [objEquiv_map]
      simp
    rw [hδ, twistedCupOne_map ha]
  · simp only [adjointPairing, LinearMap.mk₂_apply, h1, h2']
    norm_num
    abel

/-- The twisted cup-one product vanishes where the second cochain does. -/
theorem twistedCupOne_mem_relativeCochains {S : Set X}
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) 2) {ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hψ : ψ ∈ vanishingCochains S 2) :
    twistedCupOne a φ ψ ∈ relativeCochains ℤ X (MonoidAlgebra ℂ Γ) S 3 := by
  refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
  have h0 : ∀ t, trivialised a σ ψ t = 0 := fun t => by
    rw [trivialised, mem_relativeCochains_iff_forall.1 hψ _ (forall_toMap_map_mem _ hσ), mul_zero]
  rw [twistedCupOne, pairedCupOne]
  refine Finset.sum_eq_zero fun J _ => ?_
  unfold cochainOnFace
  split_ifs <;> simp [h0]

/-- **The intersection pairing is hermitian** on relative cocycles, on a chain whose boundary
they do not see. -/
theorem equivariantPairing_symm (ha : IsGroupCocycle a) {S : Set X} {z : singularChain X 4}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hφ : φ ∈ equivariantCocycles a S)
    (hψ : ψ ∈ equivariantCocycles a S) :
    equivariantPairing a z φ ψ = adjointElement (equivariantPairing a z ψ φ) := by
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 3 (twistedCupOne a φ ψ) z
  rw [linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ)
      (twistedCupOne_mem_relativeCochains φ hψ.1) hz] at h
  rw [show singularCoboundary ℤ X (MonoidAlgebra ℂ Γ) 3 (twistedCupOne a φ ψ) =
    fun σ => adjointElement (twistedCup a 2 2 4 ψ φ σ) - twistedCup a 2 2 4 φ ψ σ from
      funext (singularCoboundary_twistedCupOne ha hφ.2 hψ.2)] at h
  refine (sub_eq_zero.1 ?_).symm
  rw [← h, ← adjointAddHom_apply, equivariantPairing_eq_cupValue, equivariantPairing_eq_cupValue,
    cupValue_apply, cupValue_apply]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul,
    adjointAddHom_apply, smul_sub, Finset.sum_sub_distrib]

/-- The relative twisted `2`-cocycles, as a submodule for scalars on the right. -/
def twistedCocycles (a : singularCochain X Γ 1) (S : Set X) :
    Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ (singularCochain X (MonoidAlgebra ℂ Γ) 2) where
  carrier := equivariantCocycles a S
  zero_mem' := ⟨mem_relativeCochains_iff_forall.2 fun _ _ => rfl,
    by simpa using map_zero (twistedCoboundary a 2)⟩
  add_mem' hφ hψ := ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
    rw [Pi.add_apply, mem_relativeCochains_iff_forall.1 hφ.1 σ hσ,
      mem_relativeCochains_iff_forall.1 hψ.1 σ hσ, add_zero], by
    rw [← twistedCoboundary_apply, map_add, twistedCoboundary_apply, twistedCoboundary_apply,
      hφ.2, hψ.2, add_zero]⟩
  smul_mem' r φ hφ := ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
    rw [Pi.smul_apply, mem_relativeCochains_iff_forall.1 hφ.1 σ hσ, smul_zero], by
    rw [← twistedCoboundary_apply, map_smul, twistedCoboundary_apply, hφ.2, smul_zero]⟩

/-- The intersection pairing on the submodule of relative cocycles is hermitian. -/
theorem hermitianPairing_cocycles (ha : IsGroupCocycle a) {S : Set X} {z : singularChain X 4}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) :
    HermitianPairing fun x y : twistedCocycles a S => cupValue a 2 2 4 z x.1 y.1 where
  symm x y := equivariantPairing_symm ha hz x.2 y.2
  add_left x x' y := cupValue_add_left z x.1 x'.1 y.1
  smul_left r x y := cupValue_smul_left z (MulOpposite.op r) x.1 y.1

end FarTopology.Rho

end
