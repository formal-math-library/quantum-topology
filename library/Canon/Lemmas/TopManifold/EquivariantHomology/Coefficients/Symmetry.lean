/-
The intersection pairing of cocycles with values in a ring over the group algebra is hermitian.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.CupOne
import Canon.Lemmas.TopManifold.EquivariantHomology.Coefficients.CompactDuality

/-!
# The intersection pairing with coefficients is hermitian

Let `S` be a ring with involution over the group algebra.  Carried back to the vertex `0`, twisted
cochains with values in `S` on the faces of one simplex are ordinary cochains, paired by
`(x, y) ↦ x̄ y`.  The coboundary of the cup-one product of two cocycles is the difference of their
product and of the conjugate of the product in the other order.

## Main results

* `TopManifold.EquivariantHomology.linearCombination_extendCap_symm`: the symmetry.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Finset
open TopManifold.IsEquivariantL2Signature TopologicalFour.InfiniteRank FarTopology.Rho

noncomputable section

namespace TopManifold.EquivariantHomology

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
  {S : Type} [Ring S] (ι : MonoidAlgebra ℂ Γ →+* S)

/-- A cochain on the simplices of one simplex, carried back to its vertex `0`. -/
def extendTrivialised (a : singularCochain X Γ 1) {N m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌) (φ : singularCochain X S m)
    (t : (SSet.stdSimplex.{0}.obj ⦋N⦌) _⦋m⦌) : S :=
  ι (edgeFromZero a ((SSet.stdSimplex.objEquiv t).toOrderHom 0) σ) *
    φ ((TopCat.toSSet.obj (TopCat.of X)).map (SSet.stdSimplex.objEquiv t).op σ)

/-- A twisted cocycle carried back to the vertex `0` is an ordinary cocycle. -/
theorem sum_extendTrivialised_δ (ha : IsGroupCocycle a) {N m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌) {φ : singularCochain X S m}
    (hφ : ∀ c, Finsupp.linearCombination S φ (extendBoundary ι a m c) = 0)
    (t : (SSet.stdSimplex.{0}.obj ⦋N⦌) _⦋m + 1⦌) :
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        extendTrivialised ι a σ φ ((SSet.stdSimplex.{0}.obj ⦋N⦌).δ i t) = 0 := by
  have hδ : ∀ i : Fin (m + 2), extendTrivialised ι a σ φ ((SSet.stdSimplex.{0}.obj ⦋N⦌).δ i t) =
      ι (edgeFromZero a ((SSet.stdSimplex.objEquiv t).toOrderHom (i.succAbove 0)) σ) *
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ i
          ((TopCat.toSSet.obj (TopCat.of X)).map (SSet.stdSimplex.objEquiv t).op σ)) := fun i => by
    rw [SimplicialObject.δ_def, SimplicialObject.δ_def, sset_map_map, extendTrivialised,
      objEquiv_map]
    rfl
  have h := hφ (Finsupp.single
    ((TopCat.toSSet.obj (TopCat.of X)).map (SSet.stdSimplex.objEquiv t).op σ) 1)
  rw [extendBoundary, Finsupp.linearCombination_single, one_smul, simplexBoundary] at h
  simp only [map_add, map_sum, map_zsmul, extendChain_single, Finsupp.linearCombination_single,
    map_one, smul_eq_mul, one_mul] at h
  have h' := congrArg
    (ι (edgeFromZero a ((SSet.stdSimplex.objEquiv t).toOrderHom 0) σ) * ·) h
  simp only [mul_zero] at h'
  rw [← h', mul_add, Finset.mul_sum, Fin.sum_univ_succ]
  congr 1
  · rw [hδ, ← mul_assoc, ← map_mul]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [Fin.succAbove_zero, Fin.succ_zero_eq_one,
      ← edgeFromZero_map_mul ha (SSet.stdSimplex.objEquiv t) 1 σ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hδ, Fin.succ_succAbove_zero, mul_smul_comm]

variable [StarRing S]

variable (S) in
/-- The coefficient pairing `(x, y) ↦ x̄ y`. -/
def starPairing : S →ₗ[ℤ] S →ₗ[ℤ] S :=
  (LinearMap.mul ℤ S).comp (starAddEquiv (R := S)).toAddMonoidHom.toIntLinearMap

/-- The value of the pairing. -/
@[simp] theorem starPairing_apply (x y : S) : starPairing S x y = star x * y := rfl

/-- The twisted cup-one product of two `2`-cochains with values in the ring. -/
def extendCupOne (a : singularCochain X Γ 1) (φ ψ : singularCochain X S 2) :
    singularCochain X S 3 := fun σ =>
  pairedCupOne (S := SSet.stdSimplex.{0}.obj ⦋3⦌) (starPairing S) 2 2 3
    (extendTrivialised ι a σ φ) (extendTrivialised ι a σ ψ) (SSet.stdSimplex.objEquiv.symm (𝟙 _))

variable {ι} (hι : ∀ r, ι (adjointElement r) = star (ι r))
include hι

/-- The twisted cup-one product on a face is the one of the trivialised cochains. -/
theorem extendCupOne_map (ha : IsGroupCocycle a) {N : ℕ} (f : ⦋3⦌ ⟶ ⦋N⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌) (φ ψ : singularCochain X S 2) :
    pairedCupOne (S := SSet.stdSimplex.{0}.obj ⦋N⦌) (starPairing S) 2 2 3
        (extendTrivialised ι a σ φ) (extendTrivialised ι a σ ψ) (SSet.stdSimplex.objEquiv.symm f) =
      extendCupOne ι a φ ψ ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) := by
  set τ := (TopCat.toSSet.obj (TopCat.of X)).map f.op σ with hτ
  set e := edgeFromZero a (f.toOrderHom 0) σ
  have he : star (ι e) * ι e = 1 := by
    rw [← hι, ← map_mul, show adjointElement e * e = 1 by simp [e, MonoidAlgebra.one_def], map_one]
  have hface : ∀ (θ : singularCochain X S 2) (L : Finset (Fin (3 + 1))),
      cochainOnFace (S := SSet.stdSimplex.{0}.obj ⦋N⦌) (extendTrivialised ι a σ θ) L
          (SSet.stdSimplex.objEquiv.symm f) =
        ι e * cochainOnFace (S := SSet.stdSimplex.{0}.obj ⦋3⦌) (extendTrivialised ι a τ θ) L
          (SSet.stdSimplex.objEquiv.symm (𝟙 _)) := fun θ L => by
    unfold cochainOnFace
    split_ifs with h
    · simp only [extendTrivialised, simplexFaceOn, op_comp, hτ, sset_map_map]
      rw [← mul_assoc, ← map_mul]
      show ι (edgeFromZero a (f.toOrderHom _) σ) * _ = _
      rw [← edgeFromZero_map_mul ha f _ σ]
      simp only [SSet.stdSimplex.objEquiv, e]
      rfl
    · rw [mul_zero]
  rw [extendCupOne, pairedCupOne, pairedCupOne]
  refine Finset.sum_congr rfl fun J _ => congrArg _ ?_
  rw [hface, hface, starPairing_apply, starPairing_apply, star_mul, mul_assoc,
    ← mul_assoc (star (ι e)), he, one_mul]

omit [StarRing S] hι in
/-- The value on a face of a cochain carried back to the vertex `0`. -/
theorem extendTrivialised_map {N m : ℕ} (f : ⦋m⦌ ⟶ ⦋N⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌) (φ : singularCochain X S m) :
    extendTrivialised ι a σ φ ((SSet.stdSimplex.{0}.obj ⦋N⦌).map f.op
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))) =
        ι (edgeFromZero a (f.toOrderHom 0) σ) *
          φ ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) := by
  rw [extendTrivialised, objEquiv_map, Equiv.apply_symm_apply, Category.comp_id]

/-- The cup-one product of two cocycles has for coboundary the difference of the two orders of the
product. -/
theorem singularCoboundary_extendCupOne (ha : IsGroupCocycle a) {φ ψ : singularCochain X S 2}
    (hφ : ∀ c, Finsupp.linearCombination S φ (extendBoundary ι a 2 c) = 0)
    (hψ : ∀ c, Finsupp.linearCombination S ψ (extendBoundary ι a 2 c) = 0)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋4⦌) :
    singularCoboundary ℤ X S 3 (extendCupOne ι a φ ψ) σ =
      star (Finsupp.linearCombination S φ (extendCap ι a 2 2 4 (Finsupp.single σ 1) ψ)) -
        Finsupp.linearCombination S ψ (extendCap ι a 2 2 4 (Finsupp.single σ 1) φ) := by
  have key := sum_pairedCupOne_δ (S := SSet.stdSimplex.{0}.obj ⦋4⦌) (n := 3) (starPairing S)
    (sum_extendTrivialised_δ ι ha σ hφ) (sum_extendTrivialised_δ ι ha σ hψ) rfl
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  rw [singularCoboundary_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_) (key.trans ?_)
  · rw [SimplicialObject.δ_def, SimplicialObject.δ_def]
    have hδ : (SSet.stdSimplex.{0}.obj ⦋4⦌).map (SimplexCategory.δ j).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) := by
      refine SSet.stdSimplex.objEquiv.injective ?_
      rw [objEquiv_map]
      simp
    rw [hδ, extendCupOne_map hι ha]
  · have h0 : ι (edgeFromZero a ((frontFace 2 4).toOrderHom 0) σ) = 1 := by
      rw [show (frontFace 2 4).toOrderHom 0 = 0 from Fin.ext (by rw [frontFace_val]; simp),
        edgeFromZero, edgeValue_self ha, ← MonoidAlgebra.one_def, map_one]
    have hf : ∀ (f g : ⦋2⦌ ⟶ ⦋4⦌) (k : ℕ), (-1 : ℤ) ^ k • starPairing S
        (extendTrivialised ι a σ φ ((SSet.stdSimplex.{0}.obj ⦋4⦌).map f.op
          (SSet.stdSimplex.objEquiv.symm (𝟙 _))))
        (extendTrivialised ι a σ ψ ((SSet.stdSimplex.{0}.obj ⦋4⦌).map g.op
          (SSet.stdSimplex.objEquiv.symm (𝟙 _)))) = (-1 : ℤ) ^ k •
        (star (ι (edgeFromZero a (f.toOrderHom 0) σ) *
          φ ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)) *
          (ι (edgeFromZero a (g.toOrderHom 0) σ) *
            ψ ((TopCat.toSSet.obj (TopCat.of X)).map g.op σ))) := fun f g k => by
      rw [extendTrivialised_map, extendTrivialised_map, starPairing_apply]
    refine (congrArg₂ (· + ·) (hf _ _ _) (hf _ _ _)).trans ?_
    simp only [h0, one_mul, extendCap, Finsupp.linearCombination_single, one_smul, smul_eq_mul,
      star_mul, star_star, mul_assoc]
    norm_num
    abel

omit hι in
/-- The twisted cup-one product vanishes where the second cochain does. -/
theorem extendCupOne_mem_relativeCochains {B : Set X} (φ : singularCochain X S 2)
    {ψ : singularCochain X S 2} (hψ : ψ ∈ relativeCochains ℤ X S B 2) :
    extendCupOne ι a φ ψ ∈ relativeCochains ℤ X S B 3 := by
  refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
  have h0 : ∀ t, extendTrivialised ι a σ ψ t = 0 := fun t => by
    rw [extendTrivialised, mem_relativeCochains_iff_forall.1 hψ _ (forall_toMap_map_mem _ hσ),
      mul_zero]
  rw [extendCupOne, pairedCupOne]
  refine Finset.sum_eq_zero fun J _ => ?_
  unfold cochainOnFace
  split_ifs <;> simp [h0]

/-- **The intersection pairing is hermitian** on relative cocycles with values in the ring, on a
chain whose boundary they do not see. -/
theorem linearCombination_extendCap_symm (ha : IsGroupCocycle a) {B : Set X} {z : singularChain X 4}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X B 3) {φ ψ : singularCochain X S 2}
    (hφ : φ ∈ extendCocycles ι a B) (hψ : ψ ∈ extendCocycles ι a B) :
    Finsupp.linearCombination S ψ (extendCap ι a 2 2 4 z φ) =
      star (Finsupp.linearCombination S φ (extendCap ι a 2 2 4 z ψ)) := by
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 3 (extendCupOne ι a φ ψ) z
  rw [linearCombination_eq_zero_of_mem_relativeCochains (R := ℤ)
    (extendCupOne_mem_relativeCochains φ hψ.1) hz] at h
  refine (sub_eq_zero.1 ?_).symm
  rw [← h]
  clear h hz
  induction z using Finsupp.induction_linear with
  | zero => simp [extendCap]
  | add z z' h h' =>
    simp only [extendCap, map_add, star_add] at h h' ⊢
    rw [← h, ← h']
    abel
  | single σ m =>
    have h1 : ∀ θ : singularCochain X S 2, extendCap ι a 2 2 4 (Finsupp.single σ m) θ =
        m • extendCap ι a 2 2 4 (Finsupp.single σ 1) θ := fun θ => by
      rw [extendCap, extendCap, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, h1, map_zsmul, map_zsmul, star_zsmul, ← smul_sub, Finsupp.linearCombination_single,
      singularCoboundary_extendCupOne hι ha hφ.2 hψ.2]

end TopManifold.EquivariantHomology

end
