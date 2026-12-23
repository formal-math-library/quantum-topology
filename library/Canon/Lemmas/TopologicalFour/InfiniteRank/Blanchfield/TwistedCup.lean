/-
The twisted product of cochains with values in a group algebra.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Adjoint
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The twisted product of cochains and its Leibniz rule

For a group cocycle `a` on a space `X` the product of twisted cochains `φ`, `ψ` takes on a simplex
the conjugate of the value of `φ` on the front face times the value of `ψ` on the back face,
carried along the edge to the first vertex of that face.  Its values are untwisted, and
`δ (φ ⌣ ψ) = δ_a φ ⌣ ψ ± φ ⌣ δ_a ψ`: on the simplices of one simplex both cochains are trivialised
by carrying them back to the vertex `0`, and the rule is the untwisted one.

## Main results

* `TopologicalFour.InfiniteRank.singularCoboundary_twistedCup`: the Leibniz rule.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}

/-- The element of the edge from the vertex `0` to the vertex `j`. -/
abbrev edgeFromZero (a : singularCochain X Γ 1) {n : ℕ} (j : Fin (n + 1))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : MonoidAlgebra ℂ Γ :=
  MonoidAlgebra.single (edgeValue a 0 j (Fin.zero_le _) σ) 1

/-- The twisted product of a `p`-cochain and a `q`-cochain, in degree `n`. -/
def twistedCup (a : singularCochain X Γ 1) (p q n : ℕ)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    singularCochain X (MonoidAlgebra ℂ Γ) n := fun σ =>
  adjointElement (φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op σ)) *
    (edgeFromZero a ((backFace q n).toOrderHom 0) σ *
      ψ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op σ))

omit [Group Γ] in
/-- The edge values of a simplex pulled back along an operator. -/
theorem edgeValue_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i j : Fin (m + 1)) (h : i ≤ j)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    edgeValue a i j h ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) =
      edgeValue a (f.toOrderHom i) (f.toOrderHom j) (f.toOrderHom.monotone h) σ := by
  rw [edgeValue, edgeValue, sset_map_map]
  refine congrArg (fun g : ⦋1⦌ ⟶ ⦋n⦌ => a ((TopCat.toSSet.obj (TopCat.of X)).map g.op σ))
    (simplexHom_ext_val _ _ fun k => ?_)
  fin_cases k <;> rfl

/-- The edge values of a cocycle multiply along three vertices. -/
theorem edgeValue_mul (ha : IsGroupCocycle a) {n : ℕ} {i j l : Fin (n + 1)} (hij : i ≤ j)
    (hjl : j ≤ l) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    edgeValue a i j hij σ * edgeValue a j l hjl σ = edgeValue a i l (hij.trans hjl) σ := by
  have h := ha ((TopCat.toSSet.obj (TopCat.of X)).map
    (SimplexCategory.mkOfLeComp i j l hij hjl).op σ)
  rw [edgeValue_map, edgeValue_map, edgeValue_map] at h
  exact h

/-- The edge from a vertex to itself has value one. -/
theorem edgeValue_self (ha : IsGroupCocycle a) {n : ℕ} (i : Fin (n + 1))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : edgeValue a i i le_rfl σ = 1 :=
  mul_left_cancel ((edgeValue_mul ha le_rfl le_rfl σ).trans (mul_one _).symm)

/-- Two edges from the vertex `0` differ by the edge between their ends. -/
theorem edgeFromZero_map_mul (ha : IsGroupCocycle a) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    edgeFromZero a (f.toOrderHom 0) σ *
        edgeFromZero a j ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) =
      edgeFromZero a (f.toOrderHom j) σ := by
  rw [edgeFromZero, edgeFromZero, edgeFromZero, MonoidAlgebra.single_mul_single, edgeValue_map,
    edgeValue_mul ha, mul_one]

/-- The coefficient pairing `(x, y) ↦ x̄ y`. -/
def adjointPairing :
    MonoidAlgebra ℂ Γ →ₗ[ℤ] MonoidAlgebra ℂ Γ →ₗ[ℤ] MonoidAlgebra ℂ Γ :=
  LinearMap.mk₂ ℤ (fun x y => adjointElement x * y)
    (fun x x' y => by simp [adjointElement_add, add_mul])
    (fun c x y => by
      show adjointElement (c • x) * y = c • (adjointElement x * y)
      rw [← adjointAddHom_apply, map_zsmul, adjointAddHom_apply, smul_mul_assoc])
    (fun x y y' => mul_add _ _ _) (fun c x y => mul_smul_comm _ _ _)

/-- A cochain on the simplices of one simplex, carried back to its vertex `0`. -/
def trivialised (a : singularCochain X Γ 1) {N m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) m)
    (t : (SSet.stdSimplex.{0}.obj ⦋N⦌) _⦋m⦌) : MonoidAlgebra ℂ Γ :=
  edgeFromZero a ((SSet.stdSimplex.objEquiv t).toOrderHom 0) σ *
    φ ((TopCat.toSSet.obj (TopCat.of X)).map (SSet.stdSimplex.objEquiv t).op σ)

/-- The operator of a pulled back simplex of a simplex. -/
theorem objEquiv_map {N m l : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (t : (SSet.stdSimplex.{0}.obj ⦋N⦌) _⦋m⦌) :
    SSet.stdSimplex.objEquiv ((SSet.stdSimplex.{0}.obj ⦋N⦌).map f.op t) =
      f ≫ SSet.stdSimplex.objEquiv t :=
  rfl

/-- The trivialised cochain on a face. -/
theorem trivialised_δ {N m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) m) (t : (SSet.stdSimplex.{0}.obj ⦋N⦌) _⦋m + 1⦌)
    (i : Fin (m + 2)) :
    trivialised a σ φ ((SSet.stdSimplex.{0}.obj ⦋N⦌).δ i t) =
      edgeFromZero a ((SSet.stdSimplex.objEquiv t).toOrderHom (i.succAbove 0)) σ *
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ i
          ((TopCat.toSSet.obj (TopCat.of X)).map (SSet.stdSimplex.objEquiv t).op σ)) := by
  rw [SimplicialObject.δ_def, SimplicialObject.δ_def, sset_map_map, trivialised, objEquiv_map]
  rfl

/-- The coboundary of a trivialised cochain is the trivialised twisted coboundary. -/
theorem sum_trivialised_δ (ha : IsGroupCocycle a) {N m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) m)
    (t : (SSet.stdSimplex.{0}.obj ⦋N⦌) _⦋m + 1⦌) :
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        trivialised a σ φ ((SSet.stdSimplex.{0}.obj ⦋N⦌).δ i t) =
      trivialised a σ (equivariantCoboundary a φ) t := by
  simp only [trivialised_δ]
  simp only [trivialised, equivariantCoboundary]
  rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    rw [← mul_assoc, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      ← edgeFromZero_map_mul ha (SSet.stdSimplex.objEquiv t) 1 σ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.succ_succAbove_zero, mul_smul_comm]

/-- The product of two trivialised cochains is the twisted product. -/
theorem adjointPairing_trivialised (ha : IsGroupCocycle a) {N p q n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌) (f : ⦋n⦌ ⟶ ⦋N⦌)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    cochainCupAux (S := SSet.stdSimplex.{0}.obj ⦋N⦌) adjointPairing p q n (trivialised a σ φ)
        (trivialised a σ ψ) (SSet.stdSimplex.objEquiv.symm f) =
      twistedCup a p q n φ ψ ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) := by
  have h0 : (frontFace p n).toOrderHom 0 = 0 := Fin.ext (by rw [frontFace_val]; simp)
  have hcancel : adjointElement (edgeFromZero a (f.toOrderHom 0) σ) *
      edgeFromZero a (f.toOrderHom 0) σ = 1 := by
    simp [edgeFromZero, MonoidAlgebra.one_def]
  rw [cochainCupAux_apply]
  simp only [trivialised, adjointPairing, LinearMap.mk₂_apply, twistedCup, sset_map_map]
  show adjointElement (edgeFromZero a (f.toOrderHom ((frontFace p n).toOrderHom 0)) σ * _) *
      (edgeFromZero a (f.toOrderHom ((backFace q n).toOrderHom 0)) σ * _) = _
  rw [h0, adjointElement_mul, ← edgeFromZero_map_mul ha f ((backFace q n).toOrderHom 0) σ,
    mul_assoc, mul_assoc, ← mul_assoc (adjointElement (edgeFromZero a (f.toOrderHom 0) σ)),
    hcancel, one_mul]
  rfl

/-- **The Leibniz rule** of the twisted product. -/
theorem singularCoboundary_twistedCup (ha : IsGroupCocycle a) (p q : ℕ)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) (ψ : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    singularCoboundary ℤ X (MonoidAlgebra ℂ Γ) (p + q) (twistedCup a p q (p + q) φ ψ) =
      twistedCup a (p + 1) q (p + q + 1) (equivariantCoboundary a φ) ψ +
        (-1 : ℤ) ^ p • twistedCup a p (q + 1) (p + q + 1) φ (equivariantCoboundary a ψ) := by
  funext σ
  have key := cochainCupAux_leibniz (S := SSet.stdSimplex.{0}.obj ⦋p + q + 1⦌)
    (adjointPairing (Γ := Γ)) p q (trivialised a σ φ) (trivialised a σ ψ)
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  simp only [sum_trivialised_δ ha] at key
  rw [adjointPairing_trivialised ha, adjointPairing_trivialised ha, op_id,
    CategoryTheory.Functor.map_id] at key
  refine Eq.trans ?_ key
  rw [singularCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have hδ : (SSet.stdSimplex.{0}.obj ⦋p + q + 1⦌).δ i (SSet.stdSimplex.objEquiv.symm (𝟙 _)) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) := by
    refine SSet.stdSimplex.objEquiv.injective ?_
    rw [SimplicialObject.δ_def, objEquiv_map]
    simp
  rw [hδ, adjointPairing_trivialised ha, SimplicialObject.δ_def]

end TopologicalFour.InfiniteRank

end
