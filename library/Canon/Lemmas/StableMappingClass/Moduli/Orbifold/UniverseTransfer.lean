/-
Cochains along continuous maps between spaces in any universes.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# Cochains along maps between universes

The transport of chains along a continuous map between spaces in any universes has an adjoint on
cochains, which carries cocycles to cocycles and cup products to cup products.  It brings the
results proved for spaces in `Type` to the moduli spaces, which live in `Type 1`.

## Main definitions

* `StableMappingClass.singularCochainTransport`: the cochain map.

## Main results

* `StableMappingClass.linearCombination_singularChainTransport`: the adjunction.
* `StableMappingClass.singularCochainTransport_cochainCupAux`: compatibility with cup products.
-/

open CategoryTheory Simplicial Opposite

universe u v w

noncomputable section

namespace StableMappingClass

open AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Composition with a map commutes with the simplicial operators. -/
theorem ofMap_comp_toMap_map (f : C(X, Y)) {p n : ℕ} (θ : ⦋p⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    SingularSimplex.ofMap (f.comp
        (SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map θ.op σ))) =
      (TopCat.toSSet.obj (TopCat.of Y)).map θ.op
        (SingularSimplex.ofMap (f.comp (SingularSimplex.toMap σ))) :=
  rfl

variable {R : Type*} [CommRing R] {A : Type w} [AddCommGroup A] [Module R A]

/-- The pull-back of cochains along a continuous map between spaces in any universes. -/
def singularCochainTransport (R : Type*) [CommRing R] {A : Type w} [AddCommGroup A] [Module R A]
    (f : C(X, Y)) (n : ℕ) : singularCochain Y A n →ₗ[R] singularCochain X A n :=
  LinearMap.funLeft R A fun σ => SingularSimplex.ofMap (f.comp (SingularSimplex.toMap σ))

/-- The pull-back is adjoint to the transport of chains. -/
theorem linearCombination_singularChainTransport (f : C(X, Y)) (n : ℕ)
    (φ : singularCochain Y A n) (c : singularChain X n) :
    Finsupp.linearCombination ℤ φ (singularChainTransport f n c) =
      Finsupp.linearCombination ℤ (singularCochainTransport R f n φ) c := by
  rw [singularChainTransport, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

/-- The pull-back commutes with the coboundary. -/
theorem singularCochainTransport_singularCoboundary (f : C(X, Y)) (n : ℕ)
    (φ : singularCochain Y A n) :
    singularCochainTransport R f (n + 1) (singularCoboundary R Y A n φ) =
      singularCoboundary R X A n (singularCochainTransport R f n φ) := by
  funext σ
  change ∑ i : Fin (n + 2), _ = ∑ i : Fin (n + 2), _
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun τ => ((-1) ^ (i : ℕ) : ℤ) • φ τ)
      (ofMap_comp_toMap_map f (SimplexCategory.δ i) σ).symm

/-- Pull-backs of cocycles are cocycles. -/
theorem singularCochainTransport_mem_singularCocyclesB (f : C(X, Y)) {n : ℕ}
    {φ : singularCochain Y A n} (hφ : φ ∈ singularCocyclesB R Y A n) :
    singularCochainTransport R f n φ ∈ singularCocyclesB R X A n := by
  rw [singularCocyclesB, LinearMap.mem_ker] at hφ ⊢
  rw [← singularCochainTransport_singularCoboundary, hφ, map_zero]

/-- The pull-back is compatible with cup products. -/
theorem singularCochainTransport_cochainCupAux (f : C(X, Y)) (m : A →ₗ[R] A →ₗ[R] A) (p q n : ℕ)
    (φ : singularCochain Y A p) (ψ : singularCochain Y A q) :
    singularCochainTransport R f n (cochainCupAux m p q n φ ψ) =
      cochainCupAux m p q n (singularCochainTransport R f p φ)
        (singularCochainTransport R f q ψ) := by
  funext σ
  exact congr_arg₂ (fun a b => m (φ a) (ψ b)) (ofMap_comp_toMap_map f (frontFace p n) σ).symm
    (ofMap_comp_toMap_map f (backFace q n) σ).symm

/-- Pulling back along a map with a right inverse loses nothing. -/
theorem singularCochainTransport_leftInverse {f : C(X, Y)} {g : C(Y, X)} (h : ∀ y, f (g y) = y)
    (n : ℕ) (φ : singularCochain Y A n) :
    singularCochainTransport R g n (singularCochainTransport R f n φ) = φ := by
  funext σ
  change φ (SingularSimplex.ofMap (f.comp (SingularSimplex.toMap
    (SingularSimplex.ofMap (g.comp (SingularSimplex.toMap σ)))))) = φ σ
  rw [SingularSimplex.toMap_ofMap, ← ContinuousMap.comp_assoc,
    show f.comp g = ContinuousMap.id Y from ContinuousMap.ext h, ContinuousMap.id_comp,
    SingularSimplex.ofMap_toMap]

/-- The image of a cycle is a cycle. -/
theorem singularChainBoundary_transport_eq_zero (f : C(X, Y)) {n : ℕ} {c : singularChain X n}
    (hc : singularChainBoundary X n c = 0) :
    singularChainBoundary Y n (singularChainTransport f n c) = 0 := by
  cases n with
  | zero => rfl
  | succ k => rw [singularChainBoundary_transport, hc, map_zero]

end StableMappingClass
