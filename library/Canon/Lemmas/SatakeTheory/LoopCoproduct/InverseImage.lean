/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Cup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PullbackClass
import Canon.SatakeTheory.GrassmannianClass

/-!
# The multiplication of loops on the cohomology of the affine Grassmannian

The loops of level `N`, modulo arcs congruent to `1`, are a torsor `π : E ⟶ Gr` over the part of
level `N` of the affine Grassmannian, and multiply with its lattices: `m : E × Gr ⟶ Gr`,
`(g, h Λ₀) ↦ g h Λ₀`. The coproduct of the Hopf algebra `H*(Gr)` is the map `Δ` with
`m^* y = (π × id)^* (Δ y)`.

## Main definitions

* `SatakeTheory.IsInverseImage`: the inverse image of a class on a closed subset.
* `SatakeTheory.loopProduct`: the product `E × Gr` of loops and lattices of a level.
* `SatakeTheory.IsLoopCoproduct`: the coproduct of `H*(Gr)` for the multiplication of loops.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace
open scoped DirectSum TensorProduct

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

section InverseImage

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z} (f : Y ⟶ X) [Smooth f.left] {a : ℕ}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}

/-- Let `t : O_Y ⟶ K` be the constant sheaf on a closed subset `W` of `Y`, so that the maps
`O_Y ⟶ K⟦a⟧` are the classes of degree `a` on `W`, and let `f : Y ⟶ X` be smooth with `f(W) ⊆ Z`.
The class `y` is the **inverse image** `f^* x` of a class `x` on `Z`: the restriction
`f^* k_Z ⟶ k_W` carries the inverse image of `x` to it. -/
def IsInverseImage (x : closedCohomology X hZ a)
    (t : (singleFunctor _ 0).obj (structureModule Y) ⟶ K)
    (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K (a : ℤ)) : Prop :=
  IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv (toConstantComplex X hZ)
    (toConstantComplex X hZ ≫ x) t y

variable {X' : Over (Spec (CommRingCat.of k))} [Smooth X'.hom] [IsProper X'.hom] {Z' : Set X'.left}
  {hZ' : IsClosed Z'} (f' : Y ⟶ X') [Smooth f'.left]

/-- The class `z` on a closed subset of `Y` is the cup product `f^* x ∪ f'^* x'` of the inverse
images of classes `x` and `x'` along maps `f` and `f'` out of `Y`. -/
def IsCupOfInverseImages {p q : ℕ} (x : closedCohomology X hZ p) (x' : closedCohomology X' hZ' q)
    (t : (singleFunctor _ 0).obj (structureModule Y) ⟶ K)
    (z : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K ((p + q : ℕ) : ℤ)) : Prop :=
  ∃ y y', IsInverseImage f x t y ∧ IsInverseImage f' x' t y' ∧
    IsClassCup t y y' z (by push_cast; ring)

/-- On the closed subset of `Y` with constant sheaf `t`, the inverse image of a class
`y = (y₀, y₁, …)` along a map `m` is `m^* y = ∑ f^* xᵢ ∪ f'^* xᵢ'`, in each degree. -/
def IsCoproductAlong (m : Y ⟶ X) [Smooth m.left] (y : ∀ a, closedCohomology X hZ a) {r : ℕ}
    {p q : Fin r → ℕ} (x : ∀ i, closedCohomology X hZ (p i))
    (x' : ∀ i, closedCohomology X' hZ' (q i))
    (t : (singleFunctor _ 0).obj (structureModule Y) ⟶ K) : Prop :=
  ∃ z : ∀ i, ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K ((p i + q i : ℕ) : ℤ),
    (∀ i, IsCupOfInverseImages f f' (x i) (x' i) t (z i)) ∧
    ∀ a, IsInverseImage m (y a) t
      (∑ i, Pi.single (M := fun a : ℕ => ShiftedHom _ K (a : ℤ)) (p i + q i) (z i) a)

end InverseImage

section Products

variable {k : Type u} [Field k] {A B C : Over (Spec (CommRingCat.of k))}

/-- The first projection of a product of smooth varieties is smooth. -/
theorem smooth_prod_fst [Smooth B.hom] : Smooth (prod.fst : A ⨯ B ⟶ A).left := by
  rw [← Over.prodLeftIsoPullback_hom_fst]
  infer_instance

/-- The second projection of a product of smooth varieties is smooth. -/
theorem smooth_prod_snd [Smooth A.hom] : Smooth (prod.snd : A ⨯ B ⟶ B).left := by
  rw [← Over.prodLeftIsoPullback_hom_snd]
  infer_instance

/-- Composites of smooth maps are smooth. -/
theorem smooth_comp_left (f : A ⟶ B) (g : B ⟶ C) [Smooth f.left] [Smooth g.left] :
    Smooth (f ≫ g).left :=
  inferInstanceAs (Smooth (f.left ≫ g.left))

end Products

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_prod smooth_graphAct smooth_graphAmbient
  smooth_graphLattice smooth_prod_fst smooth_prod_snd smooth_comp_left

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The part of level `N` of the affine Grassmannian in the ambient variety of level `b`. -/
def levelLocus (N b : ℕ) : Closeds (ρ.latticeAmbient b k).left :=
  ⟨closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded N g}), isClosed_closure⟩

/-- The product `E × Gr^(N)` of the torsor `E` of the loops of level `N` and the part of level `N`
of the affine Grassmannian: the pairs of the graph of a loop, from the window of level `b` to that
of level `c`, and a lattice. -/
def loopProduct (N b c : ℕ) : Closeds (torsorProduct ρ b c).left :=
  (graphLocus ρ b c).preimage (prod.fst : torsorProduct ρ b c ⟶ _).left.continuous ⊓
    ((levelLocus ρ N c).preimage
      (prod.fst ≫ graphLattice ρ b c : torsorProduct ρ b c ⟶ _).left.continuous ⊓
    (levelLocus ρ N b).preimage (prod.snd : torsorProduct ρ b c ⟶ _).left.continuous)

variable [IsAlgClosed k] [CharZero k]
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- An element `t = ∑ xᵢ ⊗ xᵢ'` of `H*(Gr) ⊗ H*(Gr)` is the **coproduct of `y` for the
multiplication of loops**: `m^* y = ∑ π^* xᵢ ∪ pr₂^* xᵢ'` on the products `E × Gr` of the loops and
the lattices of each level, for `m (g, h Λ₀) = g h Λ₀` and `π (g, h Λ₀) = g Λ₀`. -/
def IsLoopCoproduct (y : TotalCohomology ρ γ)
    (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ) : Prop :=
  ∃ (r : ℕ) (p q : Fin r → ℕ) (x : ∀ i, grassmannianCohomology ρ γ (p i))
    (x' : ∀ i, grassmannianCohomology ρ γ (q i)),
    t = ∑ i, DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) (p i) (x i) ⊗ₜ[k]
      DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) (q i) (x' i) ∧
    ∀ N, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∃ (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (torsorProduct ρ b c))))
        (t₀ : (singleFunctor _ 0).obj (structureModule (torsorProduct ρ b c)) ⟶ K),
        IsConstantComplex (loopProduct ρ N b c) t₀ ∧
        IsCoproductAlong (prod.fst ≫ graphLattice ρ b c) prod.snd (graphAct ρ b c)
          (fun a => (y a).1 c) (fun i => (x i).1 c) (fun i => (x' i).1 b) t₀

end SatakeTheory

end
