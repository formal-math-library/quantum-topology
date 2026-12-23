import Canon.CGP.RenormalizedGraph
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Lyubashenko.LinkNumber
import Canon.ModifiedTrace
import Canon.TensorCat.DualCoendMul
import Canon.TensorCat.ThreeModular
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The renormalised Lyubashenko invariant of ribbon graphs in 3-manifolds

A framed link `K` and a coloured ribbon graph `T` in space are evaluated together by cutting: an
edge of `T` with a projective colour `V` is opened, every component of `K` is opened at a little
arc at the bottom and gets a variable colour, the Reshetikhin–Turaev values are factored through
the coend, an integral is inserted on each component and the modified trace is taken.

## Main definitions

* `Lyubashenko.bottomArcs`: the little arcs beside one vertical strand.
* `Lyubashenko.IsStabilizationPair`: the stabilization coefficients `Δ₊`, `Δ₋` of an integral.
* `Lyubashenko.IsRenormalizationPair`: the constants `D`, `δ` made from them.
* `Lyubashenko.IsCutValueAt`: the number `F'_Λ(K ∪ T)` of a cut at the colour `V`.
* `Lyubashenko.IsRenormalizedValueAt`: the number `L'(M, T)` of a cut at the colour `V`.
* `Lyubashenko.IsPairDiffeomorphism`: diffeomorphisms of manifolds with graphs.
-/

open CategoryTheory MonoidalCategory Metric
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace Lyubashenko

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Rows

variable [RightRigidCategory C]

/-- The bottom row of a cut graph: for each component a pair of ends of a strand of colour
`X j`, directed down and up, then the end `(V, +)` of the opened edge. -/
def bottomRow : (n : ℕ) → (Fin n → C) → C → FreeMonoidalCategory (C × Bool)
  | 0, _, V => .of (V, true)
  | n + 1, X, V =>
    .tensor (.tensor (.of (X 0, false)) (.of (X 0, true))) (bottomRow n (fun j => X j.succ) V)

/-- The little arcs that close the pairs of ends of `Lyubashenko.bottomRow` from below, beside
the vertical strand of colour `V`. -/
def bottomArcs : (n : ℕ) → (X : Fin n → C) → (V : C) →
    RibbonDiagramB C (.of (V, true)) (bottomRow n X V)
  | 0, _, V => .id (.of (V, true))
  | n + 1, X, V =>
    (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).inv).comp
      ((RibbonDiagramB.nestedCup (.of (X 0, false))).tensor
        (bottomArcs n (fun j => X j.succ) V))

end Rows

variable [RigidCategory C]

/-- The morphism from the object of the bottom row to `F^{⊗n} ⊗ V` given by the legs of the
coend, the family on `X ⊗ ᘁX` read on `Xᘁ ⊗ X` by `TensorCat.toRightCoendLeg`. -/
def bottomLegs {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) : (n : ℕ) → (X : Fin n → C) → (V : C) →
    (RibbonDiagramB.obj (bottomRow n X V) ⟶ BraidRep.tensorPow F n ⊗ V)
  | 0, _, V => (λ_ V).inv
  | n + 1, X, V =>
    (TensorCat.toRightCoendLeg i (X 0) ⊗ₘ bottomLegs i n (fun j => X j.succ) V) ≫
      (α_ F (BraidRep.tensorPow F n) V).inv

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]

/-- The morphism `Λ` is a nonzero two-sided integral of the coend, for its multiplication and its
counit. -/
def IsNonzeroIntegral {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F) : Prop :=
  Λ ≠ 0 ∧ ∃ (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C), TensorCat.IsDualCoendMul (𝟭 C) hF m ∧
    TensorCat.IsCoendCounit (𝟭 C) F i ε ∧ TensorCat.IsTwoSidedIntegral m ε Λ

/-- The nonzero scalars `dp = Δ₊` and `dm = Δ₋` are the stabilization coefficients of `θ` at the
morphism `Λ` to the coend: with the counit `ε` and the automorphism `θ_F` that the twist induces,
`ε ∘ θ_F ∘ Λ = Δ₊ id` and `ε ∘ θ_F⁻¹ ∘ Λ = Δ₋ id`. The category is twist non-degenerate at an
integral when it has such a pair.

See more: rggpr-3-dimensional-tqfts p.14
Convention: for any automorphism `θ` of the identity and any morphism `Λ`; in the source the twist and an integral of a finite unimodular category. The coend is of `X ⊗ ᘁX`, where `θ_X` acts on `X`. -/
def IsStabilizationPair (θ : 𝟭 C ≅ 𝟭 C) {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)
    (Λ : 𝟙_ C ⟶ F) (dp dm : k) : Prop :=
  ∃ (ε : F ⟶ 𝟙_ C) (θF : F ≅ F), TensorCat.IsCoendCounit (𝟭 C) F i ε ∧
    (∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
    Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C) ∧ Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C) ∧ dp ≠ 0 ∧ dm ≠ 0

/-- The scalars `D` and `δ` are normalization constants of the renormalised invariant:
`D² = Δ₊ Δ₋` and `δ = D / Δ₋` for stabilization coefficients `Δ±` of `θ` at `Λ`.

See more: rggpr-3-dimensional-tqfts p.22
Convention: a relation, as `D` is one of two square roots; `θ` and `Λ` as in the stabilization coefficients. -/
def IsRenormalizationPair (θ : 𝟭 C ≅ 𝟭 C) {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)
    (Λ : 𝟙_ C ⟶ F) (D δ : k) : Prop :=
  ∃ dp dm : k, IsStabilizationPair k θ i Λ dp dm ∧ D ^ 2 = dp * dm ∧ δ = D / dm

/-- The scalar `x` is a value `F'_Λ(K ∪ T)` at the projective colour `V` of the closed ribbon
diagram `G = K ∪ T` of the cube whose ribbons `κ j` are the components of the link `K`.

For every colouring `X` of the components of `K` a graph `T_X` from
`(X₁, -) (X₁, +) ⋯ (Xₙ, -) (Xₙ, +) (V, +)` to `(V, +)` gives `G` recoloured by `X` when the pairs
are joined by little arcs below and the strand of `V` is closed on the right. The
Reshetikhin–Turaev values of these graphs are `f ∘ (ι_{X₁} ⊗ ⋯ ⊗ ι_{Xₙ} ⊗ V)` for a morphism
`f : F^{⊗n} ⊗ V ⟶ V`, and `x = t_V (f ∘ (Λ^{⊗n} ⊗ V))`. Here `t` is a modified trace on the
projectives, so `θ` is a ribbon twist, and `Λ` is a nonzero two-sided integral of the coend.

In a finite unimodular ribbon category the number depends neither on the cuts nor on the edge, by
`Lyubashenko.isCutValueAt_unique`.

See more: rggpr-3-dimensional-tqfts p.20
See more: rggpr-3-dimensional-tqfts p.21
Convention: a relation over all cuts, no uniqueness built in; one cut per colouring, harmless as `f` is fixed by the cut of one colouring; the coend is of `X ⊗ ᘁX`, read on `Xᘁ ⊗ X` by `(ᘁY)ᘁ ≅ Y`; the ideal is the projectives; finiteness and unimodularity of `C` are not asked. -/
def IsCutValueAt (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) {n : ℕ} (κ : Fin n → Fin G.graph.ribbons) (V : C) (x : k) :
    Prop :=
  ModifiedTrace.IsRightTrace θ (isProjective C) t ∧ IsNonzeroIntegral hF Λ ∧
  ∃ (hV : isProjective C V)
    (T : ∀ X : Fin n → C, RibbonDiagramB C (bottomRow n X V) (.of (V, true)))
    (f : BraidRep.tensorPow F n ⊗ V ⟶ V),
    (∀ X : Fin n → C, ∃ G' : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C) RibbonGraphB.Boundary.empty,
      G.IsRecolouring κ X G' ∧
        G'.IsPresentedBy (RibbonDiagramB.closure ((bottomArcs n X V).comp (T X)))) ∧
    (∀ X : Fin n → C, bottomLegs i n X V ≫ f = RibbonDiagramB.eval θ (T X)) ∧
    t ⟨V, hV⟩ ((λ_ V).inv ≫ (powPoint Λ n ▷ V) ≫ f) = x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The scalar `z` is a value `L'(M, T) = D^(-1-n) δ^(-σ(K)) F'_Λ(K ∪ T)` at the projective colour
`V` of the ribbon graph `T` in the oriented manifold `M`: some framed link `K` with `n` components
in the 3-sphere is a surgery presentation of `(M, T)`, `σ(K)` is the signature of its linking
matrix and `F'_Λ(K ∪ T)` is a value of a cut at `V`. The constants are those of
`Lyubashenko.IsRenormalizationPair`: `D² = Δ₊ Δ₋` and `δ = D / Δ₋` for the stabilization
coefficients, which are nonzero, so `Λ` is twist non-degenerate and `D` and `δ` are nonzero.

In a finite unimodular ribbon category the number exists for every projective colour of an edge
and depends only on the pair `(M, T)`, by `Lyubashenko.renormalized_invariant`.

See more: rggpr-3-dimensional-tqfts p.22
Convention: `T` has blue edges only, no red ones; a relation over all presentations and cuts, components oriented by the link, no uniqueness built in; `Δ₊`, `Δ₋`, `D` and `δ` are nonzero, by `Lyubashenko.IsStabilizationPair`; finiteness and unimodularity of `C` are asked where it is used. -/
def IsRenormalizedValueAt (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D δ : k)
    (T : RibbonGraphB.InManifold C o) (V : C) (z : k) : Prop :=
  IsRenormalizationPair k θ i Λ D δ ∧
  ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin G.graph.ribbons) (x : k),
    CGP.IsSurgeryPresentation Tb φ G κ T ∧ IsCutValueAt k θ hF Λ t G κ V x ∧
      z = D ^ (-1 - (n : ℤ)) * δ ^ (-((L.linkingMatrix fun j =>
        (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) * x

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- The diffeomorphism `f : M → M'` is an orientation-preserving diffeomorphism of the pairs
`(M, T)` and `(M', T')`: it preserves orientation and carries `T` onto `T'` as coloured ribbon
graphs.

See more: rggpr-3-dimensional-tqfts p.22
Convention: a graph is carried with its colours, directions, framings and coupon bases, not with parametrisations. -/
def IsPairDiffeomorphism (f : M ≃ₘ^∞⟮I, I'⟯ M') (T : RibbonGraphB.InManifold C o)
    (T' : RibbonGraphB.InManifold C o') : Prop :=
  (∀ p, o.PreservesAt o' f p) ∧ T.Carries f T'

end Lyubashenko

end
