/-
Feeding morphisms into others as a product of chains.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cones
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Between

/-!
# Feeding as a product of chains

Placing a morphism between strips and feeding it into another one is induced by a pairing of
oriented simplices.

## Main definitions

* `StatementNotions.OpenModuli.Universal.feeding`: this pairing.

## Main results

* `StatementNotions.OpenModuli.Universal.between_comp_eq`: the composite is the product of chains.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open CategoryTheory Simplicial ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization
  ChainFactorization.DerivedExtension OrientedSimplicialSet OrientedCategory

namespace OrientedSimplicialSet

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : OrientedSimplicialSet.{u}}

theorem Hom.mapChains_comp (ψ : Y.Hom Z) (φ : X.Hom Y) (x : X.Chains K d) :
    (ψ.comp φ).mapChains K d x = ψ.mapChains K d (φ.mapChains K d x) :=
  LinearMap.congr_fun (f := (ψ.comp φ).mapChains K d) (g := ψ.mapChains K d ∘ₗ φ.mapChains K d)
    (chains_ext fun σ => by
      rw [LinearMap.comp_apply, mapChains_chain, mapChains_chain, mapChains_chain]
      rfl) x

end OrientedSimplicialSet

namespace OrientedPairing

open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction StatementNotions.ChainPairing

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : OrientedSimplicialSet.{u}}

/-- The product of a vertex with a simplex. -/
theorem cross_vertex (P : OrientedPairing X Y Z) {q : ℕ} (v : X.simplices _⦋0⦌)
    (b : Y.simplices _⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋0⦌) : P.cross K d (chain K d v) (chain K d b) =
      (((d * X.degree v * q).negOnePow : ℤ) : K) •
        chain K d (P.toFun q (X.simplices.map θ.op v) b) := by
  rw [cross_chain, shuffle]
  refine congrArg _ ?_
  rw [Nat.zero_add, Finset.powersetCard_zero, Finset.sum_singleton,
    show EZ.sgn 0 ∅ = 1 from rfl, Int.cast_one, one_smul, term,
    gop_ext (EZ.bmono _) monotone_id (g := fun x => x) fun i hi => rfl, gop_id,
    Subsingleton.elim (gop q 0 _ _) θ]
  simp

end OrientedPairing

namespace Universal

variable {L : Type u} (S : OrientedCategory L) {K : Type u} [CommRing K] {d : ℤ}

/-- The boundary type of a sequence of intervals. -/
abbrev seqBoundary (a : List (L × L)) : OpenBoundary L := ⟨openBoundary a, rfl⟩

/-- A morphism placed between strips and then fed into another one. -/
def feeding (c a b e x : List (L × L)) :
    OrientedPairing (S.hom (seqBoundary ((c ++ b) ++ e)) (seqBoundary x))
      (S.hom (seqBoundary a) (seqBoundary b))
      (S.hom (seqBoundary ((c ++ a) ++ e)) (seqBoundary x)) :=
  (S.comp ((seqBoundary (c ++ e)).union (seqBoundary a))
      ((seqBoundary (c ++ e)).union (seqBoundary b)) (seqBoundary x)).compHom
    ((S.before (α := (seqBoundary (c ++ e)).union (seqBoundary b))
        (β := seqBoundary ((c ++ e) ++ b)) (appendIso (c ++ e) b) _).comp
      (S.before (α := seqBoundary ((c ++ e) ++ b)) (β := seqBoundary ((c ++ b) ++ e))
        (IntervalPerm.swapLast c e b).boundaryIso _))
    (S.unionLeft (seqBoundary (c ++ e)) (seqBoundary a) (seqBoundary b))
    ((S.before (α := seqBoundary ((c ++ a) ++ e)) (β := seqBoundary ((c ++ e) ++ a))
        (IntervalPerm.swapLast c a e).boundaryIso _).comp
      (S.before (α := seqBoundary ((c ++ e) ++ a))
        (β := (seqBoundary (c ++ e)).union (seqBoundary a)) (appendIso (c ++ e) a).symm _))

theorem cross_feeding {c a b e x : List (L × L)}
    (f : (S.hom (seqBoundary a) (seqBoundary b)).Chains K d)
    (g : (S.hom (seqBoundary ((c ++ b) ++ e)) (seqBoundary x)).Chains K d) :
    (feeding S c a b e x).cross K d g f = (S.comp _ _ _).cross K d
      ((S.comp (seqBoundary ((c ++ e) ++ a)) _ _).cross K d ((S.comp _ _ _).cross K d
        ((S.comp ((seqBoundary (c ++ e)).union (seqBoundary b)) _ _).cross K d
          ((S.comp (seqBoundary ((c ++ e) ++ b)) _ _).cross K d g
            (S.stripChain K d (IntervalPerm.swapLast c e b).boundaryIso))
          (S.stripChain K d (appendIso (c ++ e) b)))
        ((S.union _ _ (seqBoundary a) (seqBoundary b)).cross K d
          (S.stripChain K d (BoundaryIso.refl (seqBoundary (c ++ e)).1)) f))
        (S.stripChain (β := (seqBoundary (c ++ e)).union (seqBoundary a)) K d
          (appendIso (c ++ e) a).symm))
      (S.stripChain K d (IntervalPerm.swapLast c a e).boundaryIso) := by
  have h₁ : (S.unionLeft (seqBoundary (c ++ e)) (seqBoundary a) (seqBoundary b)).mapChains K d f =
      (S.union _ _ (seqBoundary a) (seqBoundary b)).cross K d
        (S.stripChain K d (BoundaryIso.refl (seqBoundary (c ++ e)).1)) f := by
    refine LinearMap.congr_fun (chains_ext fun {n} σ => ?_) f
    rw [Hom.mapChains_chain, stripChain, OrientedPairing.cross_vertex_left _ _ (S.degree_strip 0 _)
      _ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), S.map_strip]
    rfl
  rw [feeding, OrientedPairing.cross_compHom, Hom.mapChains_comp, Hom.mapChains_comp,
    S.mapChains_before, S.mapChains_before, S.mapChains_before, S.mapChains_before, h₁]

theorem between_comp_eq {c a b e x : List (L × L)}
    (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (g : (sequence ((c ++ b) ++ e) : ChainCategory S K d) ⟶ sequence x) :
    between c f e ≫ g = (feeding S c a b e x).cross K d g f := by
  refine Eq.trans ?_ (cross_feeding S f g).symm
  rw [between, beside]
  simp only [Category.assoc]
  rfl

end Universal

end StatementNotions.OpenModuli

end
