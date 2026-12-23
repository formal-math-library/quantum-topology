import Canon.OblomkovRozansky.ClosureInvariants.Cochains

/-!
# The descent to the quotient of the triples by the Borel subgroup

Let the Borel subgroup `B` act on a space `S` with an equivariant map `π` to the triples
`(X, Y, v)`.  A factorization of zero on `S`, equivariant for `B` up to its corrections, descends to
a complex on the quotient of the triples by `B`.

Such a complex is given by a `B`-equivariant complex on the triples.  To get it, `S` is written as
the quotient of the points `(b, z)`, with `b` in `B` and `z` in `S`, by `c (b, z) = (b c⁻¹, c z)`;
the left translations of `b` are the action of `B` that is left over, and `(b, z) ↦ b π(z)` is the
map to the triples.

## Main definitions

* `OblomkovRozansky.descendedComplex π P`: the complex of a factorization of zero on `S`.
* `OblomkovRozansky.invariantComplex P`: the case of the points `((X, Y, v), Y')`.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-! ### The complex -/

section Complex

variable {S : BorelSpace Unit unitFunctions n 1} (π : TripleMap S)
  (P : MixedFactorization S fun _ => 0)

/-- The descent to the quotient of the triples `(X, Y, v)` by the Borel subgroup `B` of a
factorization of zero on a space over the triples: the part of its derived invariants that the torus
fixes.  On the triples themselves this complex is the value of `derivedDescent`, up to isomorphism
in the derived category.

See more: oblomkov-rozansky-knot-homology-sheaves p.21; the descent to the quotient by `B`
See more: oblomkov-rozansky-knot-homology-sheaves p.47; the derived quotient
See more: oblomkov-rozansky-knot-homology-sheaves p.9; invariants of the diagonal copy
See more: oblomkov-rozansky-knot-homology-sheaves p.38; the Chevalley–Eilenberg complex
Convention: p.21's `(·)^B`, by p.47's derived quotient, there of a product, of any factorization of 0 (p.9). A complex on the quotient is `B`-equivariant on all triples: `S = (B×S)/B`, pushed by `b (X,Y,v)`; outer `B` moves `b` only, so `∂ = 0`; fixed part `CE_𝔫(P)^T`; stable locus cut in `DerivedCategory`. -/
def descendedComplex : PeriodicComplex n :=
  letI := movedModule π P
  let σ := (derivedInvariants (F := 0) (productPullback P)).1
  let D := (derivedInvariants (F := 0) (productPullback P)).2
  let c (m : invariantCochains (productPullback P)) :
    (productSpace S).cochainModule (productPullback P).carrier := ⟨m.1, m.2.1⟩
  { carrier := invariantCochains (productPullback P)
    scalarTower := isScalarTower_movedModule π P
    rep := invariantCochainsRep P
    rational := isRationalRep_invariantCochainsRep P
    rep_smul := fun h f m => Subtype.ext (funext fun T => funext fun z => by
      show (monomialWeight Unit T (scalingStrong n h) : ℂ) •
          (productPullback P).rep (strongIncl Unit n 1 (scalingStrong n h))
            (f.1 (movedTriple π (evaluationPoint (h, z))) • m.1 T _) =
        f.1 (h⁻¹ • movedTriple π z) • (monomialWeight Unit T (scalingStrong n h) : ℂ) •
          (productPullback P).rep (strongIncl Unit n 1 (scalingStrong n h)) (m.1 T _)
      rw [map_smul, smul_comm, movedTriple_evaluationPoint])
    sign :=
      { toFun := fun m => ⟨σ (c m), totalSign_mem m.2⟩
        map_add' := fun m m' => Subtype.ext (congrArg Subtype.val (σ.map_add (c m) (c m')) :)
        map_smul' := fun f m => Subtype.ext
          (congrArg Subtype.val (σ.map_smul (movedFunction π f) (c m)) :) }
    sign_sign := fun m => Subtype.ext (funext fun T => funext fun z => by
      show (-1 : ℂ) ^ T.card • P.sign ((-1 : ℂ) ^ T.card • P.sign (m.1 T z)) = m.1 T z
      rw [map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      exact P.sign_sign _)
    sign_rep := fun h m => Subtype.ext (totalSign_formRep (Q := productPullback P) _ _)
    differential :=
      { toFun := fun m => ⟨D (c m), total_mem m.2⟩
        map_add' := fun m m' => Subtype.ext (congrArg Subtype.val (D.map_add (c m) (c m')) :)
        map_smul' := fun f m => Subtype.ext
          (congrArg Subtype.val (D.map_smul (movedFunction π f) (c m)) :) }
    differential_differential := fun m => Subtype.ext
      (((productPullback P).total_total m.1 m.2.1).trans
        (funext fun _ => funext fun _ => zero_smul ℂ _))
    sign_differential := fun m => Subtype.ext
      (FurtherNotions.DerivedInvariants.totalSign_total (productPullback P) m.2.1)
    differential_rep := fun h m => Subtype.ext (total_actCochain P h m.2.1) }

end Complex

/-! ### The closure -/

section Closure

variable (n) in
/-- The map `((X, Y, v), Y') ↦ (X, Y, v)`. -/
abbrev restrictedTripleMap : TripleMap (restrictedSpace n) :=
  ⟨⟨RestrictedPoint.triple, fun _ _ => rfl⟩, fun _ => triple_mem_restrictedRing⟩

variable (P : MixedFactorization (restrictedSpace n) fun _ => 0)

/-- A factorization pulled back to the points `(b, ((X, Y, v), Y'))`. -/
abbrev elementPullback : MixedFactorization (closureSpace n) fun _ => 0 :=
  (forgetElement n).pullbackObj P

/-- The invariant cochains on the points `(b, ((X, Y, v), Y'))`. -/
abbrev invariantSections :
    Submodule ℂ (Finset (Root n 1) → (closureSpace n).Point → (elementPullback P).carrier) :=
  invariantCochains (elementPullback P)

instance instModuleInvariantSections : Module (FreeTriple.functions n) (invariantSections P) :=
  movedModule (restrictedTripleMap n) P

instance instIsScalarTowerInvariantSections :
    IsScalarTower ℂ (FreeTriple.functions n) (invariantSections P) :=
  isScalarTower_movedModule (restrictedTripleMap n) P

/-- The derived invariants of `B` in a factorization of zero on the points `((X, Y, v), Y')`, as
cochains on the points `(b, ((X, Y, v), Y'))`.

See more: oblomkov-rozansky-knot-homology-sheaves p.47; the derived quotient
See more: oblomkov-rozansky-knot-homology-sheaves p.21; the descent to the quotient by `B`
See more: oblomkov-rozansky-knot-homology-sheaves p.50; the push-forward along `Y'`
See more: oblomkov-rozansky-knot-homology-sheaves p.9; invariants of the diagonal copy
See more: oblomkov-rozansky-knot-homology-sheaves p.18; its use in the complex of a braid
See more: oblomkov-rozansky-knot-homology-sheaves p.38; the Chevalley–Eilenberg complex
Convention: p.47's derived quotient in p.9's setting, diagonal `B`, any factorization of zero (there the product): `CE_𝔫(·)^T` on `B×(X,Y,v,Y')`, pushed by `b • (X, Y, v)` (`Y'` as `π_y*`), outer `B` moving `b` only, so `∂ = 0`; `B`-fixed part `CE_𝔫(P)^T`; all triples, stable locus cut in `DerivedCategory`. -/
def invariantComplex : PeriodicComplex n :=
  { descendedComplex (restrictedTripleMap n) P with
    carrier := invariantSections P
    module := instModuleInvariantSections P }

/-- The representation on these cochains. -/
def invariantSectionsRep : Representation ℂ (EquivGroup Unit n 1) (invariantSections P) :=
  invariantCochainsRep P

/-- The point at which the action of an element evaluates such a cochain. -/
def actPoint (q : EquivGroup Unit n 1 × ClosurePoint n) : ClosurePoint n :=
  leftTranslate (q.1.2.1 0)⁻¹ ((scalingPart n q.1)⁻¹ • q.2)

end Closure

end OblomkovRozansky
