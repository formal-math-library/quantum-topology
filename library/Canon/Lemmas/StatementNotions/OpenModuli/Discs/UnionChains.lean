/-
Chains of filling systems of unions of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Feeding
import Canon.Lemmas.StatementNotions.OpenModuli.ProductCells

/-!
# Chains of filling systems of unions

The union of two surfaces with chains of filling systems is a surface with the product of the
chains, up to sign.

## Main results

* `StatementNotions.OpenModuli.FlaggedFamily.union_chains`: the product.
-/

open CategoryTheory Simplicial ChainFactorization Opposite Set

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

variable {L : Type u} {T : OrientationTheory L} {α α' β β' : OpenBoundary L} {P Q R : Type}
  [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- A monotone map of pairs in a higher universe. -/
def uliftPair (f : P × Q →o R) : ULift.{u} P × ULift.{u} Q →o ULift.{u} R where
  toFun p := ⟨f (p.1.down, p.2.down)⟩
  monotone' _ _ h := f.monotone h

namespace FlaggedFamily

variable {x : FlaggedFamily T α.1 α'.1 0 P} {y : FlaggedFamily T β.1 β'.1 0 Q}
  {z : FlaggedFamily T (α.union β).1 (α'.union β').1 0 R} {i j}
  (h : SurfaceFamily.IsUnion x.surface y.surface z.surface i j)
  (ho : T.Glues j i y.orientation x.orientation z.orientation) {f : P × Q →o R}
  (hf : ∀ p q, z.flag (f (p, q)) = h.left.isEmbeddingFamily.arcs '' x.flag p ∪
    h.right.isEmbeddingFamily.arcs '' y.flag q)

include ho hf

/-- The simplices of filling systems on a union of surfaces. -/
theorem union_simplex {n : ℕ} (A : (nerve (ULift.{u} P)) _⦋n⦌) (B : (nerve (ULift.{u} Q)) _⦋n⦌) :
    ((fillingFlags T).union α α' β β').toFun n (x.simplex A) (y.simplex B) =
      z.simplex ((nervePairing (uliftPair.{u} f)).toFun n A B) := by
  refine union_flagClass (i := fun b => i (ExtendedSimplex.map id b))
    (j := fun b => j (ExtendedSimplex.map id b)) ⟨h.comap id, T.glues_comap_union id h ho,
      fun k => ?_⟩
  refine (hf _ _).trans ?_
  rw [← h.left.isEmbeddingFamily.arcs_comap id, ← h.right.isEmbeddingFamily.arcs_comap id]
  rfl

/-- **Chains of filling systems on a union of surfaces.** -/
theorem union_chains (K : Type u) [Field K] (d : ℤ) {m : ℤ}
    (c : (ofSSet (nerve (ULift.{u} P))).Chains K 0) {c' : (ofSSet (nerve (ULift.{u} Q))).Chains K 0}
    (hc' : c' ∈ (ofSSet (nerve (ULift.{u} Q))).ofDegree K 0 m) :
    ((fillingFlags T).union α α' β β').cross K d (x.chains K d c) (y.chains K d c') =
      (((d * T.degree x.surface * m).negOnePow : ℤ) : K) •
        z.chains K d ((nervePairing (uliftPair.{u} f)).cross K 0 c c') := by
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_ofDegree
    (((fillingFlags T).union α α' β β').cross K d (x.chains K d c) ∘ₗ y.chains K d -
      (((d * T.degree x.surface * m).negOnePow : ℤ) : K) •
        (z.chains K d ∘ₗ (nervePairing (uliftPair.{u} f)).cross K 0 c)) ⊥ (fun q B hB => ?_) hc'))
  obtain rfl : (q : ℤ) = m := by simpa using hB
  refine (Submodule.mem_bot K).2 (sub_eq_zero.2 (LinearMap.congr_fun
    (f := (((fillingFlags T).union α α' β β').cross K d).flip (y.chains K d (chain K 0 B)) ∘ₗ
      x.chains K d) (g := (((d * T.degree x.surface * q).negOnePow : ℤ) : K) • (z.chains K d ∘ₗ
        ((nervePairing (uliftPair.{u} f)).cross K 0).flip (chain K 0 B)))
          (chains_ext fun {p} A => ?_) c))
  have hS (S : Finset ℕ) : ((fillingFlags T).union α α' β β').term (p + q) (x.simplex A)
      (y.simplex B) S = z.simplex ((nervePairing (uliftPair.{u} f)).term (p + q) A B S) :=
    (congrArg₂ _ (x.map_simplex _ A) (y.map_simplex _ B)).trans (union_simplex h ho hf _ _)
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply]
  rw [chains_chain, chains_chain, OrientedPairing.cross_chain, OrientedPairing.cross_chain,
    OrientedPairing.shuffle, OrientedPairing.shuffle, map_smul, map_sum]
  simp only [map_smul, chains_chain, hS]
  rw [show ((fillingFlags T).hom α α').degree (x.simplex A) = T.degree x.surface from
    (degree_flagClass (x.pull id (nerveHom A))).trans (T.degree_comap _ _), zero_mul, zero_mul,
    Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]

end FlaggedFamily

end StatementNotions.OpenModuli
