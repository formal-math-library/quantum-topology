/-
The unions of two manifolds along their boundary are the manifolds obtained by gluing.
-/
import Canon.Lemmas.UniversalPairing.WellDefined

/-!
# The closed manifold obtained by gluing

Let `A` and `B` be compact oriented manifolds with the same boundary `S`.  Gluing `A` to the reverse
of `B` along `S` gives a closed oriented manifold, whose space is the quotient of the disjoint
union, and the unions of `A` and `B` along `S` are the manifolds diffeomorphic to it.

## Main results

* `BordismB.SigmaManifold.IsUnion.iff_diffeomorphic`: a union is determined up to a diffeomorphism.
* `BordismB.SigmaManifold.exists_isUnion_iff_diffeomorphic`: the manifold obtained by gluing.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SigmaManifold

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S}
  {X X' : ClosedOrientedManifold (m + 1)}

/-- The unions of two manifolds along their boundary form one class of diffeomorphic manifolds. -/
theorem IsUnion.iff_diffeomorphic (h : A.IsUnion B X) :
    A.IsUnion B X' ↔ X.orientation.Diffeomorphic X'.orientation := by
  refine ⟨h.diffeomorphic_of_equiv ((equiv_equivalence S).refl A) ((equiv_equivalence S).refl B),
    fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨a, b, i, j, ha, hb, hi, hj, hi', hj', hr, hij, hio, hjo, hab⟩ := h
  have hd := f.mdifferentiable (by simp)
  refine ⟨a, b, f ∘ i, f ∘ j, ha, hb, f.contMDiff.comp hi, f.contMDiff.comp hj,
    f.injective.comp hi', f.injective.comp hj', ?_, fun x y => f.injective.eq_iff.trans (hij x y),
    fun x => .comp (hf _) (hio x) (hd _) (hi.mdifferentiable (by simp) x),
    fun x => .comp (Manifold.Orientation.preserves_neg_neg_iff.2 hf _) (hjo x) (hd _)
      (hj.mdifferentiable (by simp) x), fun p => ?_⟩
  · rw [range_comp, range_comp, ← image_union, hr, image_univ]
    exact f.surjective.range_eq
  · rw [show unionBicollar a b (f ∘ i) (f ∘ j) = f ∘ unionBicollar a b i j from
      funext fun q => (apply_ite f _ _ _).symm]
    exact .comp (𝓡 (m + 1)) X'.carrier (hab p) (f.isLocalDiffeomorph _)

/-- **The closed manifold obtained by gluing** `A` to the reverse of `B` along `S`.  Its space is
the quotient of the disjoint union that identifies the two points of `A` and `B` that come from one
point of `S`, with a smooth structure for which the two inclusions are smooth.  The unions of `A`
and `B` along `S` are the manifolds diffeomorphic to it. -/
theorem exists_isUnion_iff_diffeomorphic (A B : SigmaManifold S) :
    ∃ (X : ClosedOrientedManifold (m + 1)) (i : A.carrier → X.carrier) (j : B.carrier → X.carrier),
      IsQuotientMap (Sum.elim i j) ∧ Injective i ∧ Injective j ∧
        ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i ∧ ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j ∧
        (∀ x y, i x = j y ↔ ∃ p, x = A.boundaryMap p ∧ y = B.boundaryMap p) ∧
        A.orientation.Preserves X.orientation i ∧ B.orientation.Reverses X.orientation j ∧
        ∀ X', A.IsUnion B X' ↔ X.orientation.Diffeomorphic X'.orientation := by
  obtain ⟨X, h⟩ := A.exists_isUnion B
  have h' := h
  obtain ⟨a, b, i, j, -, -, hi, hj, hi', hj', hr, hij, hio, hjo, -⟩ := h
  refine ⟨X, i, j, .of_surjective_continuous ?_ (hi.continuous.sumElim hj.continuous), hi', hj',
    hi, hj, hij, hio, hjo, fun X' => h'.iff_diffeomorphic⟩
  rw [← range_eq_univ, Sum.elim_range, hr]

end BordismB.SigmaManifold
