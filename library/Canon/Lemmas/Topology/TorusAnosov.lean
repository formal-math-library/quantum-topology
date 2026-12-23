/-
Homeomorphisms of the torus homotopic to a hyperbolic monomial map: no power is homotopic to the
identity, and no family of disjoint essential simple closed curves is preserved.
-/
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Topology.PermuteComponents
import Canon.Lemmas.Matrix.HyperbolicSL2
import Canon.Lemmas.Surface.Circle

/-!
# Anosov homeomorphisms of the torus

Let `A` be an integer two-by-two matrix of determinant one with `|tr A| > 2`, and let `g` be a
homeomorphism of the torus `Circle × Circle` homotopic to the monomial map of `A` (for instance
that map itself, such as Arnold's cat map for `A = !![2, 1; 1, 1]`).  Then

* no positive power of `g` is homotopic to the identity (`Torus.not_homotopic_pow_id`);
* `g` does not map onto itself any non-empty finite union of pairwise disjoint simple closed
  curves none of which is null-homotopic (`Torus.image_iUnion_range_ne`).

These are the two halves of the statement that the mapping class of `g` is pseudo-Anosov:
it is neither periodic nor reducible.
-/

open Topology Set

namespace Torus

/-- If a homeomorphism `g` of the torus is homotopic to the monomial map of `A`, then `g ^ m` is
homotopic to the monomial map of `A ^ m`. -/
theorem homotopic_pow {g : Circle × Circle ≃ₜ Circle × Circle} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (g : C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A)) (m : ℕ) :
    ((g ^ m : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap (A ^ m)) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, monomialMap_one]
    exact ContinuousMap.Homotopic.refl _
  | succ m ih =>
    rw [pow_succ, pow_succ, monomialMap_mul]
    exact ih.comp h

/-- No positive power of a homeomorphism of the torus homotopic to a hyperbolic monomial map is
homotopic to the identity. -/
theorem not_homotopic_pow_id {g : Circle × Circle ≃ₜ Circle × Circle}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = 1) (htr : 2 < |A.trace|)
    (h : (g : C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A)) {m : ℕ}
    (hm : 0 < m) :
    ¬ ((g ^ m : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id (Circle × Circle)) := by
  intro hid
  have h1 : (monomialMap (A ^ m)).Homotopic (monomialMap 1) := by
    rw [monomialMap_one]
    exact (homotopic_pow h m).symm.trans hid
  exact Matrix.pow_ne_one_of_two_lt_abs_trace A hdet htr hm (monomialMap_homotopic_iff.1 h1)

/-- A homeomorphism `g` of the torus homotopic to a hyperbolic monomial map does not map an
essential simple closed curve onto itself, nor does any positive power of `g`: if `γ` is an
embedding of the circle which is not null-homotopic, then `g ^ m` does not map the image of `γ`
onto itself. -/
theorem pow_image_range_ne {g : Circle × Circle ≃ₜ Circle × Circle}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = 1) (htr : 2 < |A.trace|)
    (h : (g : C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A))
    (γ : C(Circle, Circle × Circle)) (hγ : IsEmbedding γ) (hess : ¬ γ.Nullhomotopic) {m : ℕ}
    (hm : 0 < m) : (g ^ m : Circle × Circle ≃ₜ Circle × Circle) '' range γ ≠ range γ := by
  intro himg
  set G : Circle × Circle ≃ₜ Circle × Circle := g ^ m with hG
  -- `G ∘ γ` is another parametrisation of the same curve
  have hemb : IsEmbedding (G ∘ γ) := G.isEmbedding.comp hγ
  have hrange : range γ = range (G ∘ γ) := by rw [range_comp, himg]
  obtain ⟨s, hs⟩ := Circle.exists_homeomorph_of_range_eq hγ hemb hrange
  have hcomp : (G : C(Circle × Circle, Circle × Circle)).comp γ =
      γ.comp (s : C(Circle, Circle)) := by
    ext z : 1
    exact hs z
  have h1 : loopClass ((G : C(Circle × Circle, Circle × Circle)).comp γ) =
      (A ^ m).mulVec (loopClass γ) := loopClass_comp_of_homotopic (homotopic_pow h m) γ
  have h2 := loopClass_comp_homeomorph γ s
  rw [← hcomp, h1] at h2
  exact hess (loopClass_eq_zero_iff.1 (Matrix.eq_zero_of_pow_mulVec_eq A hdet htr hm h2))

/-- A homeomorphism of the torus homotopic to a hyperbolic monomial map preserves no non-empty
finite family of pairwise disjoint essential simple closed curves: if the `γ i` are embeddings of
the circle with pairwise disjoint images, none of them null-homotopic, then `g` does not map the
union of their images onto itself. -/
theorem image_iUnion_range_ne {g : Circle × Circle ≃ₜ Circle × Circle}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = 1) (htr : 2 < |A.trace|)
    (h : (g : C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A))
    {ι : Type*} [Finite ι] [Nonempty ι] (γ : ι → C(Circle, Circle × Circle))
    (hγ : ∀ i, IsEmbedding (γ i)) (hess : ∀ i, ¬ (γ i).Nullhomotopic)
    (hd : Pairwise (Function.onFun Disjoint fun i => range (γ i))) :
    g '' (⋃ i, range (γ i)) ≠ ⋃ i, range (γ i) := by
  intro himg
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨m, hm, hpow⟩ := Homeomorph.exists_pow_image_eq (c := fun i => range (γ i))
    (fun i => isCompact_range (γ i).continuous)
    (fun i => isConnected_range (γ i).continuous) hd g himg i₀
  exact pow_image_range_ne hdet htr h (γ i₀) (hγ i₀) (hess i₀) hm hpow

end Torus
