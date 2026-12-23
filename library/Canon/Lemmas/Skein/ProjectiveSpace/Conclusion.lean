/-
The skein module of a manifold with a basis of two classes, as a quadratic algebra.
-/
import Canon.Skein.Module
import Canon.Skein.Framing
import Canon.Skein.CableOf
import Canon.Manifold3.Heegaard
import Canon.Manifold3.SolidTorusCore
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# From a basis of two classes to the quadratic algebra

Let `K` be a framed knot of an oriented manifold and `K₂` a framed link of two parallel copies of
it.  Suppose that the classes of the empty link and of `K` form a basis of the Kauffman bracket
skein module and that the class of `K₂` is `c` times the class of the empty link.  Then the skein
module is, as a module, the algebra `R[α] / (α² - c)`, by an isomorphism which sends the class of
the empty link to `1`, the class of `K` to `α` and the class of `K₂` to `α²`.

## Main definitions and results

* `Skein.RP3.Conclusion o c R A`: there are such `K` and `K₂`, for the core `c` and the constant
  `A³ (A + A⁻¹) (A² + A⁻²)`.
* `Skein.RP3.exists_algEquiv_of_conclusion`: the algebra structure.
-/

open scoped Manifold ContDiff

universe u

namespace Skein.RP3

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The conclusion in a manifold: a framed knot `K` with the core `c` and a framed link `K₂` of
two parallel copies of it, such that the classes of `∅` and `K` are linearly independent and span
the skein module, and the class of `K₂` is `A³ (A + A⁻¹) (A² + A⁻²)` times the class of `∅`. -/
def Conclusion (o : Manifold.Orientation I M) (c : Set M) (R : Type*) [CommRing R] (A : Rˣ) :
    Prop :=
  ∃ K K₂ : FramedLink I M, K.IsFramingOf c ∧ K₂.IsCableOf 2 K ∧
    LinearIndependent R ![SkeinModule.mk o R A ∅, SkeinModule.mk o R A K] ∧
    Submodule.span R {SkeinModule.mk o R A ∅, SkeinModule.mk o R A K} = ⊤ ∧
    SkeinModule.mk o R A K₂ = ((A : R) ^ 3 * ((A : R) + ((A⁻¹ : Rˣ) : R)) *
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • SkeinModule.mk o R A ∅

/-- **From the basis to the algebra.**  If the classes of the empty link and of a framed knot `K`
form a basis of the skein module and the class of two parallel copies of `K` is `c₀` times the
class of the empty link, the skein module is the algebra `R[α] / (α² - c₀)`: a linear isomorphism
sends the class of the empty link to `1`, the class of `K` to `α` and the class of the two
parallel copies to `α²`. -/
theorem exists_linearEquiv_adjoinRoot (o : Manifold.Orientation I M) (R : Type u) [CommRing R]
    (A : Rˣ) (c₀ : R) {K K₂ : FramedLink I M}
    (hli : LinearIndependent R ![SkeinModule.mk o R A ∅, SkeinModule.mk o R A K])
    (hsp : Submodule.span R {SkeinModule.mk o R A ∅, SkeinModule.mk o R A K} = ⊤)
    (hrel : SkeinModule.mk o R A K₂ = c₀ • SkeinModule.mk o R A ∅) :
    ∃ e : SkeinModule o R A ≃ₗ[R] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C c₀),
      e (SkeinModule.mk o R A ∅) = 1 ∧
      e (SkeinModule.mk o R A K) = AdjoinRoot.root _ ∧
      e (SkeinModule.mk o R A K₂) = AdjoinRoot.root _ ^ 2 := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (SkeinModule o R A) := Module.subsingleton R _
    have : Subsingleton (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C c₀)) :=
      Module.subsingleton R _
    exact ⟨LinearEquiv.ofSubsingleton _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  set f : Polynomial R := Polynomial.X ^ 2 - Polynomial.C c₀ with hf
  have hmonic : f.Monic := Polynomial.monic_X_pow_sub_C c₀ two_ne_zero
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hspan : ⊤ ≤ Submodule.span R
      (Set.range ![SkeinModule.mk o R A ∅, SkeinModule.mk o R A K]) := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, hsp]
  set b := Module.Basis.mk hli hspan with hb
  set pb := AdjoinRoot.powerBasis' hmonic with hpb
  have hdim : pb.dim = 2 := by rw [hpb, AdjoinRoot.powerBasis'_dim, hdeg]
  set e := b.equiv pb.basis (finCongr hdim.symm) with he
  have hgen : pb.gen = AdjoinRoot.root f := by rw [hpb, AdjoinRoot.powerBasis'_gen]
  have h0 : e (SkeinModule.mk o R A ∅) = 1 := by
    have h := b.equiv_apply (b' := pb.basis) 0 (finCongr hdim.symm)
    rw [hb, Module.Basis.mk_apply] at h
    rw [he, hb]
    simpa [PowerBasis.basis_eq_pow] using h
  have h1 : e (SkeinModule.mk o R A K) = AdjoinRoot.root f := by
    have h := b.equiv_apply (b' := pb.basis) 1 (finCongr hdim.symm)
    rw [hb, Module.Basis.mk_apply] at h
    rw [he, hb]
    simpa [PowerBasis.basis_eq_pow, hgen] using h
  refine ⟨e, h0, h1, ?_⟩
  rw [hrel, map_smul, h0]
  have hroot : AdjoinRoot.root f ^ 2 - AdjoinRoot.of f c₀ = 0 := by
    have h := AdjoinRoot.eval₂_root f
    rw [hf] at h
    simpa [Polynomial.eval₂_sub, Polynomial.eval₂_pow] using h
  rw [sub_eq_zero] at hroot
  rw [hroot, Algebra.smul_def, mul_one]
  rfl

/-- **The algebra structure from the conclusion.**  The statement of the theorem on the skein
algebra of `L(2, 1)` for a manifold with a Heegaard splitting of genus one, a core of its first
solid torus and the conclusion `Skein.RP3.Conclusion` for this core. -/
theorem exists_algEquiv_of_conclusion (o : Manifold.Orientation I M) {V₁ V₂ c : Set M}
    (hH : Manifold3.IsHeegaardSplitting 1 V₁ V₂) (hc : Manifold3.IsSolidTorusCore V₁ c)
    (R : Type u) [CommRing R] (A : Rˣ) (h : Conclusion o c R A) :
    ∃ (V : Type u) (_ : Ring V) (_ : Algebra R V) (e : SkeinModule o R A ≃ₗ[R] V),
      e (SkeinModule.mk o R A ∅) = 1 ∧
      ∃ φ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C
            ((A : R) ^ 3 * ((A : R) + ((A⁻¹ : Rˣ) : R)) *
              ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))) ≃ₐ[R] V,
        ∃ (V₁ V₂ c : Set M) (K K₂ : FramedLink I M),
          Manifold3.IsHeegaardSplitting 1 V₁ V₂ ∧ Manifold3.IsSolidTorusCore V₁ c ∧
          K.IsFramingOf c ∧ K₂.IsCableOf 2 K ∧
          φ (AdjoinRoot.root _) = e (SkeinModule.mk o R A K) ∧
          φ (AdjoinRoot.root _ ^ 2) = e (SkeinModule.mk o R A K₂) := by
  obtain ⟨K, K₂, hK, hK₂, hli, hsp, hrel⟩ := h
  obtain ⟨e, h0, h1, h2⟩ := exists_linearEquiv_adjoinRoot o R A _ hli hsp hrel
  exact ⟨_, inferInstance, inferInstance, e, h0, AlgEquiv.refl, V₁, V₂, c, K, K₂, hH, hc, hK, hK₂,
    h1.symm, h2.symm⟩

end Skein.RP3
