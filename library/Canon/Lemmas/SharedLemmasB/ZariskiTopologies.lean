/-
The Zariski topologies of the library are one topology.
-/
import Canon.AffineVariety.Zariski
import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.LinearAlgebraicGroup.Basic
import Canon.RingTheory.CharacterZariski
import Mathlib.CategoryTheory.Yoneda
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# The Zariski topologies agree

The Zariski topology of affine space, whose closed sets are the sets of common zeros of
polynomials, is compared with three others:

* the topology on the characters of an algebra, taken for the polynomial algebra;
* the topology on the points of a functor on algebras, taken for the functor that the polynomial
  algebra represents;
* the topology on a group of invertible matrices given by its regular functions.

The first two are the topology of affine space, and the third is its subspace topology for the
coordinates given by the matrix entries.

## Main results

* `SharedLemmasB.Zariski.zariskiTopology_eq_induced`: the coordinates of the characters of an algebra
  with given generators.
* `SharedLemmasB.Zariski.isHomeomorph_aeval`: points of affine space and characters of the polynomial
  algebra.
* `SharedLemmasB.Zariski.zariskiTopologyPoints_coyoneda`: the points of a functor represented by an
  algebra are the characters of the algebra, with the same topology.
* `SharedLemmasB.Zariski.induced_zariskiTopologyPoints`: points of affine space as a functor.
* `SharedLemmasB.Zariski.zariskiTopology_generalLinear`: invertible matrices.
-/

open Topology CategoryTheory

namespace SharedLemmasB.Zariski

universe u

section Characters

variable {k : Type*} [Field k]

/-- The closed sets of characters of an algebra are cut out by elements of the algebra. -/
theorem isClosed_characters_iff {A : Type*} [CommRing A] [Algebra k A] (Z : Set (A →ₐ[k] k)) :
    IsClosed[AlgHom.zariskiTopology k A] Z ↔ ∃ S : Set A, Z = {φ | ∀ a ∈ S, φ a = 0} := by
  have key (S : Set A) : {φ : A →ₐ[k] k | ∀ a ∈ S, φ a = 0} =
      AlgHom.kerMaximal k A ⁻¹' (MaximalSpectrum.toPrimeSpectrum ⁻¹' PrimeSpectrum.zeroLocus S) :=
    rfl
  rw [@isClosed_induced_iff _ _ MaximalSpectrum.zariskiTopology]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨W, hW, rfl⟩ := isClosed_induced_iff.1 hY
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus W).1 hW
    exact ⟨S, (key S).symm⟩
  · rintro ⟨S, rfl⟩
    exact ⟨_, isClosed_induced_iff.2 ⟨_, PrimeSpectrum.isClosed_zeroLocus S, rfl⟩, (key S).symm⟩

/-- **The characters of an algebra with generators `a i` carry the topology of their coordinates**,
as a subspace of affine space. -/
theorem zariskiTopology_eq_induced {A σ : Type*} [CommRing A] [Algebra k A] (a : σ → A)
    (ha : Algebra.adjoin k (Set.range a) = ⊤) : AlgHom.zariskiTopology k A =
      (AffineVariety.zariskiTopology k σ).induced fun φ i => φ (a i) := by
  have key (φ : A →ₐ[k] k) (p : MvPolynomial σ k) :
      MvPolynomial.eval (fun i => φ (a i)) p = φ (MvPolynomial.aeval a p) := by
    rw [← MvPolynomial.aeval_eq_eval]
    exact (congr($(MvPolynomial.comp_aeval a φ) p)).symm
  let _ := AffineVariety.zariskiTopology k σ
  refine TopologicalSpace.ext_isClosed fun V => ?_
  rw [isClosed_characters_iff, isClosed_induced_iff]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨{x | ∀ p ∈ MvPolynomial.aeval a ⁻¹' s, MvPolynomial.eval x p = 0},
      (AffineVariety.isClosed_iff_isAlgebraicSet _).2 ⟨_, rfl⟩, Set.ext fun φ => ?_⟩
    refine ⟨fun h b hb => ?_, fun h p hp => (key φ p).trans (h _ hp)⟩
    obtain ⟨p, rfl⟩ : b ∈ (MvPolynomial.aeval a : MvPolynomial σ k →ₐ[k] A).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, ha]
      exact Algebra.mem_top
    exact (key φ p).symm.trans (h p hb)
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := (AffineVariety.isClosed_iff_isAlgebraicSet t).1 ht
    refine ⟨MvPolynomial.aeval a '' s, Set.ext fun φ => ?_⟩
    simp [key]

/-- The Zariski topology of affine space is pulled back from the one on the characters of the
polynomial algebra. -/
theorem induced_aeval (σ : Type*) :
    (AlgHom.zariskiTopology k (MvPolynomial σ k)).induced
      (fun x : σ → k => MvPolynomial.aeval x) = AffineVariety.zariskiTopology k σ := by
  rw [zariskiTopology_eq_induced MvPolynomial.X MvPolynomial.adjoin_range_X, induced_compose]
  exact (congrArg (TopologicalSpace.induced · _)
    (funext fun x => funext fun i => MvPolynomial.aeval_X x i)).trans
      (@induced_id _ (AffineVariety.zariskiTopology k σ))

/-- **Affine space and characters.** Evaluation of polynomials is a homeomorphism from affine space
to the characters of the polynomial algebra, for the two Zariski topologies. -/
theorem isHomeomorph_aeval (σ : Type*) :
    @IsHomeomorph _ _ (AffineVariety.zariskiTopology k σ)
      (AlgHom.zariskiTopology k (MvPolynomial σ k)) (fun x : σ → k => MvPolynomial.aeval x) := by
  let _ := AffineVariety.zariskiTopology k σ
  let _ := AlgHom.zariskiTopology k (MvPolynomial σ k)
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨⟨(induced_aeval σ).symm⟩, fun x y h => ?_⟩,
    fun φ => ⟨fun i => φ (MvPolynomial.X i), ?_⟩⟩
  · funext i
    simpa using DFunLike.congr_fun h (MvPolynomial.X i)
  · exact MvPolynomial.algHom_ext fun i => by simp

end Characters

section Points

variable {k : Type u} [Field k]

/-- **Representable functors.** On the points of the functor represented by an algebra, which are
its characters, the Zariski topology given by closed subfunctors is that of the characters. -/
theorem zariskiTopologyPoints_coyoneda (A : CommAlgCat.{u} k) :
    AlgebraicGeometry.zariskiTopologyPoints (coyoneda.obj (Opposite.op A)) =
      (AlgHom.zariskiTopology k A).induced (fun f : A ⟶ CommAlgCat.of k k => f.hom) := by
  refine TopologicalSpace.ext_isClosed fun Z => ?_
  rw [AlgebraicGeometry.isClosed_zariskiTopologyPoints_iff,
    @isClosed_induced_iff _ _ (AlgHom.zariskiTopology k A)]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨I, hI⟩ := hY A (𝟙 A)
    refine ⟨_, (isClosed_characters_iff _).2 ⟨I, rfl⟩, Set.ext fun f => ?_⟩
    refine Iff.trans ?_ ((hI (CommAlgCat.of k k) f).symm.trans ?_)
    · exact Iff.rfl
    · exact iff_of_eq (congrArg (· ∈ Y.obj (CommAlgCat.of k k)) (Category.id_comp f))
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨S, rfl⟩ := (isClosed_characters_iff Y).1 hY
    refine ⟨{ obj := fun R => {f : A ⟶ R | ∀ a ∈ S, f.hom a = 0}
              map := fun {R T} φ f hf a ha => ?_ },
      fun R f => ⟨Ideal.span (f.hom '' S), fun T φ => ?_⟩, rfl⟩
    · change φ.hom (f.hom a) = 0
      rw [hf a ha, map_zero]
    · change (∀ a ∈ S, φ.hom (f.hom a) = 0) ↔ ∀ b ∈ Ideal.span (f.hom '' S), φ.hom b = 0
      refine ⟨fun h b hb => ?_, fun h a ha => h _ (Ideal.subset_span ⟨a, ha, rfl⟩)⟩
      have : Ideal.span (f.hom '' S) ≤ RingHom.ker φ.hom :=
        Ideal.span_le.2 fun _ ⟨a, ha, e⟩ => e ▸ h a ha
      exact this hb

/-- **Affine space as a functor.** The Zariski topology of affine space is that of the points of the
functor represented by the polynomial algebra. -/
theorem induced_zariskiTopologyPoints (σ : Type u) :
    (AlgebraicGeometry.zariskiTopologyPoints
      (coyoneda.obj (Opposite.op (CommAlgCat.of k (MvPolynomial σ k))))).induced
        (fun x : σ → k => CommAlgCat.ofHom (MvPolynomial.aeval x)) =
      AffineVariety.zariskiTopology k σ := by
  rw [zariskiTopologyPoints_coyoneda, induced_compose]
  exact induced_aeval σ

end Points

section GeneralLinear

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K] [Infinite K]

/-- A regular function on a group of invertible matrices is a polynomial in the entries divided by a
power of the determinant. -/
theorem exists_polynomial_of_mem_regularFunctions {f : GL n K → K}
    (hf : f ∈ LinearAlgebraicGroup.regularFunctions n K) :
    ∃ (m : ℕ) (p : MvPolynomial (n × n) K), ∀ g : GL n K,
      f g * (g : Matrix n n K).det ^ m =
        MvPolynomial.eval (fun i : n × n => (g : Matrix n n K) i.1 i.2) p := by
  have hdet (g : GL n K) : MvPolynomial.eval (fun i : n × n => (g : Matrix n n K) i.1 i.2)
      (Matrix.mvPolynomialX n n K).det = (g : Matrix n n K).det := by
    rw [RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval]
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨i, rfl⟩ | rfl
    · exact ⟨0, MvPolynomial.X i, fun g => by simp⟩
    · refine ⟨1, 1, fun g => ?_⟩
      rw [pow_one, map_one, inv_mul_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero g)]
  | algebraMap c => exact ⟨0, MvPolynomial.C c, fun g => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨m, p, hp⟩ := h
    obtain ⟨m', p', hp'⟩ := h'
    refine ⟨m + m', p * (Matrix.mvPolynomialX n n K).det ^ m' +
      p' * (Matrix.mvPolynomialX n n K).det ^ m, fun g => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hdet, ← hp, ← hp', Pi.add_apply]
    ring
  | mul f f' _ _ h h' =>
    obtain ⟨m, p, hp⟩ := h
    obtain ⟨m', p', hp'⟩ := h'
    refine ⟨m + m', p * p', fun g => ?_⟩
    rw [map_mul, ← hp, ← hp', Pi.mul_apply]
    ring

/-- **Invertible matrices.** The Zariski topology of a group of invertible matrices, given by its
regular functions, is the subspace topology of the affine space of all matrices. -/
theorem zariskiTopology_generalLinear :
    LinearAlgebraicGroup.zariskiTopology n K = (AffineVariety.zariskiTopology K (n × n)).induced
      (fun (g : GL n K) (i : n × n) => (g : Matrix n n K) i.1 i.2) := by
  refine TopologicalSpace.ext_isClosed fun Z => ?_
  rw [LinearAlgebraicGroup.zariskiTopology, AlgebraicSet.isClosed_iff,
    @isClosed_induced_iff _ _ (AffineVariety.zariskiTopology K (n × n))]
  constructor
  · rintro ⟨S, rfl⟩
    choose m p hp using fun f : LinearAlgebraicGroup.regularFunctions n K =>
      exists_polynomial_of_mem_regularFunctions f.2
    refine ⟨{x | ∀ q ∈ p '' S, MvPolynomial.eval x q = 0},
      (AffineVariety.isClosed_iff_isAlgebraicSet _).2 ⟨_, rfl⟩, Set.ext fun g => ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image, AlgebraicSet.zeroLocus,
      ← hp, mul_eq_zero, pow_eq_zero_iff', Matrix.GeneralLinearGroup.det_ne_zero g, false_and,
      or_false]
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨S, rfl⟩ := (AffineVariety.isClosed_iff_isAlgebraicSet Y).1 hY
    let c (i : n × n) : LinearAlgebraicGroup.regularFunctions n K :=
      ⟨fun g => (g : Matrix n n K) i.1 i.2, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩
    have hc (q : MvPolynomial (n × n) K) (g : GL n K) :
        ((MvPolynomial.aeval c q : LinearAlgebraicGroup.regularFunctions n K) : GL n K → K) g =
          MvPolynomial.eval (fun i : n × n => (g : Matrix n n K) i.1 i.2) q :=
      DFunLike.congr_fun (MvPolynomial.comp_aeval c ((Pi.evalAlgHom K (fun _ : GL n K => K) g).comp
        (LinearAlgebraicGroup.regularFunctions n K).val)) q
    refine ⟨MvPolynomial.aeval c '' S, Set.ext fun g => ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image, AlgebraicSet.zeroLocus,
      hc]

end GeneralLinear

end SharedLemmasB.Zariski
