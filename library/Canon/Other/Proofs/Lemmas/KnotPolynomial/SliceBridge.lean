import Canon.Other.Proofs.Lemmas.KnotPolynomial.SliceSequence
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwistedRationalHomology

/-!
# The Alexander polynomial on the boundary of a slice disc complement

For a space with an integral cocycle and an embedded path-connected space carrying a loop of value
one, the Alexander polynomial of the embedded space, its variable inverted if need be, is up to a
unit the polynomial of `T` on the rational twisted homology of the image in degree one.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

namespace EdgeTwist

variable {X : Type} [TopologicalSpace X] {φ : SingularSimplex X 1 → ℤ}
  (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0)
  {N : Type} [TopologicalSpace N] {f : C(N, X)}

/-- The homology of an embedded space and of its image, as pairs with the empty set. -/
def comapRangeEquiv {R : Type} [CommRing R] (θ : EdgeTwist X R) (hf : Topology.IsEmbedding f)
    (k : ℕ) : (θ.comap f).PairHomology Set.univ ∅ k ≃ₗ[R] θ.PairHomology (Set.range f) ∅ k :=
  ((θ.comap f).homologyEquivEmpty Set.univ k).symm.trans
    ((LinearEquiv.ofBijective _ (θ.comapRangeMap_bijective hf k)).trans
      (θ.homologyEquivEmpty (Set.range f) k))

/-- Pulled back, the integral twist with rational coefficients is the rational one. -/
lemma comap_mapRing_laurentTwist :
    ((EdgeTwist.ofCocycle (laurentTUnit ℤ) φ hφ).comap f).mapRing laurentIntToRat =
      (laurentTwist hφ).comap f :=
  eq_of_val_eq fun σ ↦ Units.ext <| by
    show laurentIntToRat ((laurentTUnit ℤ ^ φ (f.comp σ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((laurentTUnit ℚ ^ φ (f.comp σ) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹])
    rw [val_laurentTUnit_zpow, val_laurentTUnit_zpow, laurentIntToRat_T]

/-- The Alexander polynomial of an embedded space with a loop of value one, or that with the
variable inverted, has value `±1` at `1` and is up to a unit the polynomial of `T` on the rational
twisted homology of the image in degree one. -/
theorem exists_associated_actCharpoly_range [PathConnectedSpace N] (hf : Topology.IsEmbedding f)
    (hfin : Module.Finite ℤ[T;T⁻¹]
      ((EdgeTwist.ofCocycle (laurentTUnit ℤ) φ hφ).Homology (Set.range f) 1))
    {x₀ : N} {t : FundamentalGroup N x₀} (ht : Subgroup.zpowers (Abelianization.of t) = ⊤)
    {p : Path x₀ x₀} (hp : φ (f.comp (Hurewicz.pathSimplex p)) = 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsGroupAlexanderPolynomial t Δ) :
    ∃ Δ' : ℤ[T;T⁻¹], (Δ' = Δ ∨ Δ' = LaurentPolynomial.invert Δ) ∧
      IsUnit (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ') ∧
      ∀ [Module.Finite ℚ ((laurentTwist hφ).PairHomology (Set.range f) ∅ 1)],
        Associated (laurentIntToRat Δ') (actCharpoly ℚ[T;T⁻¹]
          ((laurentTwist hφ).PairHomology (Set.range f) ∅ 1) (LaurentPolynomial.T 1)) := by
  let θ := EdgeTwist.ofCocycle (laurentTUnit ℤ) φ hφ
  let e : (θ.comap f).Exponent :=
    ⟨fun σ ↦ φ (f.comp σ), fun σ ↦ val_laurentTUnit_zpow ℤ _⟩
  have : Module.Finite ℤ[T;T⁻¹] ((θ.comap f).PairHomology Set.univ ∅ 1) :=
    have := Module.Finite.equiv (θ.homologyEquivEmpty (Set.range f) 1)
    Module.Finite.equiv (θ.comapRangeEquiv hf 1).symm
  have key := e.finite_and_associated_charpoly_rat ht
    (g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) hp hΔ
  rw [comap_mapRing_laurentTwist hφ] at key
  obtain ⟨h, Δ', hΔ', h1, hassoc⟩ := key
  refine ⟨Δ', hΔ', h1, ?_⟩
  intro hrange
  rw [← actCharpoly_congr ((laurentTwist hφ).comapRangeEquiv hf 1)]
  exact hassoc

end EdgeTwist

end Canon

end
