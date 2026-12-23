import Canon.Other.Proofs.Lemmas.Knot.Concordance.SliceComplement
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SliceSequence
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.CocycleMonodromy
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.FlatBox
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.RationalDuality

/-!
# Duality on the complement of a slice disc over `ℚ[X]/G`

Let `D` be a closed set with flat boxes in a compact Hausdorff space `X` and `φ` an integral
cocycle on its complement whose sums on small loops around `D` are `±1`. For a monic palindromic
`G` with `G(0)` and `G(1)` nonzero, the twist by the root of `G` is carried to its inverse by the
involution of `ℚ[X]/G`, so a chain that caps isomorphically gives the duality that the sequence of
the pair needs, and duality inside the boundary set kills its homology in the top degree.

## Main results

* `Canon.laurentTwist_associated_charpoly`
* `Canon.laurentTwist_subsingleton_homology`
* `Canon.laurentTwist_subsingleton_homology_trace`
-/

noncomputable section

open Set Topology Polynomial Module
open scoped LaurentPolynomial

namespace Canon

namespace LaurentQuotient

variable {G : ℚ[X]}

/-- Inverting the root, as an automorphism of `ℚ[X]/G`. -/
def conjAlgEquiv (h0 : G.coeff 0 ≠ 0) (hrev : G.reverse = G) :
    AdjoinRoot G ≃ₐ[ℚ] AdjoinRoot G :=
  AlgEquiv.ofAlgHom (conjAlgHom h0 hrev) (conjAlgHom h0 hrev)
    (AlgHom.ext (conjAlgHom_conjAlgHom h0 hrev)) (AlgHom.ext (conjAlgHom_conjAlgHom h0 hrev))

end LaurentQuotient

open LaurentQuotient EdgeTwist

section Twist

variable {Z : Type} [TopologicalSpace Z] {φ : SingularSimplex Z 1 → ℤ}
  (hφ : (EdgeTwist.trivial Z ℤ).coboundary 1 φ = 0) {G : ℚ[X]}

/-- Read in `ℚ[X]/G` the twist by `T` is the twist by the root. -/
lemma laurentTwist_mapRing (h0 : G.coeff 0 ≠ 0) :
    (laurentTwist hφ).mapRing (ofLaurent h0) = EdgeTwist.ofCocycle (rootUnit h0) φ hφ := by
  rw [laurentTwist, ofCocycle_mapRing]
  congr 1
  refine Units.ext ?_
  show ofLaurent h0 (laurentTUnit ℚ : ℚ[T;T⁻¹]ˣ) = _
  rw [laurentTUnit, IsUnit.unit_spec, ofLaurent_T, zpow_one]

/-- The involution of `ℚ[X]/G` carries the twist by the root to its inverse. -/
lemma ofCocycle_rootUnit_mapRing_conj (h0 : G.coeff 0 ≠ 0) (hrev : G.reverse = G) :
    (EdgeTwist.ofCocycle (rootUnit h0) φ hφ).mapRing ↑(conjAlgEquiv h0 hrev) =
      (EdgeTwist.ofCocycle (rootUnit h0) φ hφ).inv := by
  rw [ofCocycle_mapRing, ofCocycle_inv]
  congr 1
  exact Units.ext (conjAlgHom_rootUnit h0 hrev)

/-- A path-connected set with a loop of value one has no homology of degree zero over a quotient
in which `G(1) ≠ 0`. -/
theorem laurentTwist_subsingleton_homology_zero {A : Set Z} (hA : IsPathConnected A) {x₀ : Z}
    {γ : SingularSimplex Z 1} (hγ : Set.range γ ⊆ A) (hs : γ (simplexVertex 0) = x₀)
    (ht : γ (simplexVertex 1) = x₀) (hφγ : φ γ = 1) (h0 : G.coeff 0 ≠ 0) (h1 : G.eval 1 ≠ 0) :
    Subsingleton (((laurentTwist hφ).mapRing (ofLaurent h0)).Homology A 0) := by
  refine subsingleton_of_forall_eq 0 fun y ↦
    (((laurentTwist hφ).mapRing (ofLaurent h0)).homologyEquivEmpty A 0).injective ?_
  obtain ⟨z', hz'⟩ := (laurentTwist hφ).changeRing_surjective_zero (A := A) (B := ∅)
    (ofLaurent_surjective h0) (((laurentTwist hφ).mapRing (ofLaurent h0)).homologyEquivEmpty A 0 y)
  obtain ⟨z, rfl⟩ := ((laurentTwist hφ).homologyEquivEmpty A 0).surjective z'
  have e : toLaurent G • ((LaurentPolynomial.C (G.eval 1)⁻¹ : ℚ[T;T⁻¹]) • z) = z := by
    rw [smul_eq_evalOne_smul hφ hA hγ hs ht hφγ (toLaurent G), evalOne_toLaurent, smul_smul,
      ← map_mul, mul_inv_cancel₀ h1, map_one, one_smul]
  rw [← hz', ← e, map_smul, map_smulₛₗ, ofLaurent_toLaurent, AdjoinRoot.mk_self, zero_smul,
    map_zero]

end Twist

section Slice

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {D B : Set X} {n : ℕ}
  {φ : SingularSimplex ↥Dᶜ 1 → ℤ}
  (hφ : (EdgeTwist.trivial ↥Dᶜ ℤ).coboundary 1 φ = 0) {G : ℚ[X]}
  (hW : IsOpen Dᶜ) (hD : HasFlatBoxes D)
  (hn : ∀ (V : Set X) (U : Fin 4 → Set ↥Dᶜ) (γ : Fin 4 → SingularSimplex ↥Dᶜ 1),
    IsFlatBox D V → (V ∩ D).Nonempty → IsCyclicCover U → ⋃ i, U i = Subtype.val ⁻¹' V →
      IsCyclicLoop U γ → IsUnit (∑ i, φ (γ i)))

omit [CompactSpace X] [T2Space X] in
include hφ hD hn in
/-- Around the removed set the inverse of the twist by the root has acyclic germs. -/
lemma isGermAcyclic_ofCocycle_rootUnit (h0 : G.coeff 0 ≠ 0) (h1 : G.eval 1 ≠ 0) :
    ∀ x ∈ Dᶜᶜ, ∀ k, IsGermAcyclic (subtypeInclusion Dᶜ)
      (EdgeTwist.ofCocycle (rootUnit h0) φ hφ).inv (zeroWithin (AdjoinRoot G) ∅) {x} k :=
  fun _ hx k ↦ isGermAcyclic_singleton_of_isFlatBox hD (not_not.1 hx)
    (hasUnitMonodromy_ofCocycle hφ (not_not.1 hx) hn (isUnit_rootUnit_sub_one h0 h1)).2 k

variable (h0 : G.coeff 0 ≠ 0) (hG : G.Monic) (hrev : G.reverse = G) (h1 : G.eval 1 ≠ 0)
  {μ : TwistedChains X (AdjoinRoot G) (n + 1)}
  (hμ : (EdgeTwist.trivial X (AdjoinRoot G)).boundary n μ ∈ twistedWithin (AdjoinRoot G) B n)
  (hac : (((laurentTwist hφ).mapRing (ofLaurent h0)).capTheory μ hW hμ).IsAcyclicOn univ)

include hD hn hG hrev h1 hac

/-- In complementary degrees the polynomial on the homology modulo the boundary is, up to units,
that on the homology of the complement with the variable inverted. -/
theorem laurentTwist_associated_charpoly {i j : ℕ} (hij : i + j = n + 1)
    [Module.Finite ℚ (((laurentTwist hφ).mapRing (ofLaurent h0)).PairHomology univ
      (Subtype.val ⁻¹' B) j)]
    [Module.Finite ℚ (((laurentTwist hφ).mapRing (ofLaurent h0)).Homology (univ : Set ↥Dᶜ) i)] :
    Associated
      (actCharpoly (AdjoinRoot G) (((laurentTwist hφ).mapRing (ofLaurent h0)).PairHomology univ
        (Subtype.val ⁻¹' B) j) (ofLaurent h0 (LaurentPolynomial.T 1)))
      (LaurentPolynomial.invert (actCharpoly (AdjoinRoot G)
        (((laurentTwist hφ).mapRing (ofLaurent h0)).Homology (univ : Set ↥Dᶜ) i)
        (ofLaurent h0 (LaurentPolynomial.T 1)))) := by
  have := hG.finite_adjoinRoot
  have hT : ofLaurent h0 (LaurentPolynomial.T 1) = (rootUnit h0 : (AdjoinRoot G)ˣ) := by
    rw [ofLaurent_T, zpow_one]
  obtain ⟨hfin, h⟩ := ((laurentTwist hφ).mapRing
    (ofLaurent h0)).finite_and_associated_charpoly_pairHomology hW hμ
    (by rw [laurentTwist_mapRing]; exact isGermAcyclic_ofCocycle_rootUnit hφ hD hn h0 h1)
    (fun a ha ↦ exists_topCoeff_mul_ne_zero hG ha) hac hij (conjAlgEquiv h0 hrev)
    (by rw [laurentTwist_mapRing, ofCocycle_rootUnit_mapRing_conj]) (rootUnit h0)
    (conjAlgHom_rootUnit h0 hrev)
  rw [hT]
  exact h

/-- When the homology modulo the boundary vanishes, so does that of the complement in the
complementary degree. -/
theorem laurentTwist_subsingleton_homology {i j : ℕ} (hij : i + j = n + 1)
    [Subsingleton (((laurentTwist hφ).mapRing (ofLaurent h0)).PairHomology univ
      (Subtype.val ⁻¹' B) j)] :
    Subsingleton (((laurentTwist hφ).mapRing (ofLaurent h0)).Homology (univ : Set ↥Dᶜ) i) := by
  have := hG.finite_adjoinRoot
  exact ((laurentTwist hφ).mapRing (ofLaurent h0)).subsingleton_homology_of_pairHomology hW hμ
    (by rw [laurentTwist_mapRing]; exact isGermAcyclic_ofCocycle_rootUnit hφ hD hn h0 h1)
    (fun a ha ↦ exists_topCoeff_mul_ne_zero hG ha) hac hij (conjAlgEquiv h0 hrev)
    (by rw [laurentTwist_mapRing, ofCocycle_rootUnit_mapRing_conj])

end Slice

section Trace

variable {X : Type} [TopologicalSpace X] {D B : Set X} [CompactSpace B] [T2Space B] {n : ℕ}
  {φ : SingularSimplex ↥Dᶜ 1 → ℤ}
  (hφ : (EdgeTwist.trivial ↥Dᶜ ℤ).coboundary 1 φ = 0) {G : ℚ[X]}

/-- Duality inside `B`: its part outside `D`, path connected with a loop of value one, has no
homology over `ℚ[X]/G` in the top degree. -/
theorem laurentTwist_subsingleton_homology_trace
    (hW : IsOpen (Subtype.val ⁻¹' D : Set B)ᶜ) (hD : HasFlatBoxes (Subtype.val ⁻¹' D : Set B))
    (hn : ∀ (V : Set B) (U : Fin 4 → Set ↥(Subtype.val ⁻¹' D : Set B)ᶜ)
      (γ : Fin 4 → SingularSimplex ↥(Subtype.val ⁻¹' D : Set B)ᶜ 1),
      IsFlatBox (Subtype.val ⁻¹' D) V → (V ∩ Subtype.val ⁻¹' D).Nonempty → IsCyclicCover U →
        ⋃ i, U i = Subtype.val ⁻¹' V → IsCyclicLoop U γ →
          IsUnit (∑ i, φ ((traceInclusion B D).comp (γ i))))
    (hA : IsPathConnected (Subtype.val ⁻¹' B : Set ↥Dᶜ)) {x₀ : ↥Dᶜ}
    {γ : SingularSimplex ↥Dᶜ 1} (hγ : Set.range γ ⊆ Subtype.val ⁻¹' B)
    (hs : γ (simplexVertex 0) = x₀) (ht : γ (simplexVertex 1) = x₀) (hφγ : φ γ = 1)
    (h0 : G.coeff 0 ≠ 0) (hG : G.Monic) (hrev : G.reverse = G) (h1 : G.eval 1 ≠ 0)
    {μ : TwistedChains B (AdjoinRoot G) (n + 1)}
    (hμ : (EdgeTwist.trivial B (AdjoinRoot G)).boundary n μ ∈
      twistedWithin (AdjoinRoot G) ∅ n)
    (hac : (((laurentTwist (coboundary_comp_eq_zero hφ (traceInclusion B D))).mapRing
      (ofLaurent h0)).capTheory μ hW hμ).IsAcyclicOn univ) :
    Subsingleton (((laurentTwist hφ).mapRing (ofLaurent h0)).Homology
      (Subtype.val ⁻¹' B : Set ↥Dᶜ) (n + 1)) := by
  set θ := (laurentTwist hφ).mapRing (ofLaurent h0)
  set θ' := (laurentTwist (coboundary_comp_eq_zero hφ (traceInclusion B D))).mapRing (ofLaurent h0)
  have hθ : θ.comap (traceInclusion B D) = θ' := rfl
  have hbij := θ.comapRangeMap_bijective (isEmbedding_traceInclusion B D)
  have hr := range_traceInclusion B D
  have h00 : Subsingleton (θ'.Homology univ 0) := by
    have := laurentTwist_subsingleton_homology_zero hφ hA hγ hs ht hφγ h0 h1
    rw [← hθ, (Equiv.ofBijective _ (hbij 0)).subsingleton_congr, hr]
    exact this
  have : Subsingleton (θ'.PairHomology univ (Subtype.val ⁻¹' (∅ : Set B)) 0) := by
    rw [preimage_empty]
    exact (θ'.homologyEquivEmpty univ 0).symm.toEquiv.subsingleton
  have := laurentTwist_subsingleton_homology (coboundary_comp_eq_zero hφ (traceInclusion B D)) hW
    hD hn h0 hG hrev h1 hμ hac (add_zero (n + 1))
  rw [← hr]
  exact (Equiv.ofBijective _ (hbij (n + 1))).subsingleton_congr.1 this

end Trace

end Canon
