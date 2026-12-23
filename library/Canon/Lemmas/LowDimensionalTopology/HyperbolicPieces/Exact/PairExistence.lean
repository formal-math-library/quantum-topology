/-
Two lattices pass the exact tests.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.ExactPair
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticeCertificate
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticePairs

/-!
# Exact data of two lattices

Two groups with faithful lattice representations have exact certificates of two sizes, rational
bounds and reasons for the pairs of short tuples, such that the tests of both sides pass with the
inequalities of the sizes and the gaps, and with any further demands that every number meets.

## Main results

* `LowDimensionalTopology.Exact.exists_passing_pair`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy

noncomputable section

namespace LowDimensionalTopology.Exact

/-- A clause of obligations alone. -/
theorem meets_obligations {θ : ℝ} {P : Presentation} {O : Obligations} (h : Holds θ O) :
    Meets θ P [[(O, [])]] := by
  intro cl hcl
  rw [List.mem_singleton] at hcl
  subst hcl
  exact ⟨_, List.mem_cons_self, h, by simp⟩

/-- **Two lattices pass the exact tests of a complete list of isomorphisms.** -/
theorem exists_passing_pair {P Q : Presentation}
    {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    {ρ' : listedGroup Q →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} (hρ : Function.Injective ρ)
    (hρ' : Function.Injective ρ')
    {K : Subgroup (listedGroup P)} {K' : Subgroup (listedGroup Q)} [K.Normal] [K.FiniteIndex]
    [K'.Normal] [K'.FiniteIndex] {s s' : List Bool}
    (hK : ∀ w, listedVal P w ∈ K ↔ wordParity s w = false)
    (hK' : ∀ w, listedVal Q w ∈ K' ↔ wordParity s' w = false)
    (hΓ : IsTorsionFreeLattice (K.map ρ)) (hΓ' : IsTorsionFreeLattice (K'.map ρ'))
    (htrans : ∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), ∀ g ∈ cuspStab (K.map ρ) a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))
    (htrans' : ∀ (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), ∀ g ∈ cuspStab (K'.map ρ') a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))
    {extra extra' : Demands} (hextra : ∀ θ, Meets θ P extra)
    (hextra' : ∀ θ, Meets θ Q extra') :
    ∃ (Ms Ms' : List Mat) (D L D' L' : LatticeCode) (b : SizeBounds) (rs : List PairReason)
      (cert cert' : List Choice × RootCert),
      Ms.length = P.1 ∧ Ms'.length = Q.1 ∧
      (∀ c ∈ D.cusps ++ L.cusps, wordParity s c.fstGen = false) ∧
      (∀ c ∈ D'.cusps ++ L'.cusps, wordParity s' c.fstGen = false) ∧
      pairTest P Q s s' L'.nearList L.nearList rs = true ∧
      latticeTest P (Ms, [D, L]) ([[(sourceSize P Ms D L b, [])]] ++
        [[(([], sourceGaps P Q Ms L'.nearList L.nearList rs), [])]] ++
        sourceDemands P Ms D b ++ extra) cert = true ∧
      latticeTest Q (Ms', [D', L']) ([[(targetSize Q Ms' D' L' b, [])]] ++
        [[(([], targetGaps P Q Ms' L'.nearList L.nearList rs), [])]] ++ extra') cert' = true := by
  classical
  obtain ⟨θ, θ', hθ, hθ', Ms, Ms', hMs, hMs', σ, σ', hσ, hσ', D, L, D', L', hD, hL, hD', hL',
    htwice, hnear, hS, hS'⟩ := exists_exact_pair hρ hρ' K K' hΓ hΓ' htrans htrans'
      (insert 1 (genSet P)) (insert 1 (genSet Q))
  obtain ⟨b, hsize, hdem, hsize'⟩ := exists_sizeBounds hσ hσ'
    (zero_lt_one.trans hD.one_lt_bigRadius) (zero_lt_one.trans hL.one_lt_bigRadius)
    (zero_lt_one.trans hD'.one_lt_bigRadius) (zero_lt_one.trans hL'.one_lt_bigRadius)
    htwice hnear hS hS'
  obtain ⟨rs, hrs, hgap, hgap'⟩ := exists_pairTest (s := s) (s' := s') hσ hσ'
    hD.isCertificate.injective hD'.isCertificate.injective L'.nearList L.nearList
  have hsource : Meets θ P ([[(sourceSize P Ms D L b, [])]] ++
      [[(([], sourceGaps P Q Ms L'.nearList L.nearList rs), [])]] ++
      sourceDemands P Ms D b ++ extra) := by
    simp only [meets_append]
    exact ⟨⟨⟨meets_obligations hsize, meets_obligations ⟨by simp, hgap⟩⟩, hdem⟩, hextra θ⟩
  have htarget : Meets θ' Q ([[(targetSize Q Ms' D' L' b, [])]] ++
      [[(([], targetGaps P Q Ms' L'.nearList L.nearList rs), [])]] ++ extra') := by
    simp only [meets_append]
    exact ⟨⟨meets_obligations hsize', meets_obligations ⟨by simp, hgap'⟩⟩, hextra' θ'⟩
  obtain ⟨short, cert, hcert⟩ := exists_latticeTest hθ hσ (Ls := [D, L])
    (by simp only [List.forall_mem_cons]; exact ⟨⟨K, hD⟩, ⟨K, hL⟩, by simp⟩) hsource
  obtain ⟨short', cert', hcert'⟩ := exists_latticeTest hθ' hσ' (Ls := [D', L'])
    (by simp only [List.forall_mem_cons]; exact ⟨⟨K', hD'⟩, ⟨K', hL'⟩, by simp⟩) htarget
  refine ⟨Ms, Ms', { D with shortList := short D }, { L with shortList := short L },
    { D' with shortList := short' D' }, { L' with shortList := short' L' }, b, rs, cert, cert',
    hMs, hMs', ?_, ?_, hrs, hcert, hcert'⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    · exact (hK _).1 (hD.isCertificate.fstGen_mem ⟨i, hi⟩)
    · exact (hK _).1 (hL.isCertificate.fstGen_mem ⟨i, hi⟩)
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    · exact (hK' _).1 (hD'.isCertificate.fstGen_mem ⟨i, hi⟩)
    · exact (hK' _).1 (hL'.isCertificate.fstGen_mem ⟨i, hi⟩)

end LowDimensionalTopology.Exact
