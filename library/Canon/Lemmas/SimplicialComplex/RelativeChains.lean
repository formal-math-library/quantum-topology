/-
The simplicial chain complex of an abstract simplicial complex modulo its boundary.
-/
import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Simplicial chains modulo the boundary

For an abstract simplicial complex `A` of dimension `n`, the boundary
`AbstractSimplicialComplex.boundary` consists of the simplices lying in an `(n - 1)`-simplex
that is a face of exactly one `n`-simplex, and `AbstractSimplicialComplex.relativeChainComplex`
is the quotient of the simplicial chain complex by the chains of the boundary.

## Main results

* `AbstractSimplicialComplex.card_le_of_mem_boundary`: a simplex of the boundary has at most
  `n` vertices; in particular there are no chains of the boundary in the degrees `q ≥ n`
  (`boundaryChains_eq_bot_of_le`).
* `AbstractSimplicialComplex.toRelativeChainComplex`: the quotient map from the simplicial
  chain complex to the relative one.
* `AbstractSimplicialComplex.relativeChainComplex_d_mkQ_eq_zero_iff`: a chain is a cycle modulo
  the boundary exactly when its boundary is a chain of the boundary.
* `AbstractSimplicialComplex.bijective_homologyMap_toRelativeChainComplex`: for a complex
  without boundary, the quotient map is bijective on homology.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace AbstractSimplicialComplex

variable {V : Type u} {A : AbstractSimplicialComplex V} {n : ℕ}

/-- A simplex of the boundary in dimension `n` has at most `n` vertices. -/
theorem card_le_of_mem_boundary {s : Finset V} (hs : s ∈ A.boundary n) : s.card ≤ n := by
  obtain ⟨-, t, -, hst, ht, -⟩ := hs
  exact (Finset.card_le_card hst).trans ht.le

variable [LinearOrder V]

/-- A chain is a chain of the boundary exactly when every simplex with a coefficient other than
`0` lies in the boundary. -/
theorem mem_boundaryChains_iff {q : ℕ} (c : A.Simplex q →₀ ℤ) :
    c ∈ A.boundaryChains n q ↔ ∀ s, c s ≠ 0 → s.vertices ∈ A.boundary n :=
  Finsupp.mem_supported' ℤ c |>.trans ⟨fun h s hs => by_contra fun hn => hs (h s hn),
    fun h s hs => by_contra fun hn => hs (h s hn)⟩

/-- There are no chains of the boundary, other than `0`, in the degrees `q ≥ n`. -/
theorem boundaryChains_eq_bot_of_le {q : ℕ} (h : n ≤ q) : A.boundaryChains n q = ⊥ := by
  refine le_bot_iff.1 fun c hc => ?_
  refine (Submodule.mem_bot ℤ).2 (Finsupp.ext fun s => by_contra fun hs => ?_)
  have h1 := card_le_of_mem_boundary ((mem_boundaryChains_iff c).1 hc s hs)
  have h2 := s.card_eq
  omega

/-- For a complex without boundary there are no chains of the boundary other than `0`. -/
theorem boundaryChains_eq_bot_of_boundary_eq_bot (h : A.boundary n = ⊥) (q : ℕ) :
    A.boundaryChains n q = ⊥ := by
  refine le_bot_iff.1 fun c hc => ?_
  refine (Submodule.mem_bot ℤ).2 (Finsupp.ext fun s => by_contra fun hs => ?_)
  have h1 : s.vertices ∈ A.boundary n := (mem_boundaryChains_iff c).1 hc s hs
  rw [h] at h1
  exact h1

variable (A n)

/-- The differential of the relative chain complex is induced by the differential of the
simplicial chain complex. -/
theorem relativeChainComplex_d_succ_mkQ (q : ℕ) (c : A.Simplex (q + 1) →₀ ℤ) :
    ((A.relativeChainComplex n).d (q + 1) q).hom ((A.boundaryChains n (q + 1)).mkQ c) =
      (A.boundaryChains n q).mkQ (((A.simplicialChainComplex ℤ).d (q + 1) q).hom c) := by
  have h : (A.relativeChainComplex n).d (q + 1) q =
      ModuleCat.ofHom ((A.boundaryChains n (q + 1)).mapQ (A.boundaryChains n q)
        ((A.simplicialChainComplex ℤ).d (q + 1) q).hom (A.boundaryChains_le_comap n q)) :=
    ChainComplex.of_d
      (fun q => ModuleCat.of ℤ ((A.simplicialChainComplex ℤ).X q ⧸ A.boundaryChains n q))
      (fun q => ModuleCat.ofHom ((A.boundaryChains n (q + 1)).mapQ (A.boundaryChains n q)
        ((A.simplicialChainComplex ℤ).d (q + 1) q).hom (A.boundaryChains_le_comap n q))) q
  rw [h]
  rfl

/-- The quotient map from the simplicial chain complex of `A` to the chain complex modulo the
boundary. -/
noncomputable def toRelativeChainComplex :
    A.simplicialChainComplex ℤ ⟶ A.relativeChainComplex n where
  f q := ModuleCat.ofHom (A.boundaryChains n q).mkQ
  comm' i j hij := ModuleCat.hom_ext (LinearMap.ext fun c => by
    obtain rfl : i = j + 1 := hij.symm
    exact (relativeChainComplex_d_succ_mkQ A n j c))

/-- The differential of the relative chain complex is induced by the differential of the
simplicial chain complex, between any two degrees. -/
theorem relativeChainComplex_d_mkQ (i j : ℕ) (c : A.Simplex i →₀ ℤ) :
    ((A.relativeChainComplex n).d i j).hom ((A.boundaryChains n i).mkQ c) =
      (A.boundaryChains n j).mkQ (((A.simplicialChainComplex ℤ).d i j).hom c) :=
  congrArg (fun f => f.hom c) ((A.toRelativeChainComplex n).comm i j)

/-- Every chain of the relative chain complex is the class of a chain of `A`. -/
theorem exists_mkQ_eq (q : ℕ) (x : (A.relativeChainComplex n).X q) :
    ∃ c : A.Simplex q →₀ ℤ, (A.boundaryChains n q).mkQ c = x :=
  (A.boundaryChains n q).mkQ_surjective x

/-- A chain is a cycle modulo the boundary exactly when its boundary is a chain of the
boundary. -/
theorem relativeChainComplex_d_mkQ_eq_zero_iff (i j : ℕ) (c : A.Simplex i →₀ ℤ) :
    ((A.relativeChainComplex n).d i j).hom ((A.boundaryChains n i).mkQ c) = 0 ↔
      ((A.simplicialChainComplex ℤ).d i j).hom c ∈ A.boundaryChains n j := by
  rw [relativeChainComplex_d_mkQ]
  exact Submodule.Quotient.mk_eq_zero _

variable {A n}

/-- For a complex without boundary the quotient map to the chain complex modulo the boundary
is an isomorphism. -/
theorem isIso_toRelativeChainComplex (h : A.boundary n = ⊥) :
    IsIso (A.toRelativeChainComplex n) := by
  have hq : ∀ q, IsIso ((A.toRelativeChainComplex n).f q) := fun q => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun c₁ c₂ hc => ?_, fun x => ?_⟩
    · have h0 : c₁ - c₂ ∈ A.boundaryChains n q :=
        (Submodule.Quotient.eq _).1 hc
      rw [boundaryChains_eq_bot_of_boundary_eq_bot h q, Submodule.mem_bot] at h0
      exact sub_eq_zero.1 h0
    · exact Submodule.Quotient.mk_surjective _ x
  exact HomologicalComplex.Hom.isIso_of_components _

/-- For a complex without boundary the quotient map induces a bijection from the simplicial
homology to the homology modulo the boundary. -/
theorem bijective_homologyMap_toRelativeChainComplex (h : A.boundary n = ⊥) (q : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (A.toRelativeChainComplex n) q).hom := by
  have := isIso_toRelativeChainComplex h
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

end AbstractSimplicialComplex
