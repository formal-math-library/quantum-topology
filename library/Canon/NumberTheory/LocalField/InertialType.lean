import Canon.NumberTheory.GaloisRepresentation.WeilDeligne

variable {k : Type*} [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] {G : Type*} [Group G] [TopologicalSpace G]

section

variable {π : G →* Gal(Ω/k)} {E : Type*} [Field E] {n : ℕ}

/-- A representation `τ : I_K → GL_n(E)` of the inertia group `I_K = ker π` (inside
`W_K = π.weilGroup`) is an inertial representation: it has open kernel, in the continuity form
of `Representation.IsWeilContinuous` (`τ` is trivial on `U ∩ I_K` for some open `U ∋ 1` of
`G_K`; for a topological group `G` this says `ker τ` is open in `I_K`), and it extends to the
Weil group, i.e. `τ = ρ|_{I_K}` for some homomorphism `ρ : W_K →* GL_n(E)`.
See more: C.
Catalogue: nt-def-inertial-type. -/
def IsInertialType (τ : π.ker.subgroupOf π.weilGroup →* GL (Fin n) E) : Prop :=
  (∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ σ : π.ker.subgroupOf π.weilGroup, ((σ : π.weilGroup) : G) ∈ U → τ σ = 1) ∧
    ∃ ρ : π.weilGroup →* GL (Fin n) E, ∀ σ : π.ker.subgroupOf π.weilGroup, ρ σ.1 = τ σ

end

variable (π : G →* Gal(Ω/k)) (E : Type*) [Field E] (n : ℕ)

/-- An inertial type of dimension `n` with coefficients in `E`: the isomorphism class of a
representation `τ : I_K → GL_n(E)` with open kernel that extends to `W_K`
(`IsInertialType`), two representations being isomorphic when they are conjugate
by some `A ∈ GL_n(E)`, `τ' = A τ A⁻¹`.
See more: C.
Catalogue: nt-def-inertial-type. -/
def InertialType :=
  Quot fun τ τ' : {τ : π.ker.subgroupOf π.weilGroup →* GL (Fin n) E // IsInertialType τ} =>
    ∃ A : GL (Fin n) E, ∀ σ, τ'.1 σ = A * τ.1 σ * A⁻¹
