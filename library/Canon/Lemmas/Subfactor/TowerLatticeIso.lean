import Canon.LambdaLattice.CommutingSquares
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso

/-!
# λ-lattices realised on the relative commutants of a Jones tower

A λ-lattice of commuting squares `G` is realised on a Jones tower `T` when a star-isomorphism of
its union onto the union of the relative commutants `(T 0)' ∩ T j` carries the algebra `A i j`
onto `(T i)' ∩ T j`, the Jones projections to those of the tower, the horizontal expectations to
the conditional expectations of the tower that preserve the trace, and the vertical ones to the
maps `x ↦ τ • ∑ k, a k * x * b k` for dual bases `a`, `b` of `T (i + 1)` over `T i`. These are
the clauses of the standard invariant of a subfactor.

* `Subfactor.Tower.isomorphic_of_realisations`: two λ-lattices of commuting squares that are
  realised on Jones towers of one inclusion are isomorphic.
-/

namespace Subfactor

namespace Tower

universe u v u' v'

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {B' : Type v} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
  {𝔄 : Type u'} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {𝔅 : Type v'} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}

/-- **Uniqueness of the lattice of higher relative commutants.** Let `T` and `T'` be Jones towers
of one inclusion, in algebras of any two universes, and let the λ-lattices of commuting squares
`G₁` and `G₂` be realised on them: star-isomorphisms `φ`, `φ'` of their unions onto the unions of
the relative commutants carry the algebras `A i j` onto `(T i)' ∩ T j`, the Jones projections to
those of the towers, the horizontal expectations to the expectations that preserve the trace and
the vertical ones to `x ↦ τ • ∑ k, a k * x * b k` for dual bases of `T (i + 1)` over `T i`.
Then `G₁` and `G₂` are isomorphic. -/
theorem isomorphic_of_realisations {G₁ : CommutingSquareLattice 𝔄}
    {G₂ : CommutingSquareLattice 𝔅} (hJ : IsJonesTower N M T e tr)
    (hJ' : IsJonesTower N M T' e' tr')
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : (∀ i j x, x ∈ G₁.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j)) ∧
      (∀ j, (φ (G₁.e j) : B) = e j) ∧
      (∀ i j (x : G₁.alg i (j + 1)), ∀ z ∈ T j,
        tr (φ (G₁.condR i j x) * z) = tr (φ x * z)) ∧
      ∀ i, ∃ (n : ℕ) (a b : Fin n → B), (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧
        ∑ k, a k * e (i + 1) * b k = 1 ∧
        ∀ j (x : G₁.alg i j), (φ (G₁.condL i j x) : B) = tr (e 1) • ∑ k, a k * φ x * b k)
    (φ' : 𝔅 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T' 0) (T' j) : StarSubalgebra ℂ B'))
    (hφ' : (∀ i j x, x ∈ G₂.alg i j ↔ (φ' x : B') ∈ relativeCommutant (T' i) (T' j)) ∧
      (∀ j, (φ' (G₂.e j) : B') = e' j) ∧
      (∀ i j (x : G₂.alg i (j + 1)), ∀ z ∈ T' j,
        tr' (φ' (G₂.condR i j x) * z) = tr' (φ' x * z)) ∧
      ∀ i, ∃ (n : ℕ) (a b : Fin n → B'), (∀ k, a k ∈ T' (i + 1)) ∧ (∀ k, b k ∈ T' (i + 1)) ∧
        ∑ k, a k * e' (i + 1) * b k = 1 ∧
        ∀ j (x : G₂.alg i j), (φ' (G₂.condL i j x) : B') = tr' (e' 1) • ∑ k, a k * φ' x * b k) :
    G₁.Isomorphic G₂ := by
  obtain ⟨hφ, hφe, hφR, hφL⟩ := hφ
  obtain ⟨hφ', hφ'e, hφ'R, hφ'L⟩ := hφ'
  have hT := hJ.isAlgebraic
  have hT' := hJ'.isAlgebraic
  obtain ⟨Ψ, hΨ, hΨe, -, hΨR, hΨL⟩ := hJ.exists_starAlgEquiv_iSup_relativeCommutant hJ'
  -- the isomorphism, and its form on elements
  have hmap : ∀ (x : 𝔄) (y : 𝔅), ((φ.trans Ψ).trans φ'.symm) x = y ↔ Ψ (φ x) = φ' y :=
    fun x y => by
      rw [StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_eq, StarAlgEquiv.trans_apply]
  have hmem : ∀ i j (x : 𝔄), x ∈ G₁.alg i j →
      ((Ψ (φ x) : (⨆ j, relativeCommutant (T' 0) (T' j) : StarSubalgebra ℂ B')) : B') ∈
        relativeCommutant (T' i) (T' j) := fun i j x hx => (hΨ i j (φ x)).2 ((hφ i j x).1 hx)
  refine ⟨(φ.trans Ψ).trans φ'.symm, fun i j x => ?_, fun j => ?_, fun i j x y hxy => ?_,
    fun i j x y hxy => ?_⟩
  · rw [hφ i j x, hφ' i j, StarAlgEquiv.trans_apply, StarAlgEquiv.apply_symm_apply,
      StarAlgEquiv.trans_apply]
    exact (hΨ i j (φ x)).symm
  · rw [hmap]
    apply Subtype.ext
    rw [hφ'e]
    exact hΨe j _ (hφe j)
  · -- horizontal expectations
    have hxy' : Ψ (φ x) = φ' y := (hmap _ _).1 hxy
    rw [hmap]
    apply Subtype.ext
    refine hT'.eq_of_tr_mul_eq (k := j)
      (mem_of_mem_relativeCommutant (hmem i j _ (G₁.condR i j x).2))
      (mem_of_mem_relativeCommutant ((hφ' i j _).1 (G₂.condR i j y).2)) fun z' hz' => ?_
    rw [hΨR j (φ x) (φ (G₁.condR i j x)) (hφR i j x) z' hz', hφ'R i j y z' hz', hxy']
  · -- vertical expectations
    have hxy' : Ψ (φ x) = φ' y := (hmap _ _).1 hxy
    obtain ⟨n, a, b, ha, hb, hab, hL⟩ := hφL i
    obtain ⟨n', a', b', ha', hb', hab', hL'⟩ := hφ'L i
    have hxc : ∀ s ∈ T i, s * (φ x : B) = φ x * s :=
      (mem_relativeCommutant_iff.1 ((hφ i j x).1 x.2)).2
    have hyc : ∀ s ∈ T' i, s * (φ' y : B') = φ' y * s :=
      (mem_relativeCommutant_iff.1 ((hφ' i j y).1 y.2)).2
    have h1 : (φ (G₁.condL i j x) : B) = lexp T e tr i (φ x) := by
      rw [hL j x, lexp_apply hT ⟨ha, hb, hab⟩ hxc]
    have h2 := hΨL i (φ x) (φ (G₁.condL i j x)) hxc h1
    rw [hxy', lexp_apply hT' ⟨ha', hb', hab'⟩ hyc, ← hL' j y] at h2
    rw [hmap]
    exact Subtype.ext h2

end Tower

end Subfactor
