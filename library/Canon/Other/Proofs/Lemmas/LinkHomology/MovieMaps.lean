import Canon.Other.Proofs.Lemmas.Knot.Drawing.Matched
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Existence
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie

/-!
# The chain maps of a movie on homology

A relabelling is an isomorphism of chains that keeps cycles of each bidegree. Every movie has
chain maps, and any two of them differ by boundaries on cycles.
-/

noncomputable section

namespace Canon.LinkDiagram

/-- Two relabellings that match the same two drawings are equal. -/
theorem Drawing.relabelling_eq_of_isMatched {D D' : LinkDiagram} {L : Link} {V : D.Drawing L}
    {V' : D'.Drawing L} {M M' : D.Relabelling D'} (h : V.IsMatched V' M.crossing M.circle)
    (h' : V.IsMatched V' M'.crossing M'.circle) : M = M' := by
  have hc : M.crossing = M'.crossing := Equiv.ext fun c =>
    congrArg Prod.fst (V'.injective ((h.1 c true).trans (h'.1 c true).symm))
  have hk : M.circle = M'.circle := Equiv.ext fun k =>
    V'.freeCircle.injective (Subtype.ext ((h.2 k).trans (h'.2 k).symm))
  cases M; cases M'
  subst hc hk
  rfl

end Canon.LinkDiagram

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- The signed renumbering of the generators by a relabelling, as an isomorphism. -/
def relabelEquiv (M : D.Relabelling D') :
    (KhovanovGenerator D.toUnorientedDiagram → R) ≃ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  signedReindex R (M.slotMatch.generatorEquiv (Equiv.refl _))
    fun g => inversionsOn M.crossing g.state

/-- The isomorphism of a relabelling is its chain map. -/
theorem relabelEquiv_apply (M : D.Relabelling D')
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    relabelEquiv M v = relabelChains R M v := by
  rw [relabelChains_eq]; rfl

/-- The inverse of a relabelling takes chains back to chains of the same bidegree. -/
theorem symm_mem_khovanovChains (M : D.Relabelling D') {i j : ℤ}
    {u : KhovanovGenerator D'.toUnorientedDiagram → R} (hu : u ∈ khovanovChains R D' i j) :
    (relabelEquiv M).symm u ∈ khovanovChains R D i j := by
  intro g hg
  have hf : M.slotMatch.flips = false := rfl
  set G := M.slotMatch.generatorEquiv (Equiv.refl _) with hG
  have hc : (G g).state.card = g.state.card := by
    simp [G, SlotMatch.generatorEquiv_state, SlotMatch.stateEquiv, hf]
  have hdeg : (G g).bracketDegree = g.bracketDegree :=
    congrArg₂ (· + ·) (M.slotMatch.sum_degree_label _ g) (congrArg _ hc)
  have hz : u (G g) = 0 := hu (G g) fun h => hg <| by
    simpa [homologicalDegree, quantumDegree, bracketHeight, hc, hdeg,
      numPositive_eq_of_relabelling M, numNegative_eq_of_relabelling M] using h
  show (-1) ^ inversionsOn M.crossing g.state * u (G g) = 0
  rw [hz, mul_zero]

/-- The inverse of a relabelling takes cycles back to cycles of the same bidegree. -/
theorem symm_mem_khovanovCycles (M : D.Relabelling D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {i j : ℤ} {u : KhovanovGenerator D'.toUnorientedDiagram → R}
    (hu : u ∈ khovanovCycles R D' i j) :
    (relabelEquiv M).symm u ∈ khovanovCycles R D i j := by
  refine Submodule.mem_inf.2
    ⟨symm_mem_khovanovChains M hu.1, LinearMap.mem_ker.2 ((relabelEquiv M).injective ?_)⟩
  rw [map_zero, relabelEquiv_apply,
    ← (isKhovanovChainMap_relabelChains M hD hD').differential_apply, ← relabelEquiv_apply,
    LinearEquiv.apply_symm_apply]
  exact hu.2

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A step between drawn diagrams has a chain map. -/
theorem MovieStep.exists_isStepMap (R : Type*) [CommRing R] (step : MovieStep D D')
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) : ∃ φ, step.IsStepMap R φ := by
  cases step with
  | relabel M => exact ⟨_, rfl⟩
  | move m =>
    obtain ⟨f, -, hf, -⟩ := m.exists_maps (R := R) hD hD'
    exact ⟨f, hf⟩
  | unmove m =>
    obtain ⟨-, g, -, hg, -⟩ := m.exists_maps (R := R) hD' hD
    exact ⟨g, hg⟩
  | birth => exact ⟨_, rfl⟩
  | death => exact ⟨_, rfl⟩
  | saddle => exact ⟨_, rfl⟩

/-- Two chain maps of one step differ by boundaries on cycles. -/
theorem MovieStep.IsStepMap.sub_mem_boundaries {step : MovieStep D D'}
    {φ φ' : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (h : step.IsStepMap R φ) (h' : step.IsStepMap R φ')
    {i j : ℤ} {z : KhovanovGenerator D.toUnorientedDiagram → R}
    (hz : z ∈ khovanovCycles R D i j) :
    φ z - φ' z ∈ khovanovBoundaries R D' i (j + step.degree) := by
  cases step with
  | move m =>
    rw [show (MovieStep.move m).degree = 0 from rfl, add_zero]
    exact ReidemeisterMove.IsMoveMap.sub_mem_boundaries hD hD' h h' hz
  | unmove m =>
    rw [show (MovieStep.unmove m).degree = 0 from rfl, add_zero]
    exact ReidemeisterMove.IsInverseMoveMap.sub_mem_boundaries hD' hD h h' hz
  | relabel M => simp [show φ = φ' from h.trans h'.symm]
  | birth => simp [show φ = φ' from h.trans h'.symm]
  | death => simp [show φ = φ' from h.trans h'.symm]
  | saddle => simp [show φ = φ' from h.trans h'.symm]

namespace Movie

variable {L : Link} {a : ℝ} {V : D.Drawing L}

/-- Every movie has a chain map. -/
theorem exists_isMovieMap (R : Type*) [CommRing R] :
    ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'} (m : Movie T a V b V'),
      ∃ φ, m.IsMovieMap R φ
  | _, _, _, _, .nil _ => ⟨LinearMap.id, by rw [IsMovieMap]⟩
  | _, _, _, V', .cons (W := W) init step lt hs h => by
    obtain ⟨ψ, hψ⟩ := exists_isMovieMap R init
    obtain ⟨χ, hχ⟩ := step.exists_isStepMap R W.isPlanar V'.isPlanar
    exact ⟨χ ∘ₗ ψ, by rw [IsMovieMap]; exact ⟨ψ, χ, hψ, hχ, rfl⟩⟩

/-- Two chain maps of one movie differ by boundaries on cycles. -/
theorem IsMovieMap.sub_mem_boundaries :
    ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'} {m : Movie T a V b V'}
      {φ φ' : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
        (KhovanovGenerator D'.toUnorientedDiagram → R)},
      m.IsMovieMap R φ → m.IsMovieMap R φ' → ∀ {i j : ℤ}
      {z : KhovanovGenerator D.toUnorientedDiagram → R}, z ∈ khovanovCycles R D i j →
        φ z - φ' z ∈ khovanovBoundaries R D' i (j + m.degree)
  | _, _, _, _, .nil _, _, _, h, h', _, _, _, _ => by
    rw [IsMovieMap] at h h'
    simp [h, h']
  | _, _, _, V', .cons (W := W) init step _ _ _, φ, φ', h, h', i, j, z, hz => by
    rw [IsMovieMap] at h h'
    obtain ⟨ψ, χ, hψ, hχ, rfl⟩ := h
    obtain ⟨ψ', χ', hψ', hχ', rfl⟩ := h'
    have hm := (hχ.isKhovanovChainMap W.isPlanar V'.isPlanar).mem_boundaries
      (hψ.sub_mem_boundaries hψ' hz)
    have hn := hχ.sub_mem_boundaries W.isPlanar V'.isPlanar hχ'
      (hψ'.isKhovanovChainMap.mem_cycles hz)
    rw [degree, ← add_assoc]
    have := Submodule.add_mem _ hm hn
    simpa [map_sub] using this

end Movie

end Canon.LinkHomology

end
