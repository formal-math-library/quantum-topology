import Canon.Quantum.TopologicalOrder
import Canon.Lemmas.Quantum.DiagonalLevels
import Canon.Lemmas.Quantum.LocalOpOnApply
import Canon.Lemmas.Quantum.SchemaScaling
import Canon.Lemmas.Quantum.StarWeightedSchema
import Canon.Lemmas.Quantum.ZeroSchema
import Mathlib.Tactic

/-!
# The axioms of topological quantum order

Facts about the two axioms on subspaces of a system of sites, and the Hamiltonian schemas that
they show to be stable.

* A line satisfies the error correction axiom on every region, every subspace satisfies it on
  the empty region, and the whole space of a system with a site of two states fails it.
* `Quantum.isTQO1_span_pair_add`: an error detecting code of dimension two satisfies the error
  correction axiom.
* The line of a basis state is homogeneous with every subspace whose vectors look like that
  state on the region, and it is not homogeneous with the whole space.
* `Quantum.isTQO_of_diagonal`: both axioms for diagonal Hamiltonians on qubits whose lowest
  level is reached at one configuration only.
* `Quantum.isStable_starWeightedSchema`: the schema with weights read off the closed stars is
  stable.
* `Quantum.HamiltonianSchema.IsStable.scale`: a stable schema rescaled by a positive number is
  stable.
-/

namespace Quantum

section Subspaces

variable {X : Type} [Fintype X] [DecidableEq X] {L : X → Type} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- A line satisfies the error correction axiom on every region: a space of dimension one has
no two states to tell apart. -/
theorem isTQO1_span_singleton (X : Type) [Fintype X] [DecidableEq X] (L : X → Type)
    [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] (ψ₀ : EuclideanSpace ℂ (∀ x, L x))
    (A : Finset X) : IsTQO1 (ℂ ∙ ψ₀) A := by
  intro M
  by_cases h0 : ψ₀ = 0
  · refine ⟨0, fun ψ hψ φ _ => ?_⟩
    rw [h0, Submodule.span_zero_singleton, Submodule.mem_bot] at hψ
    rw [hψ, inner_zero_left, inner_zero_left, mul_zero]
  · have hne : (inner ℂ ψ₀ ψ₀ : ℂ) ≠ 0 := inner_self_ne_zero.2 h0
    refine ⟨inner ℂ ψ₀ (localOpOn A M ψ₀) / inner ℂ ψ₀ ψ₀, fun ψ hψ φ hφ => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hψ
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    field_simp

/-- Every subspace satisfies the error correction axiom on the empty region: an operator on no
site is a multiple of the identity. -/
theorem isTQO1_empty (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) : IsTQO1 G ∅ := by
  intro M
  have u : ∀ i : (∅ : Finset X), L i := fun i => absurd i.2 (Finset.notMem_empty _)
  refine ⟨M u u, fun ψ _ φ _ => ?_⟩
  rw [localOpOn_empty M u]
  exact inner_smul_right _ _ _

/-- The error correction axiom on a region gives it on every smaller region. -/
theorem isTQO1_mono {G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))} {A A' : Finset X}
    (hG : IsTQO1 G A') (h : A ⊆ A') : IsTQO1 G A := by
  intro M
  obtain ⟨B, hB⟩ := exists_localOpOn_eq_of_subset h M
  rw [hB]
  exact hG B

/-- The error correction axiom for a subspace gives it for every smaller subspace. -/
theorem isTQO1_anti {G G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))} {A : Finset X}
    (hG : IsTQO1 G' A) (h : G ≤ G') : IsTQO1 G A := fun M =>
  let ⟨z, hz⟩ := hG M
  ⟨z, fun ψ hψ φ hφ => hz ψ (h hψ) φ (h hφ)⟩

/-- A subspace that holds the basis states of two configurations fails the error correction
axiom on every region with a site at which the two configurations differ: the projector onto
the value of the first at that site tells the two states apart. -/
theorem not_isTQO1_of_single_mem (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) (A : Finset X)
    (x₀ : X) (hx₀ : x₀ ∈ A) (x y : ∀ x, L x) (hxy : x x₀ ≠ y x₀)
    (hxG : EuclideanSpace.single x (1 : ℂ) ∈ G) (hyG : EuclideanSpace.single y (1 : ℂ) ∈ G) :
    ¬ IsTQO1 G A := by
  intro h
  obtain ⟨z, hz⟩ := h (Matrix.diagonal fun u => if u ⟨x₀, hx₀⟩ = x x₀ then 1 else 0)
  have hx := hz (EuclideanSpace.single x 1) hxG (EuclideanSpace.single x 1) hxG
  have hy := hz (EuclideanSpace.single y 1) hyG (EuclideanSpace.single y 1) hyG
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    localOpOn_diagonal_apply] at hx hy
  simp only [if_true, map_one, PiLp.single_apply, mul_one] at hx
  simp only [if_neg hxy.symm, map_one, one_mul, PiLp.single_apply, if_true, mul_one] at hy
  rw [← hx] at hy
  exact one_ne_zero hy.symm

/-- The whole space fails the error correction axiom on a region with a site that has two
states: the projector onto one of them tells two basis states apart. -/
theorem not_isTQO1_top (A : Finset X) (x₀ : X) (hx₀ : x₀ ∈ A) (x y : ∀ x, L x)
    (hxy : x x₀ ≠ y x₀) : ¬ IsTQO1 (⊤ : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) A :=
  not_isTQO1_of_single_mem ⊤ A x₀ hx₀ x y hxy Submodule.mem_top Submodule.mem_top

/-- The matrix element of `M ⊗ Id` between the basis states of two configurations: the entry
of `M` at their restrictions when they agree outside the region, and `0` otherwise. -/
theorem inner_single_localOpOn_single (A : Finset X)
    (M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ) (x w : ∀ x, L x) :
    inner ℂ (EuclideanSpace.single x (1 : ℂ)) (localOpOn A M (EuclideanSpace.single w 1)) =
      if ∀ i, i ∉ A → x i = w i then M (fun i => x i) (fun i => w i) else 0 := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, localOpOn_apply,
    Finset.sum_eq_single w (fun v _ hv => by simp [hv]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- The inner product of the basis states of two configurations. -/
theorem inner_single_single (x w : ∀ x, L x) :
    inner ℂ (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single w (1 : ℂ)) =
      if x = w then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]

/-- An error detecting code of dimension two. Let `x₁`, `y₁`, `x₂`, `y₂` be four configurations
any two of which differ at a site outside the region `A`, and such that on `A` the first two
look like the last two, in this order or in the other. Then the plane of the states
`|x₁⟩ + |y₁⟩` and `|x₂⟩ + |y₂⟩` satisfies the error correction axiom on `A`: an operator on `A`
cannot turn one of the four configurations into another, and it has the same mean value in the
two states. -/
theorem isTQO1_span_pair_add (A : Finset X) (x₁ y₁ x₂ y₂ : ∀ x, L x)
    (h₁ : ∃ j, j ∉ A ∧ x₁ j ≠ y₁ j) (h₂ : ∃ j, j ∉ A ∧ x₂ j ≠ y₂ j)
    (hxx : ∃ j, j ∉ A ∧ x₁ j ≠ x₂ j) (hxy : ∃ j, j ∉ A ∧ x₁ j ≠ y₂ j)
    (hyx : ∃ j, j ∉ A ∧ y₁ j ≠ x₂ j) (hyy : ∃ j, j ∉ A ∧ y₁ j ≠ y₂ j)
    (hA : ((∀ j ∈ A, x₁ j = x₂ j) ∧ ∀ j ∈ A, y₁ j = y₂ j) ∨
      ((∀ j ∈ A, x₁ j = y₂ j) ∧ ∀ j ∈ A, y₁ j = x₂ j)) :
    IsTQO1 (ℂ ∙ (EuclideanSpace.single x₁ (1 : ℂ) + EuclideanSpace.single y₁ 1) ⊔
      ℂ ∙ (EuclideanSpace.single x₂ (1 : ℂ) + EuclideanSpace.single y₂ 1)) A := by
  intro M
  have hne : ∀ {x w : ∀ x, L x}, (∃ j, j ∉ A ∧ x j ≠ w j) → ¬ ∀ i, i ∉ A → x i = w i :=
    fun ⟨j, hj, hjne⟩ h => hjne (h j hj)
  have hne' : ∀ {x w : ∀ x, L x}, (∃ j, j ∉ A ∧ x j ≠ w j) → ¬ ∀ i, i ∉ A → w i = x i :=
    fun ⟨j, hj, hjne⟩ h => hjne (h j hj).symm
  have hneq : ∀ {x w : ∀ x, L x}, (∃ j, j ∉ A ∧ x j ≠ w j) → x ≠ w :=
    fun ⟨j, _, hjne⟩ h => hjne (congrFun h j)
  have hneq' : ∀ {x w : ∀ x, L x}, (∃ j, j ∉ A ∧ x j ≠ w j) → w ≠ x :=
    fun h h' => hneq h h'.symm
  have hsum : M (fun i => x₂ i) (fun i => x₂ i) + M (fun i => y₂ i) (fun i => y₂ i) =
      M (fun i => x₁ i) (fun i => x₁ i) + M (fun i => y₁ i) (fun i => y₁ i) := by
    rcases hA with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have e1 : (fun i : A => x₂ i) = fun i : A => x₁ i := funext fun i => (hx i i.2).symm
      have e2 : (fun i : A => y₂ i) = fun i : A => y₁ i := funext fun i => (hy i i.2).symm
      rw [e1, e2]
    · have e1 : (fun i : A => y₂ i) = fun i : A => x₁ i := funext fun i => (hx i i.2).symm
      have e2 : (fun i : A => x₂ i) = fun i : A => y₁ i := funext fun i => (hy i i.2).symm
      rw [e1, e2, add_comm]
  refine ⟨(M (fun i => x₁ i) (fun i => x₁ i) + M (fun i => y₁ i) (fun i => y₁ i)) / 2,
    fun ψ hψ φ hφ => ?_⟩
  obtain ⟨ψ₁, hψ₁, ψ₂, hψ₂, rfl⟩ := Submodule.mem_sup.1 hψ
  obtain ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩ := Submodule.mem_sup.1 hφ
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hψ₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hψ₂
  obtain ⟨a', rfl⟩ := Submodule.mem_span_singleton.1 hφ₁
  obtain ⟨b', rfl⟩ := Submodule.mem_span_singleton.1 hφ₂
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_single_localOpOn_single, inner_single_single,
    if_neg (hne h₁), if_neg (hne' h₁), if_neg (hne h₂), if_neg (hne' h₂), if_neg (hne hxx),
    if_neg (hne' hxx), if_neg (hne hxy), if_neg (hne' hxy), if_neg (hne hyx),
    if_neg (hne' hyx), if_neg (hne hyy), if_neg (hne' hyy), if_neg (hneq h₁),
    if_neg (hneq' h₁), if_neg (hneq h₂), if_neg (hneq' h₂), if_neg (hneq hxx),
    if_neg (hneq' hxx), if_neg (hneq hxy), if_neg (hneq' hxy), if_neg (hneq hyx),
    if_neg (hneq' hyx), if_neg (hneq hyy), if_neg (hneq' hyy), if_true, implies_true]
  linear_combination (starRingEnd ℂ b * b') * hsum

/-- A subspace is homogeneous with itself on every region. -/
theorem isTQO2_refl (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) (A : Finset X) :
    IsTQO2 G G A := fun _ => Iff.rfl

omit [DecidableEq X] [∀ x, Fintype (L x)] in
/-- A vector whose coordinates vanish away from the configuration `x₀` is a multiple of the
basis state of `x₀`. -/
theorem eq_smul_single (x₀ : ∀ x, L x) (ψ : EuclideanSpace ℂ (∀ x, L x))
    (hψ : ∀ w, w ≠ x₀ → ψ.ofLp w = 0) : ψ = ψ.ofLp x₀ • EuclideanSpace.single x₀ (1 : ℂ) := by
  ext w
  by_cases hw : w = x₀
  · subst hw
    simp
  · simp [hψ w hw, hw]

/-- A subspace of multiples of one basis state satisfies the error correction axiom on every
region. -/
theorem isTQO1_of_single (x₀ : ∀ x, L x) (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)))
    (hG : ∀ ψ ∈ G, ∀ w, w ≠ x₀ → ψ.ofLp w = 0) (A : Finset X) : IsTQO1 G A := by
  refine isTQO1_anti (isTQO1_span_singleton X L (EuclideanSpace.single x₀ (1 : ℂ)) A)
    fun ψ hψ => ?_
  rw [eq_smul_single x₀ ψ (hG ψ hψ)]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Homogeneity for a product state. Let `G` be the line of the basis state of a configuration
`x₀`, and let `G'` be a subspace that contains this state and whose vectors have coordinates
only at configurations that agree with `x₀` on the region `A`. Then `G` and `G'` are
homogeneous on `A`: on `A` the vectors of `G'` look like the basis state. -/
theorem isTQO2_of_single (x₀ : ∀ x, L x) (G G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)))
    (A : Finset X) (hG : ∀ ψ ∈ G, ∀ w, w ≠ x₀ → ψ.ofLp w = 0)
    (h0 : EuclideanSpace.single x₀ (1 : ℂ) ∈ G)
    (hG' : ∀ ψ ∈ G', ∀ w, (∃ i ∈ A, w i ≠ x₀ i) → ψ.ofLp w = 0)
    (h0' : EuclideanSpace.single x₀ (1 : ℂ) ∈ G') : IsTQO2 G G' A := by
  intro M
  constructor
  · intro h ψ hψ
    have hM : ∀ y : ∀ x, L x, M (fun i => y i) (fun i => x₀ i) = 0 := by
      intro y
      have h1 := congrArg (fun φ : EuclideanSpace ℂ (∀ x, L x) =>
        φ.ofLp fun i => if i ∈ A then y i else x₀ i) (h _ h0)
      simp only [localOpOn_apply, PiLp.single_apply, PiLp.zero_apply] at h1
      rw [Finset.sum_eq_single x₀ (fun w _ hw => by rw [if_neg hw, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      rw [if_pos rfl, mul_one, if_pos fun i hi => if_neg hi] at h1
      have h2 : (fun i : A => if (i : X) ∈ A then y i else x₀ i) = fun i : A => y i :=
        funext fun i => if_pos i.2
      rwa [h2] at h1
    ext y
    rw [localOpOn_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : ∃ i ∈ A, w i ≠ x₀ i
    · rw [hG' ψ hψ w hw, mul_zero]
    · push Not at hw
      have h2 : (fun i : A => w i) = fun i : A => x₀ i := funext fun i => hw i i.2
      rw [h2, hM y, ite_self, zero_mul]
  · intro h ψ hψ
    rw [eq_smul_single x₀ ψ (hG ψ hψ), map_smul, h _ h0', smul_zero]

/-- Failure of homogeneity. On a region with a site `x₀`, the line of a basis state and the
whole space are not homogeneous when some configuration differs from that of the basis state at
`x₀`: the projector onto the other value at `x₀` annihilates the line and not the space. -/
theorem not_isTQO2_single_top (A : Finset X) (x₀ : X) (hx₀ : x₀ ∈ A) (x y : ∀ x, L x)
    (hxy : x x₀ ≠ y x₀) :
    ¬ IsTQO2 (ℂ ∙ EuclideanSpace.single x (1 : ℂ)) ⊤ A := by
  intro h
  have h1 := (h (Matrix.diagonal fun u => if u ⟨x₀, hx₀⟩ = y x₀ then 1 else 0)).1 (by
    intro ψ hψ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hψ
    rw [map_smul]
    have h2 : localOpOn A (Matrix.diagonal fun u : ∀ i : A, L i =>
        if u ⟨x₀, hx₀⟩ = y x₀ then (1 : ℂ) else 0) (EuclideanSpace.single x (1 : ℂ)) = 0 := by
      ext w
      rw [localOpOn_diagonal_apply]
      by_cases hw : w = x
      · subst hw
        simp [hxy]
      · simp [hw]
    rw [h2, smul_zero]) (EuclideanSpace.single y 1) Submodule.mem_top
  have h3 := congrArg (fun φ : EuclideanSpace ℂ (∀ x, L x) => φ.ofLp y) h1
  simp only [localOpOn_diagonal_apply, PiLp.single_apply, PiLp.zero_apply] at h3
  simp at h3

end Subspaces

section Schemas

variable {n : ℕ} {d : ℕ} {c : Set ℕ}

/-- A site of a region lies in the region with its nearest neighbours added, with its whole
closed star. -/
theorem starSites_subset_starNeighbourhood {K : AbstractSimplicialComplex (Fin n)}
    {A : Finset (sites c K)} {t : sites c K} (ht : t ∈ A) :
    starSites c K (t : Finset (Fin n)) ⊆ starNeighbourhood A :=
  Finset.subset_biUnion_of_mem (fun t : sites c K => starSites c K (t : Finset (Fin n))) ht

/-- Both axioms for diagonal Hamiltonians on qubits. Let the Hamiltonian have the energies
`E`, zero at the configuration `0` and positive elsewhere, and let the Hamiltonian of a region
have the energies `EB`, zero at `0`, nowhere negative, and not zero at the configurations with
a qubit of `A` away from `0`. Then the ground space satisfies the error correction axiom on
`A`, and the two ground spaces are homogeneous on `A`. -/
theorem isTQO_of_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (E EB : (ι → Fin 2) → ℝ) (hE0 : E 0 = 0) (hE : ∀ w, w ≠ 0 → 0 < E w) (hB0 : EB 0 = 0)
    (hB : ∀ w, 0 ≤ EB w) (hBA : ∀ w, (∃ i ∈ A, w i ≠ 0) → EB w ≠ 0) :
    IsTQO1 (L := fun _ : ι => Fin 2) (groundSpace (diagonalHamiltonian E)) A ∧
      IsTQO2 (L := fun _ : ι => Fin 2) (groundSpace (diagonalHamiltonian E))
        (groundSpace (diagonalHamiltonian EB)) A := by
  have hg : groundEnergy (diagonalHamiltonian E) = 0 :=
    groundEnergy_diagonalHamiltonian E 0 ⟨⟨0, hE0⟩, by
      rintro _ ⟨w, rfl⟩
      by_cases hw : w = 0
      · rw [hw, hE0]
      · exact (hE w hw).le⟩
  have hgB : groundEnergy (diagonalHamiltonian EB) = 0 :=
    groundEnergy_diagonalHamiltonian EB 0 ⟨⟨0, hB0⟩, by
      rintro _ ⟨w, rfl⟩
      exact hB w⟩
  have hmem : ∀ ψ : EuclideanSpace ℂ (ι → Fin 2),
      ψ ∈ groundSpace (diagonalHamiltonian E) ↔ ∀ w, E w ≠ 0 → ψ.ofLp w = 0 := fun ψ => by
    rw [groundSpace_eq_eigenspace (isSelfAdjoint_diagonalHamiltonian E), hg]
    exact mem_eigenspace_diagonalHamiltonian_iff E 0 ψ
  have hmemB : ∀ ψ : EuclideanSpace ℂ (ι → Fin 2),
      ψ ∈ groundSpace (diagonalHamiltonian EB) ↔ ∀ w, EB w ≠ 0 → ψ.ofLp w = 0 := fun ψ => by
    rw [groundSpace_eq_eigenspace (isSelfAdjoint_diagonalHamiltonian EB), hgB]
    exact mem_eigenspace_diagonalHamiltonian_iff EB 0 ψ
  have hG : ∀ ψ ∈ groundSpace (diagonalHamiltonian E), ∀ w : ι → Fin 2, w ≠ 0 →
      ψ.ofLp w = 0 := fun ψ hψ w hw => (hmem ψ).1 hψ w (hE w hw).ne'
  have h0 : EuclideanSpace.single (0 : ι → Fin 2) (1 : ℂ) ∈
      groundSpace (diagonalHamiltonian E) := by
    rw [hmem]
    intro w hw
    have hw0 : w ≠ 0 := fun h => hw (h ▸ hE0)
    simp [hw0]
  have hG' : ∀ ψ ∈ groundSpace (diagonalHamiltonian EB), ∀ w : ι → Fin 2,
      (∃ i ∈ A, w i ≠ (0 : ι → Fin 2) i) → ψ.ofLp w = 0 := fun ψ hψ w hw =>
    (hmemB ψ).1 hψ w (hBA w hw)
  have h0' : EuclideanSpace.single (0 : ι → Fin 2) (1 : ℂ) ∈
      groundSpace (diagonalHamiltonian EB) := by
    rw [hmemB]
    intro w hw
    have hw0 : w ≠ 0 := fun h => hw (h ▸ hB0)
    simp [hw0]
  exact ⟨isTQO1_of_single (L := fun _ : ι => Fin 2) 0 _ hG A,
    isTQO2_of_single (L := fun _ : ι => Fin 2) 0 _ _ A hG h0 hG' h0'⟩

/-- The schema that charges a qubit away from `0` the inverse of the number of sites in its
closed star is stable: its ground states are the multiples of the product state `|0…0⟩` on
every triangulation, and the terms of the sites of a region already force its qubits to be in the
state `0`. -/
theorem isStable_starWeightedSchema (c : Set ℕ) : (starWeightedSchema c).IsStable := by
  classical
  refine ⟨1, one_pos, 1, one_pos, fun Y _ _ _ _ T v r _ _ _ => ?_⟩
  rw [starWeightedSchema_hamiltonian c (isSurfaceComplex_complex T),
    HamiltonianSchema.regionHamiltonian,
    sum_localOpOn_starWeightedSchema c (isSurfaceComplex_complex T)]
  refine isTQO_of_diagonal _ _ _ (starWeightedEnergy_zero c T.complex)
    (starWeightedEnergy_pos c T.complex) (starWeightedPartEnergy_zero c T.complex _)
    (starWeightedPartEnergy_nonneg c T.complex _) ?_
  rintro w ⟨i, hi, hwi⟩
  exact (starWeightedPartEnergy_pos c T.complex _ w i (Finset.mem_filter.2
    ⟨Finset.mem_univ _, starSites_subset_starNeighbourhood hi⟩) hwi).ne'

/-- The Hamiltonian of a region for the rescaled schema is the rescaled Hamiltonian of the
region. -/
theorem HamiltonianSchema.scale_regionHamiltonian (a : ℝ) (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) (B : Finset (sites c K)) :
    (S.scale a).regionHamiltonian K B = (a : ℂ) • S.regionHamiltonian K B := by
  classical
  exact sum_localOpOn_scale a S K _

/-- A stable schema rescaled by a positive number is stable: the ground spaces of its
Hamiltonians and of their regions do not change. -/
theorem HamiltonianSchema.IsStable.scale {S : HamiltonianSchema d c} (hS : S.IsStable) {b : ℝ}
    (hb : 0 < b) : (S.scale b).IsStable := by
  obtain ⟨a, ha, α, hα, h⟩ := hS
  refine ⟨a, ha, α, hα, fun Y _ _ _ _ T v r hr hdisk hbeyond => ?_⟩
  rw [HamiltonianSchema.scale_hamiltonian, HamiltonianSchema.scale_regionHamiltonian,
    groundSpace_smul _ hb, groundSpace_smul _ hb]
  exact h Y T v r hr hdisk hbeyond

end Schemas

end Quantum
