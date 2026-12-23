/-
The diagonal change of basis from the relations of the blocks.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SwapBlocks

/-!
# Blocks with the quadratic relation and the relation of Jucys–Murphy elements

On a graded graph with at most two paths of two steps between two vertices, blocks with a
quadratic relation which move the scalars `x` of one step to those of the next have their
diagonal entries and the products of the others fixed.  So two families of them, both with the
relation of cubes, differ by nonzero scalars of the edges.

## Main definitions and results

* `FarTopology.ConformalBlocks.IsBoxGraph`: what is asked of the graph.
* `FarTopology.ConformalBlocks.HasBlockRelations`: what is asked of the blocks.
* `FarTopology.ConformalBlocks.IsBoxGraph.offDiag_ne_zero`,
  `FarTopology.ConformalBlocks.IsBoxGraph.diag_ne_diag`: what Schur's lemma uses.
* `FarTopology.ConformalBlocks.IsBoxGraph.exists_scalars`: the change of basis.
-/

namespace FarTopology.ConformalBlocks

variable {k : Type*} [Field k] {I : ℕ → Type*} (edge : ∀ m, I m → I (m + 1) → Prop)
  (a b : k) (x : ∀ m, I m → I (m + 1) → k)

/-- A graded graph with squares and cubes and scalars of the edges which tell the steps out of
one vertex apart. -/
structure IsBoxGraph : Prop where
  /-- One vertex with one step. -/
  subsingleton_one : Subsingleton (I 1)
  /-- Two predecessors have one common predecessor. -/
  meet : ∀ m (μ μ' : I (m + 1)) (ν : I (m + 1 + 1)), edge (m + 1) μ ν → edge (m + 1) μ' ν →
    μ ≠ μ' → ∃! ρ, edge m ρ μ ∧ edge m ρ μ'
  /-- Two vertices have at most one common predecessor. -/
  below : ∀ m (u u' : I (m + 1)) (ν ν' : I (m + 2)), edge (m + 1) u ν → edge (m + 1) u ν' →
    edge (m + 1) u' ν → edge (m + 1) u' ν' → ν ≠ ν' → u = u'
  /-- At most two paths join two vertices in two steps. -/
  two : ∀ m σ ρ ρ' ρ'' ν, edge m σ ρ → edge m σ ρ' → edge m σ ρ'' → edge (m + 1) ρ ν →
    edge (m + 1) ρ' ν → edge (m + 1) ρ'' ν → ρ = ρ' ∨ ρ = ρ'' ∨ ρ' = ρ''
  /-- Three predecessors lie over a cube. -/
  cubes : ∀ m (A B C : I (m + 1 + 1)) (ν : I (m + 1 + 1 + 1)) (a b d : I (m + 1)),
    edge _ A ν → edge _ B ν → edge _ C ν → A ≠ B → A ≠ C → B ≠ C → edge _ b A → edge _ d A →
    edge _ a B → edge _ d B → edge _ a C → edge _ b C →
    b ≠ d ∧ a ≠ d ∧ a ≠ b ∧ ∃ σ, edge m σ a ∧ edge m σ b ∧ edge m σ d
  /-- The product of the eigenvalues is not zero. -/
  eigen_mul : a * b ≠ 0
  /-- The eigenvalues are not opposite. -/
  eigen_add : a + b ≠ 0
  /-- The scalars are not zero. -/
  scalar_ne_zero : ∀ m μ ν, edge m μ ν → x m μ ν ≠ 0
  /-- The scalars tell the steps out of a vertex apart. -/
  separates : ∀ m μ ν ν', edge m μ ν → edge m μ ν' → ν ≠ ν' → x m μ ν ≠ x m μ ν'
  /-- Round a square they are exchanged. -/
  square : ∀ m σ ρ ρ' ν, edge m σ ρ → edge m σ ρ' → edge (m + 1) ρ ν → edge (m + 1) ρ' ν →
    ρ ≠ ρ' → x (m + 1) ρ ν = -(a * b) * x m σ ρ'
  /-- The two sides of a square are not in one ratio with the eigenvalues. -/
  generic : ∀ m σ ρ ρ' ν, edge m σ ρ → edge m σ ρ' → edge (m + 1) ρ ν → edge (m + 1) ρ' ν →
    ρ ≠ ρ' → a * x m σ ρ + b * x m σ ρ' ≠ 0

variable [∀ m, Fintype (I m)] [∀ m, DecidableEq (I m)]
  (g : ∀ m, I m → I (m + 1) → I (m + 1) → I (m + 2) → k)

/-- The relations of the blocks: row `ρ'`, column `ρ`. -/
structure HasBlockRelations : Prop where
  /-- Off the paths the entries vanish. -/
  eq_zero : ∀ m σ ρ' ρ ν, ¬(edge m σ ρ ∧ edge (m + 1) ρ ν) ∨
    ¬(edge m σ ρ' ∧ edge (m + 1) ρ' ν) → g m σ ρ' ρ ν = 0
  /-- The quadratic relation. -/
  quadratic : ∀ m σ ρ' ρ'' ν, edge m σ ρ'' → edge (m + 1) ρ'' ν →
    ∑ ρ, g m σ ρ' ρ ν * g m σ ρ ρ'' ν =
      (a + b) * g m σ ρ' ρ'' ν - if ρ' = ρ'' then a * b else 0
  /-- The blocks move the scalars to those of the next step. -/
  twist : ∀ m σ ρ' ρ'' ν, edge m σ ρ'' → edge (m + 1) ρ'' ν →
    ∑ ρ, g m σ ρ' ρ ν * x m σ ρ * g m σ ρ ρ'' ν = if ρ' = ρ'' then x (m + 1) ρ'' ν else 0

variable {edge a b x g}

/-- **A block with one path**: its entry is fixed by the scalars. -/
theorem HasBlockRelations.single (h : HasBlockRelations edge a b x g) {m : ℕ} {σ : I m}
    {ρ : I (m + 1)} {ν : I (m + 2)} (h₁ : edge m σ ρ) (h₂ : edge (m + 1) ρ ν)
    (hone : ∀ ρ', edge m σ ρ' → edge (m + 1) ρ' ν → ρ' = ρ) :
    (a + b) * x m σ ρ * g m σ ρ ρ ν = x (m + 1) ρ ν + a * b * x m σ ρ := by
  have hq := h.quadratic m σ ρ ρ ν h₁ h₂
  have ht := h.twist m σ ρ ρ ν h₁ h₂
  have hz : ∀ ρ', ρ' ≠ ρ → g m σ ρ' ρ ν = 0 := fun ρ' hne =>
    h.eq_zero m σ ρ' ρ ν (Or.inr fun hp => hne (hone ρ' hp.1 hp.2))
  rw [Finset.sum_eq_single ρ (fun ρ' _ hne => by rw [hz ρ' hne, mul_zero])
    (fun hn => absurd (Finset.mem_univ ρ) hn), if_pos rfl] at hq ht
  linear_combination ht - x m σ ρ * hq

open Matrix in
/-- **A block with two paths**: the hypotheses of the two-by-two seminormal block. -/
theorem HasBlockRelations.pair (H : IsBoxGraph edge a b x)
    (h : HasBlockRelations edge a b x g) {m : ℕ} {σ : I m} {ρ ρ' : I (m + 1)} {ν : I (m + 2)}
    (h₁ : edge m σ ρ) (h₁' : edge m σ ρ') (h₂ : edge (m + 1) ρ ν) (h₂' : edge (m + 1) ρ' ν)
    (hne : ρ ≠ ρ') :
    let G : Matrix (Fin 2) (Fin 2) k :=
      !![g m σ ρ ρ ν, g m σ ρ ρ' ν; g m σ ρ' ρ ν, g m σ ρ' ρ' ν]
    (G - a • 1) * (G - b • 1) = 0 ∧
      G * !![x m σ ρ, 0; 0, x m σ ρ'] * G = (-(a * b)) • !![x m σ ρ', 0; 0, x m σ ρ] := by
  intro G
  have key : ∀ (w : I (m + 1) → k) (i j : I (m + 1)),
      ∑ u, g m σ i u ν * w u * g m σ u j ν =
        g m σ i ρ ν * w ρ * g m σ ρ j ν + g m σ i ρ' ν * w ρ' * g m σ ρ' j ν := fun w i j => by
    rw [← Finset.sum_pair (f := fun u => g m σ i u ν * w u * g m σ u j ν) hne]
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
    rw [h.eq_zero m σ i u ν (Or.inl fun hp => ?_), zero_mul, zero_mul]
    rcases H.two m σ ρ ρ' u ν h₁ h₁' hp.1 h₂ h₂' hp.2 with e | e | e
    · exact hne e
    · exact hu (by simp [e])
    · exact hu (by simp [e])
  have hq : ∀ i j, edge m σ j → edge (m + 1) j ν →
      g m σ i ρ ν * g m σ ρ j ν + g m σ i ρ' ν * g m σ ρ' j ν =
        (a + b) * g m σ i j ν - if i = j then a * b else 0 := fun i j hj hj' => by
    simpa [h.quadratic m σ i j ν hj hj'] using (key 1 i j).symm
  have ht : ∀ i j, edge m σ j → edge (m + 1) j ν →
      g m σ i ρ ν * x m σ ρ * g m σ ρ j ν + g m σ i ρ' ν * x m σ ρ' * g m σ ρ' j ν =
        if i = j then x (m + 1) j ν else 0 := fun i j hj hj' =>
    ((key (x m σ) i j).symm).trans (h.twist m σ i j ν hj hj')
  have q00 := hq ρ ρ h₁ h₂
  have q01 := hq ρ ρ' h₁' h₂'
  have q10 := hq ρ' ρ h₁ h₂
  have q11 := hq ρ' ρ' h₁' h₂'
  have t00 := ht ρ ρ h₁ h₂
  have t01 := ht ρ ρ' h₁' h₂'
  have t10 := ht ρ' ρ h₁ h₂
  have t11 := ht ρ' ρ' h₁' h₂'
  simp only [if_pos, if_neg hne, if_neg hne.symm] at q00 q01 q10 q11 t00 t01 t10 t11
  rw [H.square m σ ρ ρ' ν h₁ h₁' h₂ h₂' hne] at t00
  rw [H.square m σ ρ' ρ ν h₁' h₁ h₂' h₂ hne.symm] at t11
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · linear_combination q00
  · linear_combination q01
  · linear_combination q10
  · linear_combination q11
  · linear_combination t00
  · linear_combination t01
  · linear_combination t10
  · linear_combination t11

/-- The entries off the diagonal do not vanish. -/
theorem IsBoxGraph.offDiag_ne_zero (H : IsBoxGraph edge a b x)
    (h : HasBlockRelations edge a b x g) {m : ℕ} {σ : I m} {ρ ρ' : I (m + 1)} {ν : I (m + 2)}
    (h₁ : edge m σ ρ) (h₁' : edge m σ ρ') (h₂ : edge (m + 1) ρ ν) (h₂' : edge (m + 1) ρ' ν)
    (hne : ρ ≠ ρ') : g m σ ρ ρ' ν * g m σ ρ' ρ ν ≠ 0 := by
  obtain ⟨hq, hL⟩ := h.pair H h₁ h₁' h₂ h₂' hne
  simpa using swapBlock_offDiag_ne_zero hq hL H.eigen_mul
    (H.generic m σ ρ ρ' ν h₁ h₁' h₂ h₂' hne) (H.generic m σ ρ' ρ ν h₁' h₁ h₂' h₂ hne.symm)

/-- Two vertices over one path do not share its entry. -/
theorem IsBoxGraph.diag_ne_diag (H : IsBoxGraph edge a b x)
    (h : HasBlockRelations edge a b x g) {m : ℕ} {σ : I m} {ρ : I (m + 1)} {ν ν' : I (m + 2)}
    (h₁ : edge m σ ρ) (h₂ : edge (m + 1) ρ ν) (h₂' : edge (m + 1) ρ ν') (hne : ν ≠ ν')
    (hone : ∀ ρ', edge m σ ρ' → (edge (m + 1) ρ' ν ∨ edge (m + 1) ρ' ν') → ρ' = ρ) :
    g m σ ρ ρ ν ≠ g m σ ρ ρ ν' := fun e => by
  have e₁ := h.single h₁ h₂ fun ρ' u v => hone ρ' u (Or.inl v)
  have e₂ := h.single h₁ h₂' fun ρ' u v => hone ρ' u (Or.inr v)
  rw [e] at e₁
  exact H.separates (m + 1) ρ ν ν' h₂ h₂' hne (by linear_combination e₂ - e₁)

variable {g' : ∀ m, I m → I (m + 1) → I (m + 1) → I (m + 2) → k}

open scoped Classical in
/-- **The change of basis**: two families of blocks with the relations and the relation of cubes
differ by nonzero scalars of the edges. -/
theorem IsBoxGraph.exists_scalars (H : IsBoxGraph edge a b x)
    (h : HasBlockRelations edge a b x g) (h' : HasBlockRelations edge a b x g')
    (hcube : ∀ f ∈ ({g, g'} : Set (∀ m, I m → I (m + 1) → I (m + 1) → I (m + 2) → k)),
      ∀ m σ (p q r : I (m + 1)) (pq qr pr : I (m + 1 + 1)) ν, edge m σ p → edge m σ q →
      edge m σ r → edge _ p pq → edge _ q pq → edge _ q qr → edge _ r qr → edge _ p pr →
      edge _ r pr → edge _ pq ν → edge _ qr ν → edge _ pr ν → p ≠ q → q ≠ r → p ≠ r →
      pq ≠ qr → pq ≠ pr → qr ≠ pr →
      f m σ p q pq * f (m + 1) q pq qr ν * f m σ q r qr =
        f (m + 1) p pq pr ν * f m σ p r pr * f (m + 1) r pr qr ν) :
    ∃ c : ∀ m, I m → I (m + 1) → k, (∀ m μ ν, c m μ ν ≠ 0) ∧
      ∀ m ρ μ μ' ν, edge m ρ μ → edge m ρ μ' → edge (m + 1) μ ν → edge (m + 1) μ' ν →
        g' m ρ μ μ' ν * (c m ρ μ' * c (m + 1) μ' ν) =
          g m ρ μ μ' ν * (c m ρ μ * c (m + 1) μ ν) := by
  have := H.subsingleton_one
  have hdiag : ∀ m σ ρ ν, edge m σ ρ → edge (m + 1) ρ ν → g' m σ ρ ρ ν = g m σ ρ ρ ν := by
    intro m σ ρ ν h₁ h₂
    by_cases hone : ∀ ρ', edge m σ ρ' → edge (m + 1) ρ' ν → ρ' = ρ
    · exact mul_left_cancel₀ (mul_ne_zero H.eigen_add (H.scalar_ne_zero m σ ρ h₁))
        ((h'.single h₁ h₂ hone).trans (h.single h₁ h₂ hone).symm)
    · push Not at hone
      obtain ⟨ρ', h₁', h₂', hne⟩ := hone
      obtain ⟨hq, hL⟩ := h.pair H h₁ h₁' h₂ h₂' hne.symm
      obtain ⟨hq', hL'⟩ := h'.pair H h₁ h₁' h₂ h₂' hne.symm
      have e := (swapBlock_diag hq hL H.eigen_mul).1
      have e' := (swapBlock_diag hq' hL' H.eigen_mul).1
      simp at e e'
      exact mul_left_cancel₀ (sub_ne_zero.2 (H.separates m σ ρ ρ' h₁ h₁' hne.symm))
        (e'.trans e.symm)
  refine exists_edgeScalars edge g g' H.meet H.cubes hdiag (fun m σ ρ ρ' ν h₁ h₁' h₂ h₂' hne => ?_)
    hcube
  refine ⟨?_, H.offDiag_ne_zero h h₁ h₁' h₂ h₂' hne⟩
  have e := swapBlock_offDiag (h.pair H h₁ h₁' h₂ h₂' hne).1
  have e' := swapBlock_offDiag (h'.pair H h₁ h₁' h₂ h₂' hne).1
  simp at e e'
  rw [e, e', hdiag m σ ρ ν h₁ h₂]

end FarTopology.ConformalBlocks
