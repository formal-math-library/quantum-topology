/-
Spaces of paths in a graded graph with seminormal operators: uniqueness and Schur's lemma.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SwapBlocks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Towers of path spaces

In a graded graph give every vertex a space which is the product of the spaces of its predecessors,
with lines at the roots, and operators between neighbouring steps given by blocks.  The braid
relation gives the hexagon of the blocks, blocks which differ by scalars of the edges give
isomorphic towers, and the operators below a vertex have only scalars for intertwiners.

## Main results

* `FarTopology.ConformalBlocks.IsPathTower.cube`: the hexagon.
* `FarTopology.ConformalBlocks.IsPathTower.exists_intertwiner`: isomorphic towers.
* `FarTopology.ConformalBlocks.IsPathTower.schur`: Schur's lemma.
-/

open Function Module

noncomputable section

namespace FarTopology.ConformalBlocks

variable {K : Type*} [Field K] {I : ℕ → Type*} [∀ m, Fintype (I m)]
  (edge : ∀ m, I m → I (m + 1) → Prop)
  {X : ∀ m, I m → Type*} [∀ m ν, AddCommGroup (X m ν)] [∀ m ν, Module K (X m ν)]

/-- Spaces of paths with operators at neighbouring steps: the space of a vertex is the product of
those of its predecessors by the steps, a turn below the last step commutes with it, and the turn
at the last two steps has the blocks `g` (row `ρ'`, column `ρ`). -/
structure IsPathTower (g : ∀ m, I m → I (m + 1) → I (m + 1) → I (m + 2) → K)
    (step : ∀ m (μ : I m) (ν : I (m + 1)), X (m + 1) ν →ₗ[K] X m μ)
    (turn : ∀ m (_i : ℕ) (ν : I m), X m ν →ₗ[K] X m ν) : Prop where
  root : ∀ ν, Module.finrank K (X 0 ν) = 1
  step_eq_zero : ∀ m μ ν, ¬edge m μ ν → step m μ ν = 0
  block_eq_zero : ∀ m σ ρ' ρ ν, ¬(edge m σ ρ ∧ edge (m + 1) ρ ν) ∨
    ¬(edge m σ ρ' ∧ edge (m + 1) ρ' ν) → g m σ ρ' ρ ν = 0
  ext : ∀ m ν (x : X (m + 1) ν), (∀ μ, edge m μ ν → step m μ ν x = 0) → x = 0
  exists_eq : ∀ m ν (f : ∀ μ, X m μ), ∃ x, ∀ μ, edge m μ ν → step m μ ν x = f μ
  step_turn : ∀ m i, i + 1 < m → ∀ μ ν x,
    step m μ ν (turn (m + 1) i ν x) = turn m i μ (step m μ ν x)
  step_step_turn : ∀ m σ ρ' ν x, step m σ ρ' (step (m + 1) ρ' ν (turn (m + 2) m ν x)) =
    ∑ ρ, g m σ ρ' ρ ν • step m σ ρ (step (m + 1) ρ ν x)

variable {edge} {g : ∀ m, I m → I (m + 1) → I (m + 1) → I (m + 2) → K}
  {step : ∀ m (μ : I m) (ν : I (m + 1)), X (m + 1) ν →ₗ[K] X m μ}
  {turn : ∀ m (_i : ℕ) (ν : I m), X m ν →ₗ[K] X m ν}

/-- Two elements with the same steps are equal. -/
theorem IsPathTower.eq_of_step_eq (T : IsPathTower edge g step turn) {m : ℕ} {ν : I (m + 1)}
    {x y : X (m + 1) ν} (h : ∀ μ, edge m μ ν → step m μ ν x = step m μ ν y) : x = y :=
  sub_eq_zero.1 (T.ext m ν _ fun μ hμ => by rw [map_sub, h μ hμ, sub_self])

/-- The space of a vertex is the product of those of its predecessors. -/
theorem IsPathTower.exists_linearEquiv (T : IsPathTower edge g step turn) (m : ℕ) (ν : I (m + 1)) :
    ∃ E : X (m + 1) ν ≃ₗ[K] ∀ μ : {μ : I m // edge m μ ν}, X m μ.1,
      ∀ x μ, E x μ = step m μ.1 ν x := by
  classical
  refine ⟨LinearEquiv.ofBijective
    (LinearMap.pi fun μ : {μ : I m // edge m μ ν} => step m μ.1 ν)
    ⟨fun x y h => T.eq_of_step_eq fun μ hμ => congrFun h ⟨μ, hμ⟩, fun f => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨x, hx⟩ := T.exists_eq m ν fun μ => if h : edge m μ ν then f ⟨μ, h⟩ else 0
  exact ⟨x, funext fun μ => (hx μ.1 μ.2).trans (dif_pos μ.2)⟩

/-- The paths through one last edge form a summand. -/
theorem IsPathTower.exists_single (T : IsPathTower edge g step turn) {m : ℕ} {μ : I m}
    {ν : I (m + 1)} (hμ : edge m μ ν) :
    ∃ ι : X m μ →ₗ[K] X (m + 1) ν, (∀ y, step m μ ν (ι y) = y) ∧
      ∀ μ', μ' ≠ μ → ∀ y, step m μ' ν (ι y) = 0 := by
  classical
  obtain ⟨E, hE⟩ := T.exists_linearEquiv m ν
  let ι := E.symm.toLinearMap ∘ₗ
    LinearMap.single K (fun μ' : {μ // edge m μ ν} => X m μ'.1) ⟨μ, hμ⟩
  refine ⟨ι, fun y => ?_, fun μ' hne y => ?_⟩
  · exact (hE _ ⟨μ, hμ⟩).symm.trans (by simp [ι])
  · by_cases h : edge m μ' ν
    · exact (hE _ ⟨μ', h⟩).symm.trans (by
        simp [ι, show (⟨μ', h⟩ : {μ // edge m μ ν}) ≠ ⟨μ, hμ⟩ from
          fun e => hne (congrArg Subtype.val e)])
    · rw [T.step_eq_zero m μ' ν h, LinearMap.zero_apply]

/-- **Every space of a reached vertex is not zero.** -/
theorem IsPathTower.nontrivial (T : IsPathTower edge g step turn)
    (hpred : ∀ m ν, ∃ μ, edge m μ ν) : ∀ m ν, Nontrivial (X m ν)
  | 0, ν => Module.nontrivial_of_finrank_eq_succ (T.root ν)
  | m + 1, ν => by
    obtain ⟨μ, hμ⟩ := hpred m ν
    obtain ⟨ι, hι, -⟩ := T.exists_single hμ
    have := T.nontrivial hpred m μ
    exact (LeftInverse.injective hι).nontrivial

/-- **The braid relation gives the relation of cubes.** -/
theorem IsPathTower.cube (T : IsPathTower edge g step turn) (hpred : ∀ m ν, ∃ μ, edge m μ ν)
    (hbraid : ∀ m ν x, turn (m + 3) m ν (turn (m + 3) (m + 1) ν (turn (m + 3) m ν x)) =
      turn (m + 3) (m + 1) ν (turn (m + 3) m ν (turn (m + 3) (m + 1) ν x)))
    {m : ℕ} {σ : I m} {x y z : I (m + 1)} {xy yz xz : I (m + 1 + 1)} {ν : I (m + 1 + 1 + 1)}
    (hx : edge m σ x) (hy : edge m σ y) (hz : edge m σ z) (hxxy : edge _ x xy)
    (hyxy : edge _ y xy) (hyyz : edge _ y yz) (hzyz : edge _ z yz) (hxxz : edge _ x xz)
    (hzxz : edge _ z xz) (hxy : edge _ xy ν) (hyz : edge _ yz ν) (hxz : edge _ xz ν)
    (hbelow : ∀ u, edge _ u xy → edge _ u yz → u = y)
    (habove : ∀ v, edge _ x v → edge _ z v → edge _ v ν → v = xz) :
    g m σ x y xy * g (m + 1) y xy yz ν * g m σ y z yz =
      g (m + 1) x xy xz ν * g m σ x z xz * g (m + 1) z xz yz ν := by
  classical
  let P := {p : I (m + 1) × I (m + 1 + 1) //
    edge m σ p.1 ∧ edge (m + 1) p.1 p.2 ∧ edge (m + 1 + 1) p.2 ν}
  let ψ : X (m + 1 + 1 + 1) ν → P → X m σ := fun w p =>
    step m σ p.1.1 (step (m + 1) p.1.1 p.1.2 (step (m + 1 + 1) p.1.2 ν w))
  let act : Matrix P P K → (P → X m σ) → P → X m σ := fun M f p => ∑ q, M p q • f q
  have act_mul : ∀ M N f, act (M * N) f = act M (act N f) := fun M N f => funext fun p => by
    simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  let G₁ : Matrix P P K := fun p q =>
    if p.1.2 = q.1.2 then g m σ p.1.1 q.1.1 p.1.2 else 0
  let G₂ : Matrix P P K := fun p q =>
    if p.1.1 = q.1.1 then g (m + 1) p.1.1 p.1.2 q.1.2 ν else 0
  have h₁ : ∀ w, ψ (turn (m + 3) m ν w) = act G₁ (ψ w) := fun w => funext fun p => by
    have e := T.step_turn (m + 2) m (by omega) p.1.2 ν w
    show step m σ p.1.1 (step (m + 1) p.1.1 p.1.2 (step (m + 2) p.1.2 ν (turn (m + 2 + 1) m ν w))) =
      _
    rw [e, T.step_step_turn]
    simp only [act, G₁, ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij_ne_zero (fun ρ _ h => ⟨(ρ, p.1.2), ?_⟩) ?_ ?_ ?_ ?_)
    · have hρ : edge m σ ρ ∧ edge (m + 1) ρ p.1.2 := by
        by_contra hn
        exact h (by rw [T.block_eq_zero m σ p.1.1 ρ p.1.2 (Or.inl hn), zero_smul])
      exact ⟨hρ.1, hρ.2, p.2.2.2⟩
    · intro ρ _ _
      simp
    · intro a _ _ b _ _ hab
      exact congrArg (fun q : P => q.1.1) hab
    · rintro ⟨⟨u, v⟩, hu⟩ hv h
      obtain rfl : p.1.2 = v := (Finset.mem_filter.1 hv).2
      exact ⟨u, Finset.mem_univ _, h, rfl⟩
    · intro ρ _ _
      rfl
  have h₂ : ∀ w, ψ (turn (m + 3) (m + 1) ν w) = act G₂ (ψ w) := fun w => funext fun p => by
    show step m σ p.1.1 (step (m + 1) p.1.1 p.1.2
      (step (m + 1 + 1) p.1.2 ν (turn (m + 1 + 2) (m + 1) ν w))) = _
    rw [T.step_step_turn, map_sum]
    simp only [map_smul, act, G₂, ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij_ne_zero (fun ρ _ h => ⟨(p.1.1, ρ), ?_⟩) ?_ ?_ ?_ ?_)
    · have hρ : edge (m + 1) p.1.1 ρ ∧ edge (m + 1 + 1) ρ ν := by
        by_contra hn
        exact h (by rw [T.block_eq_zero (m + 1) p.1.1 p.1.2 ρ ν (Or.inl hn), zero_smul])
      exact ⟨p.2.1, hρ.1, hρ.2⟩
    · intro ρ _ _
      simp
    · intro a _ _ b _ _ hab
      exact congrArg (fun q : P => q.1.2) hab
    · rintro ⟨⟨u, v⟩, hu⟩ hv h
      obtain rfl : p.1.1 = u := (Finset.mem_filter.1 hv).2
      exact ⟨v, Finset.mem_univ _, h, rfl⟩
    · intro ρ _ _
      rfl
  -- every family of values on the paths is taken
  have hsurj : Surjective ψ := fun f => by
    have h0 : ∀ u v, ∃ w : X (m + 1) u, ∀ h : edge m σ u ∧ edge (m + 1) u v ∧ edge (m + 1 + 1) v ν,
        step m σ u w = f ⟨(u, v), h⟩ := fun u v => by
      by_cases h : edge m σ u ∧ edge (m + 1) u v ∧ edge (m + 1 + 1) v ν
      · obtain ⟨ι, hι, -⟩ := T.exists_single h.1
        exact ⟨ι (f ⟨(u, v), h⟩), fun _ => hι _⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose w hw using h0
    choose a ha using fun v => T.exists_eq (m + 1) v fun u => w u v
    obtain ⟨b, hb⟩ := T.exists_eq (m + 1 + 1) ν a
    refine ⟨b, funext fun p => ?_⟩
    show step m σ p.1.1 (step (m + 1) p.1.1 p.1.2 (step (m + 1 + 1) p.1.2 ν b)) = f p
    rw [hb _ p.2.2.2, ha _ _ p.2.2.1, hw _ _ p.2]
  have := T.nontrivial hpred m σ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X m σ)
  refine cube_of_braid edge g σ ν G₁ G₂ (fun _ _ => rfl) (fun _ _ => rfl)
    (Matrix.ext fun p q => ?_) hx hy hz hxxy hyxy hyyz hzyz hxxz hzxz hxy hyz hxz hbelow habove
  obtain ⟨w, hw⟩ := hsurj (Pi.single q v₀)
  have h := congrFun (congrArg ψ (hbraid m ν w)) p
  rw [h₁, h₂, h₁, h₂, h₁, h₂, ← act_mul, ← act_mul, ← act_mul, ← act_mul, hw] at h
  have hsingle : ∀ M : Matrix P P K, act M (Pi.single q v₀) p = M p q • v₀ := fun M => by
    simp only [act]
    rw [Finset.sum_eq_single q (fun r _ hr => by rw [Pi.single_eq_of_ne hr, smul_zero])
      (fun hq => absurd (Finset.mem_univ q) hq), Pi.single_eq_same]
  rw [hsingle, hsingle] at h
  exact smul_left_injective K hv₀ h

variable {X' : ∀ m, I m → Type*} [∀ m ν, AddCommGroup (X' m ν)] [∀ m ν, Module K (X' m ν)]
  {g' : ∀ m, I m → I (m + 1) → I (m + 1) → I (m + 2) → K}
  {step' : ∀ m (μ : I m) (ν : I (m + 1)), X' (m + 1) ν →ₗ[K] X' m μ}
  {turn' : ∀ m (_i : ℕ) (ν : I m), X' m ν →ₗ[K] X' m ν}

/-- **Two towers whose blocks differ by scalars of the edges are carried into each other.** -/
theorem IsPathTower.exists_intertwiner (T : IsPathTower edge g step turn)
    (T' : IsPathTower edge g' step' turn')
    (c : ∀ m, I m → I (m + 1) → K) (hc : ∀ m μ ν, c m μ ν ≠ 0)
    (hgc : ∀ m ρ μ μ' ν, edge m ρ μ → edge m ρ μ' → edge (m + 1) μ ν → edge (m + 1) μ' ν →
        g' m ρ μ μ' ν * (c m ρ μ' * c (m + 1) μ' ν) =
          g m ρ μ μ' ν * (c m ρ μ * c (m + 1) μ ν)) :
    ∃ Φ : ∀ m ν, X m ν →ₗ[K] X' m ν, (∀ m ν, Function.Bijective (Φ m ν)) ∧
      (∀ m μ ν x, step' m μ ν (Φ (m + 1) ν x) = c m μ ν • Φ m μ (step m μ ν x)) ∧
      ∀ m i, i + 1 < m → ∀ ν x, Φ m ν (turn m i ν x) = turn' m i ν (Φ m ν x) := by
  classical
  have h0 : ∀ ν, Nonempty (X 0 ν ≃ₗ[K] X' 0 ν) := fun ν => by
    have := Module.finite_of_finrank_eq_succ (T.root ν)
    have := Module.finite_of_finrank_eq_succ (T'.root ν)
    exact ⟨LinearEquiv.ofFinrankEq _ _ ((T.root ν).trans (T'.root ν).symm)⟩
  have hs : ∀ m (Φ : ∀ μ, X m μ ≃ₗ[K] X' m μ) (ν : I (m + 1)),
      ∃ Ψ : X (m + 1) ν ≃ₗ[K] X' (m + 1) ν,
        ∀ μ x, step' m μ ν (Ψ x) = c m μ ν • Φ μ (step m μ ν x) := fun m Φ ν => by
    obtain ⟨E, hE⟩ := T.exists_linearEquiv m ν
    obtain ⟨E', hE'⟩ := T'.exists_linearEquiv m ν
    let P : (∀ μ : {μ : I m // edge m μ ν}, X m μ.1) ≃ₗ[K]
        ∀ μ : {μ : I m // edge m μ ν}, X' m μ.1 := LinearEquiv.piCongrRight fun μ =>
      (Φ μ.1).trans (LinearEquiv.smulOfUnit (Units.mk0 (c m μ.1 ν) (hc m μ.1 ν)))
    refine ⟨(E.trans P).trans E'.symm, fun μ x => ?_⟩
    by_cases h : edge m μ ν
    · exact (hE' _ ⟨μ, h⟩).symm.trans (by simp [P, hE]; rfl)
    · simp [T.step_eq_zero m μ ν h, T'.step_eq_zero m μ ν h]
  choose next hnext using hs
  let Φ : ∀ m ν, X m ν ≃ₗ[K] X' m ν := fun m =>
    Nat.rec (motive := fun m => ∀ ν, X m ν ≃ₗ[K] X' m ν) (fun ν => (h0 ν).some) next m
  have hΦ : ∀ m μ ν x,
      step' m μ ν (Φ (m + 1) ν x) = c m μ ν • Φ m μ (step m μ ν x) := fun m μ ν x =>
    hnext m (Φ m) ν μ x
  refine ⟨fun m ν => (Φ m ν).toLinearMap, fun m ν => (Φ m ν).bijective, hΦ, ?_⟩
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi ν x
    refine T'.eq_of_step_eq fun μ hμ => ?_
    show step' j μ ν (Φ (j + 1) ν (turn (j + 1) i ν x)) =
      step' j μ ν (turn' (j + 1) i ν (Φ (j + 1) ν x))
    rcases Nat.lt_or_ge (i + 1) j with hij | hij
    · rw [hΦ, T.step_turn j i hij, T'.step_turn j i hij, hΦ, map_smul]
      exact congrArg _ (ih i hij μ _)
    · obtain rfl : j = i + 1 := by omega
      refine T'.eq_of_step_eq fun σ hσ => ?_
      show step' i σ μ (step' (i + 1) μ ν (Φ (i + 2) ν (turn (i + 2) i ν x))) =
        step' i σ μ (step' (i + 1) μ ν (turn' (i + 2) i ν (Φ (i + 2) ν x)))
      rw [hΦ, map_smul, hΦ, T.step_step_turn, T'.step_step_turn, map_sum, Finset.smul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [hΦ, map_smul (step' i σ ρ), hΦ, map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      by_cases hρ : edge i σ ρ ∧ edge (i + 1) ρ ν
      · linear_combination -hgc i σ μ ρ ν hσ hρ.1 hμ hρ.2
      · rw [T.block_eq_zero i σ μ ρ ν (Or.inl hρ), T'.block_eq_zero i σ μ ρ ν (Or.inl hρ)]
        ring

/-- An endomorphism of a line is a scalar. -/
theorem exists_smul_of_forall_exists_smul {M : Type*} [AddCommGroup M] [Module K M] {v : M}
    (hv : ∀ x, ∃ a : K, a • v = x) (S : M →ₗ[K] M) : ∃ k : K, ∀ x, S x = k • x := by
  obtain ⟨k, hk⟩ := hv (S v)
  refine ⟨k, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hv x
  rw [map_smul, ← hk, smul_comm]

/-- **Schur's lemma**: a map commuting with the turns below is a scalar, and zero between two
vertices. -/
theorem IsPathTower.schur (T : IsPathTower edge g step turn)
    [Subsingleton (I 0)] [Subsingleton (I 1)] (hpred : ∀ m ν, ∃ μ, edge m μ ν)
    (hmeet : ∀ m (μ μ' : I (m + 1)) (ν : I (m + 2)), edge (m + 1) μ ν →
      edge (m + 1) μ' ν → μ ≠ μ' → ∃ ρ, edge m ρ μ ∧ edge m ρ μ')
    (hbelow : ∀ m (u u' : I (m + 1)) (ν ν' : I (m + 2)), edge (m + 1) u ν → edge (m + 1) u ν' →
      edge (m + 1) u' ν → edge (m + 1) u' ν' → ν ≠ ν' → u = u')
    (hoff : ∀ m ρ μ μ' ν, edge m ρ μ → edge m ρ μ' → edge (m + 1) μ ν → edge (m + 1) μ' ν →
      μ ≠ μ' → g m ρ μ μ' ν ≠ 0)
    (hsep : ∀ m σ ρ ν ν', edge m σ ρ → edge (m + 1) ρ ν → edge (m + 1) ρ ν' → ν ≠ ν' →
      (∀ ρ', edge m σ ρ' → (edge (m + 1) ρ' ν ∨ edge (m + 1) ρ' ν') → ρ' = ρ) →
      g m σ ρ ρ ν ≠ g m σ ρ ρ ν') :
    ∀ m (ν ν' : I m) (S : X m ν →ₗ[K] X m ν'),
      (∀ i, i + 1 < m → ∀ x, S (turn m i ν x) = turn m i ν' (S x)) →
      (ν ≠ ν' → S = 0) ∧ ∀ h : ν = ν', ∃ k : K, ∀ x, S x = k • (h ▸ x) := by
  classical
  -- the lines at the first two levels
  have h0 : ∀ ν : I 0, ∃ v : X 0 ν, ∀ x, ∃ a : K, a • v = x := fun ν => by
    obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 (T.root ν)
    exact ⟨v, hv⟩
  have h1 : ∀ ν : I 1, ∃ v : X 1 ν, ∀ x, ∃ a : K, a • v = x := fun ν => by
    obtain ⟨μ, hμ⟩ := hpred 0 ν
    obtain ⟨v, hv⟩ := h0 μ
    obtain ⟨ι, hι, -⟩ := T.exists_single hμ
    refine ⟨ι v, fun x => ?_⟩
    obtain ⟨a, ha⟩ := hv (step 0 μ ν x)
    refine ⟨a, T.eq_of_step_eq fun μ' _ => ?_⟩
    obtain rfl := Subsingleton.elim μ μ'
    rw [map_smul, hι, ha]
  intro m
  induction m with
  | zero =>
    intro ν ν' S _
    obtain rfl := Subsingleton.elim ν ν'
    obtain ⟨v, hv⟩ := h0 ν
    exact ⟨fun h => absurd rfl h, fun _ => exists_smul_of_forall_exists_smul hv S⟩
  | succ n ih =>
    rcases n with _ | m
    · intro ν ν' S _
      obtain rfl := Subsingleton.elim ν ν'
      obtain ⟨v, hv⟩ := h1 ν
      exact ⟨fun h => absurd rfl h, fun _ => exists_smul_of_forall_exists_smul hv S⟩
    intro ν ν' S hS
    -- the components of `S` are scalars
    have hk : ∀ μ, ∃ k : K, (edge (m + 1) μ ν ∧ edge (m + 1) μ ν' ∨ k = 0) ∧
        ∀ x, step (m + 1) μ ν' (S x) = k • step (m + 1) μ ν x := by
      intro μ
      by_cases hμ' : edge (m + 1) μ ν'
      swap
      · exact ⟨0, Or.inr rfl, fun x => by simp [T.step_eq_zero _ _ _ hμ']⟩
      have hpart : ∀ (u : I (m + 1)) (hu : edge (m + 1) u ν),
          ∃ ι : X (m + 1) u →ₗ[K] X (m + 2) ν,
            (∀ y, step (m + 1) u ν (ι y) = y) ∧
            (∀ u', u' ≠ u → ∀ y, step (m + 1) u' ν (ι y) = 0) ∧
            (u ≠ μ → step (m + 1) μ ν' ∘ₗ S ∘ₗ ι = 0) ∧
            ∀ h : u = μ, ∃ k : K, ∀ y, step (m + 1) μ ν' (S (ι y)) = k • (h ▸ y) := by
        intro u hu
        obtain ⟨ι, hι, hι'⟩ := T.exists_single hu
        have hcomm : ∀ i, i + 1 < m + 1 → ∀ y, (step (m + 1) μ ν' ∘ₗ S ∘ₗ ι) (turn (m + 1) i u y) =
            turn (m + 1) i μ ((step (m + 1) μ ν' ∘ₗ S ∘ₗ ι) y) := by
          intro i hi y
          have e : ι (turn (m + 1) i u y) = turn (m + 2) i ν (ι y) := by
            refine T.eq_of_step_eq fun w _ => ?_
            rw [T.step_turn (m + 1) i hi]
            by_cases hw : w = u
            · subst hw
              rw [hι, hι]
            · rw [hι' w hw, hι' w hw, map_zero]
          simp only [LinearMap.comp_apply]
          rw [e, hS i (by omega), T.step_turn (m + 1) i hi]
        obtain ⟨hz, hs⟩ := ih u μ _ hcomm
        exact ⟨ι, hι, hι', hz, hs⟩
      choose ι hι hι' hzero hscal using hpart
      have hdec : ∀ x, x = ∑ u : {u // edge (m + 1) u ν}, ι u.1 u.2 (step (m + 1) u.1 ν x) :=
        fun x => T.eq_of_step_eq fun w hw => by
          rw [map_sum, Finset.sum_eq_single (⟨w, hw⟩ : {u // edge (m + 1) u ν})]
          · rw [hι]
          · exact fun u _ hu => hι' _ _ w (fun h => hu (Subtype.ext h.symm)) _
          · exact fun h => absurd (Finset.mem_univ _) h
      by_cases hμ : edge (m + 1) μ ν
      · obtain ⟨k, hk⟩ := hscal μ hμ rfl
        refine ⟨k, Or.inl ⟨hμ, hμ'⟩, fun x => ?_⟩
        conv_lhs => rw [hdec x]
        rw [map_sum, map_sum, Finset.sum_eq_single (⟨μ, hμ⟩ : {u // edge (m + 1) u ν})]
        · exact hk _
        · exact fun u _ hu =>
            DFunLike.congr_fun (hzero u.1 u.2 fun h => hu (Subtype.ext h)) _
        · exact fun h => absurd (Finset.mem_univ _) h
      · refine ⟨0, Or.inr rfl, fun x => ?_⟩
        conv_lhs => rw [hdec x]
        rw [map_sum, map_sum, zero_smul]
        exact Finset.sum_eq_zero fun u _ =>
          DFunLike.congr_fun (hzero u.1 u.2 fun h => hμ (h ▸ u.2)) _
    choose k hk0 hk using hk
    -- the turn at the last two steps
    have hkey : ∀ σ ρ' ρ, edge m σ ρ → edge (m + 1) ρ ν →
        k ρ' * g m σ ρ' ρ ν = g m σ ρ' ρ ν' * k ρ := by
      intro σ ρ' ρ hσ hρ
      have := T.nontrivial hpred m σ
      obtain ⟨v, hv⟩ := exists_ne (0 : X m σ)
      obtain ⟨ι₁, hι₁, -⟩ := T.exists_single hσ
      obtain ⟨ι₂, hι₂, hι₂'⟩ := T.exists_single hρ
      have h := congrArg (fun w => step m σ ρ' (step (m + 1) ρ' ν' w))
        (hS m (by omega) (ι₂ (ι₁ v)))
      simp only [hk, map_smul, T.step_step_turn] at h
      rw [Finset.sum_eq_single ρ, Finset.sum_eq_single ρ, hι₂, hι₁] at h
      · rw [smul_smul, smul_smul] at h
        exact smul_left_injective K hv h
      all_goals first
        | exact fun r _ hr => by rw [hι₂' r hr, map_zero, smul_zero, smul_zero]
        | exact fun r _ hr => by rw [hι₂' r hr, map_zero, smul_zero]
        | exact fun h => absurd (Finset.mem_univ _) h
    constructor
    · intro hne
      refine LinearMap.ext fun x => T.eq_of_step_eq fun ρ hρ' => ?_
      rw [hk, LinearMap.zero_apply, map_zero]
      suffices hz : k ρ = 0 by rw [hz, zero_smul]
      by_contra hρ0
      obtain ⟨hρν, hρν'⟩ := (hk0 ρ).resolve_right hρ0
      obtain ⟨σ, hσ⟩ := hpred m ρ
      refine hsep m σ ρ ν ν' hσ hρν hρν' hne (fun ρ' hσ' hor => ?_)
        (mul_left_cancel₀ hρ0 ((hkey σ ρ ρ hσ hρν).trans (mul_comm _ _)))
      by_contra hne'
      have hk' : k ρ' = 0 := (hk0 ρ').resolve_left fun h =>
        hne' (hbelow m ρ' ρ ν ν' h.1 h.2 hρν hρν' hne)
      rcases hor with h | h
      · have h2 := hkey σ ρ ρ' hσ' h
        rw [hk', mul_zero] at h2
        exact hoff m σ ρ ρ' ν hσ hσ' hρν h (Ne.symm hne') ((mul_eq_zero.1 h2).resolve_left hρ0)
      · have h2 := hkey σ ρ' ρ hσ hρν
        rw [hk', zero_mul] at h2
        exact hoff m σ ρ' ρ ν' hσ' hσ h hρν' hne' ((mul_eq_zero.1 h2.symm).resolve_right hρ0)
    · rintro rfl
      obtain ⟨ρ₀, hρ₀⟩ := hpred (m + 1) ν
      refine ⟨k ρ₀, fun x => T.eq_of_step_eq fun ρ hρ => ?_⟩
      rw [hk, map_smul]
      rcases eq_or_ne ρ ρ₀ with rfl | hne
      · rfl
      obtain ⟨σ, hσ, hσ₀⟩ := hmeet m ρ ρ₀ ν hρ hρ₀ hne
      have h := hkey σ ρ ρ₀ hσ₀ hρ₀
      rw [mul_comm] at h
      rw [mul_left_cancel₀ (hoff m σ ρ ρ₀ ν hσ hσ₀ hρ hρ₀ hne) h]

end FarTopology.ConformalBlocks

end
