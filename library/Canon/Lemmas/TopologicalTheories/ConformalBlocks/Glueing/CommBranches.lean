/-
Series across a node with exact jets at further branches.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.NodalSeries

/-!
# Branch functions across a node

Let `β` be branches other than the two of a node.  Functions with exact jets at `β`, without pole
or constant at the node, begin series across the node whose higher terms vanish at `β` to the
order of the jets: so at every parameter their sums have the same jets, with uniform bounds.  This
gives the branch functions of the curves plumbed at the node for a second plumbing at `β`.

## Main results

* `FarTopology.ConformalBlocks.exists_branchSeries`: the series.
-/

open Set CFT
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {κ : Type*} [Finite κ] {P : InsertionData X κ} {a b : κ} {r : ℝ}

/-- **Branch functions across a node.**  With one rate of growth, every function of the nodal
curve begins a series whose higher terms vanish at the branches `β` up to order `o`, and for each
branch and each `d ≤ o` one of these is `ξ ^ d` there and zero at the others. -/
theorem exists_branchSeries {ν : Type*} [Fintype ν] [DecidableEq ν] (β : ν → κ)
    (hβ : Function.Injective β) (hab : a ≠ b) (hβa : ∀ s, β s ≠ a) (hβb : ∀ s, β s ≠ b)
    (hx : ∀ y : X, ∃ i, i ≠ a ∧ i ≠ b ∧ i ∉ range β ∧ P.point i ∈ connectedComponent y)
    (hr : IsDiscRadius P r) (o : ℕ) :
    ∃ (n : ℕ) (M R S : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ 0 < S ∧
      (∀ f ∈ nodalFunctions P a b, ∀ A₀ : ℝ, 0 ≤ A₀ → (∀ y ∈ discExterior P r, ‖f.1 y‖ ≤ A₀) →
        ∃ u, u 0 = f ∧ IsNodalSeries P a b r S u ∧
          (∀ k, 1 ≤ k → ∀ s, ∀ j ≤ (o : ℤ), (expansionHom P (u k) (β s)).coeff j = 0) ∧
          (∀ k, 1 ≤ k → ∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ),
            (expansionHom P (u k) i).coeff j = 0) ∧
          ∀ k, ∀ y ∈ discExterior P r, ‖(u k).1 y‖ ≤ M * (A₀ + 1) * S ^ k) ∧
      ∀ s, ∀ d ≤ (o : ℤ), ∃ u, IsNodalSeries P a b r S u ∧
        (∀ k s', ∀ j ≤ (o : ℤ), (expansionHom P (u k) (β s')).coeff j =
          if k = 0 ∧ s' = s ∧ j = d then 1 else 0) ∧
        (∀ k i, i ≠ a → i ≠ b → i ∉ range β → ∀ j < -(n : ℤ),
          (expansionHom P (u k) i).coeff j = 0) ∧
        ∀ k, ∀ y ∈ discExterior P r, ‖(u k).1 y‖ ≤ M * R ^ d.natAbs * S ^ k := by
  let β' : Bool ⊕ ν → κ := Sum.elim (branchPoint a b) β
  have hab' : ∀ s t, branchPoint a b s ≠ β t := fun s t => by
    cases s
    exacts [(hβa t).symm, (hβb t).symm]
  have hβ' : Function.Injective β' := (branchPoint_injective hab).sumElim hβ hab'
  obtain ⟨n, M, R, g, hM, hR, hg⟩ := exists_multiBranchFunctions β' hβ'
    (fun y => let ⟨i, hia, hib, hi, hy⟩ := hx y; ⟨i, fun ⟨t, e⟩ => by
      rcases t with (_ | _) | t
      exacts [hia e.symm, hib e.symm, hi ⟨t, e⟩], hy⟩) hr o
  set g' : Bool → ℕ → markedFunctions P := fun s N => g (Sum.inl s) (-(N : ℤ))
  have hg' : ∀ s N, 1 ≤ N →
      (∀ s', ∀ j ≤ (0 : ℤ), (expansionHom P (g' s N) (branchPoint a b s')).coeff j =
        if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
      (∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ), (expansionHom P (g' s N) i).coeff j = 0) ∧
      ∀ y ∈ discExterior P r, ‖(g' s N).1 y‖ ≤ M * R ^ N := fun s N hN => by
    obtain ⟨hjet, hpole, hbd⟩ := hg (Sum.inl s) (-(N : ℤ)) (by omega)
    refine ⟨fun s' j hj => by simpa [β', Sum.inl.injEq] using hjet (Sum.inl s') j (by omega),
      fun i hia hib j hj => ?_, by simpa using hbd⟩
    by_cases hi : i ∈ range β
    · obtain ⟨t, rfl⟩ := hi
      simpa [β'] using hjet (Sum.inr t) j (by omega)
    · exact hpole i (fun ⟨t, e⟩ => by
        rcases t with (_ | _) | t
        exacts [hia e.symm, hib e.symm, hi ⟨t, e⟩]) j hj
  have hvan : ∀ s N, 1 ≤ N → ∀ t, ∀ j ≤ (o : ℤ),
      (expansionHom P (g' s N) (β t)).coeff j = 0 := fun s N hN t j hj => by
    simpa [β'] using (hg (Sum.inl s) (-(N : ℤ)) (by omega)).1 (Sum.inr t) j hj
  obtain ⟨S, hS, hseries⟩ := exists_isNodalSeries_bound hr hR hg'
  set M₁ := max M 1
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hM' : 0 ≤ M₁ := zero_le_one.trans hM₁
  have key : ∀ f ∈ nodalFunctions P a b, ∀ A₀ : ℝ, 0 ≤ A₀ →
      (∀ y ∈ discExterior P r, ‖f.1 y‖ ≤ A₀) → ∃ u, u 0 = f ∧ IsNodalSeries P a b r S u ∧
        (∀ k, 1 ≤ k → ∀ s, ∀ j ≤ (o : ℤ), (expansionHom P (u k) (β s)).coeff j = 0) ∧
        (∀ k, 1 ≤ k → ∀ i, i ≠ a → i ≠ b → ∀ j < -(n : ℤ),
          (expansionHom P (u k) i).coeff j = 0) ∧
        ∀ k, ∀ y ∈ discExterior P r, ‖(u k).1 y‖ ≤ (A₀ + 1) * M₁ * S ^ k := by
    intro f hf A₀ hA₀ hA
    obtain ⟨u, hu0, hu, hpole, hspan, hgrow⟩ := hseries f hf A₀ hA₀ hA
    refine ⟨u, hu0, hu, fun k hk t j hj => ?_, hpole, hgrow⟩
    refine (Submodule.span_le (p := LinearMap.ker (expansionCoeff P (β t) j))).2 ?_ (hspan k hk)
    rintro _ (⟨N, hN, rfl⟩ | ⟨N, hN, rfl⟩) <;> exact hvan _ N hN.1 t j hj
  refine ⟨n, 2 * M₁ * M₁, R, S, by positivity, hR, hS, fun f hf A₀ hA₀ hA => ?_,
    fun s d hd => ?_⟩
  · obtain ⟨u, hu0, hu, hvan', hpole, hgrow⟩ := key f hf A₀ hA₀ hA
    refine ⟨u, hu0, hu, hvan', hpole, fun k y hy => (hgrow k y hy).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  obtain ⟨hjet, hpole₀, hbd⟩ := hg (Sum.inr s) d hd
  set f := g (Sum.inr s) d
  have hf : f ∈ nodalFunctions P a b := (mem_nodalFunctions_iff P a b).2
    ⟨fun t j hj => by simpa [β'] using hjet (Sum.inl t) j (by omega), by
      have h1 := hjet (Sum.inl false) 0 (by omega)
      have h2 := hjet (Sum.inl true) 0 (by omega)
      simp only [β', Sum.elim_inl, branchPoint, cond_false, cond_true] at h1 h2
      rw [h1, h2]
      simp⟩
  have hRd : (1 : ℝ) ≤ R ^ d.natAbs := one_le_pow₀ hR
  obtain ⟨u, hu0, hu, hvan', hpole, hgrow⟩ := key f hf (M₁ * R ^ d.natAbs) (by positivity)
    fun y hy => (hbd y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨u, hu, fun k s' j hj => ?_, fun k i hia hib hi j hj => ?_, fun k y hy =>
    (hgrow k y hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [hu0, β', Sum.inr.injEq] using hjet (Sum.inr s') j hj
    · rw [hvan' k hk s' j hj, if_neg fun e => by omega]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hu0]
      exact hpole₀ i (fun ⟨t, e⟩ => by
        rcases t with (_ | _) | t
        exacts [hia e.symm, hib e.symm, hi ⟨t, e⟩]) j hj
    · exact hpole k hk i hia hib j hj
  · have h1 : 1 * 1 ≤ M₁ * R ^ d.natAbs := mul_le_mul hM₁ hRd zero_le_one hM'
    nlinarith

end FarTopology.ConformalBlocks

end
