/-
The count of the strip swap, and the two closed curves of its stack as results of the swap.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SwapRegular

/-!
# The count of the strip swap

The systems of curves which the strip swap produces from the curve `K` keep points of the two
arcs into which the two strands cut `K`, at the levels of the stack, and gain at most one point
over a set which meets the rectangle of the chart in its middle line only.  As the two points in
which the two strands cross the middle line are lost, such a system has fewer points than `K`
over this set.  With this count each of the two closed curves of the stack is a result of the
swap.

## Main results

* `Set.finite_and_ncard_lt_of_image_diff_singleton_subset`: a set which, up to one of its
  points, a map sends injectively into the image of a finite set with two points removed is
  finite and smaller.
* `Skein.StripSwap.Setup.ncard_lt_of_forall`: the count, for a set of points of the arcs kept by
  the stack and one further point.
* `Skein.StripSwap.Setup.isSwapOf_single`: each of the two curves of the stack is a result of
  the swap (`Skein.StripSwap.IsSwapOf`).
-/

open Set Function

open scoped Manifold ContDiff Topology

noncomputable section

/-- A set `B` which, up to the point `x₀`, a map sends injectively into the image of a finite
set `A` with two points of the image removed, is finite and has fewer elements than `A`. -/
theorem Set.finite_and_ncard_lt_of_image_diff_singleton_subset {α β : Type*} {A B : Set α}
    {π : α → β} (hA : A.Finite) (x₀ : α) (hinj : InjOn π (B \ {x₀})) {p₀ p₁ : β}
    (h0 : p₀ ∈ π '' A) (h1 : p₁ ∈ π '' A) (hne : p₀ ≠ p₁)
    (hsub : π '' (B \ {x₀}) ⊆ π '' A \ {p₀, p₁}) : B.Finite ∧ B.ncard < A.ncard := by
  have hA' : (π '' A).Finite := hA.image π
  have hD : (π '' A \ {p₀, p₁}).Finite := hA'.subset sdiff_subset
  have hC : (B \ {x₀}).Finite := (hD.subset hsub).of_finite_image hinj
  have hBsub : B ⊆ insert x₀ (B \ {x₀}) := fun x hx => by
    by_cases hxx : x = x₀
    · exact Or.inl hxx
    · exact Or.inr ⟨hx, hxx⟩
  have hI : (insert x₀ (B \ {x₀})).Finite := hC.insert x₀
  refine ⟨hI.subset hBsub, ?_⟩
  have hpair : ({p₀, p₁} : Set β).ncard = 2 := Set.ncard_pair hne
  have hsubpair : ({p₀, p₁} : Set β) ⊆ π '' A := by
    rintro x (rfl | rfl)
    · exact h0
    · exact h1
  have h2 : (π '' A \ {p₀, p₁}).ncard + 2 = (π '' A).ncard := by
    rw [← hpair]
    exact Set.ncard_sdiff_add_ncard_of_subset hsubpair hA'
  have h3 : (B \ {x₀}).ncard ≤ (π '' A \ {p₀, p₁}).ncard := by
    rw [← hinj.ncard_image]
    exact Set.ncard_le_ncard hsub hD
  calc B.ncard ≤ (insert x₀ (B \ {x₀})).ncard := Set.ncard_le_ncard hBsub hI
    _ ≤ (B \ {x₀}).ncard + 1 := Set.ncard_insert_le _ _
    _ < (π '' A).ncard := by omega
    _ ≤ A.ncard := Set.ncard_image_le hA

namespace Skein.StripSwap

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- **The count of the strip swap.**  Let `Γ` be a set of the surface which contains the two
points in which the two strands of `K` cross the middle line of the rectangle, and over which `K`
has finitely many points.  A set `S` whose points over `Γ` are points of the arcs of `K` kept by
the stack, at their levels, up to one further point `x₀`, has finitely many points over `Γ`,
fewer than `K`. -/
theorem ncard_lt_of_forall {S : Set (F × ℝ)} {Γ : Set F}
    (h0 : e.symm !₂[0, 0] ∈ Γ) (h1 : e.symm !₂[1, 0] ∈ Γ)
    (hfin : {x | (∃ s, K s = x) ∧ x.1 ∈ Γ}.Finite) (x₀ : F × ℝ)
    (harc : ∀ x ∈ S, x.1 ∈ Γ →
      (∃ i, ∃ σ ∈ arcDom P sa sb i, x = ((K σ).1, level i)) ∨ x = x₀) :
    {x | x ∈ S ∧ x.1 ∈ Γ}.Finite ∧
      {x | x ∈ S ∧ x.1 ∈ Γ}.ncard < {x | (∃ s, K s = x) ∧ x.1 ∈ Γ}.ncard := by
  have he := hS.chart.target_eq
  have hd := P.d_pos
  have hd0 : |(0 : ℝ)| < P.d := by rw [abs_zero]; exact hd
  have hd2 : |(0 : ℝ)| < 2 * P.d := by rw [abs_zero]; positivity
  have hcases : ∀ x ∈ {x | x ∈ S ∧ x.1 ∈ Γ} \ {x₀},
      ∃ i, ∃ σ ∈ arcDom P sa sb i, x = ((K σ).1, level i) := by
    rintro x ⟨⟨hxS, hxΓ⟩, hx0⟩
    exact (harc x hxS hxΓ).resolve_right hx0
  refine Set.finite_and_ncard_lt_of_image_diff_singleton_subset (π := Prod.fst) hfin x₀
    (p₀ := e.symm !₂[0, 0]) (p₁ := e.symm !₂[1, 0]) ?_ ?_ ?_ ?_ ?_
  · -- two points of the kept arcs with the same shadow are the same point
    intro x hx x' hx' hxx
    obtain ⟨i, σ, hσ, rfl⟩ := hcases x hx
    obtain ⟨j, σ', hσ', rfl⟩ := hcases x' hx'
    exact hS.arc_arc_eq hσ hσ' hxx
  · exact ⟨K (sa + 0), ⟨⟨sa + 0, rfl⟩, by rw [hS.strand_a 0 hd2]; exact h0⟩, hS.strand_a 0 hd2⟩
  · exact ⟨K (sb + 0), ⟨⟨sb + 0, rfl⟩, by rw [hS.strand_b 0 hd2]; exact h1⟩, hS.strand_b 0 hd2⟩
  · intro hp
    exact zero_ne_one (eq_of_symm_eq he hp).1
  · -- the kept arcs do not pass through the two points of the strands on the middle line
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, σ, hσ, rfl⟩ := hcases x hx
    refine ⟨⟨K σ, ⟨⟨σ, rfl⟩, hx.1.2⟩, rfl⟩, ?_⟩
    rintro (hp | hp)
    · exact lt_irrefl _ (hS.arc_cases i hσ hd0 le_rfl zero_le_one hp).1
    · exact lt_irrefl _ (hS.arc_cases i hσ hd0 zero_le_one le_rfl hp).2.1

/-- **The curves of the stack are results of the strip swap.**  Each of the two closed curves of
the stack is a core curve with regular shadow which runs along `K` off the rectangle, crosses the
middle line of the rectangle transversally, has its crossings in the rectangle off the middle
line, and has fewer points than `K` over the sets which meet the rectangle in the middle line
only and contain the two points of the strands on it. -/
theorem isSwapOf_single [Finite ι] (i : Fin 2) :
    IsSwapOf o K e P.d (fun _ : Fin 1 => stack K e P sa sb i) where
  core := by
    fin_cases i
    · exact hS.isCoreSystem_upper
    · exact hS.isCoreSystem_lower
  regular := hS.isRegularOver_single i
  shadow := fun _ _ hx => hS.shadow_stack i hx
  transfer := fun f _ _ hx hf => hS.transfer_stack i f hx hf
  transverse := fun _ _ _ h0 h1 hx => hS.transverse_stack i h0 h1 hx
  crossing := fun y hy => by
    obtain ⟨ξ, t, hyeq, h0, h1, ht, ht0⟩ := hS.crossingSet_single i hy
    exact ⟨ξ, t, hyeq, h0.le, h1.le, ht, ht0⟩
  hits := fun Γ hΓ h0 h1 hfin => by
    have he := hS.chart.target_eq
    refine hS.ncard_lt_of_forall (S := {x | ∃ (_ : Fin 1) (s : ℝ), stack K e P sa sb i s = x})
      h0 h1 hfin (thick e !₂[connG P i 0, 0, connZ P i 0]) ?_
    rintro x ⟨-, s, hs⟩ hx
    rcases (hS.mem_range_stack_iff i x).1 ⟨s, hs⟩ with hσ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨i, hσ⟩
    · -- a point of the connector over `Γ` lies on the middle line
      right
      rw [thick_fst] at hx
      obtain ⟨v, hv, hveq⟩ := hΓ ⟨hx, conn_mem_rect e P i ht⟩
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (symm_injective he hveq)
      have hv' : v 1 = 0 := hv
      have ht0 : t = 0 := by simpa [hv'] using h2.symm
      rw [ht0]

end Setup

end Skein.StripSwap
