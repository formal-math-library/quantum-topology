/-
Finitely many conjugates of a seed generate all of them.
-/
import Canon.Lemmas.StableMappingClass.Torelli.FiniteFamily

/-!
# Finitely many conjugates that generate

Let `x` be an automorphism in genus three and `W` a finite set of automorphisms fixing the word.
If the conjugates of `x` by `W` generate a subgroup invariant under a set `L` of automorphisms in
two neighbouring handles and their inverses, in genus three and, along triples, in genus four,
then in every genus where `L` generates the stabiliser of the word finitely many conjugates of
the extended `x` generate all of them.

## Main results

* `StableMappingClass.Handles.exists_finite_conjugates_closure_eq`.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.Handles

variable {g : ℕ}

/-- The extensions of `L` along all pairs of neighbours. -/
def neighbourExtensions (g : ℕ) (L : Set (MulAut (FreeGroup (Fin 2 ⊕ Fin 2)))) :
    Set (MulAut (FreeGroup (Fin g ⊕ Fin g))) :=
  ⋃ (U : Fin 2 ↪o Fin g) (_ : IsNeighbours U), ext U '' L

/-- `triples g s` is invariant under the group of the neighbour extensions. -/
theorem conj_mem_triples_of_mem_closure {s : Set (MulAut (FreeGroup (Fin 3 ⊕ Fin 3)))}
    {L : Set (MulAut (FreeGroup (Fin 2 ⊕ Fin 2)))} (hL : ∀ β ∈ L, β ∈ wordStabilizer 2)
    (h : ∀ k, k = 3 ∨ k = 4 → ∀ (U : Fin 2 ↪o Fin k), IsNeighbours U → ∀ β ∈ L,
      ∀ x ∈ triples k s, ext U β * x * (ext U β)⁻¹ ∈ triples k s ∧
        (ext U β)⁻¹ * x * ext U β ∈ triples k s)
    {σ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hσ : σ ∈ Subgroup.closure (neighbourExtensions g L))
    {x : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hx : x ∈ triples g s) :
    σ * x * σ⁻¹ ∈ triples g s := by
  suffices ∀ x ∈ triples g s, σ * x * σ⁻¹ ∈ triples g s ∧ σ⁻¹ * x * σ ∈ triples g s from
    (this x hx).1
  induction hσ using Subgroup.closure_induction with
  | mem σ hσ =>
    obtain ⟨U, hU, β, hβ, rfl⟩ : ∃ U, IsNeighbours U ∧ ∃ β ∈ L, ext U β = σ := by
      simpa [neighbourExtensions] using hσ
    intro x hx
    refine ⟨conj_mem_triples (hL β hβ) (fun V hV y hy => (h 3 (.inl rfl) V hV β hβ y hy).1)
      (fun V hV y hy => (h 4 (.inr rfl) V hV β hβ y hy).1) U hU hx, ?_⟩
    have := conj_mem_triples (inv_mem (hL β hβ))
      (fun V hV y hy => by simpa using (h 3 (.inl rfl) V hV β hβ y hy).2)
      (fun V hV y hy => by simpa using (h 4 (.inr rfl) V hV β hβ y hy).2) U hU hx
    simpa using this
  | one => exact fun x hx => ⟨by simpa using hx, by simpa using hx⟩
  | mul σ τ _ _ hσ hτ =>
    exact fun x hx => ⟨by simpa [mul_assoc] using (hσ _ (hτ x hx).1).1,
      by simpa [mul_assoc] using (hτ _ (hσ x hx).2).2⟩
  | inv σ _ hσ => exact fun x hx => ⟨by simpa using (hσ x hx).2, by simpa using (hσ x hx).1⟩

/-- **Finitely many conjugates generate all of them.** -/
theorem exists_finite_conjugates_closure_eq (hg : 3 ≤ g)
    {x : MulAut (FreeGroup (Fin 3 ⊕ Fin 3))}
    {W : Set (MulAut (FreeGroup (Fin 3 ⊕ Fin 3)))} (hW : W.Finite) (h1 : (1 : MulAut _) ∈ W)
    (hWs : ∀ w ∈ W, w ∈ wordStabilizer 3)
    {L : Set (MulAut (FreeGroup (Fin 2 ⊕ Fin 2)))} (hL : ∀ β ∈ L, β ∈ wordStabilizer 2)
    (h : ∀ k, k = 3 ∨ k = 4 → ∀ (U : Fin 2 ↪o Fin k), IsNeighbours U → ∀ β ∈ L,
      ∀ y ∈ triples k ((fun w => w * x * w⁻¹) '' W),
        ext U β * y * (ext U β)⁻¹ ∈ triples k ((fun w => w * x * w⁻¹) '' W) ∧
        (ext U β)⁻¹ * y * ext U β ∈ triples k ((fun w => w * x * w⁻¹) '' W))
    (hgen : wordStabilizer g ≤ Subgroup.closure (neighbourExtensions g L)) :
    ∃ A : Set (MulAut (FreeGroup (Fin g ⊕ Fin g))), A.Finite ∧
      A ⊆ (fun σ => σ * ext (firstHandles hg) x * σ⁻¹) '' wordStabilizer g ∧
      Subgroup.closure A =
        Subgroup.closure ((fun σ => σ * ext (firstHandles hg) x * σ⁻¹) '' wordStabilizer g) := by
  set A : Set (MulAut (FreeGroup (Fin g ⊕ Fin g))) :=
    ⋃ T : Fin 3 ↪o Fin g, ext T '' ((fun w => w * x * w⁻¹) '' W)
  have hA : A ⊆ (fun σ => σ * ext (firstHandles hg) x * σ⁻¹) '' wordStabilizer g := by
    intro a ha
    obtain ⟨T, _, ⟨w, hw, rfl⟩, rfl⟩ := Set.mem_iUnion.1 ha
    obtain ⟨σ, hσ, hT⟩ := exists_conj_ext_eq hg T
    refine ⟨ext T w * σ, mul_mem (ext_mem_wordStabilizer T (hWs w hw)) hσ, ?_⟩
    simp [hT x, mul_assoc]
  refine ⟨A, Set.finite_iUnion fun T => (hW.image _).image _, hA,
    le_antisymm (Subgroup.closure_mono hA) ?_⟩
  rw [Subgroup.closure_le]
  rintro _ ⟨σ, hσ, rfl⟩
  refine conj_mem_triples_of_mem_closure hL h (hgen hσ) (ext_mem_triples _ ⟨1, h1, ?_⟩)
  simp

end StableMappingClass.Handles
