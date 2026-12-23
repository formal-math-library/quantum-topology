/-
The geometric bases of the bigon, indexed by the pairs of increasing sequences of states.
-/
import Canon.Lemmas.StandardForms.BigonBases.Basis

/-!
# The geometric bases indexed by increasing sequences of states

For increasing sequences `η`, `μ` of `n` states, `η` listed by height on the left edge after the
height order there has been taken along the positive orientation, the class of the diagram of
parallel arcs with the states `η ∘ Fin.rev` and `μ` by level is a member of the geometric basis;
for each height order on the left edge these classes are pairwise different.

## Main results

* `StandardForms.BigonBases.exists_basis_of_monotone`: the indexed basis.
-/

open scoped Manifold TensorProduct
open Set Module Skein Skein.Bigon QuantumGroup

noncomputable section

namespace StandardForms.BigonBases

variable (R : Type*) [CommRing R] [Nontrivial R] (r : Rˣ)

/-- For each height order `ε` on the left edge the stated diagrams of parallel arcs, indexed by
the pairs of increasing sequences of states, form a basis of the stated skein algebra, and the
members of this basis are those of the sorted diagrams. -/
theorem exists_basis_of_monotone (ε : ℤˣ) :
    ∃ b : Basis (Σ n : ℕ, {x : (Fin n → ℤˣ) × (Fin n → ℤˣ) // Monotone x.1 ∧ Monotone x.2}) R
        (StatedSkein orientation R r),
      (∀ x, b x = StatedSkein.mk orientation R r
        (arcs.tangle ε (fun j => x.2.1.1 j.rev) x.2.1.2)) ∧
      range b = range (basisDiagram R r ε) := by
  set f : (Σ n : ℕ, {x : (Fin n → ℤˣ) × (Fin n → ℤˣ) // Monotone x.1 ∧ Monotone x.2}) →
      StatedSkein orientation R r := fun x =>
    StatedSkein.mk orientation R r (arcs.tangle ε (fun j => x.2.1.1 j.rev) x.2.1.2) with hfdef
  have hrange : range f = range (basisDiagram R r ε) := by
    rw [← basis_eq_range_basisDiagram]
    ext y
    constructor
    · rintro ⟨⟨n, ⟨η, μ⟩, hη, hμ⟩, rfl⟩
      exact ⟨_, ⟨n, _, μ, fun i j hij => hη (Fin.rev_le_rev.2 hij), hμ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, ζ, μ, hζ, hμ, rfl⟩, rfl⟩
      refine ⟨⟨n, ⟨fun k => ζ k.rev, μ⟩, fun i j hij => hζ (Fin.rev_le_rev.2 hij), hμ⟩, ?_⟩
      simp only [hfdef, Fin.rev_rev]
  have hinj : Function.Injective f := by
    rintro ⟨n, ⟨η, μ⟩, hη, hμ⟩ ⟨m, ⟨η', μ'⟩, hη', hμ'⟩ h
    obtain ⟨p, hp, e⟩ := OqSL2.exists_eq_signsBelow_of_antitone n (fun j => η j.rev)
      fun i j hij => hη (Fin.rev_le_rev.2 hij)
    obtain ⟨s, hs, rfl⟩ := OqSL2.exists_eq_neg_signsBelow_of_monotone n μ hμ
    obtain ⟨p', hp', e'⟩ := OqSL2.exists_eq_signsBelow_of_antitone m (fun j => η' j.rev)
      fun i j hij => hη' (Fin.rev_le_rev.2 hij)
    obtain ⟨s', hs', rfl⟩ := OqSL2.exists_eq_neg_signsBelow_of_monotone m μ' hμ'
    have h1 : basisDiagram R r ε ⟨(n, p, s), hp, hs⟩ =
        basisDiagram R r ε ⟨(m, p', s'), hp', hs'⟩ := by
      simpa only [hfdef, e, e', basisDiagram] using h
    have h2 := (linearIndependent_basisDiagram R r ε).injective h1
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    have h3 : η = η' := funext fun k => by
      simpa only [Fin.rev_rev] using congrFun (e.trans e'.symm) k.rev
    subst h3
    rfl
  have hli : LinearIndependent R f := by
    refine (linearIndepOn_id_range_iff hinj).1 ?_
    rw [hrange]
    exact (linearIndependent_basisDiagram R r ε).linearIndepOn_id
  have hsp : ⊤ ≤ Submodule.span R (range f) := by
    rw [hrange, span_range_basisDiagram]
  refine ⟨Basis.mk hli hsp, fun x => Basis.mk_apply hli hsp x, ?_⟩
  rw [Basis.coe_mk, hrange]

end StandardForms.BigonBases
