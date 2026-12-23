/-
A potential for the index of discs less a multiple of their jump across one circle.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TriangleLabels

/-!
# Potentials for labelled indices

On a set of generators that are joined by discs let the index of loops be twice their multiplicity
at the basepoint and `w` times their jump across one circle.  Then the index of the other classes,
less these two terms, is the difference of a function of the generators.

## Main results

* `RefinedNotions.exists_potential`: the function.
-/

open scoped Manifold
open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FurtherProofs.OpenBook

noncomputable section

namespace RefinedNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Circle → S} {z p p' : S} {i₀ : Fin d} {w : ℤ}

/-- **A potential for labelled indices.** -/
theorem exists_potential (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hz : z ∉ circleSet a ∪ circleSet b) {θ : ℝ} (hθ : b i₀ (Circle.exp θ) ∉ circleSet a)
    (hpp : AreBeside (circleSet a ∪ circleSet b) (b i₀) θ p p')
    {G : Set (SymmetricProductSpace S d)}
    (hG : ∀ x ∈ G, x ∈ torus (range ∘ a) ∩ torus (range ∘ b) ∧ HasLoopIndex a b z i₀ w x)
    (hjoin : ∀ x ∈ G, ∀ x' ∈ G,
      Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')) :
    ∃ A : SymmetricProductSpace S d → ℤ, ∀ x ∈ G, ∀ x' ∈ G,
      ∀ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x',
        HasLabelledIndex a b z p p' w φ (A x - A x') := by
  classical
  have hp := hpp.1
  have hp' := hpp.2.1
  -- every class has a labelled index
  have hex {x x' : SymmetricProductSpace S d}
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') :
      ∃ k, HasLabelledIndex a b z p p' w φ k := by
    have hmult {q : S} (hq : q ∉ circleSet a ∪ circleSet b) :
        ∃ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) q φ m :=
      CLS.exists_hasClassMultiplicity (fun k h => hq (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
        (fun k h => hq (Or.inr (mem_iUnion.2 ⟨k, h⟩))) φ
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
    obtain ⟨n, hn⟩ := hmult hz
    obtain ⟨m, hm⟩ := hmult hp
    obtain ⟨m', hm'⟩ := hmult hp'
    exact ⟨_, μ, n, m, m', hμ, hn, hm, hm', rfl⟩
  have hadd {x y v : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
      (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
      (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ b))
      {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
      {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y v} {k l : ℤ}
      (h : HasLabelledIndex a b z p p' w φ k) (h' : HasLabelledIndex a b z p p' w ψ l) :
      HasLabelledIndex a b z p p' w (juxtapose φ ψ) (k + l) := by
    obtain ⟨μ₁, n₁, i₁, j₁, h₁, h₂, h₃, h₄, rfl⟩ := h
    obtain ⟨μ₂, n₂, i₂, j₂, k₁, k₂, k₃, k₄, rfl⟩ := h'
    exact ⟨_, _, _, _, (isMaslovIndex_juxtapose ha hb hab hx hy hv h₁ k₁ _).2 rfl,
      isClassMultiplicity_juxtapose hz hx hy hv h₂ k₂,
      isClassMultiplicity_juxtapose hp hx hy hv h₃ k₃,
      isClassMultiplicity_juxtapose hp' hx hy hv h₄ k₄, by ring⟩
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  have hA (x : SymmetricProductSpace S d) : ∃ k : ℤ, x ∈ G →
      ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x₀ x,
        HasLabelledIndex a b z p p' w φ (-k) := by
    by_cases hx : x ∈ G
    · obtain ⟨φ⟩ := hjoin x₀ hx₀ x hx
      obtain ⟨k, hk⟩ := hex φ
      exact ⟨-k, fun _ => ⟨φ, by rwa [neg_neg]⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose A hA using hA
  refine ⟨A, fun x hx x' hx' φ => ?_⟩
  obtain ⟨k, hk⟩ := hex φ
  obtain ⟨χ, hχ⟩ := hA x hx
  obtain ⟨χ', hχ'⟩ := hA x' hx'
  obtain ⟨ψ, hμ, hn⟩ := exists_reversed_class ha hb hab (hG _ hx₀).1 (hG _ hx').1 χ'
  have hψ : HasLabelledIndex a b z p p' w ψ (A x') := by
    obtain ⟨μ, n, i, j, h₁, h₂, h₃, h₄, e⟩ := hχ'
    exact ⟨-μ, -n, -i, -j, hμ _ h₁, hn z hz _ h₂, hn p hp _ h₃, hn p' hp' _ h₄, by
      linear_combination -e⟩
  obtain ⟨μ, n, i, j, h₁, h₂, h₃, h₄, e⟩ := hadd (hG _ hx₀).1 (hG _ hx').1 (hG _ hx₀).1
    (hadd (hG _ hx₀).1 (hG _ hx).1 (hG _ hx').1 hχ hk) hψ
  have h0 := (hG _ hx₀).2.eq_add ha hb hz hθ hpp h₁ h₂ h₃ h₄
  rwa [show A x - A x' = k by linear_combination -h0 - e]

end RefinedNotions

end
