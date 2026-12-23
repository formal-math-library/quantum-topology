/-
An oriented surface of every genus with one boundary circle.
-/
import Canon.Lemmas.StableMappingClass.Closing.Proofs.DiscComplement

/-!
# A model of the surface with one boundary circle

The closed model surface of genus `g` less an open disc is a smooth oriented surface of genus `g`
with one boundary circle.

## Main results

* `StableMappingClass.Closing.exists_oneBoundarySurface`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Closing

/-- In every genus there is a smooth oriented surface with one boundary circle. -/
theorem exists_oneBoundarySurface (g : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : Manifold.Orientation (𝓡∂ 2) S) (x₀ : S),
      x₀ ∈ (𝓡∂ 2).boundary S ∧ Surface.IsOfType S g 1 0 := by
  obtain ⟨y⟩ : Nonempty (Canon.HandlebodyProfile.Surface g) := inferInstance
  obtain ⟨Φ, hΦ, hd⟩ := Manifold.exists_smallDiscs (p := fun _ : Fin 1 => y)
    (injective_of_subsingleton _) (U := fun _ => univ) fun _ => ⟨isOpen_univ, mem_univ y⟩
  have hsrc := fun i => (hΦ i).1
  have hemb := fun i => Manifold.isOpenEmbedding_of_source_eq_univ (hsrc i)
  have hL := isOfType_compl_discs hemb hd
  obtain ⟨v, hv⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have hx : Φ 0 v ∈ (⋃ i, Φ i '' ball 0 1)ᶜ := fun hm => by
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hm
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := (hemb 0).injective he
    exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hv)
  obtain ⟨cs, hm, hval, hder, hbd⟩ :=
    Manifold.exists_isManifold_compl_discs hsrc hd ⟨_, hx⟩
  exact ⟨↥(⋃ i, Φ i '' ball 0 1)ᶜ, inferInstance, cs, hm,
    (QuantumRep.closedModelOrientation g).comap Subtype.val (hval.of_le (by simp)) hder,
    ⟨_, hx⟩, (hbd _).2 (mem_iUnion_of_mem 0 ⟨v, hv, rfl⟩), hL⟩

end StableMappingClass.Closing
