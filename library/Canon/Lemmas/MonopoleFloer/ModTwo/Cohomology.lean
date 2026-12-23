/-
Monopole Floer cohomology modulo two from the integral groups.
-/
import Canon.Lemmas.MonopoleFloer.ModTwo.Complex
import Canon.Lemmas.MonopoleFloer.Opposite.Duality
import Canon.Lemmas.MonopoleFloer.Unique

/-!
# Monopole Floer cohomology modulo two

The “from” cohomology is the “to” homology of the manifold with the opposite orientation. So the
integral groups determine it modulo two.

## Main result

* `MonopoleFloer.exists_isHatCohomology_modTwo`: **the “from” cohomology**.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Duality modulo two**: the “from” cohomology is the “to” homology of the manifold with the
opposite orientation. -/
theorem exists_isCheckHomologyModTwo_of_isHatCohomologyModTwo
    {B : ModuleCat.{0} (ZMod 2)} (hB : IsHatCohomologyModTwo o s B) :
    ∃ A : ModuleCat.{0} (ZMod 2)[X],
      IsCheckHomologyModTwo (-o) (SmoothEulerStructure.conj s) A ∧ Nonempty (B ≃+ A) := by
  borelize Y
  obtain ⟨-, e, he, u, q, hq, ⟨f⟩⟩ := hB
  have h := areOpposite_neg e u q
  have he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => -e i x) univ :=
    ⟨fun hx => (he.linearIndependent hx).neg, fun {x} hx => by
      refine (he.generating hx).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact neg_mem_iff.1 (Submodule.subset_span ⟨i, rfl⟩),
      fun i => (he.contMDiffOn i).neg_section⟩
  have hq' := h.isFloerDatum he he' hq
  obtain ⟨-, ⟨hu, -⟩, hus, ht, ha⟩ := id hq'
  obtain ⟨p⟩ := (inferInstance : Nonempty Y)
  obtain ⟨σ, hσ⟩ := exists_isGenericSection hus hu.2.1 ht ha p
  obtain ⟨g⟩ := h.symm.nonempty_hatHomology_equiv he' he
  obtain ⟨g'⟩ := HeegaardFloer.PolynomialHomology.nonempty_addEquiv
    (hasChainAction (-o) (SmoothEulerStructure.conj s) _ he' _ _ hq' p σ hσ)
  exact ⟨_, ⟨‹_›, _, he', _, _, hq', p, σ, hσ, ⟨LinearEquiv.refl _ _⟩⟩,
    ⟨(f.symm.toAddEquiv.trans g.toAddEquiv).trans g'⟩⟩

/-- **The “from” cohomology modulo two** is determined by the integral one. -/
theorem exists_isHatCohomology_modTwo {B : ModuleCat.{0} (ZMod 2)}
    (hB : IsHatCohomologyModTwo o s B) :
    ∃ W : ModuleCat.{0} ℤ, IsHatCohomology o s W ∧ Nonempty (B ≃+ ModTwo W) := by
  obtain ⟨A, hA, ⟨f⟩⟩ := exists_isCheckHomologyModTwo_of_isHatCohomologyModTwo hB
  obtain ⟨V, hV, ⟨g⟩⟩ := exists_isCheckHomology_modTwo hA
  obtain ⟨W, hW⟩ : ∃ W : ModuleCat.{0} ℤ, IsHatCohomology o s W := by
    borelize Y
    obtain ⟨-, e, he, u, q, hq, -⟩ := hB
    obtain ⟨d⟩ := hq.nonempty_orientationData
    exact ⟨_, ‹_›, e, he, u, q, hq, d, ⟨LinearEquiv.refl _ _⟩⟩
  obtain ⟨V', hV', ⟨k⟩⟩ := exists_isCheckHomology_of_isHatCohomology hW
  obtain ⟨l⟩ := nonempty_linearEquiv_of_isCheckHomology hV hV'
  obtain ⟨m⟩ := nonempty_modTwo_congr (l.toAddEquiv.trans k)
  exact ⟨W, hW, ⟨(f.trans g).trans m⟩⟩

end MonopoleFloer
