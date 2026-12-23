/-
Spin structures on a surgered 3-manifold and the characteristic sets of the linking matrix.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians
import Canon.Published2.CharacteristicSet
import Canon.Published2.CharacteristicSublink

/-!
# Spin structures as solutions of the characteristic equations

The characteristic sublinks of the spin structures on the result of surgery on a framed link are the
solutions of the characteristic equations of its linking matrix, and every solution belongs to
exactly one spin structure.

## Main result

* `Published2.SpinSurgery.exists_equiv_isCharacteristicSet`
-/

open scoped Manifold ContDiff
open Metric

namespace Published2.SpinSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o} {n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The combinatorial description of spin structures.**  Sending a spin structure on the result of
surgery to its characteristic sublink is a bijection onto the characteristic sets of the linking
matrix. -/
theorem exists_equiv_isCharacteristicSet (h : Kirby.IsSurgeryExterior L T M o g) :
    ∃ e : Manifold.SpinStructureB o p₀ ≃
        {C : Finset (Fin n) // IsCharacteristicSet (L.toLink.linkingMatrix L.framing) C},
      ∀ σ C, IsCharacteristicSublink σ g T C ↔ (e σ).1 = C := by
  obtain ⟨h₁, h₂⟩ := SpinModular.characteristicSublinks (p₀ := p₀) h
  choose C hC huniq using h₁
  choose S hS hSu using h₂
  have hCS : ∀ D hD, C (S D hD) = D := fun D hD => (huniq _ D ⟨hD, hS D hD⟩).symm
  refine ⟨⟨fun σ => ⟨C σ, (hC σ).1⟩, fun D => S D.1 D.2,
    fun σ => (hSu _ (hC σ).1 σ (hC σ).2).symm, fun D => Subtype.ext (hCS D.1 D.2)⟩,
    fun σ D => ⟨fun hD => ?_, fun hD => hD ▸ (hC σ).2⟩⟩
  have e := (SpinModular.existsUnique_meridianValues h (by decide) σ).unique (hC σ).2 hD
  ext i
  have hi := congrFun e i
  by_cases h1 : i ∈ C σ <;> by_cases h2 : i ∈ D <;> simp_all

end Published2.SpinSurgery
