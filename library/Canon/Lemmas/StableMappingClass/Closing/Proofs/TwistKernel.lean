/-
Automorphisms fixing the relator that are trivial modulo it.
-/
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.Closing.BirmanKernel
import Canon.Lemmas.StableMappingClass.Closing.Proofs.CappingKernel
import Canon.Lemmas.StableMappingClass.Closing.Proofs.RelatorCentraliser

/-!
# The kernel of capping in a marking

In a marking of a surface of genus at least two with one boundary circle, a mapping class acting
trivially modulo the relator acts as the conjugation by a power of the relator.  When all
automorphisms fixing the relator come from mapping classes, this is the property `TwistKernel`.

## Main results

* `StableMappingClass.Closing.exists_markedAction_eq_conj`.
* `StableMappingClass.Closing.twistKernel_of_le_range_markedAction`.
-/

open Set Surface Surface.Johnson
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Closing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- **The kernel of capping, marked.**  A mapping class acting trivially modulo the relator acts
as the conjugation by a power of it. -/
theorem exists_markedAction_eq_conj (hS : IsOfType S g 1 0) (hg : 2 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    {γ : Path x₀ x₀} (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
    (hμ : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = surfaceRelator g)
    (φ : Mod o (∅ : Set S))
    (h : ∀ z, markedAction hx₀ μ φ z * z⁻¹ ∈ Subgroup.normalClosure {surfaceRelator g}) :
    ∃ n : ℤ, markedAction hx₀ μ φ = MulAut.conj (surfaceRelator g ^ n) := by
  have := hS.compactSpace
  obtain ⟨κ, -, -⟩ := exists_basedCapping o hS hx₀
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  set q := (FundamentalGroup.map (cappingMap κ) x₀).comp μ.symm.toMonoidHom
  have hq : Subgroup.normalClosure {surfaceRelator g} ≤ q.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rw [singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, ← hμ]
    simpa [q] using map_capping_fromPath κ hγ
  have hX : IsOfType (Canon.HandlebodyProfile.Surface g) g 0 0 :=
    isOfType_of_homeomorph_standard (nonempty_homeomorph_closedModel_standard g).some
  obtain ⟨d, hd⟩ := exists_mapOfEq_eq_conj_of_map_capping κ
    (QuantumRep.closedModelOrientation g) hg hX ⟨f, fun b hb => f.2.1.2 b hb⟩ hx₀ fun a => by
      have ha := hq (h (μ a))
      rw [MonoidHom.mem_ker, markedAction_mk_apply, map_mul, map_inv, mul_inv_eq_one] at ha
      simpa [q] using ha
  have hact : ∀ z, markedAction hx₀ μ (QuotientGroup.mk f) z = μ d * z * (μ d)⁻¹ := fun z => by
    obtain ⟨a, rfl⟩ := μ.surjective z
    rw [markedAction_mk_apply, hd, map_mul, map_mul, map_inv]
  have hfix := markedAction_mem_stabilizer hx₀ μ hγ hμ (QuotientGroup.mk f : Mod o (∅ : Set S))
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, hact, mul_inv_eq_iff_eq_mul] at hfix
  obtain ⟨n, hn⟩ := exists_zpow_eq_of_commute_surfaceRelator (by omega) hfix
  exact ⟨n, MulEquiv.ext fun z => by rw [hact, hn, MulAut.conj_apply]⟩

/-- If the marked action reaches every automorphism fixing the relator, those trivial modulo the
relator are conjugations by its powers. -/
theorem twistKernel_of_le_range_markedAction (hS : IsOfType S g 1 0) (hg : 2 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    {γ : Path x₀ x₀} (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
    (hμ : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = surfaceRelator g)
    (hrange : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range) : TwistKernel g := by
  intro θ hθ hmod
  obtain ⟨φ, rfl⟩ := hrange hθ
  exact exists_markedAction_eq_conj hS hg hx₀ μ hγ hμ φ hmod

end StableMappingClass.Closing
