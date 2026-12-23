/-
Stallings' fibration theorem: proofs.
-/
import Canon.Manifold3.Fibration.Proofs.Assembly
import Canon.Manifold3.Fibration.Proofs.BandProduct
import Canon.Manifold3.Fibration.Proofs.FibreBand
import Canon.Manifold3.Stallings.Statements
import Canon.Manifold3.ThurstonNorm.Proofs.BandBundle

/-!
# Stallings' fibration theorem: proofs

The kernel is carried by a connected two-sided surface cut from an action on the line; a map to
the circle winding a collar of it induces the class, and its band over the complementary arc has
two ends that carry its group.  Irreducibility makes the band a product, so the map is homotopic
to a bundle with that surface as fibre, which is smoothed.

## Main results

* `Manifold3.exists_fiberBundle_inducing_proved`
* `Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved`

## Implementation notes

The ring structure of `ZMod 2` is written out in the hypothesis on the kernel, since here the
field structure would be found in its place.
-/

noncomputable section

open Set Function Topology Bundle Real
open scoped Manifold ContDiff unitInterval

namespace Manifold3

open Canon

/-- A class with finitely generated kernel, not of order two, is that of a map homotopic to a
bundle whose fibres are copies of a connected smooth two-sided surface. -/
private theorem exists_homotopic_bundle {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (hM : IsIrreducible M) {x₀ : M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hφ : Surjective φ) (hfg : φ.ker.FG)
    (h2 : ¬ Nonempty (φ.ker ≃* Multiplicative (ZMod 2))) :
    ∃ (f F : C(M, Circle)) (S : Set M),
      (∀ z, ∃ e : Trivialization (f ⁻¹' {z}) f, z ∈ e.baseSet) ∧ f.Homotopic F ∧
      (∀ γ, Circle.windingNumber (F x₀) (FundamentalGroup.map F x₀ γ) = φ γ) ∧
      IsSmoothTwoSidedSurface S ∧ IsConnected S ∧ ∀ z, Nonempty (↥S ≃ₜ ↥(f ⁻¹' {z})) := by
  obtain ⟨F, a, b, U, S, h, hF, hab, hb, hFφ, hreg, hh, hU, hS, hSp, hsph, hW, hends⟩ :=
    exists_fibre_band hM hφ hfg
  have hsub : ∀ c, c = a ∨ c = b → F ⁻¹' {Circle.exp (2 * π * c)} ⊆
      F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) := fun c hc =>
    preimage_mono (singleton_subset_iff.2 ⟨c, by
      rcases hc with rfl | rfl
      exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩], rfl⟩)
  obtain ⟨⟨θa⟩, -, ha⟩ := hends a (.inl rfl)
  obtain ⟨⟨θb⟩, -, -⟩ := hends b (.inr rfl)
  obtain ⟨H, hHi, hHr, hH0, hH1⟩ := Circle.exists_band_product hF hab hb hreg hM
    hW.isConnected (fun c hc => (hends c hc).2.1) (fun c hc h x => ((hends c hc).2.2 h x).1)
    (fun c hc x => ((hends c hc).2.2 (hsub c hc) x).2.1)
    (fun c hc => ⟨fun e => hsph.false ((hends c hc).1.some.trans e)⟩)
    (fun x => ⟨fun e => h2 ⟨(ha (hsub a (.inl rfl)) x).2.2.some.symm.trans e⟩⟩)
    (θa.symm.trans θb)
  obtain ⟨f, hfF, hf, hfib⟩ :=
    Circle.exists_homotopic_locallyTrivial_of_band F hab hb h hh hU H hHi hHr hH0 hH1
  exact ⟨f, F, S, hf, hfF, hFφ, hS, hSp.isConnected, fun z => ⟨θa.trans (hfib z).some⟩⟩

/-- **Stallings' fibration theorem.**

Route: Stallings' geometric proof, not the homological one of the cited note.  The incompressible
surface dual to the class and the step where finite generation puts the kernel on one component
are `Manifold3.exists_fibre_surface`; the Loop Theorem that compresses the surface is
`Canon.exists_isPLDiscIn_isEssential`, and the kernel fixes a line in the tree of the surface, in
place of an infinite chain of amalgams.  The map winding a collar of the
component, and the cut manifold whose two ends each carry its group, are
`Manifold3.exists_fibre_band`.  The product theorem, where a sphere and a group of order two are
excluded, is `Circle.exists_band_product`; departing from a citation of it, it is proved by
cutting discs, closed ends being reduced to bordered ones along an annulus.  Reglueing is
`Circle.exists_homotopic_locallyTrivial_of_band`, and the bundle form is
`Manifold3.exists_isFiberBundle_of_homotopic`. -/
theorem exists_fiberBundle_inducing_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : IsIrreducible M) (x₀ : M) (φ : FundamentalGroup M x₀ →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (hfg : φ.ker.FG)
    (h2 : ¬ Nonempty (@MulEquiv φ.ker (Multiplicative (ZMod 2)) _
      (@Multiplicative.mul _ (@Distrib.toAdd _ (@instDistribOfSemiring _
        (@CommSemiring.toSemiring _ (@CommRing.toCommSemiring _ (ZMod.commRing 2)))))))) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : SecondCountableTopology F)
      (_ : CompactSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F) (p : C(M, Circle)),
      Bundle.IsFiberBundle F p ∧
      ∀ γ : FundamentalGroup M x₀,
        Circle.windingNumber (p x₀) (FundamentalGroup.map p x₀ γ) = φ γ := by
  obtain ⟨f, F, S, hf, hfF, hF, hS, -, hSf⟩ := exists_homotopic_bundle hM hφ hfg h2
  exact exists_isFiberBundle_of_homotopic hf hfF hF hS hSf

/-- **Stallings' fibration theorem, with the fibre group.**

Route: the survey cites Stallings for this; his geometric proof is followed.  The incompressible
surface dual to the class, and the step where finite generation puts the kernel on one component,
are `Manifold3.exists_fibre_surface`; the Loop Theorem enters there as
`Canon.IsSmoothTwoSidedSurface.exists_compressionChart_of_not_isPi1Injective`.  The cut manifold
whose two ends each carry its group is `Manifold3.exists_fibre_band`.  The product theorem, where a
sphere and a group of order two are excluded, is `Circle.exists_band_product`.  Reglueing is
`Circle.exists_homotopic_locallyTrivial_of_band`.  Departures: the kernel fixes a line in the tree
of the surface, in place of an infinite chain of amalgams; the product theorem is not cited but
proved, by cutting discs.  The smoothing, implicit in a piecewise linear proof, is
`Manifold3.exists_isSmoothSurfaceBundle_isConnected_fiber`, which isotopes the first return to a
diffeomorphism.  The exact sequence of the bundle, giving the fibre group as the kernel, is
`Topology.CircleBundle.injective_map_component_and_range_eq_ker`; both are assembled in
`Manifold3.exists_smoothSurfaceBundle_of_homotopic`. -/
theorem exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : IsIrreducible M) (x₀ : M) (φ : FundamentalGroup M x₀ →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (hfg : φ.ker.FG)
    (h2 : ¬ Nonempty (@MulEquiv φ.ker (Multiplicative (ZMod 2)) _
      (@Multiplicative.mul _ (@Distrib.toAdd _ (@instDistribOfSemiring _
        (@CommSemiring.toSemiring _ (@CommRing.toCommSemiring _ (ZMod.commRing 2)))))))) :
    ∃ p : C(M, Circle), IsSmoothSurfaceBundle p ∧
      (IsCompact (p ⁻¹' {p x₀}) ∧ IsConnected (p ⁻¹' {p x₀}) ∧
        Nonempty (ChartedSpace (EuclideanHalfSpace 2) ↥(p ⁻¹' {p x₀}))) ∧
      (∃ e : FundamentalGroup Circle (p x₀) ≃* Multiplicative ℤ,
        ∀ γ : FundamentalGroup M x₀, e (FundamentalGroup.map p x₀ γ) = φ γ) ∧
      Function.Injective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {p x₀}), M))
          ⟨x₀, rfl⟩) ∧
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {p x₀}), M))
          ⟨x₀, rfl⟩).range = φ.ker ∧
      Nonempty (FundamentalGroup ↥(p ⁻¹' {p x₀}) ⟨x₀, rfl⟩ ≃* φ.ker) := by
  obtain ⟨f, F, S, hf, hfF, hF, hS, hSc, hSf⟩ := exists_homotopic_bundle hM hφ hfg h2
  exact exists_smoothSurfaceBundle_of_homotopic hf hfF hF hS hSc hSf

end Manifold3
