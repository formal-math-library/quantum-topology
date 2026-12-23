import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderModule
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ComplementTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Normalization
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairBlowDown
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairFormula
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Uniqueness

/-!
# The base cases of the surgery formula for presented knots

A component other than the knot's which is unknotted by itself is blown down, and for a
presentation by one unknot both homology spheres are the sphere and the knot is trivial, so both
sides of the surgery formula vanish.

## Main results

* `Canon.IsPairPresentation.exists_blowDown_presentsUnitSurgeries`
* `Canon.IsPairPresentation.isUnit_alexander_of_isUnknot`
* `Canon.IsPairPresentation.satisfiesSurgeryFormula_of_isUnknot`
-/

noncomputable section

open Set Topology Module
open Canon.Link.IsOpenTubeFamily (sphereTube)
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.IsPairPresentation

variable {M : OrientedHomologySphere} {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents}
  {f : Fin L.numComponents → ℤ}

/-- The blown down presentation presents the same surgeries with coefficient `1`. -/
theorem exists_blowDown_presentsUnitSurgeries (h : IsPairPresentation M K L k₀ f)
    {i : Fin L.numComponents} (hi : i ≠ k₀) (hu : (L.sublink {i}).IsUnknot) :
    ∃ (L' : Link) (k₀' : Fin L'.numComponents) (f' : Fin L'.numComponents → ℤ),
      L'.numComponents + 1 = L.numComponents ∧
        IsPairPresentation M K L' k₀' f' ∧ PresentsUnitSurgeries L k₀ f L' k₀' f' :=
  let ⟨L', k', f', hn, h', hN⟩ := h.exists_blowDown hi hu
  ⟨L', k', f', hn, h', fun _ h₁ => hN 1 h₁⟩

/-- The homology sphere of a presentation by one component is the sphere, and the component is
the knot in it. -/
theorem exists_homeomorph_sphere (h : IsPairPresentation M K L k₀ f) (h₁ : L.numComponents = 1) :
    ∃ e : SphereThree ≃ₜ M.carrier,
      IsTopologicallyOrientationPreserving OrientedHomologySphere.sphere.orientation
        M.orientation e ∧ e '' (L.sublink {k₀}).sphereImage = K := by
  obtain ⟨T, ψ, σ, hT, hl, g, rfl⟩ := h.gluing
  have : IsEmpty (Fin (L.sublink (L.otherComponents k₀)).numComponents) :=
    ⟨fun a => Finset.ne_of_mem_erase ((L.otherComponents k₀).orderEmbOfFin_mem rfl a)
      (Fin.ext (by have := ((L.otherComponents k₀).orderEmbOfFin rfl a).2; omega))⟩
  obtain ⟨e, he, ho⟩ :=
    (g.isFramedSurgeryGluing (Link.isFramedLinkTubes_sublink hl _)).exists_homeomorph_of_isEmpty
  exact ⟨e, ho, by rw [he, hT.1.sphereImage_sublink_singleton]⟩

/-- The surgeries with coefficient `1` presented by one unknot give the sphere. -/
theorem areOrientedHomeomorphic_sphere_of_isUnknot (h : IsPairPresentation M K L k₀ f)
    (h₁ : L.numComponents = 1) (hu : (L.sublink {k₀}).IsUnknot) {N : OrientedHomologySphere}
    (hN : L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation) :
    AreOrientedHomeomorphic N.orientation OrientedHomologySphere.sphere.orientation := by
  obtain ⟨T, -, -, hT, hl, -⟩ := h.gluing
  obtain ⟨T₁, hT₁, hl₁, -, -⟩ := hT.twistComponent hl k₀ 1
  rw [h.knot, zero_add] at hT₁
  let u : Unique (Fin L.numComponents) :=
    ⟨⟨k₀⟩, fun a => Fin.ext (by have := a.2; have := k₀.2; omega)⟩
  have hS := hT₁.exists_isFramedSurgeryGluing_sphere hl₁ k₀ hu
    (Or.inl (Function.update_self _ _ _)) (Fin L.numComponents)
  rw [show (fun _ : Fin L.numComponents => sphereTube T₁ k₀) = sphereTube T₁ from
    funext fun a => congrArg (sphereTube T₁) (Subsingleton.elim _ _)] at hS
  obtain ⟨σ, ψ, g⟩ := hS
  obtain ⟨v, hv, hvf⟩ :=
    SpatialFramedLink.exists_framingNumber_eq_apply L (Function.update f k₀ 1)
  let F : SpatialFramedLink := ⟨L, v, hv⟩
  have hFf : F.framingNumber = Function.update f k₀ 1 := funext hvf
  obtain ⟨d, hd⟩ := SpatialFramedLink.exists_diffeomorph_of_isIntegralSurgery (K := F) (K' := F)
    (SpatialFramedLink.isIsotopic_refl F) (hFf ▸ hN)
    (show F.toLink.IsIntegralSurgery F.framingNumber
        OrientedHomologySphere.sphere.orientation from
      hFf ▸ ⟨T₁, _, _, hT₁, hT₁.1.isSurgeryGluing_of_isFramedSurgeryGluing g⟩)
  exact ⟨d.toHomeomorph,
    isTopologicallyOrientationPreserving_of_mdifferentiable (d.mdifferentiable (by simp)) hd⟩

/-- The Alexander polynomials of a knot presented by one unknot are units. -/
theorem isUnit_alexander_of_isUnknot (h : IsPairPresentation M K L k₀ f)
    (h₁ : L.numComponents = 1) (hu : (L.sublink {k₀}).IsUnknot) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsAlexanderPolynomialIn M.carrier K Δ) : IsUnit Δ := by
  obtain ⟨e, -, rfl⟩ := h.exists_homeomorph_sphere h₁
  obtain ⟨φ, -, hφ⟩ := hu.areAmbientIsotopic_sphereImage
  let Φ : M.carrier ≃ₜ SphereThree := e.symm.trans φ
  have hΦ : ∀ y, y ∉ e '' (L.sublink {k₀}).sphereImage ↔
      Φ y ∉ Knot.unknot.1.sphereImage := fun y => by
    rw [show Knot.unknot.1.sphereImage = (Link.unlink 1).sphereImage from rfl, ← hφ,
      e.image_eq_preimage_symm]
    simp [Φ]
  obtain ⟨x, t, -, h1, -⟩ := hΔ.of_homeomorph_compl (Φ.subtype hΦ)
  obtain ⟨g, hg⟩ := Knot.exists_generator_unknot x
  rw [AlexanderModule.fittingIdeal_eq_top_of_cyclic g hg t, top_le_iff,
    Ideal.span_singleton_eq_top] at h1
  exact h1

/-- A presentation by one unknot has the surgery formula, for every function unchanged by
oriented homeomorphisms. -/
theorem satisfiesSurgeryFormula_of_isUnknot {c : OrientedHomologySphere → ℤ}
    (hi : ∀ M N : OrientedHomologySphere,
      AreOrientedHomeomorphic M.orientation N.orientation → c M = c N)
    (a : ℤ) (h : IsPairPresentation M K L k₀ f) (h₁ : L.numComponents = 1)
    (hu : (L.sublink {k₀}).IsUnknot) : SatisfiesSurgeryFormula c a M K L k₀ f := by
  intro N Δ hN hΔ
  obtain ⟨e, he, -⟩ := h.exists_homeomorph_sphere h₁
  rw [hi N _ (h.areOrientedHomeomorphic_sphere_of_isUnknot h₁ hu hN), hi _ M ⟨e, he⟩, sub_self,
    secondDerivAtOne_of_associated
      (associated_one_iff_isUnit.2 (h.isUnit_alexander_of_isUnknot h₁ hu hΔ.1)).symm hΔ.2.1 hΔ.2.2]
  simp

end Canon.IsPairPresentation

end
