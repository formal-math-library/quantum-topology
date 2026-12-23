import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.LinkFiltration
import Canon.Other.Proofs.Lemmas.Manifold.Casson.AlexanderPolynomial
import Canon.Other.Proofs.Lemmas.Manifold.Casson.DiagonalPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.UnitSurgery
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryHomology

/-!
# Casson's axioms on algebraically split links

Surgery on one component of an algebraically split unit-framed link is surgery with coefficient
`±1` on a knot and leaves the other components such a link. So the axioms give the change of an
invariant under surgery on the whole link, and two invariants with the axioms differ by the same
amount on a homology sphere and on what surgery on such a link makes of it. As every homology
sphere is surgery in the sphere on such a link, they are equal.

## Main results

* `Canon.eq_of_splitLink`
* `Canon.IsCassonInvariant.sub_eq_of_splitLink`
* `Canon.IsCassonInvariant.unique`
-/

noncomputable section

open Topology Module Set
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

/-- The map of a surgery on the empty link is an orientation-preserving homeomorphism. -/
theorem IsFramedSurgeryGluing.exists_homeomorph_of_isEmpty {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [CompactSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : ManifoldOrientation (𝓡 3) M}
    {o' : ManifoldOrientation (𝓡 3) N} {ι : Type*} [IsEmpty ι] {τ : ι → Circle × ℂ → M}
    {σ : ι → Circle × ℂ → N} {ψ : M → N} (h : IsFramedSurgeryGluing o o' τ σ ψ) :
    ∃ e : M ≃ₜ N, ⇑e = ψ ∧ IsTopologicallyOrientationPreserving o o' e := by
  have hU : (⋃ i, coreCircle (τ i))ᶜ = univ := by simp
  have hc : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := contMDiffOn_univ.1 (hU ▸ h.contMDiffOn)
  have hb : Function.Bijective ψ := by
    refine ⟨Set.injOn_univ.1 (hU ▸ h.injOn), fun q => ?_⟩
    obtain ⟨p, -, hp⟩ := h.image_compl.symm.subset (show q ∈ (⋃ i, coreCircle (σ i))ᶜ by simp)
    exact ⟨p, hp⟩
  exact ⟨(hc.continuous.isClosedEmbedding hb.1).isEmbedding.toHomeomorphOfSurjective hb.2, rfl,
    isTopologicallyOrientationPreserving_of_mdifferentiable (hc.mdifferentiable (by simp))
      fun p => h.orientation p isEmptyElim⟩

/-- Surgery on the empty link gives an orientation-preservingly homeomorphic manifold. -/
theorem IsFramedSurgery.areOrientedHomeomorphic_of_isEmpty {M N : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [CompactSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : ManifoldOrientation (𝓡 3) M}
    {o' : ManifoldOrientation (𝓡 3) N} {ι : Type*} [IsEmpty ι] {τ : ι → Circle × ℂ → M}
    (h : IsFramedSurgery o o' τ) : AreOrientedHomeomorphic o o' :=
  let ⟨_, _, h⟩ := h
  let ⟨e, _, he⟩ := h.exists_homeomorph_of_isEmpty
  ⟨e, he⟩

/-- A function of homology spheres unchanged by oriented homeomorphisms and by surgery with
coefficient `±1` on knots with Seifert-framed tubes is unchanged by surgery on algebraically split
unit-framed links. -/
theorem eq_of_splitLink {α : Type*} {f : OrientedHomologySphere → α}
    (hi : ∀ (M N : OrientedHomologySphere) (φ : M.carrier ≃ₜ N.carrier),
      IsTopologicallyOrientationPreserving M.orientation N.orientation φ → f M = f N)
    (hstep : ∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (ε : ℤˣ)
      (τ : Circle × ℂ → M.carrier), IsSeifertFramedTube M.orientation K τ →
        IsReciprocalSurgery M.orientation N.orientation K ε → f M = f N) :
    ∀ (d : ℕ) (M N : OrientedHomologySphere) (τ : Fin d → Circle × ℂ → M.carrier),
      IsUnitFramedSplitLink M.orientation τ → IsFramedSurgery M.orientation N.orientation τ →
        f N = f M := by
  intro d
  induction d with
  | zero =>
    intro M N τ _ h
    obtain ⟨φ, hφ⟩ := h.areOrientedHomeomorphic_of_isEmpty
    exact (hi M N φ hφ).symm
  | succ d ih =>
    rintro M N τ ⟨hl, hu, hs⟩ hN
    obtain ⟨ε, hε⟩ := hu 0
    obtain ⟨P, _, _, _, o₁, S, ψ, _, _, hg⟩ := hε.exists_isReciprocalGluing ε
    let M₁ : OrientedHomologySphere :=
      ⟨{ carrier := P, orientation := o₁ }, hg.isIntegralHomologySphere M.isIntegralHomologySphere⟩
    let ι₀ := ↥({0} : Finset (Fin (d + 1)))
    let u : Unique ι₀ :=
      ⟨⟨⟨0, Finset.mem_singleton_self _⟩⟩, fun c => Subtype.ext (Finset.mem_singleton.1 c.2)⟩
    have hl₀ : IsFramedLinkTubes M.orientation fun i : ι₀ => τ i :=
      ⟨fun i => hl.tube i, fun _ _ hij => hl.disjoint (Subtype.val_injective.ne hij),
        inferInstance⟩
    have h₁ : IsFramedSurgeryGluing M.orientation M₁.orientation (fun i : ι₀ => τ i)
        (fun _ => S ∘ unitChange ε) ψ := hg.isFramedSurgeryGluing (ι := ι₀) hl₀
    let e : ι₀ ⊕ Fin d → Fin (d + 1) := Sum.elim Subtype.val Fin.succ
    have he : Function.Bijective e := by
      refine ⟨Function.Injective.sumElim Subtype.val_injective (Fin.succ_injective d)
        fun c i e => Fin.succ_ne_zero i (e.symm.trans (Finset.mem_singleton.1 c.2)), fun j => ?_⟩
      induction j using Fin.cases with
      | zero => exact ⟨.inl default, rfl⟩
      | succ i => exact ⟨.inr i, rfl⟩
    obtain ⟨σ₂, ψ₂, h₂⟩ := hN.reindex (Equiv.ofBijective e he)
    rw [show τ ∘ Equiv.ofBijective e he = Sum.elim (fun i : ι₀ => τ i) fun i => τ i.succ from
      funext fun c => by cases c <;> rfl] at h₂
    obtain ⟨φ, hφ⟩ := h₁.sublink h₂
    have hsplit : IsUnitFramedSplitLink M₁.orientation fun i : Fin d => ψ ∘ τ i.succ :=
      ⟨h₁.isFramedLinkTubes_succ hl,
        h₁.isUnitFramed_image hl.range_succ_subset hs.exists_null_off_zero
          fun i => hu i.succ,
        h₁.isAlgebraicallySplit_image hl.comp_succ hl.range_succ_subset hs.exists_null_off_zero
          fun i j hij => hs _ _ ((Fin.succ_injective d).ne hij)⟩
    have hR : IsReciprocalSurgery M.orientation M₁.orientation (coreCircle (τ 0)) ε :=
      ⟨_, S, ψ, hg⟩
    exact (ih M₁ N _ hsplit ⟨_, φ, hφ⟩).trans (hstep M M₁ _ ε _ hε hR).symm

variable {a b : OrientedHomologySphere → ℤ}

/-- Two invariants with Casson's axioms differ by the same amount on a homology sphere and on the
result of surgery on an algebraically split unit-framed link in it. -/
theorem IsCassonInvariant.sub_eq_of_splitLink (ha : IsCassonInvariant a) (hb : IsCassonInvariant b)
    {d : ℕ} (M N : OrientedHomologySphere) (τ : Fin d → Circle × ℂ → M.carrier)
    (hl : IsUnitFramedSplitLink M.orientation τ)
    (hN : IsFramedSurgery M.orientation N.orientation τ) : a N - b N = a M - b M := by
  refine eq_of_splitLink (f := fun M => a M - b M)
    (fun M N φ hφ => congrArg₂ (· - ·) (ha.invariant M N φ hφ) (hb.invariant M N φ hφ))
    (fun M N K ε τ hτ hR => ?_) d M N τ hl hN
  obtain ⟨Δ, hΔ⟩ := M.exists_isNormalizedAlexanderPolynomialIn K τ hτ
  have e₁ := ha.surgery M N K _ Δ hR hΔ
  have e₂ := hb.surgery M N K _ Δ hR hΔ
  unfold IsSurgeryChange at e₁ e₂
  omega

open OrientedHomologySphere (sphere) in
/-- A function of homology spheres unchanged by oriented homeomorphisms and by surgery with
coefficient `±1` on knots takes everywhere its value on the sphere. -/
theorem eq_sphere_of_surgery_invariant {α : Type*} {f : OrientedHomologySphere → α}
    (hi : ∀ (M N : OrientedHomologySphere) (φ : M.carrier ≃ₜ N.carrier),
      IsTopologicallyOrientationPreserving M.orientation N.orientation φ → f M = f N)
    (hstep : ∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (ε : ℤˣ)
      (τ : Circle × ℂ → M.carrier), IsSeifertFramedTube M.orientation K τ →
        IsReciprocalSurgery M.orientation N.orientation K ε → f M = f N)
    (N : OrientedHomologySphere) : f N = f sphere := by
  obtain ⟨d, τ, hl, hN⟩ := N.exists_splitLink_framedSurgery
  exact eq_of_splitLink hi hstep d sphere N τ hl hN

/-- Casson's axioms have at most one solution. -/
theorem IsCassonInvariant.unique (ha : IsCassonInvariant a) (hb : IsCassonInvariant b) :
    a = b := by
  funext N
  obtain ⟨d, τ, hl, hN⟩ := N.exists_splitLink_framedSurgery
  have := ha.sub_eq_of_splitLink hb OrientedHomologySphere.sphere N τ hl hN
  rw [ha.sphere OrientedHomologySphere.sphere ⟨Diffeomorph.refl (𝓡 3) SphereThree ∞⟩,
    hb.sphere OrientedHomologySphere.sphere ⟨Diffeomorph.refl (𝓡 3) SphereThree ∞⟩] at this
  omega

end Canon

end
