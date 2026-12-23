import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.CoreShift

/-!
# Two surgeries on one manifold in general position

The second of two surgery gluings of one manifold is followed by a diffeomorphism isotopic to the
identity, so that the cores of the first and a given banded link come from space off the second
link. Links in the manifold stay in their isotopy classes.

## Main results

* `Canon.Link.IsSurgeryGluing.comp_orientationPreserving`
* `Canon.Link.IsSurgeryGluing.exists_general_position`
* `Canon.Link.IsSurgeryGluing.exists_isIsotopic_spatial`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

namespace Link.IsSurgeryGluing

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A surgery gluing is an exchange along the tubes read in the sphere. -/
theorem isSurgeryExchange (g : L.IsSurgeryGluing o τ ψ σ) :
    IsSurgeryExchange (ManifoldOrientation.sphere 3) o (fun i p => toSphereThree (τ i p)) σ ψ := by
  have hc := g.tubes.tubeCores_toSphereThree
  have hcσ : tubeCores σ = (ψ '' L.sphereImageᶜ)ᶜ := by
    ext y
    simp only [tubeCores, mem_iUnion, mem_range, mem_compl_iff]
    exact ⟨fun ⟨i, t, ht⟩ => ht ▸ g.core_notMem i t, fun h => (g.cover y).resolve_left h⟩
  refine
    { source_tubes := g.tubes.isTubeSystem_toSphereThree
      target_tubes :=
        { isLocalDiffeomorph := g.solid_localDiffeomorph
          periodic := g.solid_periodic
          eq_imp := fun i j p q e => ?_ }
      isLocalDiffeomorphAt := hc ▸ g.exterior_localDiffeomorph
      injOn := hc ▸ g.exterior_injective
      image_compl := by rw [hc, hcσ, compl_compl]
      preservesOrientation := fun q hq => g.preservesOrientationAt_exterior (hc ▸ hq)
        L.isClosed_sphereImage
      exchange := g.gluing }
  have e' : onSolidTorus (σ i) (tubeCover p) = onSolidTorus (σ j) (tubeCover q) := by
    rwa [onSolidTorus_tubeCover (g.solid_periodic i), onSolidTorus_tubeCover (g.solid_periodic j)]
  obtain ⟨hij, h1, h2⟩ := g.onSolidTorus_injective e'
  obtain ⟨h3, k, hk⟩ := exists_int_of_tubeCover_eq (Prod.ext h1 h2)
  exact ⟨hij, h3, k, hk⟩

/-- A surgery gluing followed by an orientation-preserving diffeomorphism. -/
theorem comp_orientationPreserving (g : L.IsSurgeryGluing o τ ψ σ) (D : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hD : IsOrientationPreserving o o' D) :
    L.IsSurgeryGluing o' τ (D ∘ ψ) fun i => D ∘ σ i :=
  g.tubes.isSurgeryGluing_of_isSurgeryExchange
    (g.isSurgeryExchange.comp_diffeomorphism D.bijective D.isLocalDiffeomorph hD)

/-- One point over the added point and the new cores make up what does not come from space. -/
theorem exists_spatial_eq (g : L.IsSurgeryGluing o τ ψ σ) {y : M}
    (hy : y ≠ ψ northPole) (hyσ : ∀ i t, σ i (t, 0) ≠ y) :
    ∃ x ∉ L.image, ψ (toSphereThree x) = y := by
  obtain ⟨q, hq, rfl⟩ := (g.cover y).resolve_right fun ⟨i, t, e⟩ => hyσ i t e
  have hN : q ≠ northPole := fun e => hy (congrArg ψ e)
  exact ⟨ofSphereThree q, fun h => hq ⟨_, h, toSphereThree_ofSphereThree hN⟩,
    congrArg ψ (toSphereThree_ofSphereThree hN)⟩

/-- The second gluing can be moved by a diffeomorphism isotopic to the identity so that the cores
of the first and a given link come from space off the second link. -/
theorem exists_general_position {M : ClosedOrientedManifold 3} {F₂ : Link} {n : ℕ}
    {σ : Fin n → ℝ × ℂ → M.carrier}
    {τ₂ : Fin F₂.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ₂ : SphereThree → M.carrier}
    {σ₂ : Fin F₂.numComponents → ℝ × ℂ → M.carrier} (hσ : IsTubeSystem σ)
    (g₂ : F₂.IsSurgeryGluing M.orientation τ₂ ψ₂ σ₂) (L : FramedLink (𝓡 3) M.carrier) :
    ∃ D : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier,
      (∀ (L' : FramedLink (𝓡 3) M.carrier) (hi), L'.IsIsotopic
        (L'.map D.contMDiff D.injective hi)) ∧
      F₂.IsSurgeryGluing M.orientation τ₂ (D ∘ ψ₂) (fun i => D ∘ σ₂ i) ∧
      (∀ i t, ∃ x ∉ F₂.image, D (ψ₂ (toSphereThree x)) = σ i (t, 0)) ∧
      ∀ i t, ∃ x ∉ F₂.image, D (ψ₂ (toSphereThree x)) = (L.band i t).proj := by
  let k : Fin n ⊕ Fin L.numComponents → ℝ → M.carrier :=
    Sum.elim (fun i t => σ i (t, 0)) fun i t => (L.band i t).proj
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
    rintro (i | i)
    · exact (hσ.isLocalDiffeomorph i).contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)
    · exact L.isFramedLinkBand.contMDiff_proj i
  have hper : ∀ j, Periodic (k j) 1 := by
    rintro (i | i) t
    · exact hσ.periodic i t 0
    · exact congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic i t)
  have hX : IsCompact (⋃ j, range (k j)) :=
    isCompact_iUnion fun j => (hper j).compact_of_continuous one_ne_zero (hk j).continuous
  let γ : Option (Fin F₂.numComponents) → ℝ → M.carrier := fun a =>
    a.elim (fun _ => ψ₂ northPole) fun i t => σ₂ i (t, 0)
  have hγ : ∀ a, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ a) (Icc 0 1) := by
    rintro (_ | i)
    · exact contMDiffOn_const
    · exact ((g₂.isSurgeryExchange.target_tubes.isLocalDiffeomorph i).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)).contMDiffOn
  obtain ⟨h, hh, hdis⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hX.isClosed subset_rfl
    (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1) hγ
    (B := ∅) isCompact_empty (empty_disjoint _) isOpen_univ fun _ => subset_univ _
  obtain ⟨D, rfl⟩ := hh.exists_diffeomorph
  have key : ∀ j t a s, D (γ a s) ≠ k j t := by
    intro j t a s e
    have hs : γ a s ∈ γ a '' Icc 0 1 := by
      cases a with
      | none => exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      | some i =>
        obtain ⟨u, hu, e⟩ := Periodic.exists_mem_Ico₀
          (f := fun t => σ₂ i (t, 0)) (fun t => g₂.solid_periodic i t 0) one_pos s
        exact ⟨u, Ico_subset_Icc_self hu, e.symm⟩
    exact disjoint_left.1 hdis ⟨γ a s, .inr (mem_iUnion.2 ⟨a, hs⟩), e⟩ (mem_iUnion.2 ⟨j, t, rfl⟩)
  have g' := g₂.comp_orientationPreserving D (hh.isOrientationPreserving M.orientation)
  refine ⟨D, fun L' hi => ?_, g', fun i t => ?_, fun i t => ?_⟩
  · obtain ⟨Φ, h₁, h₂, -, h₃, h₄⟩ := hh.exists_family L' (W := univ) (subset_univ _) (subset_univ _)
    exact .rel _ _ ⟨Equiv.refl _, fun _ => false, Φ, h₁, h₂, h₃, fun i t => h₄ i t⟩
  · exact g'.exists_spatial_eq (fun e => key (.inl i) t none 0 e.symm)
      fun j s e => key (.inl i) t (some j) s e
  · exact g'.exists_spatial_eq (fun e => key (.inr i) t none 0 e.symm)
      fun j s e => key (.inr i) t (some j) s e

/-- Every banded link is isotopic to one that comes from space off the link of a gluing. -/
theorem exists_isIsotopic_spatial {M : ClosedOrientedManifold 3} {F : Link}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
    (g : F.IsSurgeryGluing M.orientation τ ψ σ) (L : FramedLink (𝓡 3) M.carrier) :
    ∃ L' : FramedLink (𝓡 3) M.carrier, L.IsIsotopic L' ∧
      ∀ i t, ∃ x ∉ F.image, ψ (toSphereThree x) = (L'.band i t).proj := by
  obtain ⟨D, hiso, -, -, hL⟩ := g.exists_general_position (n := 0) (σ := fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ L
  have hi : ∀ E : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier, ∀ x,
      Injective (mfderiv (𝓡 3) (𝓡 3) E x) := fun E x =>
    (bijective_differential (E.isLocalDiffeomorph x) (by simp)).injective
  set L' := L.map D.symm.contMDiff D.symm.injective (hi D.symm)
  have h : (fun i t => tangentMap (𝓡 3) (𝓡 3) D (tangentMap (𝓡 3) (𝓡 3) D.symm (L.band i t))) =
      L.band := funext₂ fun i t => by
    rw [← tangentMap_comp_at _ (D.contMDiff.mdifferentiableAt (by simp))
      (D.symm.contMDiff.mdifferentiableAt (by simp)),
      show D ∘ D.symm = id from funext D.apply_symm_apply, tangentMap_id, id]
  have e : L'.map D.contMDiff D.injective (hi D) = L := by
    show FramedLink.mk L.numComponents
      (fun i t => tangentMap (𝓡 3) (𝓡 3) D (tangentMap (𝓡 3) (𝓡 3) D.symm (L.band i t))) _ = _
    simp only [h]
  refine ⟨L', .symm _ _ (e ▸ hiso L' (hi D) :), fun i t => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hL i t
  exact ⟨x, hx, (D.symm_apply_apply _).symm.trans (congrArg D.symm hxy)⟩

end Link.IsSurgeryGluing

end Canon
