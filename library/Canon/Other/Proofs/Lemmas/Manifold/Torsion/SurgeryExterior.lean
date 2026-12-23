import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ComplementEuler
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AngleHomSurjective
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianLiftRelations
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EulerCellCount
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkExteriorTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TopSplitting
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.QuantumInvariant.CGP.PhaseCharacter

/-!
# The torsion of the exterior of the cores of a surgery

A finite complex of dimension three which is a deformation retract of the complement of a link
has the group, the Euler characteristic and the split last differential of a link exterior. So
one sign and one monomial turn its torsion at every character into the Alexander–Conway function
at half the values on the meridians.

## Main results

* `Canon.Link.bijective_lift_angleHom`
* `Canon.Link.exists_sign_torsion_retract_eq_alexanderConway`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold ContDiff

namespace Canon

/-- The linking numbers with the components identify the abelianised group of a link with the
free group on the components. -/
theorem Link.bijective_lift_angleHom (L : Link) (y : ↥L.complement) :
    Function.Bijective (Abelianization.lift (L.angleHom (L.complementMap y))) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun g hg => ?_, fun v => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨g', rfl⟩ := (L.bijective_map_complementMap y).2 g
    obtain ⟨k, hk⟩ := L.exists_eq_prod_zpow_angleHom y
      (Abelianization.of.comp (FundamentalGroup.map L.complementMap y))
    refine (hk g').trans (Finset.prod_eq_one fun i _ => ?_)
    rw [show L.angleHom (L.complementMap y) (FundamentalGroup.map L.complementMap y g') = 1 from
      (Abelianization.lift_apply_of _ _).symm.trans hg]
    exact zpow_zero _
  · obtain ⟨γ, hγ⟩ := L.exists_angleHom_eq y v.toAdd
    exact ⟨Abelianization.of (FundamentalGroup.map L.complementMap y γ),
      (Abelianization.lift_apply_of _ _).trans (Multiplicative.toAdd.injective hγ)⟩

/-- The complement of a link in the sphere is not compact. -/
theorem Link.noncompactSpace_compl_sphereImage (L : Link) (hL : L.numComponents ≠ 0) :
    NoncompactSpace ↥(L.sphereImage)ᶜ := by
  refine ⟨fun h => ?_⟩
  have : PathConnectedSpace SphereThree := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one)
  have hclosed : IsClosed (L.sphereImage)ᶜ := by
    have := (h.image continuous_subtype_val).isClosed
    rwa [image_univ, Subtype.range_coe] at this
  rcases isClopen_iff.1 (⟨hclosed, L.isClosed_sphereImage.isOpen_compl⟩ :
      IsClopen (L.sphereImage)ᶜ) with h0 | h1
  · exact (h0.le L.northPole_notMem_sphereImage).elim
  · exact (h1.ge (mem_univ (toSphereThree (L.curve ⟨0, Nat.pos_of_ne_zero hL⟩ 0))))
      ⟨_, mem_iUnion.2 ⟨_, 0, rfl⟩, rfl⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)]

/-- Let a finite complex of dimension at most three be a deformation retract of the complement of
a link with a family of tubes. One sign and one monomial serve at all characters with the values
`exp (2 u i)` on the meridians, none of them one: the complex is acyclic exactly when the
Alexander–Conway function does not vanish at `u`, and then its torsion is that value times
them. -/
theorem Link.exists_sign_torsion_retract_eq_alexanderConway {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hT : L.IsOpenTubeFamily τ)
    {x : X} {P : MaximalAbelianCover X x} (K : CellularChainComplex P)
    (hK : ∀ i, 3 < i → K.complex.rank i = 0) {j : C(X, ↥(L.sphereImage)ᶜ)}
    {r : C(↥(L.sphereImage)ᶜ, X)} (hr : ∀ p, r (j p) = p)
    (hom : (j.comp r).Homotopic (ContinuousMap.id _))
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    ∃ (ε : ℤˣ) (v : Fin L.numComponents → ℤ),
      ∀ (χ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* ℂ)
        (u : Fin L.numComponents → ℂ),
        (∀ γ, χ (MonoidAlgebra.of ℤ _ (Abelianization.of γ)) =
          exp (2 * ∑ i, ((L.angleHom (j x) (FundamentalGroup.map j x γ)).toAdd i : ℂ) * u i)) →
        (∀ i, exp (2 * u i) ≠ 1) →
          ((K.complex.baseChange χ).IsAcyclic ↔ f u ≠ 0) ∧
            ∀ h : (K.complex.baseChange χ).IsAcyclic,
              h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u := by
  have hS := L.pathConnectedSpace_compl_sphereImage
  have : PathConnectedSpace X :=
    (show Function.Surjective r from fun p => ⟨j p, hr p⟩).pathConnectedSpace r.continuous
  obtain ⟨y, hy⟩ := L.isPathConnected_complement.nonempty
  -- the group
  let E : ContinuousMap.HomotopyEquiv X ↥(L.sphereImage)ᶜ :=
    { toFun := j
      invFun := r
      left_inv := by
        rw [show r.comp j = ContinuousMap.id X from ContinuousMap.ext hr]
      right_inv := hom }
  let e₁ : FundamentalGroup X x ≃* FundamentalGroup ↥(L.sphereImage)ᶜ (j x) :=
    MulEquiv.ofBijective (FundamentalGroup.map j x)
      ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.map_bijective _ _)
  let e := e₁.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (j x) (L.complementMap ⟨y, hy⟩)))
  let A := e.abelianizationCongr.trans
    (MulEquiv.ofBijective _ (L.bijective_lift_angleHom ⟨y, hy⟩))
  have hA : ∀ γ, A (Abelianization.of γ) = L.angleHom (j x) (FundamentalGroup.map j x γ) :=
    fun γ => L.angleHom_conj
      (PathConnectedSpace.somePath (j x) (L.complementMap ⟨y, hy⟩))
      (FundamentalGroup.map j x γ)
  have := L.noncompactSpace_compl_sphereImage hf.1
  let hcharts : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(L.sphereImage)ᶜ :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨_, L.isClosed_sphereImage.isOpen_compl⟩)
  obtain ⟨ε, v, key⟩ := K.exists_sign_torsion_eq_alexanderConway hK
    (K.rank_add_rank_of_hasEulerChar hK
      ((hT.hasEulerChar_compl_sphereImage).of_homotopyEquiv E.symm))
    (K.surjective_transpose_of_retract (hK 4 (by norm_num)) hr hom) L ⟨y, hy⟩
    (L.angleHom _) (L.isLinkingHom_angleHom _) e A (fun γ => rfl) hf
  refine ⟨ε, v, fun χ u hχ hu => key χ u (fun h => ?_) hu⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, Abelianization.of γ = h := QuotientGroup.mk_surjective h
  rw [hχ, hA]

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

end SpatialFramedLink

end Canon

end
