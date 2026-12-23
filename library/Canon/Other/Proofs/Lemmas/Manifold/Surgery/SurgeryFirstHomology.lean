import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryCharacter
import Mathlib.RingTheory.FiniteType

/-!
# The first homology of a surgery on a framed link

The linking numbers with the components identify the first homology of the complement of a framed
link with the free group on the components. The longitudes die in the surgery and nothing else
does, so the first homology of the surgery is presented by the linking matrix.

## Main results

* `Canon.SpatialFramedLink.exists_homologyPresentation`
-/

noncomputable section

open Set Topology Matrix
open scoped Manifold ContDiff

namespace Canon

open SolidTorusCore Link Link.IsOpenTubeFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

namespace SpatialFramedLink

variable {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- Every vector of integers is the vector of angles of a loop at a point of the sphere off the
link. -/
theorem exists_angleHom_toAdd_eq (F : SpatialFramedLink) (w₀ : ↥(F.toLink.sphereImage)ᶜ)
    (v : Fin F.numComponents → ℤ) : ∃ γ, (F.toLink.angleHom w₀ γ).toAdd = v := by
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  have := isPathConnected_iff_pathConnectedSpace.1 F.toLink.isPathConnected_complement
  obtain ⟨x⟩ : Nonempty ↥F.toLink.complement := inferInstance
  obtain ⟨γ, hγ⟩ := F.toLink.exists_angleHom_eq x v
  exact ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (F.toLink.complementMap x) w₀)
      (FundamentalGroup.map F.toLink.complementMap x γ), by rw [angleHom_conj, hγ]⟩

/-- The first homology of a surgery on a framed link is presented by the linking matrix, a loop
off the link being sent to the vector of its linking numbers. -/
theorem exists_homologyPresentation (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (w₀ : ↥(F.toLink.sphereImage)ᶜ) :
    ∃ φ : (Fin F.numComponents → ℤ) →+ AbelianizedFundamentalGroup M (g.exteriorMap w₀),
      Function.Surjective φ ∧ (∀ x, φ x = 0 ↔ ∃ u, F.linkingMatrix *ᵥ u = x) ∧
      ∀ γ, φ (F.toLink.angleHom w₀ γ).toAdd =
        abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ γ) := by
  classical
  let cls : FundamentalGroup ↥(F.toLink.sphereImage)ᶜ w₀ →*
      Multiplicative (AbelianizedFundamentalGroup M (g.exteriorMap w₀)) :=
    Abelianization.of.comp (FundamentalGroup.map g.exteriorMap w₀)
  have hcls : ∀ γ, (cls γ).toAdd =
      abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ γ) := fun _ => rfl
  let P := (F.toLink.angleHom w₀).prod cls
  obtain ⟨μ, hμ⟩ := hτ.1.exists_meridians w₀
  let m := fun k => P (μ k)
  have hgen : ∀ γ, P γ ∈ Subgroup.closure (range m) := fun γ =>
    (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun
      (hμ _ ((QuotientGroup.mk' (Subgroup.closure (range m))).comp P) fun k =>
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_closure ⟨k, rfl⟩)) γ)
  let T : (Fin F.numComponents → ℤ) →ₗ[ℤ] (Fin F.numComponents → ℤ) :=
    Fintype.linearCombination ℤ fun k => (m k).1.toAdd
  let C : (Fin F.numComponents → ℤ) →ₗ[ℤ] AbelianizedFundamentalGroup M (g.exteriorMap w₀) :=
    Fintype.linearCombination ℤ fun k => (m k).2.toAdd
  have hcomb : ∀ p ∈ Subgroup.closure (range m), ∃ N, T N = p.1.toAdd ∧ C N = p.2.toAdd := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem q hq =>
      obtain ⟨k, rfl⟩ := hq
      exact ⟨Pi.single k 1, by simp [T, Fintype.linearCombination_apply_single],
        by simp [C, Fintype.linearCombination_apply_single]⟩
    | one => exact ⟨0, by simp, by simp⟩
    | mul q r _ _ hq hr =>
      obtain ⟨N, h1, h2⟩ := hq
      obtain ⟨N', h1', h2'⟩ := hr
      exact ⟨N + N', by simp [h1, h1'], by simp [h2, h2']⟩
    | inv q _ hq =>
      obtain ⟨N, h1, h2⟩ := hq
      exact ⟨-N, by simp [h1], by simp [h2]⟩
  have hT : Function.Surjective T := fun v => by
    obtain ⟨γ, rfl⟩ := F.exists_angleHom_toAdd_eq w₀ v
    obtain ⟨N, hN, -⟩ := hcomb _ (hgen γ)
    exact ⟨N, hN⟩
  let E := LinearEquiv.ofBijective T
    ⟨OrzechProperty.injective_of_surjective_endomorphism T hT, hT⟩
  have hfac : ∀ γ, (C.comp E.symm.toLinearMap) (F.toLink.angleHom w₀ γ).toAdd =
      abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ γ) := fun γ => by
    obtain ⟨N, h1, h2⟩ := hcomb _ (hgen γ)
    have hN : E.symm (F.toLink.angleHom w₀ γ).toAdd = N := E.injective (by
      rw [E.apply_symm_apply]; exact h1.symm)
    rw [← hcls, LinearMap.comp_apply]
    exact (congrArg C hN).trans h2
  refine ⟨(C.comp E.symm.toLinearMap).toAddMonoidHom, fun c => ?_, fun x => ⟨fun hx => ?_, ?_⟩,
    hfac⟩
  · obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul c)
    obtain ⟨γ, rfl⟩ := g.surjective_map_exterior w₀ z
    exact ⟨_, (hfac γ).trans (congrArg Additive.ofMul hz)⟩
  · obtain ⟨γ, rfl⟩ := F.exists_angleHom_toAdd_eq w₀ x
    have h0 : abelianizedClass (FundamentalGroup.map g.exteriorMap w₀ γ) = 0 :=
      (hfac γ).symm.trans hx
    let R : AddSubgroup (Fin F.numComponents → ℤ) := F.linkingMatrix.mulVecLin.range.toAddSubgroup
    let Q : FundamentalGroup ↥(F.toLink.sphereImage)ᶜ w₀ →*
        Multiplicative ((Fin F.numComponents → ℤ) ⧸ R) :=
      (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' R)).comp (F.toLink.angleHom w₀)
    have hrow : ∀ i, F.linkingMatrix i ∈ R := fun i => ⟨Pi.single i 1, funext fun j => by
      simp [F.isSymm_linkingMatrix.apply i j]⟩
    obtain ⟨Φ, hΦ⟩ := g.exists_perm_extending w₀ Q fun i y c l hl => by
      refine Multiplicative.toAdd.injective ((QuotientAddGroup.eq_zero_iff _).2 ?_)
      rw [angleHom_longitude hτ i c l hl]
      exact hrow i
    obtain ⟨χ, hχ⟩ := exists_hom_of_mulRight _ (g.surjective_map_exterior w₀) Q Φ hΦ
    have hQ : Q γ = 1 := by
      have h1 : Abelianization.of (FundamentalGroup.map g.exteriorMap w₀ γ) = 1 := h0
      rw [← hχ, ← Abelianization.lift_apply_of χ, h1, map_one]
    exact (QuotientAddGroup.eq_zero_iff _).1 (congrArg Multiplicative.toAdd hQ)
  · rintro ⟨u, rfl⟩
    have hrow : ∀ i, (C.comp E.symm.toLinearMap) (F.linkingMatrix i) = 0 := fun i => by
      obtain ⟨γ, hγ, h1⟩ := exists_longitude hτ g w₀ i Abelianization.of
      rw [← hγ, hfac]
      exact h1
    rw [mulVec_eq_sum]
    simp only [LinearMap.toAddMonoidHom_coe, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [op_smul_eq_smul, F.isSymm_linkingMatrix.eq, map_smul, hrow, smul_zero]

end SpatialFramedLink

end Canon
