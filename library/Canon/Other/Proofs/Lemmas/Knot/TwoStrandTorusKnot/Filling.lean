import Canon.Other.Proofs.Lemmas.CharacterVariety.TorusKnotFillingCount
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.ModelIsotopy
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.PeripheralPair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoefficientSlope
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# The characters of the fillings of `T(2, 2n + 1)`

The group of the filling of slope `p / q` is the group with `a ^ 2 = b ^ (2n + 1)` modulo the
element `slopeElement n p q a b`. So, the slopes `0` and `4n + 2` apart, it has finitely many
characters, counted by `ncard_slopeCharacters`, and its character ring is reduced.

## Main results

* `Canon.TwoStrandTorusKnot.exists_filling_presentation`
* `Canon.TwoStrandTorusKnot.characterVariety_filling`
* `Canon.TwoStrandTorusKnot.isReduced_characterRing_filling`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff MatrixGroups

namespace Canon.TwoStrandTorusKnot

open CharacterVariety

/-- For a Seifert-framed positive tube about the torus knot there are generators of the group of
its complement in which the slopes are the elements `slopeElement` or all their inverses. -/
theorem exists_slope_gens_torusLink {n : ℕ} {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (ho : IsOrientationPreservingTube τ) (hS : IsSeifertFramed τ)
    (hK : tubeCore τ = (Link.torusLink 2 (2 * n + 1)).sphereImage) :
    ∃ a b : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)), ∃ s : ℤ,
      (s = 1 ∨ s = -1) ∧ Subgroup.closure {a, b} = ⊤ ∧ a ^ 2 = b ^ (2 * n + 1) ∧
      (∀ {H : Type} [Group H] (A B : H), A ^ 2 = B ^ (2 * n + 1) →
        ∃ f : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →* H, f a = A ∧ f b = B) ∧
      ∀ p q : ℤ, hτ.slopeLoopClass p q = TorusKnotFilling.slopeElement n p q a b ^ s := by
  obtain ⟨g, h, hg, hh, hgh⟩ := exists_preserving_image_torusLink n
  let hτ' := (hτ.homeomorph_comp h).homeomorph_comp g
  obtain ⟨a, b, s, hs, hgen, hab, hlift, hslope⟩ := exists_slope_gens n hτ'
    ((ho.homeomorph_comp hh).homeomorph_comp hg) ((hS.homeomorph_comp h).homeomorph_comp g)
    (by rw [tubeCore_homeomorph_comp, tubeCore_homeomorph_comp, hK, hgh])
  have hmem : ∀ y : ↥(tubeCore τ)ᶜ, g (h y) ∈ (tubeCore (g ∘ h ∘ τ))ᶜ := fun y => by
    rw [tubeCore_homeomorph_comp, tubeCore_homeomorph_comp]
    exact fun hy => y.2 (h.injective.mem_set_image.1 (g.injective.mem_set_image.1 hy))
  let E : ↥(tubeCore τ)ᶜ ≃ₜ ↥(tubeCore (g ∘ h ∘ τ))ᶜ := (h.trans g).subtype fun y =>
    ⟨fun hy => hmem ⟨y, hy⟩, fun hy hc => by
      obtain ⟨z, hz⟩ := hc
      exact hy ⟨z, congrArg (h.trans g) hz⟩⟩
  let e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →*
      FundamentalGroup ↥(tubeCore (g ∘ h ∘ τ))ᶜ (hτ'.torusInCompl (1, 1)) :=
    FundamentalGroup.map ⟨E, E.continuous⟩ (hτ.torusInCompl (1, 1))
  have he : Function.Bijective e :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _
  let e' := MulEquiv.ofBijective e he
  have heslope : ∀ p q, e' (hτ.slopeLoopClass p q) = hτ'.slopeLoopClass p q := fun p q => by
    refine Eq.trans ?_ ((mapOfEq_comp ⟨E, E.continuous⟩ hτ.torusInCompl rfl rfl rfl
      (torusBaseClass p q)).trans (mapOfEq_congr (ContinuousMap.ext fun _ => rfl) _ _ _))
    exact ((FundamentalGroup.mapOfEq_apply _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
  refine ⟨e'.symm a, e'.symm b, s, hs, ?_, by rw [← map_pow, hab, map_pow], ?_, fun p q => ?_⟩
  · have h := congrArg (Subgroup.map e'.symm.toMonoidHom) hgen
    rwa [MonoidHom.map_closure, image_pair,
      Subgroup.map_top_of_surjective _ e'.symm.surjective] at h
  · intro H _ A B hAB
    obtain ⟨φ, hA, hB⟩ := hlift A B hAB
    exact ⟨φ.comp e'.toMonoidHom, (congrArg φ (e'.apply_symm_apply a)).trans hA,
      (congrArg φ (e'.apply_symm_apply b)).trans hB⟩
  · rw [show TorusKnotFilling.slopeElement n p q (e'.symm a) (e'.symm b) = _ from
      (TorusKnotFilling.map_slopeElement e'.symm.toMonoidHom).symm, MulEquiv.coe_toMonoidHom,
      ← map_zpow, ← hslope, ← heslope, e'.symm_apply_apply]

variable {n : ℕ} {p q : ℤ} (hpq : IsCoprime p q) {M : Type} [TopologicalSpace M] [T2Space M]
  [LocallyPathConnectedSpace M]
  (hM : IsRationalSurgery (Link.torusLink 2 (2 * n + 1)).sphereImage
    (if q = 0 then (OnePoint.infty : OnePoint ℚ) else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) M)
  (x₀ : M)

include hpq hM in
/-- A presentation of the group of the filling. -/
theorem exists_filling_presentation :
    ∃ (G : Type) (_ : Group G) (a b : G) (Θ : G →* FundamentalGroup M x₀),
      Function.Surjective Θ ∧ Subgroup.closure {a, b} = ⊤ ∧ a ^ 2 = b ^ (2 * n + 1) ∧
      (∀ {H : Type} [Group H] (A B : H), A ^ 2 = B ^ (2 * n + 1) →
        ∃ f : G →* H, f a = A ∧ f b = B) ∧
      Θ.ker = Subgroup.normalClosure {TorusKnotFilling.slopeElement n p q a b} := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨τ, ho, hS, hK, hfam, j, f, hf⟩ := hM
  have hτ : IsTube τ := hfam.isTube ()
  obtain ⟨a, b, s, hs, hgen, hab, hlift, hslope⟩ :=
    exists_slope_gens_torusLink hτ ho hS hK
  obtain ⟨Φ, hΦ, hkill, hker⟩ := hτ.exists_hom_surgery_ker hf (Slope.ofRat_ite_eq_ofCoprime hpq)
    (EuclideanSpace ℝ (Fin 3))
  have := hτ.pathConnectedSpace_knotExterior
  have := IsDehnFillingBy.pathConnectedSpace (e := hτ.isTubeFamily.boundaryTorus ())
    (s := Slope.ofRat (if q = 0 then (OnePoint.infty : OnePoint ℚ)
      else (((p : ℚ) / q : ℚ) : OnePoint ℚ))) hf
  let P := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    (j (hτ.isTubeFamily.boundaryTorus () (1, 1))) x₀
  have hslope' : TorusKnotFilling.slopeElement n p q a b = hτ.slopeLoopClass p q ^ s := by
    rw [hslope, ← zpow_mul]
    rcases hs with rfl | rfl <;> simp
  refine ⟨_, inferInstance, a, b, P.toMonoidHom.comp Φ, P.surjective.comp hΦ, hgen, hab, hlift,
    le_antisymm (fun x hx => ?_) (Subgroup.normalClosure_le_normal ?_)⟩
  · have hx' : x ∈ Φ.ker := MonoidHom.mem_ker.2 (P.map_eq_one_iff.1 hx)
    have hle : Subgroup.normalClosure {hτ.slopeLoopClass p q} ≤
        Subgroup.normalClosure {TorusKnotFilling.slopeElement n p q a b} := by
      refine Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)
      have hm : TorusKnotFilling.slopeElement n p q a b ∈
          Subgroup.normalClosure {TorusKnotFilling.slopeElement n p q a b} :=
        Subgroup.subset_normalClosure (mem_singleton _)
      exact (hslope p q).symm ▸ zpow_mem hm s
    exact hle (hker hx')
  · rw [singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, hslope']
    show P (Φ _) = 1
    rw [map_zpow, hkill, one_zpow, map_one]

omit [T2Space M] [LocallyPathConnectedSpace M] in
include hM in
/-- The filling is connected. -/
theorem pathConnectedSpace_filling : PathConnectedSpace M := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨τ, -, -, -, hfam, j, f, hf⟩ := hM
  have := (hfam.isTube ()).pathConnectedSpace_knotExterior
  exact IsDehnFillingBy.pathConnectedSpace (e := (hfam.isTube ()).isTubeFamily.boundaryTorus ())
    (s := Slope.ofRat (if q = 0 then (OnePoint.infty : OnePoint ℚ)
      else (((p : ℚ) / q : ℚ) : OnePoint ℚ))) hf

include hpq hM in
/-- The characters of the filling: finitely many, in the number given by DKS. -/
theorem characterVariety_filling (hp : p ≠ 0) (hk : p ≠ (4 * n + 2) * q)
    (hfour : 4 ∣ p → IsCoprime p (2 * n + 1)) :
    Finite (characterVariety (FundamentalGroup M x₀)) ∧
      (Nat.card (characterVariety (FundamentalGroup M x₀)) : ℚ) =
        (|(p : ℚ) / 2 - (2 * n + 1) * q| - (if 2 ∣ p then 0 else 1) / 2) * n + 1 +
          ((|p| / 2 : ℤ) : ℚ) := by
  obtain ⟨G, _, a, b, Θ, hΘ, hgen, hrel, hlift, hker⟩ := exists_filling_presentation hpq hM x₀
  have hlift' := fun A B : SL(2, ℂ) => hlift A B
  have hinj : Function.Injective fun χ : FundamentalGroup M x₀ → ℂ => χ ∘ Θ :=
    hΘ.injective_comp_right
  have himage : (fun χ : FundamentalGroup M x₀ → ℂ => χ ∘ Θ) ''
      characterVariety (FundamentalGroup M x₀) =
        TorusKnotFilling.slopeCharacters n p q a b := by
    ext χ
    constructor
    · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
      refine ⟨ρ.comp Θ, ?_, rfl⟩
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1
        (hker.ge (Subgroup.subset_normalClosure rfl)), map_one]
    · rintro ⟨σ, hσ, rfl⟩
      have hle : Θ.ker ≤ σ.ker := hker ▸ Subgroup.normalClosure_le_normal
        (singleton_subset_iff.2 hσ)
      refine ⟨_, ⟨Θ.liftOfSurjective hΘ ⟨σ, hle⟩, rfl⟩, funext fun x => ?_⟩
      exact congrArg (fun y : SL(2, ℂ) => y.1.trace)
        (Θ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hΘ) ⟨σ, hle⟩ x)
  have hfin : (TorusKnotFilling.slopeCharacters n p q a b).Finite :=
    TorusKnotFilling.finite_slopeCharacters hgen hrel hlift' hp hk hfour
  refine ⟨(Set.Finite.of_finite_image (himage ▸ hfin) hinj.injOn).to_subtype, ?_⟩
  rw [Nat.card_coe_set_eq, ← ncard_image_of_injective _ hinj, himage]
  exact TorusKnotFilling.ncard_slopeCharacters hgen hrel hlift' hpq hp hk hfour

include hpq hM in
/-- The character ring of the filling is reduced. -/
theorem isReduced_characterRing_filling (hp : p ≠ 0) (hk : p ≠ (4 * n + 2) * q)
    (hfour : 4 ∣ p → IsCoprime p (2 * n + 1)) :
    IsReduced (characterRing (FundamentalGroup M x₀)) := by
  obtain ⟨G, _, a, b, Θ, hΘ, hgen, hrel, -, hker⟩ := exists_filling_presentation hpq hM x₀
  refine TorusKnotFilling.isReduced_characterRing (a := Θ a) (b := Θ b) hp hk hfour ?_
    (by rw [← map_pow, hrel, map_pow]) ?_
  · have h := congrArg (Subgroup.map Θ) hgen
    rwa [MonoidHom.map_closure, image_pair, Subgroup.map_top_of_surjective _ hΘ] at h
  · rw [← TorusKnotFilling.map_slopeElement]
    exact MonoidHom.mem_ker.1 (hker.ge (Subgroup.subset_normalClosure rfl))

end Canon.TwoStrandTorusKnot

end
