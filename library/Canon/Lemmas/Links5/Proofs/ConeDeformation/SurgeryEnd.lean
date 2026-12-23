import Canon.Bridge.Proofs.Hyperbolic.Developing
import Canon.Lemmas.Links5.Proofs.ConeDeformation.ComplexLength
import Canon.Lemmas.Links5.Proofs.ConeDeformation.PeripheralFrame
import Canon.Lemmas.Links5.Proofs.ConeDeformation.TubeParts

/-!
# Surgery ends of a manifold with one boundary torus

For a structure on the interior of a cusped manifold with one boundary torus, an end developed onto
a deleted tube about a geodesic, given by cylindrical coordinates on neighbourhoods of the torus, is
the same as a tube end of the developing pair.

## Main results

* `hasSurgeryEnd_iff`: the two descriptions of a surgery end agree.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Links5.ConeDeformation

variable {M : Type*} [TopologicalSpace M] {e : Unit → Canon.Torus → M}
  {S : CompleteStructure (Canon.manifoldInterior 3 M)} {m l : S.Γ}

/-- **The two descriptions of a surgery end agree.** -/
theorem hasSurgeryEnd_iff (hM : Canon.IsCuspedHyperbolicManifold M e)
    (hml : Canon.IsPeripheralPair e S.otherHomeomorph () (otherGroupEquiv S.Γ m)
      (otherGroupEquiv S.Γ l)) (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) (u v : ℂ) :
    Canon.HasSurgeryEnd e S.otherHomeomorph D () (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l)
        u v ↔ (DevelopingPair.ofOther S D).IsTubeEnd m l u v := by
  obtain ⟨g₀, a, b, hc, hreg⟩ := exists_isCuspFrame_of_isPeripheralPair hM S hml
  have hγ : ∀ (γ : S.Γ) (q : Canon.UpperHalfSpace3),
      UpperHalfSpace.toOther.symm (otherGroupEquiv S.Γ γ • q) =
        (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (UpperHalfSpace.toOther.symm q) := fun γ q => by
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    rw [otherGroupEquiv_smul, IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply]
  constructor
  · rintro ⟨g, R, ψ', hR, huv, hψc, hψ, hinj, hnhds⟩
    set ψ : ℝ × ℂ → UpperHalfSpace := fun x => UpperHalfSpace.toOther.symm (ψ' x) with hψdef
    have hleft : ∀ x ∈ tubeDomain R, ψ (x.1, x.2 + u) =
        (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x) := fun x hx => by
      rw [hψdef]
      beta_reduce
      rw [(hψ x.1 hx.1 x.2).2.1, hγ]
    have hright : ∀ x ∈ tubeDomain R, ψ (x.1, x.2 + v) =
        (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x) := fun x hx => by
      rw [hψdef]
      beta_reduce
      rw [(hψ x.1 hx.1 x.2).2.2, hγ]
    have hzpow := fun {x} (hx : x ∈ tubeDomain R) i j =>
      zpow_mul_zpow_of_forall hleft hright hx i j
    -- only the group of the cusp moves points of the chart to points of it
    have hgroup : ∀ (γ : S.Γ), ∀ x ∈ tubeDomain R, ∀ y ∈ tubeDomain R,
        (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x) = ψ y →
          ∃ i j : ℤ, y = (x.1, x.2 + (i * u + j * v)) ∧ γ = m ^ i * l ^ j := by
      intro γ x hx y hy hxy
      obtain ⟨i, j, hij⟩ := hinj y hy x hx ⟨otherGroupEquiv S.Γ γ, by
        apply UpperHalfSpace.toOther.symm.injective
        exact (hγ γ _).trans hxy⟩
      rw [add_assoc] at hij
      refine ⟨i, j, hij, ?_⟩
      rw [hij, hzpow hx] at hxy
      have h1 : ((m ^ i * l ^ j)⁻¹ * γ : S.Γ) = 1 :=
        Subtype.ext (S.free _ (Subtype.coe_prop _) (ψ x) (by
          show ((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹
            ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x)) = ψ x
          rw [hxy, IsometryEquiv.inv_apply_self]))
      exact (inv_mul_eq_one.1 h1).symm
    have hchart : IsTubeChart (DevelopingPair.ofOther S D) m l g u v R ψ := by
      refine ⟨hR, UpperHalfSpace.toOther.symm.continuous.comp_continuousOn hψc, fun x hx => ?_,
        hleft, hright, fun x hx y hy hxy => ?_⟩
      · rw [DevelopingPair.ofOther_dev, hψdef]
        beta_reduce
        rw [IsometryEquiv.apply_symm_apply, (hψ x.1 hx.1 x.2).1, ← toOther_tubePoint,
          ← UpperHalfSpace.toOther_smul, IsometryEquiv.symm_apply_apply]
      · obtain ⟨i, j, hij, h1⟩ := hgroup 1 x hx y hy hxy
        obtain ⟨rfl, rfl⟩ := hc.eq_zero_of_apply_eq (x := i) (y := j) (p := ψ x)
          (by rw [← h1]; rfl)
        rw [hij]
        simp
    refine hchart.isTubeEnd hc fun r hr => ?_
    have hr' := hchart.mono hr.1 hr.2
    obtain ⟨T, hT⟩ := (hreg (ψ '' tubeDomain r)).1 (by
      convert hnhds r hr using 4
      rw [image_image]
      exact image_congr fun x _ => IsometryEquiv.apply_symm_apply _ _)
    refine ⟨max T 0, hc.setOf_lt_subset ?_ (hchart.image_left hr.2) (hchart.image_right hr.2) ?_
      (le_max_right _ _) fun p hp => hT p ((le_max_left _ _).trans_lt hp)⟩
    · have := hr'.isOpenEmbedding.isOpen_range
      rwa [range_domRestrict] at this
    · rintro γ _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      obtain ⟨i, j, -, h1⟩ :=
        hgroup γ x (tubeDomain_mono hr.2 hx) y (tubeDomain_mono hr.2 hy) hxy.symm
      exact ⟨i, j, h1⟩
  · intro h
    have huv := linearIndependent_of_isTubeEnd hc h
    obtain ⟨g, R, ψ, hψ, c, hc0, T, -, hT, hlow⟩ := exists_isTubeChart_of_isTubeEnd hc h
    obtain ⟨δ, hδ, hδR, hδT⟩ := hψ.exists_image_subset hc hc0 hlow hT 1
    have hψ' := hψ.mono hδ hδR
    refine ⟨g, δ, fun x => UpperHalfSpace.toOther (ψ x), hδ, huv,
      UpperHalfSpace.toOther.continuous.comp_continuousOn hψ'.continuousOn, fun r hr w => ?_,
      fun x hx y hy hxy => ?_, fun r hr => ?_⟩
    · have hx : ((r, w) : ℝ × ℂ) ∈ tubeDomain δ := ⟨hr, trivial⟩
      refine ⟨?_, ?_, ?_⟩
      · have h1 := hψ'.dev_apply _ hx
        rw [DevelopingPair.ofOther_dev] at h1
        rw [← UpperHalfSpace.toOther.symm.injective.eq_iff, h1, ← toOther_tubePoint,
          ← UpperHalfSpace.toOther_smul, IsometryEquiv.symm_apply_apply]
      · exact (congrArg UpperHalfSpace.toOther (hψ'.left _ hx)).trans
          (otherGroupEquiv_smul m _).symm
      · exact (congrArg UpperHalfSpace.toOther (hψ'.right _ hx)).trans
          (otherGroupEquiv_smul l _).symm
    · obtain ⟨γ', hγ'⟩ := hxy
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ'
      have h1 : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ y) = ψ x :=
        UpperHalfSpace.toOther.injective ((otherGroupEquiv_smul γ _).symm.trans hγ')
      obtain ⟨i, j, rfl⟩ := hc.exists_eq_zpow_mul_zpow (hδT (mem_image_of_mem _ hy))
        (h1 ▸ hδT (mem_image_of_mem _ hx))
      rw [← hψ'.zpow_mul_zpow hy] at h1
      refine ⟨i, j, ?_⟩
      have hy' : ((y.1, y.2 + (i * u + j * v)) : ℝ × ℂ) ∈ tubeDomain δ := ⟨hy.1, trivial⟩
      rw [add_assoc]
      exact (hψ'.injOn hy' hx h1).symm
    · obtain ⟨T', hT'⟩ := hψ.exists_setOf_lt_subset hc huv hc0 hlow hT ⟨hr.1, hr.2.trans hδR⟩
      have := (hreg (ψ '' tubeDomain r)).2 ⟨T', fun p hp => ⟨1, hT' hp⟩⟩
      rwa [image_image] at this

end Links5.ConeDeformation

end
