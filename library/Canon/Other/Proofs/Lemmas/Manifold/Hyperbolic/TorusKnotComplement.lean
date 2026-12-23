import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Knot.TorusLinkSymmetry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CentralElement
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.UnknotComplement
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Complements of torus knots have no hyperbolic structure of finite volume

The group of a non-trivial torus knot has a central element of infinite order; its image in a
uniformizing group would be central, so that the covolume is infinite.
-/

noncomputable section

open MeasureTheory Set Topology

namespace Canon

theorem UpperHalfSpace3.simplyConnectedSpace : SimplyConnectedSpace UpperHalfSpace3 := by
  have hne : (range toEuclidean).Nonempty := ⟨_, default, rfl⟩
  have := convex_range_toEuclidean.contractibleSpace hne
  have := isOpenEmbedding_toEuclidean.isEmbedding.toHomeomorph.contractibleSpace
  infer_instance

variable {X : Type*} [TopologicalSpace X]

/-- A space whose group has a central element with square outside the commutator subgroup has no
hyperbolic volume. -/
theorem not_hasHyperbolicVolume_of_center (x : X)
    (h : ∃ z ∈ Subgroup.center (FundamentalGroup X x),
      ∀ n : ℤ, n ≠ 0 → z ^ n ∉ commutator (FundamentalGroup X x)) (v : ℝ) :
    ¬HasHyperbolicVolume X v := by
  rintro ⟨-, Γ, hΓ, s, hs, hv⟩
  obtain ⟨z, hz, hzn⟩ := h
  obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
  have := hΓ.properlyDiscontinuous
  have := UpperHalfSpace3.simplyConnectedSpace
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  obtain ⟨p, hp⟩ := hq.surjective x
  set e₀ : (φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) ⁻¹' {x} := ⟨p, hp⟩
  set F := hq.fundamentalGroupToMulOpposite e₀
  set c : Γ := (F z).unop with hc
  have hcent : ∀ a : Γ, Commute a c := fun a => by
    obtain ⟨σ, hσ⟩ := hq.fundamentalGroupToMulOpposite_surjective e₀ (MulOpposite.op a)
    have := congrArg MulOpposite.unop (congrArg F (Subgroup.mem_center_iff.1 hz σ))
    rw [map_mul, map_mul, show F σ = MulOpposite.op a from hσ] at this
    simpa [Commute, SemiconjBy, hc] using this.symm
  have hc2 : c ^ (2 : ℤ) ≠ 1 := fun h1 => hzn 2 two_ne_zero <| by
    have : F (z ^ (2 : ℤ)) = 1 := MulOpposite.unop_injective (by
      rw [map_zpow, MulOpposite.unop_zpow, MulOpposite.unop_one]
      exact h1)
    rw [hq.fundamentalGroupToMulOpposite_injective e₀ (this.trans (map_one F).symm)]
    exact one_mem _
  obtain ⟨g, hg⟩ := UpperHalfSpace3.exists_sq_eq_toIsometryEquiv c.1
  have hg' : UpperHalfSpace3.toIsometryEquiv g = (c ^ (2 : ℤ)).1 := by
    rw [← hg, Subgroup.coe_zpow, zpow_two, sq]
  have htop := hΓ.measure_eq_top_of_central (g := g) (hg' ▸ SetLike.coe_mem _)
    (fun h1 => hc2 (Subtype.ext (hg'.symm.trans h1)))
    (fun a ha => hg' ▸ congrArg Subtype.val ((hcent ⟨a, ha⟩).zpow_right 2).eq) hs
  exact ENNReal.ofReal_ne_top (hv.symm.trans htop)

/-- The complement of a torus knot has no hyperbolic volume. -/
theorem Link.IsTorusKnot.not_hasHyperbolicVolume_compl {L : Link} (h : L.IsTorusKnot) (v : ℝ) :
    ¬HasHyperbolicVolume ↥(L.sphereImage)ᶜ v := by
  have unknot : ∀ {L : Link}, L.IsUnknot → ¬HasHyperbolicVolume ↥(L.sphereImage)ᶜ v :=
    fun {L} hL hv => by
    obtain ⟨g, -, hg⟩ := hL.areAmbientIsotopic_sphereImage
    obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image g
      (hg.trans (Knot.sphereImage_unknot : (Link.unlink 1).sphereImage = standardCircle))
    exact not_hasHyperbolicVolume_standardCircle_compl v (hv.congr e)
  have main : ∀ {p : ℕ} {q : ℤ}, IsCoprime (p : ℤ) q →
      ¬HasHyperbolicVolume ↥((Link.torusLink p q).sphereImage)ᶜ v := by
    intro p q hpq
    rcases p.eq_zero_or_pos with rfl | hp
    · rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 (by simpa using hpq)) with rfl | rfl
      · exact unknot torusLink_zero_one_isUnknot
      · obtain ⟨g, -, hg⟩ := (torusLink_isIsotopic_neg 0 1).areAmbientIsotopic_sphereImage
        obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image g hg
        intro hv
        exact unknot torusLink_zero_one_isUnknot (hv.congr e.symm)
    rcases eq_or_ne q 0 with rfl | hq
    · obtain rfl : p = 1 := by
        rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq) with h | h <;> omega
      exact unknot torusLink_one_zero_isUnknot
    exact not_hasHyperbolicVolume_of_center ⟨SphereThree.northPole, northPole_notMem_sphereImage _⟩
      (exists_mem_center_zpow_notMem_commutator_torusLink hp hq hpq _) v
  obtain ⟨p, q, hpq, hiso⟩ := h
  obtain ⟨g, -, hg⟩ := hiso.areAmbientIsotopic_sphereImage
  obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image g hg
  intro hv
  rcases le_total 0 p with hp | hp
  · lift p to ℕ using hp
    exact main hpq (hv.congr e)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = -(m : ℤ) := ⟨p.natAbs, by omega⟩
    obtain ⟨g', -, hg'⟩ := (torusLink_isIsotopic_neg (-(m : ℤ)) q).areAmbientIsotopic_sphereImage
    obtain ⟨e'⟩ := nonempty_compl_homeomorph_of_image g' hg'
    rw [neg_neg] at e'
    exact main (by simpa using hpq.neg_neg) (hv.congr (e.trans e'))

end Canon

end
