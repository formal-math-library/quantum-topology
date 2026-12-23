import Canon.Other.Proofs.Knot.Genus
import Canon.Other.Proofs.Lemmas.Knot.GenusZero
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.Manifold.CappedSurface.Collapse
import Canon.Other.Proofs.Lemmas.Manifold.CappedSurface.Exists
import Canon.Other.Proofs.Lemmas.Manifold.CappedSurface.Generator
import Canon.Other.Proofs.Lemmas.Manifold.CappedSurface.TwoSided
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceHomology.Components
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceHomology.ZeroSurgeryClosed
import Canon.Other.Proofs.Manifold.ThurstonNorm

/-!
# The Thurston norm of zero surgery from a genus bound

If non-separating surfaces in zero surgery on a knot bound its genus from above, a capped-off
Seifert surface of least genus minimises the Thurston norm in a class generating the second
homology.

## Main results

* `Canon.IsZeroSurgery.le_of_hasThurstonComplexity`
* `Canon.IsZeroSurgery.thurstonNorm_of_genusBound`
-/

noncomputable section

open Set Topology

namespace Canon.IsZeroSurgery

variable {K : Knot} {N : Type} [TopologicalSpace N]

/-- Where non-separating surfaces bound the genus, a surface representing a non-zero class has
complexity at least that of a capped-off surface of least genus. -/
theorem le_of_hasThurstonComplexity (hN : IsZeroSurgery K.1.sphereImage N)
    (hb : ∀ (g : ℕ) (Q : Set N), IsSurfaceOfType g 0 Q → IsTwoSided Q → IsConnected Qᶜ →
      ∃ k ≤ g, K.1.HasSeifertGenus k)
    {g : ℕ} (hg : K.1.HasSeifertGenus g) {S : Set N} {α : singularHomology 2 N} {c : ℤ}
    (hS : IsRepresentedBySurface S α) (hα : α ≠ 0) (hc : HasThurstonComplexity S c) :
    max 0 (2 * (g : ℤ) - 2) ≤ c := by
  obtain ⟨hM, ho, _⟩ := hN.closedOrientable
  obtain ⟨e⟩ := hN.nonempty_singularHomology_two_equiv
  obtain ⟨C, γ, hC, h2, hns, hle, h0⟩ := exists_nonseparating_component hM ho
    (fun k x h => by
      have := congrArg e h
      rw [map_zsmul, map_zero, smul_eq_mul, mul_eq_zero] at this
      exact this.imp_right e.map_eq_zero_iff.1) hS hα hc
  obtain ⟨k, hk, hkg⟩ := hb γ C hC h2 hns
  obtain rfl : k = g := le_antisymm (hkg.2 hg.1) (hg.2 hkg.1)
  omega

/-- Where non-separating surfaces in zero surgery bound the genus, a generator of the second
homology has the norm of a capped-off surface of least genus, which minimises it. -/
theorem thurstonNorm_of_genusBound (L : Link) (hL : L.IsKnot) (g : ℕ)
    (hg : L.HasSeifertGenus g) (hN : IsZeroSurgery L.sphereImage N)
    (hb : ∀ (g : ℕ) (Q : Set N), IsSurfaceOfType g 0 Q → IsTwoSided Q → IsConnected Qᶜ →
      ∃ k ≤ g, L.HasSeifertGenus k) :
    Nonempty (singularHomology 2 N ≃+ ℤ) ∧
      (∀ α : singularHomology 2 N, AddSubgroup.zmultiples α = ⊤ →
        HasThurstonNorm α (max 0 (2 * (g : ℤ) - 2)) ∧
          (¬ IsUnknotInSphere L.sphereImage →
            1 ≤ g ∧ ∀ x : ℤ, HasThurstonNorm α x → (g : ℚ) = ((x : ℚ) + 2) / 2)) ∧
      ∀ F : SeifertSurface L, F.HasGenus g →
        (∃ (τ : SolidTorus → SphereThree) (Q : Set N),
            tubeCore τ = L.sphereImage ∧ IsCappedOffSurface τ (toSphereThree '' F.carrier) Q) ∧
          ∀ (τ : SolidTorus → SphereThree) (Q : Set N), tubeCore τ = L.sphereImage →
            IsCappedOffSurface τ (toSphereThree '' F.carrier) Q →
              IsSurfaceOfType g 0 Q ∧ ∃ α : singularHomology 2 N,
                AddSubgroup.zmultiples α = ⊤ ∧ IsThurstonNormMinimizing Q α := by
  let K : Knot := ⟨L, hL⟩
  obtain ⟨hM, ho, _⟩ := closedOrientable (K := K) hN
  obtain ⟨e⟩ := hN.nonempty_singularHomology_two_equiv
  have hne : ∀ α : singularHomology 2 N, AddSubgroup.zmultiples α = ⊤ → α ≠ 0 := by
    rintro α hα rfl
    obtain ⟨k, hk⟩ := hα.ge (AddSubgroup.mem_top (e.symm 1))
    simpa using congrArg e hk
  have hmin : ∀ α : singularHomology 2 N, AddSubgroup.zmultiples α = ⊤ → ∀ c ∈
      {c | ∃ S : Set N, IsRepresentedBySurface S α ∧ HasThurstonComplexity S c},
        max 0 (2 * (g : ℤ) - 2) ≤ c := fun α hα c ⟨_, hS, hc⟩ =>
    le_of_hasThurstonComplexity (K := K) hN hb hg hS (hne α hα) hc
  have hcap : ∀ F : SeifertSurface L, F.HasGenus g → ∀ (τ : SolidTorus → SphereThree) (Q : Set N),
      tubeCore τ = L.sphereImage → IsCappedOffSurface τ (toSphereThree '' F.carrier) Q →
        IsSurfaceOfType g 0 Q ∧ ∀ α : singularHomology 2 N, AddSubgroup.zmultiples α = ⊤ →
          IsRepresentedBySurface Q α ∧ HasThurstonComplexity Q (max 0 (2 * (g : ℤ) - 2)) := by
    intro F hF τ Q hτ hQ
    have hQt : IsSurfaceOfType g 0 Q := hQ.isSurfaceOfType ((F.isSurfaceOfType_carrier hL
      hF).of_homeomorph (isOpenEmbedding_toSphereThree.isEmbedding.homeomorphImage _))
    have h2 : IsTwoSided Q := IsCappedOffSurface.isTwoSided hM hτ hQ
    obtain ⟨hcl, c, hc⟩ := hQt.isClosedOrientableSurfaceIn h2
    refine ⟨hQt, fun α hα => ?_⟩
    have htop := hQ.zmultiples_eq_top hN
      (isConnected_iff_connectedSpace.2 hQt.connectedSpace) hc
    have hfam : IsComponentFamily Q fun _ : Fin 1 => Q := by
      have hQc : IsConnected Q := isConnected_iff_connectedSpace.2 hQt.connectedSpace
      obtain ⟨x, hx⟩ := hQc.nonempty
      refine ⟨fun i j _ => Subsingleton.elim i j, Set.ext fun T => ⟨?_, ?_⟩⟩
      · rintro ⟨i, rfl⟩
        exact ⟨x, hx, hQc.isPreconnected.connectedComponentIn hx⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨0, (hQc.isPreconnected.connectedComponentIn hy).symm⟩
    refine ⟨?_, 1, fun _ => Q, fun _ => g, fun _ => 0, hfam, fun _ => hQt, by
      simp [surfaceEulerChar]⟩
    set β := singularHomologyMap 2 (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, N)) c
    obtain ⟨k, hk⟩ := htop.ge (AddSubgroup.mem_top α)
    obtain ⟨l, hl⟩ := hα.ge (AddSubgroup.mem_top β)
    have hkl : (l * k) • β = β := by rw [mul_zsmul]; exact (congrArg (l • ·) hk).trans hl
    have hlk : (l * k) * e β = e β := by simpa using congrArg e hkl
    have hβ : e β ≠ 0 := fun h => hne β htop (e.map_eq_zero_iff.1 h)
    have hu : IsUnit k :=
      .of_mul_eq_one_right l (mul_right_cancel₀ hβ (hlk.trans (one_mul _).symm))
    have hg' : IsFundamentalClass 2 Q (k • c) := by
      rcases Int.isUnit_iff.1 hu with rfl | rfl
      · simpa using hc
      · simpa using hc.neg
    exact ⟨hM.isTopologicalManifoldWithBoundary, hcl, 1, fun _ => Q, fun _ => k • c, hfam,
      fun _ => hg', by simp [map_zsmul, ← hk, β]⟩
  obtain ⟨F₀, hF₀⟩ := hg.1
  obtain ⟨τ₀, Q₀, hτ₀, hQ₀⟩ := exists_isCappedOffSurface (K := K) hN F₀
  have hnorm : ∀ α : singularHomology 2 N, AddSubgroup.zmultiples α = ⊤ →
      HasThurstonNorm α (max 0 (2 * (g : ℤ) - 2)) := fun α hα =>
    ⟨hM, ho, ⟨Q₀, (hcap F₀ hF₀ τ₀ Q₀ hτ₀ hQ₀).2 α hα⟩, hmin α hα⟩
  refine ⟨⟨e⟩, fun α hα => ⟨hnorm α hα, fun hu => ?_⟩, fun F hF =>
    ⟨exists_isCappedOffSurface (K := K) hN F, fun τ Q hτ hQ => ?_⟩⟩
  · have h1 : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | h
      · have := Link.IsIsotopicUnoriented.areAmbientIsotopic_sphereImage
          ((Knot.hasSeifertGenus_zero_iff K).1 hg)
        rw [show (Link.unlink 1).sphereImage = standardCircle from Knot.sphereImage_unknot] at this
        exact absurd this.symm hu
      · exact h
    refine ⟨h1, fun x hx => ?_⟩
    have hxe : x = max 0 (2 * (g : ℤ) - 2) := hx.2.2.unique (hnorm α hα).2.2
    rw [max_eq_right (by omega)] at hxe
    rw [hxe]
    push_cast
    ring
  · obtain ⟨hQt, hrep⟩ := hcap F hF τ Q hτ hQ
    have hgen : AddSubgroup.zmultiples (e.symm 1) = ⊤ := (AddSubgroup.eq_top_iff' _).2 fun a =>
      ⟨e a, e.injective (by simp)⟩
    exact ⟨hQt, e.symm 1, hgen, (hrep _ hgen).1, _, hnorm _ hgen, (hrep _ hgen).2⟩

end Canon.IsZeroSurgery

end
