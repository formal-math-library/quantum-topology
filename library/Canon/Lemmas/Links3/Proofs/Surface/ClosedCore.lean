/-
The core of the Casson invariant of a closed surface on the stabiliser of the surface word.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedHalf
import Canon.Casson.Morita.Proofs.JohnsonKernel.KernelTheorem
import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Lemmas.FurtherTheory.CassonCore.SeparatingAnnuli

/-!
# The core of a closed surface in the word model

The automorphisms of a free group that fix the surface word map onto the mapping class group of a
closed surface.  Read on them, the official core of the Casson invariant is the function
`FiniteTypeFoundations.MoritaCore.closedCore`, and the second term of the official filtration by
outer automorphisms is the group `FiniteTypeFoundations.JohnsonKernel.valueKernel`.

## Main results

* `Published3.Links.ClosedCore.exists_isCassonCore_closedCore`, `exists_isCassonCore_closedHom`: the
  core.
* `Published3.Links.ClosedCore.exists_comap_outerJohnsonFiltration`: the filtration.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ClosedCore

open FiniteTypeFoundations.MoritaCore FiniteTypeFoundations.JohnsonKernel
open Surface.Johnson (wordStabilizer)

variable {g : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- **The core of a closed surface.**  On the automorphisms trivial modulo the third term of the
lower central series, a core of the Casson invariant of a closed surface is the function
`closedCore d`, for a function `d` of the core with the known values on the twists of blocks. -/
theorem exists_isCassonCore_closedCore (hg : 2 ≤ g) (o : Manifold.Orientation (𝓡 2) X)
    (hX : _root_.Surface.IsOfType X g 0 0) {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d)
    (hval : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1)) :
    ∃ (Φ : wordStabilizer g →* _root_.Surface.Mod o (∅ : Set X))
      (D : _root_.Surface.separatingTwistSubgroup o →* Multiplicative ℤ), Surjective Φ ∧
      FiniteTypeFoundations.IsCassonCore o D ∧
      ∀ (k : _root_.Surface.separatingTwistSubgroup o) (a : wordStabilizer g), a ∈ secondTrivial g →
        Φ a = k → ((Multiplicative.toAdd (D k) : ℤ) : ℚ) = closedCore d a := by
  have := hX.connectedSpace
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨S, _, _, _, o', κ, hS, hκ⟩ := exists_capping_of_closed hX o
  have := hS.t2Space
  obtain ⟨c, hx, hγ, E, hE, η, Φ, hci, hcr, hηs, hηk, hΦ, hind, hΦker, hcomp⟩ :=
    exists_markingClasses_of_capping (o := o) hg hX hS hκ x₀
  obtain ⟨k, hk⟩ := exists_twistValue (by omega) hX hS hκ hci hcr hcomp
  have hmap := separatingTwistSubgroup_eq_map hg hX hS hκ hci hcr hcomp
  have hcore := exists_closedCoreHom hg hΦ (fun a => (hΦker a).1) hd hval
  rw [← hmap] at hcore
  obtain ⟨D, -, hD⟩ := hcore
  have htwist : ∀ (h h' : ℕ) (C : Set X) (a : _root_.Surface.separatingTwistSubgroup o),
      _root_.Surface.IsSeparatingCurveOfType C h h' → _root_.Surface.IsPositiveDehnTwist o ∅ C a →
        ((Multiplicative.toAdd (D a) : ℤ) : ℚ) = (12 * k : ℤ) * (h * h') := by
    intro h h' C a htype ha
    obtain rfl := htype.add_eq hX
    have hsep : ∃ x ∈ C, ¬ IsPreconnected (connectedComponent x \ C) :=
      exists_not_isPreconnected_iff.2 ⟨by
        obtain ⟨⟨γ, -, rfl⟩, -⟩ := htype
        exact Set.range_nonempty γ, not_isPreconnected_compl_of_type htype⟩
    obtain ⟨q, n, hn, hah, hmul⟩ := hk C a ha hsep
    have ht := blockTwist_mem_secondTrivial hn
    have hnh := hmul h (by omega) (by rwa [Nat.add_sub_cancel_left])
    rw [hD a _ (Subgroup.Normal.conj_mem inferInstance _ (zpow_mem ht k) q) hah.symm,
      closedCore_conj hd (zpow_mem ht k), closedCore_zpow hd ht, closedCore_blockTwist hval]
    rw [Nat.add_sub_cancel_left] at hnh
    have hnh' : (n : ℚ) * ((h + h' : ℕ) - n) = h * h' := by
      rw [← Nat.cast_sub (by omega)]
      exact_mod_cast hnh
    push_cast at hnh' ⊢
    linear_combination 12 * (k : ℚ) * hnh'
  refine ⟨Φ, D, hΦ, ⟨g, hX, (12 * k : ℤ), fun hk0 => ?_, htwist⟩, hD⟩
  -- otherwise all separating twists would be trivial, but the core is not zero on one handle
  obtain rfl : k = 0 := by simpa using hk0
  have h1 : 0 + 1 ≤ g := by omega
  have hbot : _root_.Surface.separatingTwistSubgroup o ≤ ⊥ := (Subgroup.closure_le _).2 (by
    rintro a ⟨C, -, hsep, ha⟩
    obtain ⟨q, n, hn, rfl, -⟩ := hk C a ha hsep
    simp)
  have hone : Φ (blockTwist 0 1 h1) = 1 := hbot (by
    rw [hmap]
    exact Subgroup.mem_map_of_mem Φ (blockTwist_mem_normalClosure h1))
  have h := hD 1 _ (blockTwist_mem_secondTrivial h1) hone
  rw [map_one, closedCore_blockTwist hval] at h
  have hg' : (2 : ℚ) ≤ g := by exact_mod_cast hg
  norm_num at h
  linarith

/-- **The core of a closed surface** as a homomorphism on the automorphisms trivial modulo the third
term of the lower central series. -/
theorem exists_isCassonCore_closedHom (hg : 2 ≤ g) (o : Manifold.Orientation (𝓡 2) X)
    (hX : _root_.Surface.IsOfType X g 0 0) {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d)
    (hval : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1)) :
    ∃ (Φ : wordStabilizer g →* _root_.Surface.Mod o (∅ : Set X))
      (D : _root_.Surface.separatingTwistSubgroup o →* Multiplicative ℤ), Surjective Φ ∧
      FiniteTypeFoundations.IsCassonCore o D ∧
      ∀ (k : _root_.Surface.separatingTwistSubgroup o) (a : secondTrivial g), Φ a = k →
        ((Multiplicative.toAdd (D k) : ℤ) : ℚ) = Multiplicative.toAdd (closedHom g hd a) := by
  obtain ⟨Φ, D, hΦ, hD, h⟩ := exists_isCassonCore_closedCore hg o hX hd hval
  exact ⟨Φ, D, hΦ, hD, fun k a => h k a a.2⟩

/-- **The Johnson kernel of a closed surface.**  The mapping classes of a closed surface that act
trivially on the third nilpotent quotient, as outer automorphisms, are the images of the
automorphisms that keep the homology classes and have value zero. -/
theorem exists_comap_outerJohnsonFiltration (hg : 2 ≤ g) (o : Manifold.Orientation (𝓡 2) X)
    (hX : _root_.Surface.IsOfType X g 0 0) (x₀ : X) :
    ∃ Φ : wordStabilizer g →* _root_.Surface.Mod o (∅ : Set X), Surjective Φ ∧
      (_root_.Surface.outerJohnsonFiltration o x₀ 2).comap Φ = valueKernel g := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  have := hX.connectedSpace
  have := hX.pathConnectedSpace
  obtain ⟨S, _, _, _, o', κ, hS, hκ⟩ := exists_capping_of_closed hX o
  obtain ⟨c, hx, hγ, E, hE, η, Φ, -, -, hηs, hηk, hΦ, hind, hΦker, -⟩ :=
    exists_markingClasses_of_capping (o := o) hg hX hS hκ x₀
  have hmem := mem_outerJohnsonFiltration_iff_exists hg hηs hηk hΦ hind hΦker 2
  have hinner : ∀ θ w, Realises θ w → θ ∈ valueKernel (n + 2) := fun θ w hw =>
    mem_valueKernel.2 ⟨MonoidHom.mem_ker.2 (homologyHom_realises hw),
      johnsonValue_eq_one_of_cappedQuotient (cappedQuotient_realises hw) _⟩
  refine ⟨Φ, hΦ, le_antisymm (fun θ hθ => ?_) fun θ hθ => ?_⟩
  · obtain ⟨α, hα, h⟩ := (hmem _).1 hθ
    have h2 := mem_secondTrivial_of_sup (by omega) h
    have hα' : α ∈ valueKernel (n + 2) :=
      mem_valueKernel.2 ⟨mem_ker_of_classMatrix (crossed_of_mem_secondTrivial h2).1,
        johnsonValue_of_secondTrivial h2⟩
    obtain ⟨w, hw⟩ := (hΦker (θ * α⁻¹)).1 (by rw [map_mul, map_inv, hα, mul_inv_cancel])
    simpa using mul_mem (hinner _ w hw) hα'
  · obtain ⟨h, h1⟩ := mem_valueKernel.1 hθ
    have hcap : θ ∈ cappedKernel (n + 2) := (QuotientGroup.eq_one_iff θ).1
      (map_eq_one_of_johnsonValue (cappedQuotient (n + 2)) (QuotientGroup.mk'_surjective _)
        cappedQuotient_blockTwist
        (by rw [QuotientGroup.ker_mk']; exact cappedKernel_le_ker_homologyHom)
        (fun _ _ hw => cappedQuotient_realises hw)
        (fun φ h => johnsonValue_eq_one_of_cappedQuotient h φ.2) h h1)
    refine (sup_le (fun φ hφ => ?_) fun φ hφ => ?_ : cappedKernel (n + 2) ≤ _) hcap
    · exact (hmem _).2 ⟨φ, rfl, fun z => Subgroup.mem_sup_left
        (FiniteTypeFoundations.MoritaCore.normalClosure_blockTwists_le_secondTrivial hφ z)⟩
    · exact Subgroup.mem_comap.2 ((hΦker φ).2 hφ ▸ one_mem _)

end Published3.Links.ClosedCore
