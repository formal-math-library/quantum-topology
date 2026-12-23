/-
The singular homology of handlebodies vanishes from degree two on.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.TopManifold.PlanarDomain
import Mathlib.Topology.Homotopy.Contractible

/-!
# The homology of handlebodies

A handlebody is a thickened planar domain, so it has the homotopy type of a compact connected
surface with non-empty boundary, whose integral homology vanishes in the degrees two and above.

## Main results

* `Manifold3.subsingleton_homology_of_homeomorph_handlebody`.
-/

open Set Topology AlgebraicTopology CategoryTheory

noncomputable section

namespace Manifold3

/-- The integral homology of the disc with holes vanishes in the degrees two and above. -/
theorem subsingleton_homology_discWithHoles (g : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton ((singularChainComplexB ℤ ↥(discWithHoles g)).homology k) := by
  set S := discWithHoles g
  have hR : (0 : ℝ) < g + 1 := by positivity
  have hS : ∀ z, z ∈ S ↔ ‖z - 0‖ ≤ (g + 1 : ℝ) ∧ ∀ j : Fin g, (1 / 4 : ℝ) ≤ ‖z - (j : ℕ)‖ :=
    fun z => by simp [S, discWithHoles, Fin.forall_iff]
  have hin : ∀ j : Fin g, ‖((j : ℕ) : ℂ) - 0‖ + 1 / 4 < (g + 1 : ℝ) := fun j => by
    have h : ((j : ℕ) : ℝ) ≤ g := by exact_mod_cast j.2.le
    simp
    linarith
  have hdisj : ∀ i j : Fin g, i ≠ j →
      (1 / 4 : ℝ) + 1 / 4 < ‖((i : ℕ) : ℂ) - (j : ℕ)‖ := fun i j hij => by
    have h : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      rcases lt_or_gt_of_ne (fun e : (i : ℕ) = j => hij (Fin.ext e)) with h | h
      · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [show ((i : ℕ) : ℂ) - (j : ℕ) = ((((i : ℕ) : ℝ) - (j : ℕ) : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hloc := TopManifold.exists_halfSpaceChart_and_mem_boundary_iff_of_roundHoles hR
    (fun _ => by norm_num) hS hin hdisj
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_discWithHoles g)
  have : ConnectedSpace S :=
    isConnected_iff_connectedSpace.1 (isPathConnected_discWithHoles g).isConnected
  have hY : ∀ y : S, ∃ (U : Set S) (φ : U → EuclideanHalfSpace 2),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ := fun y => by
    obtain ⟨Φ, hΦ⟩ := (hloc y).1
    exact ⟨Φ.source, _, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
  have h0 : Subsingleton ((singularChainComplexB ℤ ↥(univ : Set S)).homology k) := by
    rcases hk.eq_or_lt with rfl | hlt
    · refine subsingleton_homology_univ_of_boundary_point ℤ hY ?_
      have hmem : ((g + 1 : ℝ) : ℂ) ∈ S := by
        refine (hS _).2 ⟨?_, fun j => ?_⟩
        · rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg hR.le]
        have h : ((j : ℕ) : ℝ) ≤ g := by exact_mod_cast j.2.le
        rw [show ((g + 1 : ℝ) : ℂ) - (j : ℕ) = (((g : ℝ) + 1 - (j : ℕ) : ℝ) : ℂ) by simp,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      obtain ⟨Φ, hΦ, hΦ0⟩ :=
        (hloc ⟨_, hmem⟩).2.2 (Or.inl (by
          rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg hR.le]))
      exact ⟨Φ.source, _, ⟨_, hΦ⟩, Φ.open_source, Φ.isOpenEmbedding_restrict, hΦ0⟩
    · have hvan := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ hY
        (isCompact_univ (X := S))).1 k hlt
      have hempty : IsEmpty ↥((univ : Set S)ᶜ) := by
        rw [compl_univ]
        infer_instance
      exact ⟨fun a b => (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
        (subset_univ ((univ : Set S)ᶜ)) k).1 ((hvan _).trans (hvan _).symm)⟩
  have h0' : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(univ : Set S))) := h0
  exact (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) k
    (Homeomorph.Set.univ S)).symm.toEquiv.subsingleton

/-- **The homology of a handlebody**: a space homeomorphic to the standard handlebody has no
integral homology in the degrees two and above. -/
theorem subsingleton_homology_of_homeomorph_handlebody {M : Type} [TopologicalSpace M] {g k : ℕ}
    {A : Set M} (hk : 2 ≤ k) (e : A ≃ₜ handlebody g) :
    Subsingleton ((singularChainComplexB ℤ ↥A).homology k) := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  obtain ⟨h⟩ := ContractibleSpace.hequiv (Icc (0 : ℝ) 1) PUnit.{1}
  let d : ContinuousMap.HomotopyEquiv A (discWithHoles g) :=
    ((e.trans (Homeomorph.Set.prod _ _)).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl _).prodCongr h)).trans
        (Homeomorph.prodPUnit _).toHomotopyEquiv
  have h0 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(discWithHoles g))) :=
    subsingleton_homology_discWithHoles g hk
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) k
    d).toEquiv.subsingleton

end Manifold3

end
