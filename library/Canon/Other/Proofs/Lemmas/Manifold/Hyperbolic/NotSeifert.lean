import Canon.Other.Proofs.Lemmas.Algebra.CommensurableConjugates
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CentralElement
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.JSJOnePiece
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SolidTorusCompletion
import Canon.Other.Proofs.Lemmas.Manifold.SeifertEuclidean.WholeSpace
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.Lift

/-!
# Hyperbolic manifolds of finite volume are not Seifert fibred

In the group of a hyperbolic manifold a fibre of a Seifert fibration gives an element commensurable
with all its conjugates, hence a central one, so trivial when the volume is finite. Then the
fibration lifts to hyperbolic space, which is `ℝ³` and has none.

## Main results

* `Canon.IsUniformizingGroup.fibreRoots_subset_one`
* `Canon.HasHyperbolicVolume.not_isSeifertFibred`
* `Canon.HasHyperbolicVolume.hasJSJVolume_iff`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {X : Type*} [TopologicalSpace X] {v : ℝ}

namespace UpperHalfSpace3

/-- Hyperbolic space is homeomorphic to Euclidean space. -/
theorem nonempty_homeomorph_euclideanSpace :
    Nonempty (UpperHalfSpace3 ≃ₜ EuclideanSpace ℝ (Fin 3)) :=
  ⟨LatticeCusp.axisChart.trans
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph⟩

end UpperHalfSpace3

/-- On a connected covering whose deck group is the group of an orientable hyperbolic manifold of
finite volume, the roots of a Seifert fibration are trivial. -/
theorem IsUniformizingGroup.fibreRoots_subset_one
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (hΓ : IsUniformizingGroup Γ X)
    (hX : IsOrientableManifold 3 X) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain Γ s hyperbolicMeasure) (hv : hyperbolicMeasure s ≠ ⊤)
    {E N : Type*} [TopologicalSpace E] [TopologicalSpace N] [MulAction Γ E] [PreconnectedSpace E]
    [Nonempty E] {q : E → N} (hq : IsQuotientCoveringMap q Γ) {F : Set (Set N)}
    (hF : IsSeifertFibration F) : ∀ x, (SeifertCovering.fibreRoots q F x : Set Γ) ⊆ {1} := by
  have huniq : ∀ C ∈ F, ∀ C' ∈ F, ∀ z ∈ C, z ∈ C' → C = C' := fun C hC C' hC' z hz hz' =>
    (hF.1.2 z).unique ⟨hC, hz⟩ ⟨hC', hz'⟩
  have htube : ∀ z : N, ∃ (p : ℤ) (k : ℕ) (ψ : SolidTorus → N), 0 < k ∧ IsEmbedding ψ ∧
      z ∈ range ψ ∧ range ψ ∈ 𝓝[univ] z ∧ ∀ t, ψ '' fibredSolidTorusFiber p k t ∈ F := fun z => by
    obtain ⟨C, ⟨hC, hz⟩, -⟩ := hF.1.2 z
    obtain ⟨p, k, ψ, hk, -, hψ, hn, hfib⟩ := hF.2.2 C hC
    exact ⟨p, k, ψ, hk, hψ, subset_of_mem_nhdsSet hn hz,
      mem_nhdsWithin_of_mem_nhds (mem_nhdsSet_iff_forall.1 hn z hz), hfib⟩
  have hconst : ∀ x y, (SeifertCovering.fibreRoots q F x : Set Γ) =
      SeifertCovering.fibreRoots q F y := fun x y =>
    SeifertCovering.fibreRoots_eq hq huniq (fun z _ => htube z)
      (by rw [preimage_univ]; exact isPreconnected_univ) trivial trivial
  obtain ⟨x₀⟩ := ‹Nonempty E›
  obtain ⟨p, k, ψ, hk, hψ, ⟨t₀, ht₀⟩, -, hfib⟩ := htube (q x₀)
  obtain ⟨L, δ, r, -, hL, -, -, hroots⟩ :=
    SeifertCovering.exists_lift_turn hq huniq hk hψ ht₀ hfib
  have hdef : (SeifertCovering.fibreRoots q F x₀ : Set Γ) =
      {γ | ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, γ ^ n = δ ^ j} := hL ▸ hroots _
  -- the turn of a fibre is central, hence trivial
  have hcent : ∀ g : Γ, Commute g δ := fun g => by
    refine commute_of_commensurable_conj (hΓ.eq_one_of_pow_eq_one hX) (hΓ.commute_trans hX)
      (hΓ.exists_bound_root hX) (fun g => ?_) g
    have hmem : δ ∈ (SeifertCovering.fibreRoots q F x₀ : Set Γ) := by
      rw [hdef]
      exact ⟨1, one_pos, 1, by simp⟩
    have h := SeifertCovering.fibreRoots_smul hq g _ hmem
    rwa [hconst (g • x₀) x₀, hdef] at h
  have hδ : δ = 1 := by
    by_contra hne
    obtain ⟨g, hg⟩ := hΓ.exists_eq_toIsometryEquiv hX δ.2
    have htop := hΓ.measure_eq_top_of_central (g := g) (hg ▸ δ.2)
      (fun h1 => hne (Subtype.ext (hg.trans h1)))
      (fun e he => hg ▸ congrArg Subtype.val (hcent ⟨e, he⟩).eq) hs
    exact hv htop
  intro x γ hγ
  rw [hconst x x₀, hdef] at hγ
  obtain ⟨n, hn, j, hj⟩ := hγ
  exact hΓ.eq_one_of_pow_eq_one hX γ n hn (by rw [hj, hδ, one_zpow])

/-- A hyperbolic manifold of finite volume has no Seifert fibration if it is orientable. -/
theorem HasHyperbolicVolume.not_isSeifertFibration (h : HasHyperbolicVolume X v)
    (hX : IsOrientableManifold 3 X) (F : Set (Set X)) : ¬IsSeifertFibration F := fun hF => by
  obtain ⟨-, Γ, hΓ, s, hs, hv⟩ := h
  obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have hq : IsQuotientCoveringMap
      (φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) Γ :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  -- the fibration lifts to hyperbolic space
  obtain ⟨e⟩ := nonempty_homeomorph_euclideanSpace
  exact SeifertEuclidean.not_isSeifertFibration _ ((SeifertCovering.isSeifertFibration_lift hq
    (hΓ.fibreRoots_subset_one hX hs (hv ▸ ENNReal.ofReal_ne_top) hq hF) hF).image_homeomorph e)

/-- A hyperbolic manifold of finite volume is not Seifert fibred. -/
theorem HasHyperbolicVolume.not_isSeifertFibred (h : HasHyperbolicVolume X v) :
    ¬IsSeifertFibred X := fun ⟨hX, F, hF⟩ => h.not_isSeifertFibration hX F hF

/-- The total volume of a hyperbolic manifold of finite volume, which needs no cutting, is its
hyperbolic volume. -/
theorem HasHyperbolicVolume.hasJSJVolume_iff (h : HasHyperbolicVolume X v) {w : ℝ} :
    HasJSJVolume X w ↔ HasHyperbolicVolume X w :=
  hasJSJVolume_iff_hasHyperbolicVolume h.isHyperbolicThreeManifold h.not_isSeifertFibred

end Canon

end
