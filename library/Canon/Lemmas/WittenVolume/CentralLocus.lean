/-
Representations with central centraliser in a compact Lie group with finite centre.
-/
import Canon.Lemmas.Goldman.Symplectic.CentraliserOpen
import Canon.Lemmas.Goldman.Symplectic.QuotientCohomology
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Lemmas.WittenVolume.GroupOrbits

/-!
# Representations with central centraliser

In a compact connected Lie group with finite centre no vector of the Lie algebra is fixed by the
adjoint action of a set with central centraliser.  So the representations with centraliser equal
to the centre have minimal infinitesimal centraliser; the group modulo its centre acts on them
freely and properly, and their classes are a manifold whose tangent spaces are the first
cohomology.

## Main results

* `LieGroup.eq_zero_of_forall_chartAd_eq`: no fixed vectors.
* `Goldman.centralLocus_subset_minimal`: the minimality.
* `Goldman.exists_isSmoothQuotient_centralLocus`: the manifold of classes.
-/

open Filter Function NormedSpace Set Topology LieGroup.ChartCalculus
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

universe u

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [Finite (Subgroup.center G)]

/-- In a compact Lie group with finite centre, a vector fixed by a set with central centraliser
is zero. -/
theorem eq_zero_of_forall_chartAd_eq {s : Set G}
    (hs : ∀ h : G, (∀ k ∈ s, h * k = k * h) → h ∈ Subgroup.center G) {X : E}
    (hX : ∀ k ∈ s, chartAd 𝓘(ℝ, E) k X = X) : X = 0 := by
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ) := Module.Finite.trans ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
  refine repDeriv_injective (E := E) hι hinj
    (Eq.trans ?_ (map_zero (repDeriv (E := E) ι)).symm)
  set Y := repDeriv (E := E) ι X
  choose h hcen hh using (forall_chartAd_eq_iff_exp_mem_center (E := E) hι hinj X).1
    fun g => chartAd_eq_self_of_centraliser_subset_center hs hX g
  have hc : Continuous fun t : ℝ => exp (t • Y) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  have hfin : (range fun t : ℝ => exp (t • Y)).Finite :=
    ((Set.toFinite (Subgroup.center G : Set G)).image ι).subset <| by
      rintro _ ⟨t, rfl⟩
      exact ⟨h t, hcen t, hh t⟩
  have := hfin.to_subtype
  have hsub : ∀ t : ℝ, exp (t • Y) = exp ((0 : ℝ) • Y) := fun t => congrArg Subtype.val
    (PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) hc.rangeFactorization
      (x := t) (y := 0))
  have h1 : HasDerivAt (fun t : ℝ => exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (exp ((0 : ℝ) • Y))).congr_of_eventuallyEq
    (Eventually.of_forall hsub))

/-- In a compact connected Lie group with finite centre the Lie algebra has trivial centre. -/
theorem centerSubmodule_eq_bot [ConnectedSpace G] :
    Goldman.centerSubmodule 𝓘(ℝ, E) G = ⊥ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  rw [eq_bot_iff]
  intro z hz
  refine (Submodule.mem_bot ℝ).2 (eq_zero_of_forall_chartAd_eq (G := G) (s := univ)
    (fun h hh => Subgroup.mem_center_iff.2 fun k => (hh k trivial).symm) fun k _ =>
      Goldman.chartAd_apply_of_mem_centerSubmodule _ hz k)

end LieGroup

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [Finite (Subgroup.center G)]
  {π : Type} [Group π]

omit [ConnectedSpace G] in
/-- Representations with central centraliser have minimal infinitesimal centraliser. -/
theorem centralLocus_subset_minimal :
    centralLocus π G ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π := by
  intro φ hφ X
  refine ⟨fun h k => ?_, fun h γ => h (φ γ)⟩
  have hX : @id E X = 0 := LieGroup.eq_zero_of_forall_chartAd_eq (s := range φ)
    (fun k hk => hφ k <| MonoidHom.ext fun γ => mul_inv_eq_iff_eq_mul.2 (hk _ ⟨γ, rfl⟩))
    (by rintro _ ⟨γ, rfl⟩; exact (adRepresentation_apply (φ γ) X).symm.trans (h γ))
  rw [show X = 0 from hX, map_zero]

omit [ConnectedSpace G] [Finite (Subgroup.center G)] [FiniteDimensional ℝ E] in
include E in
/-- The group modulo its centre acts freely and properly on the central locus. -/
theorem actsFreelyProperlyModCenter_centralLocus :
    ActsFreelyProperlyModCenter (centralLocus π G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  exact actsFreelyProperlyModCenter_of_subset_centralLocus subset_rfl
    fun k _ hφ => conjHom_mem_centralLocus k hφ

/-- **The manifold of classes with central centraliser.** -/
theorem exists_isSmoothQuotient_centralLocus {g : ℕ} (e : π ≃* SurfaceGroup g)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    {d : ℕ} (hd : d = (2 * g - 2) * Module.finrank ℝ E) :
    (∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) M) (_ : IsManifold (𝓡 d) ∞ M)
        (p : centralLocus π G → M), IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) (centralLocus π G) p) ∧
      ∀ φ ∈ centralLocus π G, Module.finrank ℝ (groupCohomology.H1
        (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = d := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hdim : orbitSpaceDim ℝ E G g = d := by
    rw [orbitSpaceDim, LieGroup.centerSubmodule_eq_bot, finrank_bot, hd, Nat.sub_mul]
    simp
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  have hUW := centralLocus_subset_minimal (E := E) (G := G) (π := π)
  have hq := exists_isSmoothQuotient_orbitSpaceDim (E := E) (centralLocus π G)
    (isOpen_centralLocus e (LieGroup.exists_nhds_one_forall_subgroup_eq_bot E G))
    (fun k φ hφ => conjHom_mem_centralLocus k hφ)
    (actsFreelyProperlyModCenter_centralLocus (E := E)) e B hB hsym hnd hUW
  rw [hdim] at hq
  obtain ⟨M, _, _, _, _, p, hp⟩ := hq
  refine ⟨⟨M, inferInstance, inferInstance, inferInstance, inferInstance, p, hp⟩, fun φ hφ => ?_⟩
  obtain ⟨Θ, -⟩ := hp.exists_linearEquiv_H1 e B hB hsym hnd hUW ⟨φ, hφ⟩
  exact Θ.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))

end Goldman
