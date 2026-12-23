/-
The cohomology of an annulus.
-/
import Canon.Lemmas.RelativeCohomology.PlaneReflection
import Canon.Lemmas.RelativeCohomology.VectorSpace
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Annulus
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.ThinAnnulus
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.TotalSpace
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Singular
import Canon.Lemmas.Topology.ConvexHole

/-!
# The cohomology of an annulus

## Main statements

* `StatementNotions.OpenModuli.nonempty_collarEquiv`: the cohomology of an annulus.
* `StatementNotions.OpenModuli.ThinAnnulus.finrank_cohomology`: that of the thin annulus.
-/

open AlgebraicTopology DetCohomology Function Set Topology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- Homotopy equivalent spaces have the same cohomology. -/
theorem nonempty_cohomologyEquiv {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    (e : ContinuousMap.HomotopyEquiv S T) (n : ℕ) :
    Nonempty (relativeCohomology ℤ T ℤ ∅ n ≃ₗ[ℤ] relativeCohomology ℤ S ℤ ∅ n) := by
  have key {U : Type u} [TopologicalSpace U] {f g : C(U, U)} : f.Homotopic g →
      ContinuousMap.HomotopicOfPairs f g ∅ ∅ := fun ⟨H⟩ => ⟨⟨H, fun _ => mapsTo_empty _ _⟩⟩
  exact ⟨.ofBijective _ (relativeCohomology.bijective_map_of_homotopyEquiv ℤ ℤ n e.toFun e.invFun
    (mapsTo_empty _ _) (mapsTo_empty _ _) (key e.left_inv) (key e.right_inv))⟩

/-- The cohomology of the punctured plane in degree `1`. -/
theorem nonempty_puncturedPlaneEquiv :
    Nonempty (relativeCohomology ℤ ↥({0}ᶜ : Set (ℝ × ℝ)) ℤ ∅ 1 ≃ₗ[ℤ] ℤ) := by
  refine (relativeCohomology.exists_linearEquiv_planeReflection ℤ).elim fun e _ => ?_
  have h (k : ℕ) : Subsingleton (relativeCohomology ℤ (ℝ × ℝ) ℤ ∅ (k + 1)) :=
    relativeCohomology.subsingleton_of_continuousSMul ℤ ℤ _ k.succ_ne_zero
  have hT : (Subtype.val ⁻¹' ∅ : Set ↥({0}ᶜ : Set (ℝ × ℝ))) = ∅ := preimage_empty
  rw [← hT]
  refine ⟨(LinearEquiv.ofBijective (relativeCohomology.connecting ℤ ℤ _ _ 1)
    ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩).trans e⟩
  · obtain ⟨c', rfl⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℤ ℤ 1
      (empty_subset _) (fun _ h => h) c hc
    rw [(h 0).elim c' 0, map_zero]
  · exact relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℤ ℤ 1
      (mapsTo_empty _ _) c ((h 1).elim _ _)

/-- The annulus is homotopy equivalent to the punctured plane. -/
def annulusEquiv : ContinuousMap.HomotopyEquiv annulus ↥({0}ᶜ : Set ℂ) :=
  ((convex_ball 0 8).nonempty_sphereEquiv (c := 0) zero_le_one one_lt_two
    (Metric.sphere_subset_ball (by norm_num)) .subtypeVal
    (by ext; simp [annulus, and_comm])).some.trans
      (convex_univ.nonempty_sphereEquiv (r := 0) le_rfl two_pos (subset_univ _) .subtypeVal
        (by ext; simp)).some.symm

/-- The cohomology of the collar of a closed boundary is `ℤ` in the degrees `0` and `1`. -/
theorem nonempty_collarEquiv {c o i : ℕ} (hi : i < 2) (k : Fin c) :
    Nonempty (relativeCohomology ℤ (collar (.inl k : Fin c ⊕ Fin o)) ℤ ∅ i ≃ₗ[ℤ] ℤ) := by
  have e := (collarAnnulus (o := o) k).toHomotopyEquiv.trans (annulusEquiv.trans
    (Complex.equivRealProdCLM.toHomeomorph.subtype (q := (· ∈ ({0}ᶜ : Set (ℝ × ℝ)))) fun x =>
      not_congr Complex.equivRealProdCLM.map_eq_zero_iff.symm).toHomotopyEquiv)
  refine (nonempty_cohomologyEquiv e i).elim fun e => ?_
  interval_cases i
  · have : PathConnectedSpace ↥({0}ᶜ : Set (ℝ × ℝ)) := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank (by
        simp [one_add_one_eq_two]) 0)
    have h := relativeCohomology.existsUnique_eq_smul_unitClass ℤ (X := ↥({0}ᶜ : Set (ℝ × ℝ))) rfl
    exact ⟨e.symm.trans (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ _)
      ⟨fun a b hab => (h _).unique rfl hab, fun c => (h c).exists.imp fun _ h => h.symm⟩).symm⟩
  · exact nonempty_puncturedPlaneEquiv.elim fun e' => ⟨e.symm.trans e'⟩

/-- The cohomology of the thin annulus. -/
theorem ThinAnnulus.finrank_cohomology (L : Type u) (n : ℕ) {i : ℕ} (hi : i < 2) :
    Module.finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × (family L n).carrier) ℤ ∅ i) = 1 :=
  (nonempty_collarEquiv (c := 1) (o := 0) hi 0).elim fun e =>
    ((LinearEquiv.ofBijective _ (bijective_map_of_isQuis (OpenClosedFamily.isQuis_fibreMap_empty
      (Classical.arbitrary _) (mapsTo_empty _ _)) i hi)).trans e).finrank_eq.trans
        (Module.finrank_self ℤ)

end StatementNotions.OpenModuli

end
