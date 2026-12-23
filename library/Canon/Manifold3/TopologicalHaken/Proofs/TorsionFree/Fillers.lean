/-
Cycles of low degree in spaces without first and second homotopy.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SkeletalDeformation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# Cycles without low homotopy

In a simply connected space without second homotopy every simplex of dimension at most two is
deformed, compatibly with the faces, to a constant one.  So a cycle of degree one or two is
homologous to a multiple of a constant simplex, and hence bounds.

## Main results

* `NormalSurfaces.Haken.exists_boundary_eq_of_piTwo`.
-/

open Set Function Canon
open scoped Topology Topology.Homotopy

namespace NormalSurfaces.Haken

variable {X : Type} [TopologicalSpace X]

/-- The boundary of a constant triangle is a constant edge, that of a constant edge zero. -/
theorem singularBoundary_const (x : X) :
    singularBoundary X 0 (SingularSimplex.toChain (ContinuousMap.const _ x)) = 0 ∧
      singularBoundary X 1 (SingularSimplex.toChain (ContinuousMap.const _ x)) =
        SingularSimplex.toChain (ContinuousMap.const _ x : SingularSimplex X 1) := by
  have hface : ∀ {n : ℕ} (i : Fin (n + 2)),
      SingularSimplex.face (ContinuousMap.const _ x : SingularSimplex X (n + 1)) i =
        ContinuousMap.const _ x := fun _ => rfl
  constructor <;> simp [singularBoundary_toChain, hface, Fin.sum_univ_two, Fin.sum_univ_three]

/-- In a simply connected space without second homotopy the cycles of degrees one and two
bound. -/
theorem exists_boundary_eq_of_piTwo [SimplyConnectedSpace X] {x₀ : X}
    (h2 : Subsingleton (π_ 2 X x₀)) :
    (∀ z, singularBoundary X 0 z = 0 → ∃ w, singularBoundary X 1 w = z) ∧
      ∀ z, singularBoundary X 1 z = 0 → ∃ w, singularBoundary X 2 w = z := by
  obtain ⟨G, hG, hnat⟩ := exists_skeletal_deformation (N := 3) x₀ (fun p hp hp' => by
    obtain rfl | rfl : p = 1 ∨ p = 2 := by omega
    · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    · exact h2) 3
  -- the count of the simplices of a chain
  let cnt : ∀ n, singularChains X n →+ ℤ := fun n => evalChain fun _ => 1
  have hend : ∀ p ≤ 2, ∀ σ : SingularSimplex X p,
      endSimplex (G p σ) = ContinuousMap.const _ x₀ := fun p hp σ => ContinuousMap.ext fun t =>
    (hG p (hp.trans (by norm_num)) σ).2 t
      ((Set.ncard_le_card _).trans (by rw [Nat.card_fin]; omega))
  have key : ∀ p ≤ 1, ∀ z : singularChains X (p + 1), singularBoundary X p z = 0 →
      ∃ w, singularBoundary X (p + 1) w =
        cnt (p + 1) z • SingularSimplex.toChain (ContinuousMap.const _ x₀) - z := by
    intro p hp z hz
    obtain ⟨w, hw⟩ := exists_boundary_eq_evalChain_end_sub (G (p + 1)) (G p)
      (fun σ => (hG (p + 1) (by omega) σ).1) (fun σ => hnat p (by omega) σ) hz
    refine ⟨w, hw.trans (congrArg (· - z) ?_)⟩
    exact DFunLike.congr_fun (singularChains_addHom_ext
      (f := evalChain fun σ : SingularSimplex X (p + 1) => (endSimplex (G (p + 1) σ)).toChain)
      (g := (zmultiplesHom _
        (SingularSimplex.toChain (ContinuousMap.const _ x₀ : SingularSimplex X (p + 1)))).comp
          (cnt (p + 1))) fun σ => by
        simp [cnt, hend (p + 1) (by omega) σ]) z
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw⟩ := key 0 (by norm_num) z hz
    exact ⟨cnt 1 z • SingularSimplex.toChain (ContinuousMap.const _ x₀) - w, by
      rw [map_sub, map_zsmul, (singularBoundary_const x₀).2, hw]; abel⟩
  · obtain ⟨w, hw⟩ := key 1 le_rfl z hz
    have h0 := congrArg (singularBoundary X 1) hw
    rw [singularBoundary_boundary, map_sub, hz, sub_zero, map_zsmul,
      (singularBoundary_const x₀).2] at h0
    have h0' := congrArg (cnt 1) h0
    simp [cnt] at h0'
    exact ⟨-w, by rw [map_neg, hw, show cnt 2 z = 0 from h0'.symm]; simp⟩

end NormalSurfaces.Haken
