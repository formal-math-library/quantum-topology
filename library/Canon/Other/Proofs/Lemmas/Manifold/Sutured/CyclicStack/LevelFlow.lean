import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# Flows across a level that keep a second function

Near a compact part of a regular level of one function there is a flow that raises it at unit
speed and, on a closed set on which a second function is transversal to it, keeps that one. For
short times the orbits from the level are a product.

## Main results

* `Canon.Sutured.exists_crossing_flow`
* `Canon.Sutured.exists_radius_flow`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A flow that raises `G` at unit speed near a compact set and keeps `H` there on a closed set
where the two are transversal. -/
theorem exists_crossing_flow {G H : N → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {K C : Set N} (hK : IsCompact K) (hC : IsClosed C)
    (hreg : ∀ x ∈ K, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0)
    (hGH : ∀ x ∈ K ∩ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) x)) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (V : Set N),
      IsFlowOf Φ X ∧ IsOpen V ∧ K ⊆ V ∧
        (∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y (X y) = (1 : ℝ)) ∧
        ∀ y ∈ V, y ∈ C → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y (X y) = (0 : ℝ) := by
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v = (1 : ℝ) ∧
      (y ∈ C → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ))}
  have hQ : ∀ y, Convex ℝ (Q y) := fun y a ha b hb s t _ _ hst => by
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y
    let a' : EuclideanSpace ℝ (Fin 3) := a
    let b' : EuclideanSpace ℝ (Fin 3) := b
    refine ⟨show A (s • a' + t • b') = 1 from ?_, fun hy => show B (s • a' + t • b') = 0 from ?_⟩
    · rw [map_add, map_smul, map_smul, show A a' = 1 from ha.1, show A b' = 1 from hb.1,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, hst]
    · rw [map_add, map_smul, map_smul, show B a' = 0 from ha.2 hy, show B b' = 0 from hb.2 hy,
        smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
  obtain ⟨Φ, X, V, hΦ, hV, hKV, hX⟩ := exists_flow_mem_of_local hK Q hQ fun x hx => by
    by_cases hxC : x ∈ C
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hG.prodMk_space hH).contMDiffOn (mem_univ x) (hGH x ⟨hx, hxC⟩) ((1 : ℝ), (0 : ℝ))
      refine ⟨U, Y, hU, hxU, hY, fun y hy => ?_⟩
      have h := (mfderiv_pair_apply (hG.mdifferentiableAt (by simp))
        (hH.mdifferentiableAt (by simp)) (Y y)).symm.trans (hYv y hy)
      exact ⟨congrArg Prod.fst h, fun _ => congrArg Prod.snd h⟩
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ :=
        exists_local_field_mfderiv_eq_one isOpen_univ hG.contMDiffOn (mem_univ x) (hreg x hx)
      exact ⟨U ∩ Cᶜ, Y, hU.inter hC.isOpen_compl, ⟨hxU, hxC⟩, hY.mono inter_subset_left,
        fun y hy => ⟨hYv y hy.1, fun h => absurd h hy.2⟩⟩
  exact ⟨Φ, X, V, hΦ, hV, hKV, fun y hy => (hX y hy).1, fun y hy => (hX y hy).2⟩

omit [T2Space N] [SigmaCompactSpace N] in
/-- A compact set in an open set has a compact neighbourhood and a radius such that orbits of
shorter times from the neighbourhood stay in the open set, and a function of unit speed there is
linear along them. -/
theorem exists_radius_flow {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsFlowOf Φ X) {G : N → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) {K V : Set N}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hGX : ∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y (X y) = (1 : ℝ)) :
    ∃ (V₁ : Set N) (ε : ℝ), IsOpen V₁ ∧ K ⊆ V₁ ∧ 0 < ε ∧
      ∀ z ∈ V₁, ∀ t, |t| ≤ ε → Φ t z ∈ V ∧ G (Φ t z) = G z + t := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨r, hr, hmem⟩ := exists_pos_forall_abs_le (eventually_forall_mem_flow hΦ hL hV hLV)
  refine ⟨interior L, r, isOpen_interior, hKL, hr, fun z hz t ht =>
    ⟨hmem t ht z (interior_subset hz), ?_⟩⟩
  rw [hΦ.apply_eq_add_mul hG fun s hs =>
    hGX _ (hmem s ((abs_le_abs_of_mem_uIcc_zero hs).trans ht) z (interior_subset hz))]
  rw [one_mul]

end Canon.Sutured

end
