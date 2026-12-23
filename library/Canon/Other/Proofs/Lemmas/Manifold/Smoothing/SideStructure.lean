import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SideTorus

/-!
# The smooth structure pulled back through a periodic immersion

An open embedding of space composed with a periodic immersion of the side plane, regular off the
holes, descends to the line times the torus without the holes; its local inverses are compatible
charts, so it becomes a local diffeomorphism.

## Main results

* `Canon.Smoothing.exists_pullbackStructure`
-/

noncomputable section

open Set Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An open embedding after a periodic immersion of the side plane gives the line times the torus
without the holes a smooth structure in which it is a local diffeomorphism. -/
theorem exists_pullbackStructure {h : E3 → E3} (hh : IsOpenEmbedding h) {F : E2 → E2}
    (hper : ∀ y, ∀ k : Fin 2 → ℤ, Even (k 0 + k 1) →
      F (y + WithLp.toLp 2 fun i => 5 * (k i : ℝ)) = F y)
    (hreg : ∀ y, (∀ k : Fin 2 → ℤ, Odd (k 0 + k 1) → 1 < ‖y - gridCentre k‖) →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F y) :
    ∃ (_ : ChartedSpace E3 holeFreeTorus) (_ : IsManifold (𝓡 3) ∞ holeFreeTorus)
      (q : holeFreeTorus → E3), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q ∧
        ∀ (x : E3) (hx : sideQuot x ∈ holeFreeTorus),
          q ⟨sideQuot x, hx⟩ = h (Cone.join (x 0, F (Cone.planeProj x))) := by
  set Φ : E3 → E3 := fun x => h (Cone.join (x 0, F (Cone.planeProj x))) with hΦ
  have hΦper : ∀ x m, Φ (x + sideVec m) = Φ x := fun x m => by
    have h10 : Cone.planeProj (sideVec m) =
        WithLp.toLp 2 fun i => 5 * (((2 * m) i : ℤ) : ℝ) := by
      rw [planeProj_sideVec]
      ext i
      simp only [Pi.mul_apply, Pi.ofNat_apply, Int.cast_mul, Int.cast_ofNat]
      ring
    simp only [hΦ, map_add, h10, PiLp.add_apply, sideVec_apply_zero, add_zero]
    rw [hper _ _ ⟨m 0 + m 1, by simp only [Pi.mul_apply, Pi.ofNat_apply]; ring⟩]
  let φ : SideTorus → E3 := fun p => Φ (surjective_sideQuot p).choose
  have hφ : ∀ x, φ (sideQuot x) = Φ x := fun x => by
    obtain ⟨m, hm⟩ := sideQuot_eq_iff.1 (surjective_sideQuot (sideQuot x)).choose_spec
    conv_rhs => rw [hm, hΦper]
  let A : Set (OpenPartialHomeomorph SideTorus E3) := {e | EqOn e φ e.source}
  let J : ℝ × E2 ≃ₜ E3 :=
    { toFun := Cone.join
      invFun := fun x => (x 0, Cone.planeProj x)
      left_inv := fun q => Prod.ext (by simp [Cone.join_apply]) (Cone.planeProj_join q.1 q.2)
      right_inv := fun x => Cone.join_planeProj x
      continuous_toFun := Cone.join.continuous
      continuous_invFun := (PiLp.continuous_apply 2 _ 0).prodMk Cone.planeProj.continuous }
  have hcov : ∀ p ∈ holeFreeTorus, ∃ e ∈ A, p ∈ e.source := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Ψ, hΨ, hΨF⟩ := hreg (Cone.planeProj x) hx
    obtain ⟨s, hs, hsq⟩ := isLocalHomeomorph_sideQuot x
    let e := s.symm.trans ((J.symm.toOpenPartialHomeomorph.trans
      ((OpenPartialHomeomorph.refl ℝ).prod Ψ.toOpenPartialHomeomorph)).trans
        (J.toOpenPartialHomeomorph.trans (hh.toOpenPartialHomeomorph h)))
    refine ⟨e, fun p hp => ?_, ?_⟩
    · obtain ⟨hps, ⟨-, -, hy⟩, -⟩ := hp
      have h₁ : sideQuot (s.symm p) = p := by rw [hsq]; exact s.right_inv hps
      conv_rhs => rw [← h₁, hφ]
      exact congrArg (fun v => h (Cone.join ((s.symm p) 0, v))) (hΨF hy).symm
    · have h₁ : s.symm (sideQuot x) = x := by rw [hsq]; exact s.left_inv hs
      refine ⟨by rw [hsq]; exact s.map_source hs, ⟨mem_univ _, mem_univ _, ?_⟩, mem_univ _,
        mem_univ _⟩
      change Cone.planeProj (s.symm (sideQuot x)) ∈ Ψ.source
      rw [h₁]
      exact hΨ
  have hcompat : ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ e.target, e.symm y ∈ e'.source →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e' ∘ e.symm) y := fun e he e' he' y hy hy' => by
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hy,
      (e.continuousAt_symm hy).preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz hz'
    rw [Function.comp_apply, he' hz', ← he (e.map_target hz), e.right_inv hz, id]
  obtain ⟨cs, hcs, hloc⟩ := exists_isManifold_of_charts A hcov hcompat
  refine ⟨cs, hcs, fun p => φ p, fun p => ?_, fun x _ => hφ x⟩
  obtain ⟨e, he, hp⟩ := hcov p p.2
  refine (hloc p e he hp).congr_of_eventuallyEq ?_
  filter_upwards [(e.open_source.preimage continuous_subtype_val).mem_nhds hp] with z hz
  exact (he hz).symm

end Canon.Smoothing

end
