/-
The circles of the model as traces of the discs of its field.
-/
import Canon.Lemmas.Sutured.DiagramModel.Proofs.ModelField
import Canon.Lemmas.Sutured.DiagramModel.Trace
import Canon.Lemmas.Sutured.DiagramModel.TubeIntegral

/-!
# The traces of the model

## Main results

* `Sutured.DiagramModel.IsRegion.exists_tendsto_iff`: the trajectories from the middle level that
  tend to a zero start on its circle.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel.IsRegion

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {ρ : S → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s R H : N → ℝ} {V : N → EuclideanSpace ℝ (Fin 3)}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
theorem middle_notMem_slits (y : S) : (y, (0 : ℝ)) ∉ slits a ε := fun ⟨i, z, _, h⟩ => by
  rw [mul_zero] at h
  exact not_le.2 one_pos h

/-- The points of level zero are those of the surface. -/
theorem level_eq_zero_iff (D : IsRegion a ε ρ j k s R H V) (m : N) :
    s m = 0 ↔ ∃ y, j (y, 0) = m := by
  constructor
  · intro hm
    rcases D.space.cover m with ⟨x, hx, rfl⟩ | ⟨i, p, -, rfl⟩
    · rw [D.level_old x hx] at hm
      exact ⟨x.1, congrArg j (Prod.ext rfl hm.symm)⟩
    · rw [D.level_handle] at hm
      rcases mul_eq_zero.1 hm with h | h
      · have := D.tubes.mul_self i
        rw [h, zero_mul] at this
        exact (zero_ne_one this).elim
      · exact ((Real.exp_pos _).ne' h).elim
  · rintro ⟨y, rfl⟩
    exact D.level_old _ (middle_notMem_slits y)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- **The traces of the model.**  The field `u` on the side of the circle `i` is the vertical one
off the edge of the surface.  A trajectory that starts on the middle level tends to the middle of
the handle `i` exactly if it starts on the circle. -/
theorem exists_tendsto_iff [T2Space S] (D : IsRegion a ε ρ j k s R H V)
    {e : M → N} (he : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ e) (hei : Injective e) (i : ι)
    {u : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hu : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (huV : ∀ q, R (e q) ≤ 1 / 2 →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 3) (𝓡 3) e q (u q)) = ε i • V (e q))
    (hus : ∀ q, 0 ≤ ε i * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) q (u q)))
    (hu0 : ∀ q, u q = 0 ↔ ∃ i', e q = k i' 0) {p : M} (hp : e p = k i 0) {q : M}
    (hq : s (e q) = 0)
    (hdich : (∃ (c : ℝ → M) (p : M), IsMIntegralCurveOn c u (Ici 0) ∧ c 0 = q ∧ u p = 0 ∧
        Tendsto c atTop (𝓝 p)) ∨
      ∃ (c : ℝ → M) (t : ℝ), 0 < t ∧ IsMIntegralCurveOn c u (Icc 0 t) ∧ c 0 = q ∧
        H (e (c t)) = 0 ∧ 0 ≤ ε i * s (e (c t))) :
    (∃ c : ℝ → M, IsMIntegralCurveOn c u (Ici 0) ∧ c 0 = q ∧ Tendsto c atTop (𝓝 p)) ↔
      ∃ z, e q = j (a i (z, 0), 0) := by
  obtain ⟨G, hG, hG1, hG0, hGp, hGl⟩ := D.vertical.exists_tubeIntegral D.tubes D.space D.level_old
    D.level_handle i
  have hse : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (s ∘ e) := D.contMDiff_level.comp he
  -- near the edge the integral is one
  have hR1 : ∀ m, 0 < R m → G m = 1 := fun m hm => by
    rcases D.space.cover m with ⟨x, hx, rfl⟩ | ⟨i', r, -, rfl⟩
    · refine hG1 x hx ?_
      rintro ⟨z, hz⟩
      rw [D.radius_old x hx, ← hz, D.shell.apply_tube] at hm
      exact lt_irrefl _ hm
    · rw [D.radius_handle] at hm
      exact (lt_irrefl _ hm).elim
  have hR0 : ∀ m, G m = 0 → R m = 0 := fun m hm => by
    by_contra h
    have h1 := hR1 m ((D.radius_nonneg m).lt_of_ne' h)
    rw [hm] at h1
    exact zero_ne_one h1
  have hGd : ∀ r, 0 ≤ ε i * s (e r) → MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (G ∘ e) r ∧
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (G ∘ e) r (u r)) = 0 := fun r hr => by
    have h1 := ((hG _ hr).1.mdifferentiableAt (by simp))
    have h2 := ((he r).mdifferentiableAt (by simp))
    refine ⟨h1.comp r h2, ?_⟩
    by_cases hRr : R (e r) ≤ 1 / 2
    · refine (mfderiv_comp_apply r h1 h2 (u r)).trans ?_
      refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (e r)) (huV r hRr)).trans ?_
      refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (e r)) (ε i) (V (e r))).trans ?_
      exact (congrArg (fun x : ℝ => ε i * x) (hG _ hr).2).trans (mul_zero _)
    · have h3 : G ∘ e =ᶠ[𝓝 r] fun _ => 1 := eventually_of_mem
        ((isOpen_lt continuous_const (D.contMDiff_radius.continuous.comp he.continuous)).mem_nhds
          (show 0 < R (e r) by linarith)) fun x hx => hR1 _ hx
      rw [h3.mfderiv_eq, mfderiv_const]
      rfl
  have hEd : ∀ r, 0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => ε i * s (e x)) r (u r)) :=
    fun r => (hus r).trans_eq (DFunLike.congr_fun
      (const_smul_mfderiv ((hse r).mdifferentiableAt (by simp)) (ε i)) (u r)).symm
  have hpe : ε i * s (e p) = 1 := by
    rw [hp, D.level_handle]
    simp [D.tubes.mul_self]
  have hlev : ∀ r, G (e r) = 0 → ε i * s (e r) = 1 → r = p := fun r h1 h2 =>
    hei ((hGl _ h1 h2).trans hp.symm)
  have key := integral_eq_zero_iff hu (E := fun r => ε i * s (e r)) (G := G ∘ e)
    (contMDiff_const.mul hse) hEd hGd one_pos ((hu0 p).2 ⟨i, hp⟩) hpe
    ((congrArg G hp).trans hGp) hlev (fun r h1 h2 h3 => hlev r h3 ?_) (q := q) (by
      show ε i * s (e q) = 0
      rw [hq, mul_zero]) ?_
  · rw [comp_apply] at key
    obtain ⟨y, hy⟩ := (D.level_eq_zero_iff (e q)).1 hq
    rw [← key, ← hy, hG0]
    refine exists_congr fun z => ⟨fun h => by rw [h], fun h => ?_⟩
    exact (congrArg Prod.fst (D.space.injOn (middle_notMem_slits _) (middle_notMem_slits _) h)).symm
  · obtain ⟨i', hi'⟩ := (hu0 r).1 h1
    have h4 : s (e r) = ε i' := by rw [hi', (D.middle i').1]
    rw [h4] at h2 ⊢
    have h5 : ε i * ε i' * (ε i * ε i') = 1 := by
      rw [mul_mul_mul_comm, D.tubes.mul_self, D.tubes.mul_self, one_mul]
    exact (mul_self_eq_one_iff.1 h5).resolve_right fun h6 => by linarith
  · refine hdich.imp_right ?_
    rintro ⟨c, t, ht, hc, hc0, hH, h1⟩
    refine ⟨c, t, ht, hc, hc0, fun h2 => ?_⟩
    rw [D.height_eq, hR0 _ h2] at hH
    have h3 : (ε i * s (e (c t))) ^ 2 = 4 := by
      rw [mul_pow, sq (ε i), D.tubes.mul_self]
      linarith
    nlinarith

end Sutured.DiagramModel.IsRegion

end
