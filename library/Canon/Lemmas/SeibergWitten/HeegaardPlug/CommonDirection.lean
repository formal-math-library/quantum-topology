/-
One direction on all handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFieldsExist

/-!
# One direction on all handles

A unit field that is constant on each of finitely many sets can be turned so that it has the same
value on all of them. So every direction can be turned until it is standard on all handles of the
fine fields, as it is near the short orbit.

## Main results

* `SeibergWitten.VortexSurface.exists_isUnitHomotopic_of_finite`: finitely many values become one.
* `SeibergWitten.HeegaardPlug.IsThinning.exists_forall_isFitting_eq`: directions that are standard
  on all handles.
-/

open Filter Manifold Metric Quaternion Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {m : M → Fin 3 → ℝ}

/-- The square of the unit quaternion halfway between `1` and `q`. -/
private theorem half_mul_half {q : ℍ[ℝ]} (h0 : 0 ≤ q.re) (hq : normSq q = 1) :
    (‖1 + q‖⁻¹ • (1 + q)) * (‖1 + q‖⁻¹ • (1 + q)) = q := by
  have h1 : ‖1 + q‖ * ‖1 + q‖ = 2 * (1 + q.re) := by
    rw [← Quaternion.normSq_eq_norm_mul_self]
    rw [Quaternion.normSq_def'] at hq ⊢
    simp only [re_add, imI_add, imJ_add, imK_add, re_one, imI_one, imJ_one, imK_one]
    linarith
  have h2 : (1 + q) * (1 + q) = (2 * (1 + q.re)) • q := by
    have h3 : q * q = (2 * q.re) • q - 1 := by
      have h4 : q = ↑(2 * q.re) - star q := eq_sub_of_add_eq (Quaternion.self_add_star' q)
      have h5 : star q * q = 1 := by rw [Quaternion.star_mul_self, hq, Quaternion.coe_one]
      nth_rw 1 [h4]
      rw [sub_mul, h5, Quaternion.coe_mul_eq_smul]
    rw [mul_add, add_mul, add_mul, h3, one_mul, mul_one, one_mul]
    module
  rw [smul_mul_smul_comm, h2, ← mul_inv, h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- **A unit field can be turned** so that finitely many of its values become one. -/
theorem exists_isUnitHomotopic_of_finite (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ x, m x ⬝ᵥ m x = 1) {S : Set (Fin 3 → ℝ)} (hS : S.Finite) {b : Fin 3 → ℝ}
    (hb : b ⬝ᵥ b = 1) :
    ∃ g, IsUnitHomotopic g ∧ ∃ n : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧
      (∀ x, imQ (n x) = star (g x) * imQ (m x) * g x) ∧ ∀ x, m x ∈ S → n x = b := by
  have h1 (a : Fin 3 → ℝ) : ∃ q : ℍ[ℝ], 0 ≤ q.re ∧
      (a ⬝ᵥ a = 1 → normSq q = 1 ∧ imQ b = star q * imQ a * q) := by
    by_cases ha : a ⬝ᵥ a = 1
    · obtain ⟨q, hq, h⟩ := exists_normSq_eq_one_conjugating ha hb
      obtain h0 | h0 := le_total 0 q.re
      · exact ⟨q, h0, fun _ => ⟨hq, h⟩⟩
      · exact ⟨-q, by simpa using h0, fun _ => ⟨by simpa using hq, by simpa using h⟩⟩
    · exact ⟨0, le_rfl, fun h => absurd h ha⟩
  choose q hq0 hq using h1
  obtain ⟨w, hw⟩ : ∃ w : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, ℍ[ℝ]), ℍ[ℝ]⟯,
      ∀ a, 0 ≤ (w a).re ∧ (a ∈ S → w a = q a) := by
    refine exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, Fin 3 → ℝ)
      (t := fun a => {p : ℍ[ℝ] | 0 ≤ p.re ∧ (a ∈ S → p = q a)})
      (fun a p hp p' hp' s s' hs hs' h => ⟨?_, fun ha => ?_⟩) fun a => ⟨q a, ?_⟩
    · simpa using add_nonneg (mul_nonneg hs hp.1) (mul_nonneg hs' hp'.1)
    · rw [hp.2 ha, hp'.2 ha, ← add_smul, h, one_smul]
    · filter_upwards [(hS.subset (sdiff_subset (t := {a}))).isClosed.isOpen_compl.mem_nhds
        (x := a) (by simp)] with y hy
      exact ⟨hq0 a, fun hyS => by rw [not_not.1 fun h => hy ⟨hyS, Ne.symm h⟩]⟩
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => 1 + w (m x) :=
    contMDiff_const.add (w.contMDiff.comp hm)
  have hk := isUnitHomotopic_of_re_pos hp fun x => by
    have h2 := (hw (m x)).1
    simp only [re_add, re_one]
    linarith
  have hkk := hk.mul hk
  refine ⟨_, hkk, fun x => conjVec _ (m x), imVecCLM.contMDiff.comp (contMDiff_bilin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_star_quaternion hkk.contMDiff) (imQCLM.contMDiff.comp hm)) hkk.contMDiff),
    fun x => imQ_conjVec _ _, fun x hx => ?_⟩
  obtain ⟨h2, h3⟩ := hq _ (hm1 x)
  simp only [(hw (m x)).2 hx, half_mul_half (hq0 _) h2, conjVec, ← h3, imVec_imQ]

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

/-- **Every direction** can be turned, once for all fine fields, until it is standard on the handles
and near the short orbit. The tube about the short orbit has to be a part of a larger one. -/
theorem IsThinning.exists_forall_isFitting_eq {M : Type} {S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (hF : IsThinning F) {r : ℝ} (h0 : 0 < r)
    (hr : ∀ n, r < (F n).short.radius) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ (h : M → ℍ[ℝ]) (m' : M → Fin 3 → ℝ), IsUnitHomotopic h ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m' ∧ (∀ y, m' y ⬝ᵥ m' y = 1) ∧
      (∀ y, imQ (m' y) = star (h y) * imQ (m y) * h y) ∧
      (∀ y ∈ (F 0).short.image r, m' y = ![-1, 0, 0]) ∧
      ∀ (w : ℝ) (A : ℕ → Set M) (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ)
        (ε δ : ℕ → ℝ), HoldsForFineFields (fun n => (F n).shrink h0 (hr n).le) w A P ν ε δ
          fun _ N => N.IsFitting m' ∧ ∀ j, ∀ y ∈ (N.handle j).target, m' y = ![-1, 0, 0] := by
  obtain ⟨h, n, hh, hn, hn1, hhn, h1, h2⟩ := (F 0).exists_isUnitHomotopic (hr 0) hm hm1
  obtain ⟨k, hk, m', hm', hkm, h3⟩ := exists_isUnitHomotopic_of_finite hn hn1
    ((finite_range fun j => n (Sum.elim (F 0).lower (F 0).upper j 0)).insert ![-1, 0, 0])
    (b := ![-1, 0, 0]) (by simp [dotProduct, Fin.sum_univ_three])
  have h4 (y : M) : imQ (m' y) = star (h y * k y) * imQ (m y) * (h y * k y) := by
    rw [hkm, hhn, star_mul]
    simp only [mul_assoc]
  have h5 (y : M) (hy : y ∈ (F 0).short.image r) : m' y = ![-1, 0, 0] :=
    h3 y (h1 y hy ▸ mem_insert _ _)
  have hm1' := dotProduct_self_of_imQ_eq (hh.mul hk) hm1 h4
  refine ⟨_, m', hh.mul hk, hm', hm1', h4, h5, fun w A P ν ε δ => .of_isFlat ⟨0, 0, 1, one_pos,
    fun l d H a₀ a₁ b₁ _ _ _ _ _ => .of_forall fun n => .of_forall fun α H' _ _ =>
      .of_forall fun B => .of_forall fun η => ?_⟩⟩
  filter_upwards [h2 B] with μ h2 N hN
  have h6 (j) (y : M) (hy : y ∈ (N.handle j).target) : m' y = ![-1, 0, 0] := by
    have hB : 0 < B := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1
      ((N.isScaled _).source_eq ▸ (N.handle _).map_target hy))
    obtain ⟨n₀, hn₀⟩ := h2 N hN j
    have h7 : Sum.elim (F 0).lower (F 0).upper j 0 = N.handle j 0 := hN.apply_zero hB j
    exact h3 y (.inr ⟨j, (hn₀ _ (h7 ▸ (N.handle j).map_source
      ((N.isScaled j).source_eq ▸ mem_ball_self hB))).trans (hn₀ y hy).symm⟩)
  refine ⟨⟨hm1', fun j => ⟨_, h6 j⟩, ?_⟩, h6⟩
  rintro _ ⟨p, hp, rfl⟩
  exact h5 _ ⟨p, hp, ((hF.short_eq _).2 p).symm⟩

end SeibergWitten.HeegaardPlug
