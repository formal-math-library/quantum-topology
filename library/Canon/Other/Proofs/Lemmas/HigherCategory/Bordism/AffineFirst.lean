import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Affine changes of the first coordinates of families of bordisms

The change `x ↦ a x + c` of each of the first `d` coordinates of `ℝ^∞`, for `a ≠ 0`, is a
homeomorphism of the spaces of points over the times and parameters. It carries families of
bordisms to families of bordisms, so that finitely many of them can be moved into any interval.

## Main definitions

* `Canon.Bordism.affineFirst`: the homeomorphism.
* `Canon.Bordism.BordismFamilyOfDim.affineFirst`: its action on labelled families.

## Main results

* `Canon.Bordism.BordismFamilyOfDim.exists_forall_abs_le`: a labelled family is bounded.
-/

open Set Filter
open scoped Topology ContDiff

namespace Canon.Bordism

variable {D n m l : ℕ} {k : Fin n → ℕ} {d : ℕ} {a c : ℝ}

/-- The affine map `x ↦ a x + c` on the first `d` coordinates. -/
noncomputable def affineFirst (d : ℕ) (a c : ℝ) (ha : a ≠ 0) : Point n l ≃ₜ Point n l where
  toFun p := ((fun j ↦ if j < d then a * p.1.1 j + c else p.1.1 j, p.1.2), p.2)
  invFun p := ((fun j ↦ if j < d then (p.1.1 j - c) / a else p.1.1 j, p.1.2), p.2)
  left_inv p := Prod.ext (Prod.ext (funext fun j ↦ by
    by_cases hj : j < d <;> simp [hj, ha]) rfl) rfl
  right_inv p := Prod.ext (Prod.ext (funext fun j ↦ by
    by_cases hj : j < d <;> simp [hj, mul_div_cancel₀ _ ha]) rfl) rfl
  continuous_toFun := by
    refine ((continuous_pi fun j ↦ ?_).prodMk (by fun_prop)).prodMk continuous_snd
    split_ifs <;> fun_prop
  continuous_invFun := by
    refine ((continuous_pi fun j ↦ ?_).prodMk (by fun_prop)).prodMk continuous_snd
    split_ifs <;> fun_prop

variable {M : Set (Point n l)} (ha : a ≠ 0)

theorem exists_chart_image_affineFirst
    (hM : ∃ N : ℕ, (∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      ∀ N', N ≤ N' → IsFibrewiseSubmanifold D (inclPoint N' ⁻¹' M)) :
    ∃ N : ℕ, (∀ p ∈ affineFirst d a c ha '' M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold D (inclPoint N ⁻¹' (affineFirst d a c ha '' M)) := by
  obtain ⟨N₀, hzero, hfam⟩ := hM
  set N := max N₀ d
  refine ⟨N, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ j hj
    show (if j < d then a * p.1.1 j + c else p.1.1 j) = 0
    rw [if_neg (not_lt.2 ((le_max_right _ _).trans hj)),
      hzero p hp j ((le_max_left _ _).trans hj)]
  let f : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) := fun e ↦
    (fun i ↦ if (i : ℕ) < d then a * e.1 i + c else e.1 i, e.2)
  let g : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) := fun e ↦
    (fun i ↦ if (i : ℕ) < d then (e.1 i - c) / a else e.1 i, e.2)
  have hf : ContDiff ℝ ∞ f := (contDiff_pi.2 fun i ↦ by
    split_ifs <;> fun_prop).prodMk contDiff_snd
  have hg : ContDiff ℝ ∞ g := (contDiff_pi.2 fun i ↦ by
    split_ifs <;> fun_prop).prodMk contDiff_snd
  let G : (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) ≃ₜ
      ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l :=
    { toFun := fun q ↦ (f q.1, q.2)
      invFun := fun q ↦ (g q.1, q.2)
      left_inv := fun q ↦ Prod.ext (Prod.ext (funext fun i ↦ by
        by_cases hi : (i : ℕ) < d <;> simp [f, g, hi, ha]) rfl) rfl
      right_inv := fun q ↦ Prod.ext (Prod.ext (funext fun i ↦ by
        by_cases hi : (i : ℕ) < d <;> simp [f, g, hi, mul_div_cancel₀ _ ha]) rfl) rfl
      continuous_toFun := (hf.continuous.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (hg.continuous.comp continuous_fst).prodMk continuous_snd }
  have key : ∀ q, affineFirst d a c ha (inclPoint (n := n) N q) = inclPoint N (G q) := fun q ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    by_cases hj : j < N
    · simp [affineFirst, inclPoint, G, f, hj]
    · have hjd : ¬ j < d := fun h ↦ hj (h.trans_le (le_max_right _ _))
      simp [affineFirst, inclPoint, G, hj, hjd]
  have hzN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0 :=
    fun p hp j hj ↦ hzero p hp j ((le_max_left _ _).trans hj)
  convert (hfam N (le_max_left _ _)).image_openPartialHomeomorph G.toOpenPartialHomeomorph
    (subset_univ _) (fun _ _ ↦ rfl) (IsSmoothAlongFibres.of_contDiff hf)
    (IsSmoothAlongFibres.of_contDiff hg) using 1
  ext q
  have hq : inclPoint N q = affineFirst d a c ha (inclPoint N (G.symm q)) := by
    rw [key, G.apply_symm_apply]
  constructor
  · intro h
    rw [mem_preimage, hq, (affineFirst d a c ha).injective.mem_set_image] at h
    exact ⟨G.symm q, h, G.apply_symm_apply q⟩
  · rintro ⟨q', hq', rfl⟩
    exact ⟨_, hq', key q'⟩

/-- An affine change of the first coordinates carries families of bordisms to families of
bordisms. -/
theorem IsBordismFamilyOfDim.image_affineFirst {I : IntervalGrid k l}
    (hM : IsBordismFamilyOfDim D I M) (d : ℕ) (c : ℝ) :
    IsBordismFamilyOfDim D I (affineFirst d a c ha '' M) := by
  set h := affineFirst (n := n) (l := l) d a c ha
  obtain ⟨N, hN⟩ := hM.exists_chart_le
  refine
    .intro (mem_box := ?_)
      (exists_chart := exists_chart_image_affineFirst ha
        ⟨N, (hN N le_rfl).1, fun N' hle ↦ (hN N' hle).2⟩)
      (isClosed := fun q hq hb ↦ ?_)
      (proper := fun K hK hKI ↦ ?_)
      (bounded := ?_)
      (submersive := ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact hM.mem_box p hp
  · rw [← h.image_closure] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p, hM.isClosed p hp hb, rfl⟩
  · convert (hM.proper K hK hKI).image h.continuous using 1
    exact (image_inter_preimage _ _ _).symm
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.1 (Bornology.forall_isBounded_image_eval_iff.2 hM.bounded j)
    refine isBounded_iff_forall_norm_le.2 ⟨|a| * C + |c| + C, ?_⟩
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    have hp' : ‖p.1.1 j‖ ≤ C := hC _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [Real.norm_eq_abs] at hp'
    have h₀ : (0 : ℝ) ≤ C := (abs_nonneg _).trans hp'
    have h₁ : 0 ≤ |a| * C := mul_nonneg (abs_nonneg a) h₀
    show |if j < d then a * p.1.1 j + c else p.1.1 j| ≤ _
    split
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left hp' (abs_nonneg a)]
    · linarith [abs_nonneg c]
  · rintro _ ⟨p, hp, rfl⟩ i j hij w
    obtain ⟨e, he, hew⟩ := hM.submersive p hp i j hij w
    let S : Ambient n →ₗ[ℝ] Ambient n :=
      { toFun := fun v ↦ (fun j ↦ if j < d then a * v.1 j else v.1 j, v.2)
        map_add' := fun v v' ↦ Prod.ext (funext fun j ↦ by
          by_cases hj : j < d <;> simp [hj, mul_add]) rfl
        map_smul' := fun r v ↦ Prod.ext (funext fun j ↦ by
          by_cases hj : j < d <;> simp [hj, mul_left_comm]) rfl }
    have hS : Continuous S := by
      refine (continuous_pi fun j ↦ ?_).prodMk (by fun_prop)
      split_ifs <;> fun_prop
    refine ⟨S e, (Submodule.map_span_le S (tangentConeAt ℝ (fibre M p.2) p.1)
      (verticalTangent (h '' M) (h p))).2 (fun y hy ↦ ?_) ⟨e, he, rfl⟩, hew⟩
    obtain ⟨α, F, _, r, δ, hδ, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hy
    refine Submodule.subset_span (mem_tangentConeAt_of_seq F r (fun t ↦ S (δ t))
      ((map_zero S ▸ (hS.tendsto 0)).comp hδ) ?_ ?_)
    · filter_upwards [hmem] with t ht
      refine ⟨(p.1 + δ t, p.2), ht, Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl⟩
      show (if j < d then a * (p.1.1 j + (δ t).1 j) + c else p.1.1 j + (δ t).1 j) =
        (if j < d then a * p.1.1 j + c else p.1.1 j) + (if j < d then a * (δ t).1 j else (δ t).1 j)
      split_ifs <;> ring
    · simpa [Function.comp_def] using (hS.tendsto y).comp hlim

namespace BordismFamilyOfDim

/-- A labelled family with the first `d` coordinates changed by `x ↦ a x + c`. -/
noncomputable def affineFirst (v : BordismFamilyOfDim D n m k l) (d : ℕ) (a c : ℝ) (ha : a ≠ 0) :
    BordismFamilyOfDim D n m k l where
  intervals := v.intervals
  part β := Bordism.affineFirst d a c ha '' v.part β
  isBordismFamily β := (v.isBordismFamily β).image_affineFirst ha d c
  disjoint _ _ hne := (disjoint_image_iff (Bordism.affineFirst d a c ha).injective).2
    (v.disjoint hne)

/-- The first `d` coordinates of the points of a labelled family are bounded. -/
theorem exists_forall_abs_le (v : BordismFamilyOfDim D n m k l) (d : ℕ) :
    ∃ C : ℝ, ∀ β, ∀ p ∈ v.part β, ∀ j < d, |p.1.1 j| ≤ C := by
  have h : ∀ (β : Fin m) (j : Fin d), ∃ C : ℝ, ∀ p ∈ v.part β, |p.1.1 j| ≤ C := fun β j ↦
    (isBounded_iff_forall_norm_le.1
      (Bornology.forall_isBounded_image_eval_iff.2 (v.isBordismFamily β).bounded (j : ℕ))).imp
        fun C hC p hp ↦ hC _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  choose C hC using h
  obtain ⟨B, hB⟩ := (finite_range fun x : Fin m × Fin d ↦ C x.1 x.2).bddAbove
  exact ⟨B, fun β p hp j hj ↦ (hC β ⟨j, hj⟩ p hp).trans (hB ⟨(β, ⟨j, hj⟩), rfl⟩)⟩

end BordismFamilyOfDim

end Canon.Bordism
