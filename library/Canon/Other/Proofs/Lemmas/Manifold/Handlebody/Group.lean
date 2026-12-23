import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The fundamental group of a handlebody

The disc with `g` holes is a deformation retract of the plane without the centres of the holes, so
a handlebody of genus `g` is homotopy equivalent to that plane and its fundamental group is free
on `g` generators.

## Main results

* `Canon.nonempty_homotopyEquiv_discWithHoles`: the disc with holes and the punctured plane.
* `Canon.IsHandlebody.nonempty_mulEquiv_freeGroup`: the group of a handlebody is free.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

/-- The disc with `g` holes is homotopy equivalent to the plane without `g` points. -/
theorem nonempty_homotopyEquiv_discWithHoles (g : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (discWithHoles g) (AxisPunctures.complement g)) := by
  let c : Fin g → ℂ := fun i => 3 * ((i : ℂ) + 1)
  set R : ℝ := 3 * g + 2 with hRdef
  have hR0 : 0 < R := by positivity
  have hmem : ∀ {w : ℂ}, w ∈ discWithHoles g ↔ ‖w‖ ≤ R ∧ ∀ i, 1 ≤ ‖w - c i‖ := fun {w} => by
    simp [discWithHoles, dist_eq_norm, c, R]
  have hcn : ∀ i, ‖c i‖ + 1 ≤ R := fun i => by
    have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have e : c i = ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) := by simp [c]
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hsep : ∀ {i j}, i ≠ j → 2 ≤ ‖c i - c j‖ := fun {i j} h => by
    have e : c i - c j = (((3 : ℝ) * (((i : ℕ) : ℝ) - (j : ℕ))) : ℝ) := by simp [c]; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos three_pos]
    have h' : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| := Int.one_le_abs fun e => h (Fin.ext (by omega))
    have : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by exact_mod_cast h'
    linarith
  let Q : Set ℂ := {z | ∀ i, z ≠ c i}
  -- onto the closed disc, then out of the holes
  let clamp : ℂ → ℂ := fun z => (R / max R ‖z‖) • z
  let shift : ℂ → ℂ := fun z => ∑ i, max 0 (1 / ‖z - c i‖ - 1) • (z - c i)
  have hclamp : ∀ z, ‖z‖ ≤ R → clamp z = z := fun z hz => by
    simp only [clamp, max_eq_left hz, div_self hR0.ne', one_smul]
  have hclampn : ∀ z, ‖clamp z‖ ≤ R ∧ (R < ‖z‖ → ‖clamp z‖ = R) := fun z => by
    have h : ‖clamp z‖ = R / max R ‖z‖ * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine ⟨?_, fun hz => ?_⟩ <;> rw [h]
    · rw [div_mul_eq_mul_div, div_le_iff₀ (lt_max_of_lt_left hR0)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR0.le
    · rw [max_eq_right hz.le, div_mul_cancel₀ _ (hR0.trans hz).ne']
  have hseg : ∀ z ∈ Q, ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • clamp z ∈ Q := fun z hz t => by
    rcases le_or_gt ‖z‖ R with h | h
    · rw [hclamp z h, ← add_smul, sub_add_cancel, one_smul]
      exact hz
    · intro i e
      have h1 := congrArg norm e
      rw [show (1 - (t : ℝ)) • z + (t : ℝ) • clamp z = (1 - (t : ℝ) + t * (R / max R ‖z‖)) • z by
          simp only [clamp, smul_smul, add_smul],
        max_eq_right h.le, norm_smul, Real.norm_of_nonneg (by
          have := t.2.2; have := div_nonneg hR0.le (norm_nonneg z)
          nlinarith [t.2.1]),
        add_mul, mul_assoc, div_mul_cancel₀ _ (hR0.trans h).ne'] at h1
      nlinarith [hcn i, t.2.1, t.2.2]
  have hclampQ : ∀ z ∈ Q, clamp z ∈ Q := fun z hz => by simpa using hseg z hz 1
  -- the shift sees one centre at most
  have hshift : ∀ z i, ‖z - c i‖ < 1 → shift z = (1 / ‖z - c i‖ - 1) • (z - c i) ∨ z = c i :=
    fun z i hi => by
    rcases eq_or_ne z (c i) with h | h
    · exact Or.inr h
    refine Or.inl ((Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_)
    · have h2 : 1 ≤ ‖z - c j‖ := by
        linarith [hsep hj, norm_sub_le_norm_sub_add_norm_sub (c j) z (c i), norm_sub_rev z (c j)]
      rw [max_eq_left, zero_smul]
      rw [sub_nonpos, div_le_one (one_pos.trans_le h2)]
      exact h2
    · rw [max_eq_right]
      rw [sub_nonneg, le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 h))]
      linarith
  have hfix : ∀ z, (∀ i, 1 ≤ ‖z - c i‖) → shift z = 0 := fun z hz =>
    Finset.sum_eq_zero fun i _ => by
      rw [max_eq_left, zero_smul]
      rw [sub_nonpos, div_le_one (one_pos.trans_le (hz i))]
      exact hz i
  have hpush : ∀ z ∈ Q, ‖z‖ ≤ R → ∀ t : I, z + (t : ℝ) • shift z ∈ Q ∧
      z + shift z ∈ discWithHoles g := by
    intro z hz hzR t
    by_cases hall : ∀ i, 1 ≤ ‖z - c i‖
    · rw [hfix z hall, smul_zero, add_zero]
      exact ⟨hz, hmem.2 ⟨hzR, hall⟩⟩
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hs := (hshift z i hi).resolve_right (hz i)
    set ρ := ‖z - c i‖ with hρ
    have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 (hz i))
    have hn : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        ‖(z + s • shift z) - c i‖ = ρ + s * (1 - ρ) := fun s h0 h1 => by
      rw [hs, show z + s • (1 / ρ - 1) • (z - c i) - c i = (1 + s * (1 / ρ - 1)) • (z - c i) by
        rw [add_smul, one_smul, smul_smul]; abel, norm_smul, ← hρ,
        Real.norm_of_nonneg (by
          have : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ0]; linarith
          nlinarith)]
      field_simp
    have hother : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ j, j ≠ i →
        1 ≤ ‖(z + s • shift z) - c j‖ := fun s h0 h1 j hj => by
      have := hn s h0 h1
      have := norm_sub_le_norm_sub_add_norm_sub (c j) (z + s • shift z) (c i)
      rw [norm_sub_rev (c j) (z + s • shift z)] at this
      nlinarith [hsep hj]
    refine ⟨fun j e => ?_, hmem.2 ⟨?_, fun j => ?_⟩⟩
    · rcases eq_or_ne j i with rfl | hj
      · have := hn t t.2.1 t.2.2
        rw [e, sub_self, norm_zero] at this
        nlinarith [t.2.1]
      · have := hother t t.2.1 t.2.2 j hj
        rw [e, sub_self, norm_zero] at this
        linarith
    · have h := hn 1 zero_le_one le_rfl
      rw [one_smul] at h
      linarith [norm_le_norm_add_norm_sub' (z + shift z) (c i), hcn i]
    · rcases eq_or_ne j i with rfl | hj
      · have h := hn 1 zero_le_one le_rfl
        rw [one_smul] at h
        linarith
      · simpa using hother 1 zero_le_one le_rfl j hj
  have hDQ : discWithHoles g ⊆ Q := fun w hw i e => by
    have := (hmem.1 hw).2 i
    rw [e, sub_self, norm_zero] at this
    linarith
  have hclampc : Continuous clamp :=
    (continuous_const.div (continuous_const.max continuous_norm)
      fun z => (lt_max_of_lt_left hR0).ne').smul continuous_id
  have hshiftc : Continuous fun w : Q => shift w := by
    refine continuous_finsetSum _ fun i _ => Continuous.smul (f := fun w : Q =>
      max (0 : ℝ) (1 / ‖(w : ℂ) - c i‖ - 1)) (g := fun w : Q => (w : ℂ) - c i) ?_
      (continuous_subtype_val.sub continuous_const)
    have hd : Continuous fun w : Q => ‖(w : ℂ) - c i‖ :=
      (continuous_subtype_val.sub continuous_const).norm
    exact continuous_const.max ((continuous_const.div hd
      fun w => norm_ne_zero_iff.2 (sub_ne_zero.2 (w.2 i))).sub continuous_const)
  let κ : C(Q, Q) := ⟨fun w => ⟨clamp w, hclampQ w w.2⟩,
    (hclampc.comp continuous_subtype_val).subtype_mk _⟩
  let r : C(Q, discWithHoles g) := ⟨fun w => ⟨clamp w + shift (clamp w),
      (hpush _ (hclampQ w w.2) (hclampn w).1 0).2⟩,
    ((continuous_subtype_val.add hshiftc).comp κ.continuous).subtype_mk _⟩
  let ι : C(discWithHoles g, Q) := ⟨inclusion hDQ, continuous_inclusion hDQ⟩
  have hrι : r.comp ι = ContinuousMap.id _ := ContinuousMap.ext fun w => Subtype.ext <| by
    show clamp w.1 + shift (clamp w.1) = w.1
    rw [hclamp _ (hmem.1 w.2).1, hfix _ (hmem.1 w.2).2, add_zero]
  let H₁ : C(I × Q, Q) := ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : ℂ) + (p.1 : ℝ) • clamp p.2,
    hseg _ p.2.2 p.1⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let H₂ : C(I × Q, Q) := ⟨fun p => ⟨clamp p.2 + (p.1 : ℝ) • shift (clamp p.2),
    (hpush _ (hclampQ p.2 p.2.2) (hclampn p.2).1 p.1).1⟩, Continuous.subtype_mk
      ((hclampc.comp (by fun_prop)).add ((continuous_subtype_val.comp continuous_fst).smul
        ((hshiftc.comp κ.continuous).comp continuous_snd))) _⟩
  have hιr : (ι.comp r).Homotopic (ContinuousMap.id Q) := by
    refine ContinuousMap.Homotopic.symm
      (ContinuousMap.Homotopic.trans (g := κ) ⟨⟨H₁, fun w => ?_, fun w => ?_⟩⟩
        ⟨⟨H₂, fun w => ?_, fun w => ?_⟩⟩) <;> refine Subtype.ext ?_
    · simp [H₁]
    · simp [H₁, κ]
    · simp [H₂, κ]
    · simp [H₂, ι, r]
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun z => z / 3 - 1
      invFun := fun z => 3 * (z + 1)
      left_inv := fun z => by ring
      right_inv := fun z => by ring }
  have he : ∀ z, z ∈ Q ↔ e z ∈ AxisPunctures.complement g := fun z => by
    refine forall_congr' fun i => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · show z / 3 - 1 = _
      rw [h]; simp [c]
    · rw [← e.symm_apply_apply z, h]
      simp [e, c]
  exact ⟨(⟨ι, r, by rw [hrι], hιr⟩ : ContinuousMap.HomotopyEquiv _ _).trans
    (e.subtype he).toHomotopyEquiv⟩

/-- The fundamental group of a handlebody of genus `g` is free on `g` generators. -/
theorem IsHandlebody.nonempty_mulEquiv_freeGroup {g : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsHandlebody g X) (x : X) :
    Nonempty (FreeGroup (Fin g) ≃* FundamentalGroup X x) := by
  obtain ⟨φ⟩ := h
  obtain ⟨ψ⟩ := nonempty_homotopyEquiv_discWithHoles g
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  obtain ⟨u⟩ := ContractibleSpace.hequiv_unit' (X := Icc (0 : ℝ) 1)
  let E : ContinuousMap.HomotopyEquiv X (AxisPunctures.complement g) :=
    ((φ.trans (Homeomorph.Set.prod (discWithHoles g) (Icc 0 1))).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl _).prodCongr u)).trans
      ((Homeomorph.prodPUnit _).toHomotopyEquiv.trans ψ)
  have hpc : IsPathConnected (AxisPunctures.complement g) := by
    rw [show AxisPunctures.complement g = (range fun k : Fin g => ((k : ℕ) : ℂ))ᶜ by
      ext z; simp [AxisPunctures.complement, eq_comm]]
    exact (countable_range _).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have := isPathConnected_iff_pathConnectedSpace.1 hpc
  have hbij : Function.Bijective (FundamentalGroup.map E.toFun x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.map_bijective _ _
  exact ⟨((MulEquiv.ofBijective _ (AxisPunctures.bijective_lift_lasso g)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ (E.toFun x))).trans
    (MulEquiv.ofBijective _ hbij).symm⟩

end Canon

end
