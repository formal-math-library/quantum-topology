/-
The fusion rule with the box for blocks at three points of genus zero.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxLowest
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.RotatedModule
import Canon.Lemmas.ConformalBlock.Integrable.SlModule

/-!
# The fusion rule with the box

A rotation by an invertible function with a zero at the first point and a pole at the second
carries the block of a weight and its sum with the box to every other one, so at three points of
genus zero one of which is the box the blocks form a line when the weights differ by a weight of
the vector representation and there are none otherwise.

## Main results

* `FarTopology.ConformalBlocks.slVacua_ne_bot_of_add_boxShift`: the blocks.
* `FarTopology.ConformalBlocks.finrank_slVacua_box`: the fusion rule.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent QuantumGroup

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {n K : ℕ} {hN : 2 ≤ n + 2} {k : Fin (n + 2)}
  {w : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}} {s : LaurentSeries ℂ}

/-- A pair of coroot vectors acts on a highest vector by the difference of coordinates. -/
theorem op_singleSubSingle_highest (a b : Fin (n + 2)) :
    op (slRep hN w) 1 (singleSubSingle a b (1 : ℂ)) (slHighestVector hN w) =
      ((weightCoords (n := n) w.1 a : ℂ) - (weightCoords (n := n) w.1 b : ℂ)) •
        slHighestVector hN w := by
  let T : sl (Fin (n + 2)) ℂ →ₗ[ℂ] slModule hN w :=
    LinearMap.applyₗ (slHighestVector hN w) ∘ₗ (constRep (slRep hN w)).toLinearMap
  set l : Fin (n + 2) → ℂ := fun a => (weightCoords (n := n) w.1 a : ℂ)
  have h : singleSubSingle a b (1 : ℂ) ∈
      LinearMap.eqLocus T ((diagonalForm l).smulRight (slHighestVector hN w)) := by
    refine diagonalPart_le_span_coroot.trans (Submodule.span_le.2 ?_)
      (singleSubSingle_mem_diagonalPart a b)
    rintro _ ⟨i, rfl⟩
    refine ((slRep_highest w).2.2.2 i).trans ?_
    rw [LinearMap.smulRight_apply, diagonalForm_singleSubSingle]
    have hi : ((coordsWeight (weightCoords (n := n) w.1) i : ℤ) : ℂ) = (w.1 i : ℂ) :=
      congrArg _ (congrFun (coordsWeight_weightCoords (n := n) w.1) i)
    simp only [l, ← hi, coordsWeight, Int.cast_sub]
  refine h.trans ?_
  rw [LinearMap.smulRight_apply, diagonalForm_singleSubSingle]

/-- **A map onto a rotated module** from a vector of highest weight. -/
theorem exists_hom_rotate (hs : s ≠ 0) {z : slModule hN w} (hz : z ≠ 0)
    (hpos : ∀ f, VanishesBelow 1 f → ∀ x, op ((slRep hN w).rotate k hs) f x z = 0)
    (hup : ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      op ((slRep hN w).rotate k hs) 1 (single a b h (1 : ℂ)) z = 0)
    (w' : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (hwt : ∀ i : Fin (n + 1), op ((slRep hN w).rotate k hs) 1
      (singleSubSingle i.castSucc i.succ (1 : ℂ)) z = (w'.1 i : ℂ) • z) :
    ∃ G : slModule hN w' →ₗ[ℂ] slModule hN w, Function.Surjective G ∧
      ∀ f x m, G (op (slRep hN w') f x m) = op ((slRep hN w).rotate k hs) f x (G m) := by
  obtain ⟨G, hGv, hG⟩ := exists_hom_of_highest hN ((slRep hN w).rotate k hs)
    (exists_pow_rootLoop_rotate hs (isSmoothModule_slRep hN w)
      (slRep_rootLoop_pow_apply_eq_zero hN w)) w' hpos hup hwt
  refine ⟨G, LinearMap.range_eq_top.1 (slRep_eq_top_of_ne_zero hz _ ⟨_, hGv⟩ fun f x m hm =>
    rotate_stable (k := k) hs ?_ f x hm), hG⟩
  rintro f x _ ⟨m, rfl⟩
  exact ⟨op (slRep hN w') f x m, hG f x m⟩

/-- **At a simple zero** the weight rotates. -/
theorem exists_hom_rotate_zero (hs : HasOrder 1 s)
    (w' : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (hw' : w'.1 = rotateWeight K k w.1) :
    ∃ G : slModule hN w' →ₗ[ℂ] slModule hN w, Function.Surjective G ∧
      ∀ f x m, G (op (slRep hN w') f x m) = op ((slRep hN w).rotate k hs.ne_zero) f x (G m) := by
  obtain ⟨hv, hpos, hup, -⟩ := slRep_highest (hN := hN) w
  refine exists_hom_rotate hs.ne_zero hv (fun f hf x => op_rotate_eq_zero hs (Or.inr (Or.inr rfl))
    hpos (fun a b h _ hd => hup a b h ?_) hf x) (fun a b h hab => ?_) w' fun i => ?_
  · simp only [cutDegree] at hd
    split_ifs at hd with h1 h2
    · omega
    · omega
    · exact lt_of_lt_of_le (not_le.1 h1) (by assumption)
    · omega
  · rw [op_rotate_single]
    have hv' := hs.vanishesBelow_mul_zpow (a := 0) (f := 1)
      (fun m hm => by simp [HahnSeries.coeff_one, hm.ne])
      (cutDegree k (a + k) - cutDegree k (b + k))
    by_cases h1 : (a : ℕ) + k < n + 2 <;> by_cases h2 : (b : ℕ) + k < n + 2
    · rw [op_eq_coeff_zero_smul _ hpos (hv'.mono (by simp [cutDegree, le_add_iff_val, h1, h2])),
        hup _ _ _ (by rw [Fin.lt_def, Fin.val_add_eq_ite, Fin.val_add_eq_ite]; split_ifs <;> omega),
        smul_zero]
    · exact hpos _ (hv'.mono (by simp [cutDegree, le_add_iff_val, h1, h2])) _
    · exact absurd hab (by rw [Fin.lt_def]; omega)
    · rw [op_eq_coeff_zero_smul _ hpos (hv'.mono (by simp [cutDegree, le_add_iff_val, h1, h2])),
        hup _ _ _ (by rw [Fin.lt_def, Fin.val_add_eq_ite, Fin.val_add_eq_ite]; split_ifs <;> omega),
        smul_zero]
  · rw [op_rotate_coroot, LinearMap.add_apply, op_singleSubSingle_highest, LinearMap.smul_apply,
      Module.End.one_apply, ← add_smul, hs.logResidue (fun m hm => by
        simp [HahnSeries.coeff_one, hm.ne]), hw']
    simp [rotateWeight, coordsWeight]
    congr 1
    ring

/-- **At a simple pole** there is some weight. -/
theorem exists_hom_rotate_pole (hs : HasOrder (-1) s) :
    ∃ (w' : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
      (G : slModule hN w' →ₗ[ℂ] slModule hN w), Function.Surjective G ∧
      ∀ f x m, G (op (slRep hN w') f x m) = op ((slRep hN w).rotate k hs.ne_zero) f x (G m) := by
  obtain ⟨V, u, -, -, huV, hu, -, hkill, hlow, -⟩ := exists_lowest_slRep (hN := hN) w
  obtain ⟨w', G, hG, hne⟩ := exists_hom_of_kill hN ((slRep hN w).rotate k hs.ne_zero)
    (exists_pow_rootLoop_rotate hs.ne_zero (isSmoothModule_slRep hN w)
      (slRep_rootLoop_pow_apply_eq_zero hN w)) (z := u)
    (fun f hf x => op_rotate_eq_zero hs (Or.inl rfl) (hkill u huV) (fun a b h _ hd => hlow a b h (by
      simp only [cutDegree] at hd
      split_ifs at hd with h1 h2
      · omega
      · exact lt_of_lt_of_le (not_le.1 h2) h1
      · omega
      · omega)) hf x)
    (F := LinearMap.id) (by simpa using hu)
  obtain ⟨m, hm⟩ : ∃ m, G m ≠ 0 := by
    by_contra hall
    exact hne (LinearMap.ext fun m => by simpa using not_exists.1 hall m)
  refine ⟨w', G, LinearMap.range_eq_top.1 (slRep_eq_top_of_ne_zero hm _ ⟨m, rfl⟩ fun f x y hy =>
    rotate_stable (k := k) hs.ne_zero ?_ f x hy), hG⟩
  rintro f x _ ⟨y, rfl⟩
  exact ⟨op (slRep hN w') f x y, hG f x y⟩

/-- **At a unit** the box stays. -/
theorem exists_hom_rotate_box (hs : HasOrder 0 s) (hw : w.1 = boxShift (n + 2) 0) :
    ∃ G : slModule hN w →ₗ[ℂ] slModule hN w, Function.Surjective G ∧
      ∀ f x m, G (op (slRep hN w) f x m) = op ((slRep hN w).rotate k hs.ne_zero) f x (G m) := by
  obtain ⟨ε, hε0, hεpos, hεX⟩ := exists_box_slRep (hN := hN) hw
  have hεk : ε k ≠ 0 := fun h => by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hε0] at h
      exact (slRep_highest (hN := hN) w).1 h
    have h1 := hεX (single 0 k hk.symm (1 : ℂ)) k
    rw [h, map_zero, Finset.sum_eq_single 0 (fun a _ ha => by simp [ha.symm])
      (fun h' => absurd (Finset.mem_univ _) h')] at h1
    rw [hε0] at h1
    refine (slRep_highest (hN := hN) w).1 ?_
    simpa using h1.symm
  refine exists_hom_rotate hs.ne_zero hεk (fun f hf x => op_rotate_eq_zero hs (Or.inr (Or.inl rfl))
    (hεpos k) (fun a b h he => absurd rfl he) hf x) (fun a b h hab => ?_) w fun i => ?_
  · rw [op_rotate_single, op_eq_coeff_zero_smul _ (hεpos k)
      ((hs.vanishesBelow_mul_zpow HasOrder.one.1 _).mono (by simp)),
      hεX, Finset.sum_eq_zero fun l _ => ?_, smul_zero]
    simp only [val_single, Matrix.single_apply]
    rw [if_neg fun hl => (show b ≠ 0 from fun hb => absurd hab (by simp [hb]))
      (add_right_cancel (hl.2.trans (zero_add k).symm)), zero_smul]
  · rw [op_rotate_coroot, LinearMap.add_apply, hs.logResidue HasOrder.one.1, hεX,
      Finset.sum_eq_single k (fun l _ hl => by
        rw [singleSubSingle_mem_diagonalPart _ _ l k hl, zero_smul])
      (fun h => absurd (Finset.mem_univ k) h), hw, boxShift_cast]
    simp [Matrix.single_apply]

/-- **At a unit** the vacuum stays. -/
theorem exists_hom_rotate_vacuum (hs : HasOrder 0 s) (hw : w.1 = 0) :
    ∃ G : slModule hN w →ₗ[ℂ] slModule hN w, Function.Surjective G ∧
      ∀ f x m, G (op (slRep hN w) f x m) = op ((slRep hN w).rotate k hs.ne_zero) f x (G m) := by
  obtain ⟨hv, hpos, -, -⟩ := slRep_highest (hN := hN) w
  have h0 := slRep_apply_eq_zero_of_weight_zero hN w hw
  refine exists_hom_rotate hs.ne_zero hv (fun f hf x => op_rotate_eq_zero hs (Or.inr (Or.inl rfl))
    hpos (fun a b h he => absurd rfl he) hf x) (fun a b h hab => ?_) w fun i => ?_
  · rw [op_rotate_single]
    exact h0 _ (by simpa using (hs.vanishesBelow_mul_zpow HasOrder.one.1
      (cutDegree k (a + k) - cutDegree k (b + k)))) _
  · rw [op_rotate_coroot, LinearMap.add_apply, hs.logResidue HasOrder.one.1,
      h0 1 HasOrder.one.1, hw]
    simp

variable (hN)
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- A block of rotated modules gives one of the modules mapped onto them. -/
theorem slVacua_ne_bot_of_rotate (P : InsertionData X (Option (Option Unit))) (k : Fin (n + 2))
    {lab lab' : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}}
    {t : Option (Option Unit) → LaurentSeries ℂ} (ht : t ∈ P.expansions)
    (ht' : (fun i => (t i)⁻¹) ∈ P.expansions) (ht0 : ∀ i, t i ≠ 0)
    (h : slVacua hN P lab ≠ ⊥)
    (hG : ∀ j, ∃ G : slModule hN (lab' j) →ₗ[ℂ] slModule hN (lab j), Function.Surjective G ∧
      ∀ f x m, G (op (slRep hN (lab' j)) f x m) =
        op ((slRep hN (lab j)).rotate k (ht0 j)) f x (G m)) :
    slVacua hN P lab' ≠ ⊥ := by
  obtain ⟨φ, hφ, hne⟩ := (Submodule.ne_bot_iff _).1 h
  choose G hsurj hG using hG
  obtain ⟨ψ, hψ, hψv⟩ := exists_conformalBlocks_pullback (fun j => slRep hN (lab' j))
    (fun j => (slRep hN (lab j)).rotate k (ht0 j)) G hG
    (mem_conformalBlocks_rotate k P (fun j => slRep hN (lab j)) ht ht' ht0 hφ)
  refine (Submodule.ne_bot_iff _).2 ⟨ψ, hψ, fun h0 => hne (threePointForm_injective ?_)⟩
  rw [map_zero]
  refine LinearMap.ext fun m => LinearMap.ext₂ fun a w => ?_
  obtain ⟨m, rfl⟩ := hsurj none m
  obtain ⟨a, rfl⟩ := hsurj (some none) a
  obtain ⟨w, rfl⟩ := hsurj (some (some ())) w
  rw [← hψv, h0, map_zero]
  rfl

/-- **A block for every allowed pair of weights.** -/
theorem slVacua_ne_bot_of_add_boxShift (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (P : InsertionData X (Option (Option Unit)))
    (lab : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (hc : (lab (some (some ()))).1 = boxShift (n + 2) 0) (k : Fin (n + 2))
    (hν : dualWeight (lab (some none)).1 = (lab none).1 + boxShift (n + 2) k) :
    slVacua hN P lab ≠ ⊥ := by
  obtain ⟨t, ht, ht', ht0, htp, htp1, htz, htz1, htu⟩ :=
    P.exists_simpleZero_simplePole hX (j := some none) (k := none) (by simp)
  have hu : HasOrder 0 (t (some (some ()))) := htu _ (by simp) (by simp)
  let ν : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} :=
    ⟨_, dual_mem_levelWeights (lab (some none))⟩
  let μ' : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} :=
    ⟨_, rotateWeight_mem k (lab none)⟩
  let ν' : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} := ⟨_, rotateWeight_mem k ν⟩
  have hν' : (ν'.1 : Fin (n + 2 - 1) → ℤ) = μ'.1 + boxShift (n + 2) 0 := by
    have h := rotateWeight_add_boxShift (K := K) k k (lab none).1
    rw [sub_self] at h
    exact (congrArg (rotateWeight K k) hν).trans h
  have hdd : ∀ v : Fin (n + 2 - 1) → ℤ, dualWeight (dualWeight v) = v := fun v => by
    funext i
    simp [dualWeight]
  let zero' : {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} :=
    ⟨0, zero_mem_levelWeights⟩
  let lab₀ : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}
    | none => μ'
    | some none => ⟨dualWeight ν'.1, dual_mem_levelWeights ν'⟩
    | some (some ()) => lab (some (some ()))
  let lab₁ : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}
    | none => ν'
    | some none => ⟨dualWeight ν'.1, dual_mem_levelWeights ν'⟩
    | some (some ()) => zero'
  obtain ⟨w, G₁, hG₁, hG₁'⟩ := exists_hom_rotate_pole (hN := hN) (k := -k)
    (w := lab₀ (some none)) (s := t (some none)) ⟨htp, htp1⟩
  let lab₂ : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}
    | none => ν
    | some none => w
    | some (some ()) => zero'
  have hw : w = lab (some none) := by
    have h := (slVacua_ne_bot_iff_of_weight_zero hN hX P lab₂ rfl).1
      (slVacua_ne_bot_of_rotate hN P (-k) (lab' := lab₂) ht ht' ht0
        ((slVacua_ne_bot_iff_of_weight_zero hN hX P lab₁ rfl).2 (hdd ν'.1).symm) fun j =>
          match j with
          | none => exists_hom_rotate_zero ⟨htz, htz1⟩ ν
              (rotateWeight_neg_rotateWeight k ν.1).symm
          | some none => ⟨G₁, hG₁, hG₁'⟩
          | some (some ()) => exists_hom_rotate_vacuum hu rfl)
    exact Subtype.ext (by rw [← hdd w.1, ← show ν.1 = dualWeight w.1 from h]; exact hdd _)
  subst hw
  exact slVacua_ne_bot_of_rotate hN P (-k) (lab' := lab) ht ht' ht0
    (slVacua_ne_bot_of_add_box hN hX P lab₀ hc ((hdd ν'.1).trans hν')) fun j =>
      match j with
      | none => exists_hom_rotate_zero ⟨htz, htz1⟩ (lab none)
          (rotateWeight_neg_rotateWeight k (lab none).1).symm
      | some none => ⟨G₁, hG₁, hG₁'⟩
      | some (some ()) => exists_hom_rotate_box hu hc

/-- **The fusion rule with the box**: at three points of genus zero, the last labelled by the box,
the blocks form a line when the dual of the second weight is the first plus a weight of the vector
representation, and there are none otherwise. -/
theorem finrank_slVacua_box (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (P : InsertionData X (Option (Option Unit)))
    (lab : Option (Option Unit) → {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K})
    (hc : (lab (some (some ()))).1 = boxShift (n + 2) 0)
    [Decidable (∃ k, dualWeight (lab (some none)).1 = (lab none).1 + boxShift (n + 2) k)] :
    Module.finrank ℂ (slVacua hN P lab) =
      if ∃ k, dualWeight (lab (some none)).1 = (lab none).1 + boxShift (n + 2) k then 1 else 0 := by
  obtain ⟨hle, hbot⟩ := finrank_slVacua_box_le (hN := hN) hX P lab hc
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have : FiniteDimensional ℂ (slVacua hN P lab) := finiteDimensional_slVacua hN P lab
    have hne := slVacua_ne_bot_of_add_boxShift hN hX P lab hc k hk
    have hpos : Module.finrank ℂ (slVacua hN P lab) ≠ 0 := fun h0 =>
      hne (Submodule.finrank_eq_zero.1 h0)
    omega
  · rw [hbot (not_exists.1 h), finrank_bot]

end FarTopology.ConformalBlocks

end
