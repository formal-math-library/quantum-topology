/-
The product structure of a slab of a tetrahedron, by chains of faces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SlabWeights

/-!
# The level and the height in a slab of a tetrahedron

A height on a tetrahedron is given by its values at the corners, none of them within one quarter
of zero.  The slab of heights up to one quarter is a polytope, and a point of it is a combination
of the centres of a chain of faces.  Forgetting the bottom and the top in each face gives a chain
with centres at height zero, so a point gets a level at height zero; with the height this
determines the point, as the bottom or top takes the weights from the large faces down.

## Main results

* `LowDimensionalTopology.Tower.LevelSlab.bijOn_slabMap`: **the slab is the middle times an interval**.
* `LowDimensionalTopology.Tower.LevelSlab.slabMap_eq_zero_iff`: the level stays in the faces.
* `LowDimensionalTopology.Tower.LevelSlab.hasPiecesOn_slabMap`, `exists_inverse`: pieces both ways.
-/

open Set Function NormalSurfaces NormalSurfaces.Retriangulate LowDimensionalTopology.Tower.Bundle

noncomputable section

namespace LowDimensionalTopology.Tower.LevelSlab

variable {h : Fin 4 → ℝ} (hh : ∀ a, 1 / 4 < |h a|)

include hh in
/-- Every level and height is taken. -/
theorem exists_weights {p : Fin 4 → ℝ} (hp : p ∈ middle h) {r : ℝ} (hr : |r| ≤ 1 / 4) :
    ∃ l ∈ flags (cutSides (cuts h)), weightMap h l = (p, r) := by
  classical
  have hM := isCornerModel hh
  obtain ⟨l₀, hl₀, hl₀p⟩ := hM.exists_flag (y := p)
    ((setOf_forms h).symm.subset (middle_subset_slab h hp)).1
    ((setOf_forms h).symm.subset (middle_subset_slab h hp)).2
  have hh0 : (weightMap h l₀).2 = 0 := by rw [← height_flagPoint hh hl₀, hl₀p, hp.2]
  -- the chain of a point of the middle is plain
  have hplain : ∀ T, l₀ T ≠ 0 → plainPart T = T := by
    obtain ⟨i, hi⟩ := exists_side hh hl₀
    rw [weightMap_snd hi, mul_eq_zero, or_iff_right (by split_ifs <;> norm_num)] at hh0
    refine fun T hT => Finset.filter_eq_self.2 ?_
    rintro (a | b) hb
    · rfl
    rcases eq_or_ne b i with rfl | hbi
    · exact absurd ((Finset.sum_eq_zero_iff_of_nonneg fun S _ => hl₀.1 S).1 hh0 T
        (by simpa using hb)) hT
    · exact absurd hb (by rw [show b = !i by cases b <;> cases i <;> simp_all]; exact hi T hT)
  -- the side takes the weights from the large faces down
  let a : ℝ → Finset (Fin 4 ⊕ Bool) → ℝ := fun τ T =>
    min (l₀ T) (max 0 (τ - ∑ U with T ⊂ U, l₀ U))
  obtain ⟨τ, -, hτ⟩ : ∃ τ ∈ Icc (0 : ℝ) 1, ∑ T, a τ T = 4 * |r| := by
    refine intermediate_value_Icc zero_le_one
      (show Continuous fun τ => ∑ T, a τ T by fun_prop).continuousOn ⟨?_, ?_⟩
    · refine (Finset.sum_eq_zero fun T _ => ?_).trans_le (by positivity)
      have := Finset.sum_nonneg fun U (_ : U ∈ Finset.univ.filter (T ⊂ ·)) => hl₀.1 U
      simp only [a]
      rw [max_eq_left (by linarith), min_eq_right (hl₀.1 T)]
    · refine (show 4 * |r| ≤ 1 by linarith).trans_eq (hl₀.2.1.symm.trans ?_)
      refine Finset.sum_congr rfl fun T _ => ?_
      have : l₀ T + ∑ U with T ⊂ U, l₀ U ≤ 1 := by
        rw [← hl₀.2.1, ← Finset.sum_insert (show T ∉ _ by simp)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun U _ _ => hl₀.1 U
      exact (min_eq_left ((by linarith : l₀ T ≤ _).trans (le_max_right _ _))).symm
  set i : Bool := decide (0 ≤ r)
  have ha0 : ∀ T, 0 ≤ a τ T := fun T => le_min (hl₀.1 T) (le_max_left _ _)
  have hal : ∀ T, a τ T ≤ l₀ T := fun T => min_le_left _ _
  have hne : ∀ {T}, a τ T ≠ 0 → l₀ T ≠ 0 := fun {T} hT e =>
    hT (le_antisymm ((hal T).trans_eq e) (ha0 T))
  have hstair : ∀ {T U}, a τ T ≠ 0 → T ⊂ U → a τ U = l₀ U := by
    intro T U hT hTU
    have h1 : ∑ V with T ⊂ V, l₀ V < τ := by
      by_contra! hle
      exact hT (by simp [a, max_eq_left (sub_nonpos.2 hle), hl₀.1 T])
    have h2 : l₀ U + ∑ V with U ⊂ V, l₀ V ≤ ∑ V with T ⊂ V, l₀ V := by
      rw [← Finset.sum_insert (show U ∉ _ by simp)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun V hV => ?_) fun V _ _ => hl₀.1 V
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
      rcases hV with rfl | hV
      exacts [hTU, hTU.trans hV]
    exact min_eq_left ((by linarith : l₀ U ≤ _).trans (le_max_right _ _))
  let l : Finset (Fin 4 ⊕ Bool) → ℝ := ∑ T,
    (Pi.single T (l₀ T - a τ T) + Pi.single (insert (.inr i) T) (a τ T))
  have hsupp : ∀ {S}, l S ≠ 0 → (l₀ S ≠ 0 ∧ a τ S ≠ l₀ S) ∨
      ∃ T, a τ T ≠ 0 ∧ S = insert (.inr i) T := by
    intro S hS
    simp only [l, Finset.sum_apply, Pi.add_apply] at hS
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    by_cases h1 : S = insert (.inr i) T ∧ a τ T ≠ 0
    · exact .inr ⟨T, h1.2, h1.1⟩
    have h2 : (Pi.single (insert (.inr i) T) (a τ T) : Finset (Fin 4 ⊕ Bool) → ℝ) S = 0 := by
      rw [not_and, not_not] at h1
      by_cases h3 : S = insert (.inr i) T
      · simp [h1 h3]
      · simp [h3]
    rw [h2, add_zero] at hT
    obtain rfl : S = T := by_contra fun e => hT (by simp [e])
    rw [Pi.single_eq_same] at hT
    exact .inl ⟨fun e => hT (by linarith [hal S, ha0 S]), fun e => hT (by rw [e, sub_self])⟩
  refine ⟨l, ⟨fun S => ?_, ?_, fun S hS => ?_, fun S S' hS hS' => ?_⟩, ?_⟩
  · simp only [l, Finset.sum_apply, Pi.add_apply]
    refine Finset.sum_nonneg fun T _ => add_nonneg ?_ ?_ <;>
      simp [Pi.single_apply] <;> split_ifs <;> linarith [hal T, ha0 T]
  · simp only [l, Finset.sum_apply, Pi.add_apply]
    rw [Finset.sum_comm]
    simpa [Finset.sum_add_distrib] using hl₀.2.1
  · rcases hsupp hS with ⟨h1, -⟩ | ⟨T, hT, rfl⟩
    · exact hl₀.2.2.1 S h1
    · exact exists_face_insert hh (hl₀.2.2.1 T (hne hT)) (hplain T (hne hT)) i
  · have hmix : ∀ {S T}, l₀ S ≠ 0 → a τ S ≠ l₀ S → a τ T ≠ 0 → S ⊆ insert (.inr i) T := by
      intro S T h1 h2 hT
      rcases hl₀.2.2.2 S T h1 (hne hT) with hsub | hsub
      · exact hsub.trans (Finset.subset_insert _ _)
      · rcases eq_or_ssubset_of_subset hsub with rfl | hlt
        · exact Finset.subset_insert _ _
        · exact absurd (hstair hT hlt) h2
    rcases hsupp hS with ⟨h1, h2⟩ | ⟨T, hT, rfl⟩ <;>
      rcases hsupp hS' with ⟨h1', h2'⟩ | ⟨T', hT', rfl⟩
    · exact hl₀.2.2.2 S S' h1 h1'
    · exact .inl (hmix h1 h2 hT')
    · exact .inr (hmix h1' h2' hT)
    · exact (hl₀.2.2.2 T T' (hne hT) (hne hT')).imp (Finset.insert_subset_insert _)
        (Finset.insert_subset_insert _)
  · simp only [l, map_sum, map_add, weightMap, Fintype.linearCombination_apply_single]
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    constructor
    · dsimp only
      rw [← hl₀p, flagPoint]
      refine Finset.sum_congr rfl fun T _ => ?_
      rcases eq_or_ne (l₀ T) 0 with h0 | h0
      · simp [h0, le_antisymm ((hal T).trans_eq h0) (ha0 T)]
      · simp [plainPart_insert, hplain T h0, ← add_smul]
    · have hterm : ∀ T, (l₀ T - a τ T) * sideHeight T +
          a τ T * sideHeight (insert (.inr i) T) = (if i then 1 / 4 else -(1 / 4)) * a τ T := by
        intro T
        rcases eq_or_ne (l₀ T) 0 with h0 | h0
        · simp [h0, le_antisymm ((hal T).trans_eq h0) (ha0 T)]
        · have hb : ∀ b, .inr b ∉ T := fun b hb =>
            (mem_plainPart.1 ((hplain T h0).symm ▸ hb)).2 b rfl
          cases i <;> simp [sideHeight, hb] <;> ring
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [Finset.sum_congr rfl fun T _ => hterm T, ← Finset.mul_sum, hτ]
      rcases le_or_gt 0 r with h0 | h0
      · simp [i, h0, abs_of_nonneg h0]
      · simp [i, not_le.2 h0, abs_of_neg h0]

include hh in
/-- The flag of a point of the slab. -/
theorem exists_flag_slab {y : Fin 4 → ℝ} (hy : y ∈ slab h) :
    ∃ l ∈ flags (cutSides (cuts h)), flagPoint (cutSides (cuts h)) (cutPoint (cuts h)) l = y ∧
      slabMap h y = weightMap h l := by
  have hM := isCornerModel hh
  obtain ⟨l, hl, hly⟩ := hM.exists_flag ((setOf_forms h).symm.subset hy).1
    ((setOf_forms h).symm.subset hy).2
  exact ⟨l, hl, hly, by rw [slabMap, ← hly, hM.injOn_flagPoint.leftInvOn_invFunOn hl]⟩

include hh in
/-- The second value is the height. -/
theorem slabMap_snd {y : Fin 4 → ℝ} (hy : y ∈ slab h) : (slabMap h y).2 = height h y := by
  obtain ⟨l, hl, rfl, e⟩ := exists_flag_slab hh hy
  rw [e, height_flagPoint hh hl]

include hh in
/-- **The slab is the middle times an interval.** -/
theorem bijOn_slabMap :
    BijOn (slabMap h) (slab h) (middle h ×ˢ Icc (-(1 / 4)) (1 / 4)) := by
  have hM := isCornerModel hh
  refine ⟨fun y hy => ⟨?_, ?_⟩, fun y hy y' hy' he => ?_, ?_⟩
  · obtain ⟨l, hl, rfl, e⟩ := exists_flag_slab hh hy
    have hm := plain_mem_flags hl
    rw [e, weightMap_fst]
    have hmem := hM.bijOn_flagPoint.mapsTo hm
    rw [setOf_forms] at hmem
    refine ⟨hmem.1, ?_⟩
    rw [height_flagPoint hh hm, weightMap, Fintype.linearCombination_apply, Prod.snd_sum]
    refine Finset.sum_eq_zero fun T _ => ?_
    rcases eq_or_ne (∑ S with plainPart S = T, l S) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨S, rfl, -⟩ := plainWeights_ne_zero h0
      simp [sideHeight_plainPart]
  · rw [slabMap_snd hh hy]
    exact abs_le.1 hy.2
  · obtain ⟨l, hl, rfl, e⟩ := exists_flag_slab hh hy
    obtain ⟨l', hl', rfl, e'⟩ := exists_flag_slab hh hy'
    rw [injOn_weightMap hh hl hl' (by rw [← e, ← e', he])]
  · rintro ⟨p, r⟩ ⟨hp, hr⟩
    obtain ⟨l, hl, hlp⟩ := exists_weights hh hp (abs_le.2 hr)
    have hmem := hM.bijOn_flagPoint.mapsTo hl
    rw [setOf_forms] at hmem
    exact ⟨_, hmem, by rw [slabMap, hM.injOn_flagPoint.leftInvOn_invFunOn hl, hlp]⟩

include hh in
/-- A point of height zero is its own level. -/
theorem slabMap_of_middle {y : Fin 4 → ℝ} (hy : y ∈ middle h) : slabMap h y = (y, 0) := by
  have hys := middle_subset_slab h hy
  obtain ⟨l, hl, hly, e⟩ := exists_flag_slab hh hys
  have h0 : (weightMap h l).2 = 0 := by rw [← height_flagPoint hh hl, hly, hy.2]
  refine Prod.ext ?_ (e ▸ h0)
  rw [e]
  simp only
  rw [← hly, weightMap, Fintype.linearCombination_apply, Prod.fst_sum, flagPoint]
  obtain ⟨i, hi⟩ := exists_side hh hl
  rw [weightMap_snd hi, mul_eq_zero, or_iff_right (by split_ifs <;> norm_num)] at h0
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases eq_or_ne (l S) 0 with h1 | h1
  · simp [h1]
  rw [Prod.smul_fst]
  show l S • faceCentre _ _ (plainPart S) = _
  rw [show plainPart S = S from Finset.filter_eq_self.2 ?_]
  rintro (a | b) hb
  · rfl
  rcases eq_or_ne b i with rfl | hbi
  · exact absurd ((Finset.sum_eq_zero_iff_of_nonneg fun S _ => hl.1 S).1 h0 S
      (by simpa using hb)) h1
  · exact absurd hb (by rw [show b = !i by cases b <;> cases i <;> simp_all]; exact hi S h1)

include hh in
/-- The level is in the faces of its point, and in no others. -/
theorem slabMap_eq_zero_iff {y : Fin 4 → ℝ} (hy : y ∈ slab h) (a : Fin 4) :
    (slabMap h y).1 a = 0 ↔ y a = 0 := by
  have hM := isCornerModel hh
  obtain ⟨l, hl, rfl, e⟩ := exists_flag_slab hh hy
  rw [e, weightMap_fst]
  refine (hM.form_flagPoint_eq_zero (plain_mem_flags hl) (i := .inl a)).trans
    (Iff.trans ?_ (hM.form_flagPoint_eq_zero hl (i := .inl a)).symm)
  constructor
  · intro hT S hS
    refine plainPart_subset (hT (plainPart S) fun h0 => hS ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun S' _ => hl.1 S').1 h0 S (by simp)
  · intro hS T hT
    obtain ⟨S, rfl, h0⟩ := plainWeights_ne_zero hT
    exact mem_plainPart.2 ⟨hS S h0, by simp⟩

/-- The number of chains of faces. -/
def pieceBound : ℕ := 2 ^ 2 ^ 6

/-- The chains of faces of the slab. -/
def chains (h : Fin 4 → ℝ) : Set (Finset (Finset (Fin 4 ⊕ Bool))) :=
  {σ | (∀ S ∈ σ, ∃ j, S ⊆ cutSides (cuts h) j) ∧ ∀ S ∈ σ, ∀ S' ∈ σ, S ⊆ S' ∨ S' ⊆ S}

/-- Weights on chains are weights on the sets of a family. -/
theorem trianglesSpace_chains : trianglesSpace (chains h) = flags (cutSides (cuts h)) := by
  classical
  ext l
  constructor
  · intro hl
    obtain ⟨σ, hσ, h1, h2, h3⟩ := mem_iUnion₂.1 hl
    have hmem : ∀ S, l S ≠ 0 → S ∈ σ := fun S hS => by_contra fun hn => hS (h3 S hn)
    exact ⟨h1, h2, fun S hS => hσ.1 S (hmem S hS),
      fun S S' hS hS' => hσ.2 S (hmem S hS) S' (hmem S' hS')⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine mem_iUnion₂.2 ⟨Finset.univ.filter fun S => l S ≠ 0,
      ⟨fun S hS => h3 S (by simpa using hS),
      fun S hS S' hS' => h4 S S' (by simpa using hS) (by simpa using hS')⟩, h1, h2,
      fun S hS => by simpa using hS⟩

/-- There are boundedly many chains. -/
theorem ncard_chains_le : (chains h).ncard ≤ pieceBound := by
  classical
  refine (ncard_le_card (s := chains h)).trans ?_
  simp [pieceBound]

include hh in
/-- The level and height have a piece for each chain and are continuous. -/
theorem hasPiecesOn_slabMap :
    HasPiecesOn pieceBound (slabMap h) (slab h) ∧ ContinuousOn (slabMap h) (slab h) := by
  have hM := isCornerModel hh
  let L : (Finset (Fin 4 ⊕ Bool) → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    Fintype.linearCombination ℝ (faceCentre (cutSides (cuts h)) (cutPoint (cuts h)))
  have hLe : ∀ l, L l = flagPoint (cutSides (cuts h)) (cutPoint (cuts h)) l := fun l =>
    Fintype.linearCombination_apply ℝ _ l
  have himg : L '' trianglesSpace (chains h) = slab h := by
    rw [trianglesSpace_chains, funext hLe, hM.bijOn_flagPoint.image_eq, setOf_forms]
  have hg : LeftInvOn (invFunOn (flagPoint (cutSides (cuts h)) (cutPoint (cuts h)))
      (flags (cutSides (cuts h)))) L (trianglesSpace (chains h)) := by
    rw [trianglesSpace_chains, funext hLe]
    exact hM.injOn_flagPoint.leftInvOn_invFunOn
  refine ⟨?_, ?_⟩
  · have h1 := (hasPiecesOn_leftInverse L.toAffineMap hg).mono ncard_chains_le
    rw [LinearMap.coe_toAffineMap, himg] at h1
    have h2 := (hasPiecesOn_affine (weightMap h).toAffineMap univ).comp h1 (mapsTo_univ _ _)
    rw [Nat.one_mul, LinearMap.coe_toAffineMap] at h2
    exact h2
  · have h1 := continuousOn_leftInverse L.continuous_of_finiteDimensional hg
    rw [himg] at h1
    exact (weightMap h).continuous_of_finiteDimensional.comp_continuousOn h1

include hh in
/-- The inverse has a piece for each chain and is continuous. -/
theorem exists_inverse :
    ∃ g : (Fin 4 → ℝ) × ℝ → Fin 4 → ℝ,
      HasPiecesOn pieceBound g (middle h ×ˢ Icc (-(1 / 4)) (1 / 4)) ∧
      ContinuousOn g (middle h ×ˢ Icc (-(1 / 4)) (1 / 4)) ∧ LeftInvOn g (slabMap h) (slab h) := by
  classical
  have hM := isCornerModel hh
  let L : (Finset (Fin 4 ⊕ Bool) → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    Fintype.linearCombination ℝ (faceCentre (cutSides (cuts h)) (cutPoint (cuts h)))
  have hLe : ∀ l, L l = flagPoint (cutSides (cuts h)) (cutPoint (cuts h)) l := fun l =>
    Fintype.linearCombination_apply ℝ _ l
  have himg : weightMap h '' trianglesSpace (chains h) =
      middle h ×ˢ Icc (-(1 / 4)) (1 / 4) := by
    rw [trianglesSpace_chains, ← (bijOn_slabMap hh).image_eq]
    ext q
    constructor
    · rintro ⟨l, hl, rfl⟩
      have hmem := hM.bijOn_flagPoint.mapsTo hl
      rw [setOf_forms] at hmem
      exact ⟨_, hmem, by rw [slabMap, hM.injOn_flagPoint.leftInvOn_invFunOn hl]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨l, hl, -, e⟩ := exists_flag_slab hh hy
      exact ⟨l, hl, e.symm⟩
  let G := invFunOn (weightMap h) (flags (cutSides (cuts h)))
  have hG : LeftInvOn G (weightMap h) (trianglesSpace (chains h)) := by
    rw [trianglesSpace_chains]
    exact (injOn_weightMap hh).leftInvOn_invFunOn
  refine ⟨L ∘ G, ?_, ?_, fun y hy => ?_⟩
  · have h1 := (hasPiecesOn_leftInverse (weightMap h).toAffineMap hG).mono ncard_chains_le
    rw [LinearMap.coe_toAffineMap, himg] at h1
    have h2 := (hasPiecesOn_affine L.toAffineMap univ).comp h1 (mapsTo_univ _ _)
    rwa [one_mul] at h2
  · have h1 := continuousOn_leftInverse (weightMap h).continuous_of_finiteDimensional hG
    rw [himg] at h1
    exact L.continuous_of_finiteDimensional.comp_continuousOn h1
  · obtain ⟨l, hl, hly, e⟩ := exists_flag_slab hh hy
    rw [comp_apply, e, hG (by rwa [trianglesSpace_chains]), hLe, hly]

end LowDimensionalTopology.Tower.LevelSlab
