import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Occupancy
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeProjection

/-!
# Points of a family of bordisms over the intervals of a first direction

Take the first direction in which a family of bordisms has a point with time in one of the closed
intervals. In the earlier directions the times of all its points stay in compact parts of the gaps,
and at such a point the family projects submersively to the remaining times. So it has such a
point over every parameter and all remaining times in the box: whether a family meets the
intervals of the first directions is seen over any times of the later directions.

## Main results

* `Canon.Bordism.IsBordismFamily.exists_over_interval`
* `Canon.Bordism.IsBordismFamily.exists_mem_interval_over`
* `Canon.Bordism.IsBordismFamily.avoidsFirst_reindex_iff`: whether a family avoids the intervals
  of the first directions is unchanged by reindexing the parameter and the later directions.
-/

open CategoryTheory Set Filter
open scoped Topology

namespace Canon.Bordism

variable {n l : ℕ} {k : Fin n → ℕ} {I : IntervalGrid k l} {M : Set (Point n l)}

/-- A time in the box outside all closed intervals lies between the outermost midpoints. -/
theorem IntervalFamily.mem_Icc_mid_of_notMem {k : ℕ} (J : IntervalFamily k l)
    {t : ℝ} {s : TopologicalSimplex l} (h₀ : J.lo 0 s < t) (h₁ : t < J.hi (Fin.last k) s)
    (h : ∀ b, t ∉ Icc (J.lo b s) (J.hi b s)) :
    t ∈ Icc (J.mid 0 s) (J.mid (Fin.last k) s) := by
  refine ⟨le_of_lt ?_, le_of_lt ?_⟩
  · exact (J.mid_mem_Ioo 0 s).2.trans (not_le.1 fun ht ↦ h 0 ⟨h₀.le, ht⟩)
  · exact (not_le.1 fun ht ↦ h (Fin.last k) ⟨ht, h₁.le⟩).trans (J.mid_mem_Ioo _ s).1

/-- The convex combinations of two times in the box over a parameter are in it. -/
theorem IntervalGrid.convexCombination_mem_box {t t' : Fin n → ℝ} {s : TopologicalSimplex l}
    (ht : (t, s) ∈ I.box) (ht' : (t', s) ∈ I.box) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ((1 - u) • t + u • t', s) ∈ I.box := fun j ↦
  convex_Ioo _ _ (ht j) (ht' j) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)

namespace IsBordismFamily

section Path

variable (hM : IsBordismFamily I M) (i : Fin n) (a : Fin (k i + 1))
  (hfirst : ∀ p ∈ M, ∀ j < i, ∀ b, p.1.2 j ∉ Icc ((I j).lo b p.2) ((I j).hi b p.2))
include hM hfirst

/-- Along a path of times and parameters in the box with times in one interval of a direction
before which the family avoids all intervals, a point over the start has one over the end. -/
theorem exists_over_path {γ : unitInterval → (Fin n → ℝ) × TopologicalSimplex l}
    (hγ : Continuous γ) (hbox : ∀ u, γ u ∈ I.box)
    (hγi : ∀ u, (γ u).1 i ∈ Icc ((I i).lo a (γ u).2) ((I i).hi a (γ u).2))
    (h₀ : ∃ p ∈ M, p.2 = (γ 0).2 ∧ ∀ j, i ≤ j → p.1.2 j = (γ 0).1 j) :
    ∃ p ∈ M, p.2 = (γ 1).2 ∧ ∀ j, i ≤ j → p.1.2 j = (γ 1).1 j := by
  let τ : (Fin n → ℝ) →L[ℝ] ({j // i ≤ j} → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj j.1
  let h : Point n l → ({j // i ≤ j} → ℝ) × TopologicalSimplex l := fun p ↦ (τ p.1.2, p.2)
  let g : unitInterval → ({j // i ≤ j} → ℝ) × TopologicalSimplex l :=
    fun u ↦ (τ (γ u).1, (γ u).2)
  have hg : Continuous g := (τ.continuous.comp (continuous_fst.comp hγ)).prodMk
    (continuous_snd.comp hγ)
  have hh : Continuous h := (τ.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
    continuous_snd
  set S := g ⁻¹' (h '' M)
  have hS : ∀ u, u ∈ S ↔ ∃ p ∈ M, p.2 = (γ u).2 ∧ ∀ j, i ≤ j → p.1.2 j = (γ u).1 j := fun u ↦
    ⟨fun ⟨p, hp, e⟩ ↦ ⟨p, hp, congrArg Prod.snd e,
      fun j hj ↦ congrFun (congrArg Prod.fst e) ⟨j, hj⟩⟩,
      fun ⟨p, hp, e, e'⟩ ↦ ⟨p, hp, Prod.ext (funext fun j ↦ e' j.1 j.2) e⟩⟩
  suffices hclopen : IsClopen S from
    (hS 1).1 (hclopen.eq_univ ⟨0, (hS 0).2 h₀⟩ ▸ mem_univ 1)
  refine ⟨?_, isOpen_iff_mem_nhds.2 fun u hu ↦ ?_⟩
  · -- the earlier times lie between the outermost midpoints
    let c : unitInterval × (Fin n → unitInterval) → (Fin n → ℝ) × TopologicalSimplex l :=
      fun x ↦ (fun j ↦ if j < i then (1 - (x.2 j : ℝ)) * (I j).mid 0 (γ x.1).2 +
        (x.2 j : ℝ) * (I j).mid (Fin.last _) (γ x.1).2 else (γ x.1).1 j, (γ x.1).2)
    have hc : Continuous c := by
      have hs : Continuous fun x : unitInterval × (Fin n → unitInterval) ↦ (γ x.1).2 :=
        continuous_snd.comp (hγ.comp continuous_fst)
      refine (continuous_pi fun j ↦ ?_).prodMk hs
      by_cases hj : j < i
      · simp only [if_pos hj]
        have h₁ := ((I j).continuous_mid 0).comp hs
        have h₂ := ((I j).continuous_mid (Fin.last _)).comp hs
        fun_prop
      · simp only [if_neg hj]
        exact (continuous_apply j).comp (continuous_fst.comp (hγ.comp continuous_fst))
    have hcbox : range c ⊆ I.box := by
      rintro _ ⟨⟨u, v⟩, rfl⟩ j
      show (if j < i then _ else _) ∈ Ioo _ _
      split_ifs with hj
      · have h₁ := (I j).mid_mem_Ioo 0 (γ u).2
        have h₂ := (I j).mid_mem_Ioo (Fin.last _) (γ u).2
        have h₃ := (I j).monotone_mid (γ u).2 (Fin.zero_le (Fin.last _))
        exact convex_Ioo _ _ ⟨h₁.1, h₁.2.trans_le ((I j).monotone_hi _ (Fin.zero_le _))⟩
          ⟨((I j).monotone_lo _ (Fin.zero_le _)).trans_lt h₂.1, h₂.2⟩
          (sub_nonneg.2 (v j).2.2) (v j).2.1 (sub_add_cancel _ _)
      · exact hbox u j
    have hK : IsCompact (M ∩ timeParam ⁻¹' range c) :=
      hM.proper _ (isCompact_range hc) hcbox
    have heq : S = g ⁻¹' (h '' (M ∩ timeParam ⁻¹' range c)) := by
      refine subset_antisymm (fun u hu ↦ ?_) (preimage_mono (image_mono inter_subset_left))
      obtain ⟨p, hp, hps, hpt⟩ := (hS u).1 hu
      have hv : ∀ j, ∃ v : unitInterval, j < i → (1 - (v : ℝ)) * (I j).mid 0 p.2 +
          (v : ℝ) * (I j).mid (Fin.last _) p.2 = p.1.2 j := fun j ↦ by
        by_cases hj : j < i
        · have ht := (I j).mem_Icc_mid_of_notMem (hM.mem_box p hp j).1 (hM.mem_box p hp j).2
            (hfirst p hp j hj)
          have ht' := ht
          rw [← segment_eq_Icc (ht.1.trans ht.2), segment_eq_image] at ht'
          obtain ⟨v, hv, he⟩ := ht'
          exact ⟨⟨v, hv⟩, fun _ ↦ he⟩
        · exact ⟨0, fun h ↦ absurd h hj⟩
      choose v hv using hv
      refine ⟨p, ⟨hp, ⟨(u, v), Prod.ext (funext fun j ↦ ?_) hps.symm⟩⟩,
        Prod.ext (funext fun j ↦ hpt j.1 j.2) hps⟩
      show (if j < i then _ else _) = p.1.2 j
      split_ifs with hj
      · simp only [← hps]
        exact hv j hj
      · exact (hpt j (not_lt.1 hj)).symm
    rw [heq]
    exact (hK.image hh).isClosed.preimage hg
  · obtain ⟨p, hp, hps, hpt⟩ := (hS u).1 hu
    obtain ⟨N, hN, hfam⟩ := hM.exists_chart
    have hsurj : ∀ w : {j // i ≤ j} → ℝ, ∃ v ∈ verticalTangent M p, τ v.2 = w := fun w ↦ by
      obtain ⟨v, hv, hvw⟩ := hM.submersive p hp i a (by rw [hps, hpt i le_rfl]; exact hγi u)
        fun j ↦ if hj : i ≤ j then w ⟨j, hj⟩ else 0
      exact ⟨v, hv, funext fun j ↦ by simpa [τ, j.2] using hvw j.1 j.2⟩
    have himg := hfam.image_comp_timeParam_mem_nhds τ hN hp hsurj univ_mem
    have he : h p = g u := Prod.ext (funext fun j ↦ hpt j.1 j.2) hps
    have himg' : h '' (univ ∩ M) ∈ 𝓝 (g u) := he ▸ (himg : h '' (univ ∩ M) ∈ 𝓝 (h p))
    filter_upwards [hg.continuousAt (x := u) himg'] with v ⟨p', hp', hv⟩
    exact ⟨p', hp'.2, hv⟩

/-- A family avoiding all intervals in the directions before `i` which has a point with time in an
interval in direction `i` has one over all times and parameters in the box with time there. -/
theorem exists_over_interval {p : Point n l} (hp : p ∈ M)
    (hpa : p.1.2 i ∈ Icc ((I i).lo a p.2) ((I i).hi a p.2))
    {q : (Fin n → ℝ) × TopologicalSimplex l} (hq : q ∈ I.box)
    (hqa : q.1 i ∈ Icc ((I i).lo a q.2) ((I i).hi a q.2)) :
    ∃ p' ∈ M, p'.2 = q.2 ∧ ∀ j, i ≤ j → p'.1.2 j = q.1 j := by
  -- `mid` at a parameter, and the times relative to the box
  let c : TopologicalSimplex l → Fin n → ℝ := fun s j ↦
    if hj : j = i then (I i).mid a s else (I j).mid 0 s
  have hc : ∀ s, (c s, s) ∈ I.box := fun s j ↦ by
    show (dite _ _ _) ∈ Ioo _ _
    split_ifs with hj
    · subst hj
      exact ⟨((I j).monotone_lo s (Fin.zero_le _)).trans_lt ((I j).mid_mem_Ioo a s).1,
        ((I j).mid_mem_Ioo a s).2.trans_le ((I j).monotone_hi s (Fin.le_last _))⟩
    · exact ⟨((I j).mid_mem_Ioo 0 s).1,
        ((I j).mid_mem_Ioo 0 s).2.trans_le ((I j).monotone_hi s (Fin.zero_le _))⟩
  have hci : ∀ s, c s i ∈ Icc ((I i).lo a s) ((I i).hi a s) := fun s ↦ by
    simp only [c, dite_true]
    exact Ioo_subset_Icc_self ((I i).mid_mem_Ioo a s)
  have hcc : Continuous c := continuous_pi fun j ↦ by
    by_cases hj : j = i
    · simp only [c, dif_pos hj]
      exact (I i).continuous_mid a
    · simp only [c, dif_neg hj]
      exact (I j).continuous_mid 0
  -- a segment of times over one parameter
  have hseg : ∀ {t t' : Fin n → ℝ} {s : TopologicalSimplex l}, (t, s) ∈ I.box → (t', s) ∈ I.box →
      t i ∈ Icc ((I i).lo a s) ((I i).hi a s) → t' i ∈ Icc ((I i).lo a s) ((I i).hi a s) →
      (∃ p' ∈ M, p'.2 = s ∧ ∀ j, i ≤ j → p'.1.2 j = t j) →
      ∃ p' ∈ M, p'.2 = s ∧ ∀ j, i ≤ j → p'.1.2 j = t' j := fun {t t' s} ht ht' hti hti' h ↦ by
    simpa using hM.exists_over_path i a hfirst
      (γ := fun u ↦ ((1 - (u : ℝ)) • t + (u : ℝ) • t', s)) (by fun_prop)
      (fun u ↦ I.convexCombination_mem_box ht ht' u.2)
      (fun u ↦ convex_Icc _ _ hti hti' (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _))
      (by simpa using h)
  have h₁ := hseg (hM.mem_box p hp) (hc p.2) hpa (hci p.2) ⟨p, hp, rfl, fun _ _ ↦ rfl⟩
  -- the segment of parameters at the midpoints
  let σ : unitInterval → TopologicalSimplex l := fun u ↦
    ⟨(1 - (u : ℝ)) • p.2.1 + (u : ℝ) • q.2.1,
      convex_stdSimplex ℝ _ p.2.2 q.2.2 (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)⟩
  have hσ : Continuous σ := Continuous.subtype_mk (by fun_prop) _
  have hσ₀ : σ 0 = p.2 := Subtype.ext (by simp [σ])
  have hσ₁ : σ 1 = q.2 := Subtype.ext (by simp [σ])
  have h₂ := hM.exists_over_path i a hfirst (γ := fun u ↦ (c (σ u), σ u))
    ((hcc.comp hσ).prodMk hσ) (fun u ↦ hc _) (fun u ↦ hci _) (by simpa [hσ₀] using h₁)
  simp only [hσ₁] at h₂
  exact hseg (hc q.2) hq (hci q.2) hqa h₂

end Path

/-- If a family has a point with time in a closed interval in a direction, then over every
parameter and all times of the later directions in the box it has one with time in a closed
interval in this or an earlier direction. -/
theorem exists_mem_interval_over (hM : IsBordismFamily I M) {p : Point n l} (hp : p ∈ M)
    {j : Fin n} {a : Fin (k j + 1)} (hpa : p.1.2 j ∈ Icc ((I j).lo a p.2) ((I j).hi a p.2))
    {q : (Fin n → ℝ) × TopologicalSimplex l} (hq : q ∈ I.box) :
    ∃ p' ∈ M, p'.2 = q.2 ∧ (∀ j', j < j' → p'.1.2 j' = q.1 j') ∧
      ∃ i ≤ j, ∃ b, p'.1.2 i ∈ Icc ((I i).lo b p'.2) ((I i).hi b p'.2) := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_minimal
    (s := Finset.univ.filter fun i : Fin n ↦
      ∃ p ∈ M, ∃ b, p.1.2 i ∈ Icc ((I i).lo b p.2) ((I i).hi b p.2))
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, p, hp, a, hpa⟩⟩
  obtain ⟨-, p₀, hp₀, b, hb⟩ := Finset.mem_filter.1 hi
  have hfirst : ∀ p ∈ M, ∀ j < i, ∀ b, p.1.2 j ∉ Icc ((I j).lo b p.2) ((I j).hi b p.2) :=
    fun p hp j hj b h ↦
      hj.not_ge (hmin (Finset.mem_filter.2 ⟨Finset.mem_univ j, p, hp, b, h⟩) hj.le)
  have hij : i ≤ j := not_lt.1 fun h ↦ hfirst p hp j h a hpa
  let t := Function.update q.1 i ((I i).mid b q.2)
  have hmid := (I i).mid_mem_Ioo b q.2
  have ht : (t, q.2) ∈ I.box := fun j' ↦ by
    rcases eq_or_ne j' i with rfl | h
    · simp only [t, Function.update_self]
      exact ⟨((I j').monotone_lo _ (Fin.zero_le b)).trans_lt hmid.1,
        hmid.2.trans_le ((I j').monotone_hi _ (Fin.le_last b))⟩
    · simp only [t, Function.update_of_ne h]
      exact hq j'
  obtain ⟨p', hp', hs, htimes⟩ := hM.exists_over_interval i b hfirst hp₀ hb ht
    (by simpa [t] using Ioo_subset_Icc_self hmid)
  refine ⟨p', hp', hs, fun j' hj' ↦ ?_, i, hij, b, ?_⟩
  · rw [htimes j' (hij.trans hj'.le)]
    exact Function.update_of_ne (hij.trans_lt hj').ne' _ _
  · rw [htimes i le_rfl, hs]
    simpa [t] using Ioo_subset_Icc_self hmid

end IsBordismFamily

section First

variable {d r : ℕ} {a b : SimplexCategory} {K K' : Fin (d + r) → ℕ}

/-- In none of the first `d` directions has a point of `M` its time in a closed interval. -/
def IntervalGrid.AvoidsFirst (d : ℕ) {K : Fin (d + r) → ℕ} (J : IntervalGrid K l)
    (M : Set (Point (d + r) l)) : Prop :=
  ∀ p ∈ M, ∀ (i : Fin d) (t : Fin (K (Fin.castAdd r i) + 1)),
    p.1.2 (Fin.castAdd r i) ∉
      Icc ((J (Fin.castAdd r i)).lo t p.2) ((J (Fin.castAdd r i)).hi t p.2)

/-- A family pulled back along a map of parameters and cut to a grid reindexed bijectively in the
first `d` directions avoids their intervals exactly when the family does. -/
theorem IsBordismFamily.avoidsFirst_reindex_iff {J : IntervalGrid K b.len}
    {M : Set (Point (d + r) b.len)} (hM : IsBordismFamily J M)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (hg : ∀ i : Fin d, Function.Bijective (g (Fin.castAdd r i))) (f : a ⟶ b) :
    (J.reindex g f).AvoidsFirst d
        {p | timeParam p ∈ (J.reindex g f).box ∧ (p.1, TopologicalSimplex.map f p.2) ∈ M} ↔
      J.AvoidsFirst d M := by
  refine ⟨fun h p hp i t ht ↦ ?_, fun h p hp i t ↦ h _ hp.2 i (g (Fin.castAdd r i) t)⟩
  let s : TopologicalSimplex a.len := stdSimplex.vertex 0
  let w : Fin (d + r) → ℝ := fun j ↦ ((J.reindex g f) j).mid 0 s
  have hw : (w, s) ∈ (J.reindex g f).box := fun j ↦
    ⟨(((J.reindex g f) j).mid_mem_Ioo 0 s).1,
      (((J.reindex g f) j).mid_mem_Ioo 0 s).2.trans_le
        (((J.reindex g f) j).monotone_hi _ (Fin.zero_le _))⟩
  obtain ⟨q, hq, hqs, hqt, j, hji, t', ht'⟩ :=
    hM.exists_mem_interval_over hp ht (J.mapsTo_box_reindex g f (x := (w, s)) hw)
  replace hqs : q.2 = TopologicalSimplex.map f s := hqs
  replace hqt : ∀ e, Fin.castAdd r i < e → q.1.2 e = w e := hqt
  obtain ⟨i', rfl⟩ : ∃ i' : Fin d, Fin.castAdd r i' = j :=
    ⟨⟨j, lt_of_le_of_lt hji i.isLt⟩, rfl⟩
  have hbox : timeParam ((q.1, s) : Point (d + r) a.len) ∈ (J.reindex g f).box := fun e ↦ by
    refine Fin.addCases (fun e' ↦ ?_) (fun e' ↦ ?_) e
    · obtain ⟨t₀, h₀⟩ := (hg e').2 0
      obtain ⟨t₁, h₁⟩ := (hg e').2 (Fin.last _)
      have h₀' : g (Fin.castAdd r e') 0 = 0 :=
        le_antisymm (h₀ ▸ (g _).monotone (Fin.zero_le t₀)) (Fin.zero_le _)
      have h₁' : g (Fin.castAdd r e') (Fin.last _) = Fin.last _ :=
        le_antisymm (Fin.le_last _) (h₁ ▸ (g _).monotone (Fin.le_last t₁))
      have hin := hM.mem_box q hq (Fin.castAdd r e')
      simp only [timeParam, IntervalGrid.reindex, IntervalFamily.reindex, Function.comp_apply,
        h₀', h₁', hqs] at hin ⊢
      exact hin
    · have hlt : Fin.castAdd r i < Fin.natAdd d e' := i.isLt.trans_le (Nat.le_add_right d e')
      show q.1.2 _ ∈ _
      rw [hqt _ hlt]
      exact hw _
  obtain ⟨t'', rfl⟩ := (hg i').2 t'
  refine h (q.1, s) ⟨hbox, show (q.1, _) ∈ M by rw [← hqs]; exact hq⟩ i' t'' ?_
  rw [hqs] at ht'
  exact ht'

end First

end Canon.Bordism
