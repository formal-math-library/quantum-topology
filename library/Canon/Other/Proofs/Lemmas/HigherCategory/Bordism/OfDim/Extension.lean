import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.AffineFirst
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OuterGaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PrependTimes

/-!
# Changing the last interval of a family of bordisms in one direction

Finitely many families of `(d + 1)`-dimensional bordisms in one direction are bounded, so an affine
change of their first `d` coordinates puts them into the gap between the two standard intervals,
where they are families of bordisms in all directions. So the extension of a change of the last
interval to a whole family holds for them: the changed family still avoids the intervals of the
first `d` directions, as over the last interval it does, and is carried back.

## Main definitions

* `Canon.Bordism.gapPoint`: the change of coordinates followed by reading them as times.

## Main results

* `Canon.Bordism.BordismFamilyOfDim.exists_extension`
-/

open CategoryTheory Set
open scoped Topology

namespace Canon.Bordism

variable {d m l l' : ℕ}

/-- Between `1/3` and `2/3` there is none of the two standard intervals. -/
theorem IntervalFamily.notMem_standard_of_mem {k : ℕ} (hk : k = 1) (t : Fin (k + 1))
    (s : TopologicalSimplex l) {x : ℝ} (hx : x ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    x ∉ Icc ((IntervalFamily.standard k l).lo t s) ((IntervalFamily.standard k l).hi t s) := by
  subst hk
  intro h
  simp only [IntervalFamily.standard, mem_Icc] at h
  obtain ⟨t, ht⟩ := t
  interval_cases t
  all_goals
    norm_num at h
    linarith [hx.1, hx.2]

/-- A grid in the last direction completed by standard intervals in the first `d` directions. -/
noncomputable def IntervalGrid.withStandard (K : Fin (d + 1) → ℕ)
    (J : IntervalGrid (fun i ↦ K (Fin.natAdd d i)) l) : IntervalGrid K l :=
  Fin.addCases (fun i ↦ IntervalFamily.standard (K (Fin.castAdd 1 i)) l) J

variable {K : Fin (d + 1) → ℕ} {J : IntervalGrid (fun i ↦ K (Fin.natAdd d i)) l}

/-- In the first directions the completed grid is standard. -/
theorem IntervalGrid.withStandard_castAdd (i : Fin d) :
    J.withStandard K (Fin.castAdd 1 i) = IntervalFamily.standard _ l :=
  Fin.addCases_left i

/-- In the last direction the completed grid is the given one. -/
theorem IntervalGrid.withStandard_natAdd (i : Fin 1) :
    J.withStandard K (Fin.natAdd d i) = J i :=
  Fin.addCases_right i

/-- The given grid is the tail of the completed grid. -/
theorem IntervalGrid.isTailOf_withStandard : J.IsTailOf (J.withStandard K) := fun i ↦
  ⟨rfl, fun j s ↦ by rw [IntervalGrid.withStandard_natAdd]; exact ⟨rfl, rfl⟩⟩

/-- The completed grid is normal at an interval of the given grid which is the unit interval. -/
theorem IntervalGrid.isNormal_withStandard {t : Fin (K (Fin.natAdd d 0) + 1)}
    (h : ∀ s, (J 0).lo t s = 0 ∧ (J 0).hi t s = 1) :
    (J.withStandard K).IsNormal (Fin.natAdd d 0) t := by
  refine ⟨fun j ↦ ?_, fun s ↦ by rw [IntervalGrid.withStandard_natAdd]; exact h s⟩
  refine Fin.addCases (fun i _ ↦ IntervalGrid.withStandard_castAdd i) (fun i hi ↦ ?_) j
  exact absurd (by rw [Subsingleton.elim i 0]) hi

variable {a : ℝ} (ha : a ≠ 0)

/-- The point of the space of all directions which a point becomes when its first `d` coordinates
are changed by `x ↦ a x + 1/2` and read as times. -/
noncomputable def gapPoint (d : ℕ) {a : ℝ} (ha : a ≠ 0) : Point 1 l ≃ₜ Point (d + 1) l :=
  (affineFirst d a (1 / 2) ha).trans (prependTimesHomeomorph d 1 l).symm

/-- Moving a point into the gaps keeps its parameter. -/
theorem gapPoint_snd (q : Point 1 l) : (gapPoint d ha q).2 = q.2 := rfl

/-- Moving a point into the gaps does not depend on its parameter. -/
theorem gapPoint_fst_eq (q : Point 1 l) (s : TopologicalSimplex l') :
    gapPoint d ha ((q.1, s) : Point 1 l') = ((gapPoint d ha q).1, s) := rfl

/-- In the first directions the time in the gaps is the rescaled coordinate. -/
theorem gapPoint_time_castAdd (q : Point 1 l) (i : Fin d) :
    (gapPoint d ha q).1.2 (Fin.castAdd 1 i) = a * q.1.1 i + 1 / 2 := by
  show Fin.append (fun i : Fin d ↦ (affineFirst d a (1 / 2) ha q).1.1 i)
    (affineFirst d a (1 / 2) ha q).1.2 (Fin.castAdd 1 i) = _
  rw [Fin.append_left]
  exact if_pos i.isLt

/-- In the last direction moving into the gaps keeps the time. -/
theorem gapPoint_time_natAdd (q : Point 1 l) (i : Fin 1) :
    (gapPoint d ha q).1.2 (Fin.natAdd d i) = q.1.2 i := by
  show Fin.append (fun i : Fin d ↦ (affineFirst d a (1 / 2) ha q).1.1 i)
    (affineFirst d a (1 / 2) ha q).1.2 (Fin.natAdd d i) = _
  rw [Fin.append_right]
  rfl

/-- The coordinates of the families moved into the gap. -/
theorem affine_mem_Icc {C x : ℝ} (hC : 0 ≤ C) (hx : |x| ≤ C) :
    1 / (8 * (C + 1)) * x + 1 / 2 ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
  have hpos : (0 : ℝ) < 8 * (C + 1) := by linarith
  have h : |1 / (8 * (C + 1)) * x| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 hpos), div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
    linarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  exact ⟨by linarith, by linarith⟩

namespace BordismFamilyOfDim

/-- A family whose coordinates `j < d` are bounded by `C`, moved into the gap and read in all
directions. -/
noncomputable def inGap (v : BordismFamilyOfDim (d + 1) 1 m (fun i ↦ K (Fin.natAdd d i)) l)
    (hK : ∀ i : Fin d, K (Fin.castAdd 1 i) = 1) (ha : a ≠ 0)
    (hv : ∀ β, ∀ q ∈ v.part β, ∀ j < d, a * q.1.1 j + 1 / 2 ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    BordismFamily (d + 1) m K l :=
  (v.affineFirst d a (1 / 2) ha).unprepend (v.intervals.withStandard K)
    IntervalGrid.isTailOf_withStandard (by
      rintro β _ ⟨q, hq, rfl⟩ i j
      have h := hv β q hq i i.isLt
      rw [IntervalGrid.withStandard_castAdd,
        show (Bordism.affineFirst d a (1 / 2) ha q).1.1 i = a * q.1.1 i + 1 / 2 from if_pos i.isLt]
      exact IntervalFamily.notMem_standard_of_mem (hK i) j _
        ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩)

variable {v : BordismFamilyOfDim (d + 1) 1 m (fun i ↦ K (Fin.natAdd d i)) l}
  {hK : ∀ i : Fin d, K (Fin.castAdd 1 i) = 1}
  {hv : ∀ β, ∀ q ∈ v.part β, ∀ j < d, a * q.1.1 j + 1 / 2 ∈ Icc (3 / 8 : ℝ) (5 / 8)}

/-- The grid of a family in the gaps is the completed grid. -/
theorem inGap_intervals : (v.inGap hK ha hv).intervals = v.intervals.withStandard K := rfl

/-- A moved point lies in the family in the gaps exactly over the grid from a point of the family.
-/
theorem gapPoint_mem_inGap_part {β : Fin m} {q : Point 1 l} :
    gapPoint d ha q ∈ (v.inGap hK ha hv).part β ↔
      timeParam (gapPoint d ha q) ∈ (v.intervals.withStandard K).box ∧ q ∈ v.part β := by
  refine and_congr_right' ?_
  show prependTimesHomeomorph d 1 l ((prependTimesHomeomorph d 1 l).symm
    (Bordism.affineFirst d a (1 / 2) ha q)) ∈ Bordism.affineFirst d a (1 / 2) ha '' v.part β ↔ _
  rw [Homeomorph.apply_symm_apply]
  exact (Bordism.affineFirst d a (1 / 2) ha).injective.mem_set_image

/-- A family of bordisms in one direction whose last interval is the pullback of `Q` along `α`
changes into one on the shrunk intervals whose last interval is the pullback along `β`, keeping
the members at the parameters where `α` and `β` agree and all members at times up to `1/16`. -/
theorem exists_extension {k k₀ : Fin 1 → ℕ} {a b : SimplexCategory} (hk₀ : k₀ 0 = 0)
    (Q : BordismFamilyOfDim (d + 1) 1 m k₀ b.len) (M : BordismFamilyOfDim (d + 1) 1 m k a.len)
    (hQ : ∀ s, (Q.intervals 0).lo 0 s = 0 ∧ (Q.intervals 0).hi 0 s = 1)
    (hM : ∀ s, (M.intervals 0).lo (Fin.last _) s = 0 ∧ (M.intervals 0).hi (Fin.last _) s = 1)
    (α β : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (hagree : ∀ e (p : Point 1 a.len), timeParam p ∈ M.intervals.box → 0 < p.1.2 0 →
      (p ∈ M.part e ↔ (p.1, α p.2) ∈ Q.part e)) :
    ∃ M' : BordismFamilyOfDim (d + 1) 1 m k a.len,
      M'.intervals = M.intervals.shrink (ContinuousMap.const _ 1) ∧
      ∀ e (p : Point 1 a.len), timeParam p ∈ M'.intervals.box →
        (1 / 4 < p.1.2 0 → (p ∈ M'.part e ↔ (p.1, β p.2) ∈ Q.part e)) ∧
        (α p.2 = β p.2 ∨ p.1.2 0 ≤ 1 / 16 → (p ∈ M'.part e ↔ p ∈ M.part e)) := by
  obtain ⟨K, hK, rfl⟩ : ∃ K : Fin (d + 1) → ℕ, (∀ i : Fin d, K (Fin.castAdd 1 i) = 1) ∧
      (fun i ↦ K (Fin.natAdd d i)) = k :=
    ⟨Fin.addCases (fun _ ↦ 1) k, fun i ↦ Fin.addCases_left i, funext fun i ↦ Fin.addCases_right i⟩
  obtain ⟨K₀, hK₀, rfl⟩ : ∃ K : Fin (d + 1) → ℕ, (∀ i : Fin d, K (Fin.castAdd 1 i) = 1) ∧
      (fun i ↦ K (Fin.natAdd d i)) = k₀ :=
    ⟨Fin.addCases (fun _ ↦ 1) k₀, fun i ↦ Fin.addCases_left i,
      funext fun i ↦ Fin.addCases_right i⟩
  set i₀ : Fin (d + 1) := Fin.natAdd d 0
  replace hk₀ : K₀ i₀ = 0 := hk₀
  have hne : ∀ j, j ≠ i₀ → ∃ i : Fin d, j = Fin.castAdd 1 i := fun j hj ↦ by
    revert hj
    refine Fin.addCases (fun i _ ↦ ⟨i, rfl⟩) (fun i hi ↦ ?_) j
    exact absurd (by rw [Subsingleton.elim i 0]) hi
  have hKK : ∀ j, j ≠ i₀ → K₀ j = K j := fun j hj ↦ by
    obtain ⟨i, rfl⟩ := hne j hj
    rw [hK, hK₀]
  let g : ∀ j, Fin (K₀ j + 1) →o Fin (K j + 1) := fun j ↦
    ⟨fun t ↦ if hj : j = i₀ then Fin.last _ else Fin.cast (by rw [hKK j hj]) t, fun t t' h ↦ by
      dsimp only
      split_ifs
      · exact le_rfl
      · exact Fin.le_def.2 (by simpa using h)⟩
  have hg : ∀ j, j ≠ i₀ → K₀ j = K j ∧ ∀ t, (g j t : ℕ) = t :=
    fun j hj ↦ ⟨hKK j hj, fun t ↦ by simp [g, hj]⟩
  have hlast : ∀ t, g i₀ t = Fin.last (K i₀) := fun t ↦ by simp [g]
  -- into the gap
  obtain ⟨C₁, hC₁⟩ := Q.exists_forall_abs_le d
  obtain ⟨C₂, hC₂⟩ := M.exists_forall_abs_le d
  set C := max (max C₁ C₂) 0
  set ε : ℝ := 1 / (8 * (C + 1))
  have hC : 0 ≤ C := le_max_right _ _
  have hε : ε ≠ 0 := (one_div_pos.2 (by linarith)).ne'
  have hvQ : ∀ e, ∀ q ∈ Q.part e, ∀ j < d, ε * q.1.1 j + 1 / 2 ∈ Icc (3 / 8 : ℝ) (5 / 8) :=
    fun e q hq j hj ↦ affine_mem_Icc hC
      ((hC₁ e q hq j hj).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hvM : ∀ e, ∀ q ∈ M.part e, ∀ j < d, ε * q.1.1 j + 1 / 2 ∈ Icc (3 / 8 : ℝ) (5 / 8) :=
    fun e q hq j hj ↦ affine_mem_Icc hC
      ((hC₂ e q hq j hj).trans ((le_max_right _ _).trans (le_max_left _ _)))
  let Qx : StructuredFamily (fieldStructure (frameType (d + 1) 0)) m K₀ b :=
    ⟨Q.inGap hK₀ hε hvQ, TangentField.zero _⟩
  let Mx : StructuredFamily (fieldStructure (frameType (d + 1) 0)) m K a :=
    ⟨M.inGap hK hε hvM, TangentField.zero _⟩
  have hMxI : ∀ i : Fin d, Mx.family.intervals (Fin.castAdd 1 i) = IntervalFamily.standard _ _ :=
    fun i ↦ IntervalGrid.withStandard_castAdd i
  have hnQ : Qx.family.intervals.IsNormal i₀ 0 := IntervalGrid.isNormal_withStandard hQ
  have hnM : Mx.family.intervals.IsNormal i₀ (Fin.last (K i₀)) :=
    IntervalGrid.isNormal_withStandard hM
  let J₀ : IntervalGrid K₀ a.len := Mx.family.intervals.reindex g (𝟙 a)
  have hnJ : J₀.IsNormal i₀ 0 := by
    refine ⟨fun j hj ↦ ?_, fun s ↦ ?_⟩
    · ext t s <;> simp [J₀, IntervalGrid.reindex, IntervalFamily.reindex, hnM.1 j hj,
        IntervalFamily.standard, (hg j hj).2 t, hKK j hj]
    · simp only [J₀, IntervalGrid.reindex, IntervalFamily.reindex, Function.comp_apply, hlast]
      exact hnM.2 _
  have hconst : ∀ c : C(TopologicalSimplex a.len, TopologicalSimplex b.len),
      J₀.Refines Qx.family.intervals c := fun c j t s ↦ by
    obtain ⟨h₁, h₂⟩ := hnJ.lo_hi_eq hnQ hk₀ j t s (c s)
    exact ⟨t, h₁.ge, h₂.le⟩
  have hJ₀box : ∀ p : Point (d + 1) a.len, timeParam p ∈ J₀.box →
      timeParam p ∈ Mx.family.intervals.box ∧ 0 < p.1.2 i₀ := fun p hp ↦ by
    refine ⟨?_, ?_⟩
    · simpa [TopologicalSimplex.map_id] using
        Mx.family.intervals.mapsTo_box_reindex g (𝟙 a) (x := timeParam p) hp
    · have h := (hp i₀).1
      rw [show (J₀ i₀).lo 0 (timeParam p).2 = 0 from (hnJ.2 p.2).1] at h
      exact h
  have hMQ : Mx.reindex some g (𝟙 a) = Qx.restrict α J₀ (hconst α) := by
    refine StructuredFamily.eq_of_agreeAt rfl fun p hp ↦ ?_
    refine (StructuredFamily.agreeAt_reindex Mx g (𝟙 a) hp).trans (StructuredFamily.AgreeAt.trans
      ⟨fun e ↦ ?_, fun _ _ ↦ funext fun j ↦ j.elim0⟩
      (StructuredFamily.agreeAt_restrict Qx α J₀ (hconst α) hp).symm)
    rw [TopologicalSimplex.map_id, ContinuousMap.id_apply]
    obtain ⟨hb, hpos⟩ := hJ₀box p hp
    have hbQ : timeParam ((p.1, α p.2) : Point (d + 1) b.len) ∈ Qx.family.intervals.box :=
      (hconst α).mapsTo_box (q := timeParam p) hp
    obtain ⟨q, rfl⟩ := (gapPoint d hε (l := a.len)).surjective p
    rw [gapPoint_snd, ← gapPoint_fst_eq] at hbQ ⊢
    refine ((gapPoint_mem_inGap_part hε (hK := hK) (hv := hvM)).trans (and_iff_right hb)).trans ?_
    refine Iff.trans ?_
      ((gapPoint_mem_inGap_part hε (hK := hK₀) (hv := hvQ)).trans (and_iff_right hbQ)).symm
    have hqM : timeParam q ∈ M.intervals.box := fun i ↦ by
      have h := hb (Fin.natAdd d i)
      rw [inGap_intervals, IntervalGrid.withStandard_natAdd] at h
      simpa [timeParam, gapPoint_time_natAdd, gapPoint_snd] using h
    refine hagree e q hqM ?_
    rwa [gapPoint_time_natAdd] at hpos
  obtain ⟨X, hX, hXf, hXI, hlow⟩ := StructuredFamily.exists_extension i₀ g hg hk₀ hlast Qx Mx hnQ
    hnM α β J₀ rfl (hconst α) ((J₀.refines_shrink _).trans (hconst β)) hMQ
  have hI : X.family.intervals.reindex g (𝟙 a) = J₀.shrink (ContinuousMap.const _ 1) := by
    rw [hXI, IntervalGrid.shrink_reindex]
    rfl
  have hbox' : ∀ p : Point (d + 1) a.len, timeParam p ∈ X.family.intervals.box →
      1 / 4 < p.1.2 i₀ → timeParam p ∈ (J₀.shrink (ContinuousMap.const _ 1)).box :=
    fun p hp hlt j ↦ by
    have h := hp j
    rcases eq_or_ne j i₀ with rfl | hj
    · refine ⟨?_, ?_⟩
      · simp only [timeParam, IntervalGrid.shrink, IntervalFamily.shrink, (hnJ.2 p.2).1,
          (hnJ.2 p.2).2, ContinuousMap.const_apply, Set.Icc.coe_one]
        linarith
      · simpa [hXI, IntervalGrid.shrink, IntervalFamily.shrink, J₀, IntervalGrid.reindex,
          IntervalFamily.reindex, hlast, timeParam, Fin.last] using h.2
    · have h₀ : g j 0 = 0 := Fin.ext ((hg j hj).2 0)
      have h₁ : g j (Fin.last _) = Fin.last _ :=
        Fin.ext (((hg j hj).2 _).trans (hg j hj).1)
      simpa [hXI, IntervalGrid.shrink, IntervalFamily.shrink, J₀, IntervalGrid.reindex,
        IntervalFamily.reindex, h₀, h₁, timeParam] using h
  have hXQ : ∀ p : Point (d + 1) a.len, timeParam p ∈ X.family.intervals.box → 1 / 4 < p.1.2 i₀ →
      X.AgreeAt p Qx (p.1, β p.2) := fun p hp hlt ↦ by
    have hp' := hbox' p hp hlt
    have h₁ := StructuredFamily.agreeAt_reindex X g (𝟙 a) (p := p) (by rw [hI]; exact hp')
    rw [hX, TopologicalSimplex.map_id, ContinuousMap.id_apply] at h₁
    exact h₁.symm.trans (StructuredFamily.agreeAt_restrict Qx β _ _ hp')
  -- the changed family avoids the intervals of the first directions
  have hgapX : ∀ e, ∀ p ∈ X.family.part e, ∀ (i : Fin d) (t : Fin (K (Fin.castAdd 1 i) + 1)),
      p.1.2 (Fin.castAdd 1 i) ∉ Icc ((X.family.intervals (Fin.castAdd 1 i)).lo t p.2)
        ((X.family.intervals (Fin.castAdd 1 i)).hi t p.2) := by
    intro e p hp i t ht
    let w : Fin (d + 1) → ℝ := fun j ↦
      if j = i₀ then 1 / 2 else (X.family.intervals j).mid 0 p.2
    have hw : (w, p.2) ∈ X.family.intervals.box := fun j ↦ by
      show w j ∈ _
      by_cases hj : j = i₀
      · subst hj
        simp only [w, if_true, hXI, IntervalGrid.shrink]
        have hlo := ((Mx.family.intervals i₀).shrink (ContinuousMap.const _ 1)).monotone_lo p.2
          (Fin.zero_le (Fin.last (K i₀)))
        simp only [IntervalFamily.shrink, (hnM.2 p.2).1, (hnM.2 p.2).2,
          ContinuousMap.const_apply, Set.Icc.coe_one] at hlo ⊢
        exact ⟨by linarith, by norm_num⟩
      · simp only [w, if_neg hj]
        exact ⟨((X.family.intervals j).mid_mem_Ioo 0 p.2).1,
          ((X.family.intervals j).mid_mem_Ioo 0 p.2).2.trans_le
            ((X.family.intervals j).monotone_hi _ (Fin.zero_le _))⟩
    obtain ⟨p', hp', hs', htime, j, hj, t', ht'⟩ :=
      (X.family.isBordismFamily e).exists_mem_interval_over hp ht hw
    have hlt : Fin.castAdd 1 i < i₀ := Fin.lt_def.2 (by simp [i₀, i.isLt])
    have htime₀ : p'.1.2 i₀ = 1 / 2 := by rw [htime _ hlt]; simp [w]
    have hQmem := ((hXQ p' ((X.family.isBordismFamily e).mem_box p' hp')
      (by rw [htime₀]; norm_num)).1 e).1 hp'
    obtain ⟨q, hq⟩ := (gapPoint d hε (l := b.len)).surjective (p'.1, β p'.2)
    rw [← hq] at hQmem
    have hqQ := ((gapPoint_mem_inGap_part hε (hK := hK₀) (hv := hvQ)).1 hQmem).2
    obtain ⟨i', rfl⟩ := hne j (ne_of_lt (hj.trans_lt hlt))
    have hv := hvQ e q hqQ i' i'.isLt
    rw [← gapPoint_time_castAdd hε, hq] at hv
    refine IntervalFamily.notMem_standard_of_mem (hK i') t' p'.2
      ⟨lt_of_lt_of_le (by norm_num) hv.1, lt_of_le_of_lt hv.2 (by norm_num)⟩ ?_
    rw [hXI] at ht'
    obtain ⟨h₁, h₂⟩ := (Mx.family.intervals (Fin.castAdd 1 i')).lo_le_shrink
      (ContinuousMap.const _ 1) t' p'.2
    rw [hMxI] at h₁ h₂
    simp only [IntervalGrid.shrink, hMxI] at ht'
    exact ⟨h₁.trans ht'.1, ht'.2.trans h₂⟩
  -- back from the gap
  let N : BordismFamilyOfDim (d + 1) 1 m (fun i ↦ K (Fin.natAdd d i)) a.len :=
    { intervals := fun i ↦ X.family.intervals (Fin.natAdd d i)
      part := fun e ↦ gapPoint d hε ⁻¹' X.family.part e
      isBordismFamily := fun e ↦ by
        have h := ((X.family.isBordismFamily e).image_prependTimes (hgapX e)).image_affineFirst
          (inv_ne_zero hε) d (-(1 / 2) / ε)
        have heq : Bordism.affineFirst d ε⁻¹ (-(1 / 2) / ε) (inv_ne_zero hε) ''
            (prependTimesHomeomorph d 1 a.len '' X.family.part e) =
              gapPoint d hε ⁻¹' X.family.part e := by
          rw [← Homeomorph.image_symm, image_image]
          refine image_congr fun x _ ↦ Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
          show (if j < d then ε⁻¹ * (prependTimes d x.1).1 j + -(1 / 2) / ε
              else (prependTimes d x.1).1 j) =
            if j < d then ((prependTimes d x.1).1 j - 1 / 2) / ε else (prependTimes d x.1).1 j
          split_ifs
          · field_simp
            ring
          · rfl
        exact heq ▸ h
      disjoint := fun e e' h ↦ (X.family.disjoint h).preimage _ }
  have hNI : N.intervals = M.intervals.shrink (ContinuousMap.const _ 1) := funext fun i ↦ by
    show X.family.intervals (Fin.natAdd d i) = _
    rw [hXI]
    show ((M.intervals.withStandard K) (Fin.natAdd d i)).shrink _ = _
    rw [IntervalGrid.withStandard_natAdd]
    rfl
  refine ⟨N, hNI, fun e p hp ↦ ?_⟩
  have hbox : ∀ {v : Fin d → ℝ}, (∀ i, v i ∈ Icc (3 / 8 : ℝ) (5 / 8)) →
      (∀ i, (gapPoint d hε p).1.2 (Fin.castAdd 1 i) = v i) →
      timeParam (gapPoint d hε p) ∈ X.family.intervals.box := fun {v} hv hpv j ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · show (gapPoint d hε p).1.2 _ ∈ _
      have hk := hK i
      simp only [hXI, IntervalGrid.shrink, hMxI,
        IntervalFamily.shrink, IntervalFamily.standard, hpv, ContinuousMap.const_apply,
        Set.Icc.coe_one, hk, Fin.val_zero, Fin.val_last, mem_Ioo]
      norm_num
      exact ⟨by linarith [(hv i).1], by linarith [(hv i).2]⟩
    · have h := hp i
      show (gapPoint d hε p).1.2 _ ∈ _
      rw [gapPoint_time_natAdd]
      exact h
  refine ⟨fun hlt ↦ ⟨fun hpe ↦ ?_, fun hpe ↦ ?_⟩, fun hcase ↦ ?_⟩
  · have hb := (X.family.isBordismFamily e).mem_box _ hpe
    have h := ((hXQ _ hb (by rw [gapPoint_time_natAdd]; exact hlt)).1 e).1 hpe
    rw [gapPoint_snd, ← gapPoint_fst_eq] at h
    exact ((gapPoint_mem_inGap_part hε (hK := hK₀) (hv := hvQ)).1 h).2
  · have hb := hbox (v := fun i ↦ ε * p.1.1 i + 1 / 2) (fun i ↦ hvQ e _ hpe i i.isLt)
      (gapPoint_time_castAdd hε p)
    have h := hXQ _ hb (by rw [gapPoint_time_natAdd]; exact hlt)
    refine (h.1 e).2 ?_
    rw [gapPoint_snd, ← gapPoint_fst_eq]
    refine (gapPoint_mem_inGap_part hε (hK := hK₀) (hv := hvQ)).2 ⟨?_, hpe⟩
    rw [gapPoint_fst_eq]
    exact ((J₀.refines_shrink _).trans (hconst β)).mapsTo_box (q := timeParam (gapPoint d hε p))
      (hbox' _ hb (by rwa [gapPoint_time_natAdd]))
  · have hagreeM := fun hb ↦ (hlow (gapPoint d hε p) hb
      (hcase.imp (fun h ↦ h) fun h ↦ by rwa [gapPoint_time_natAdd])).1 e
    refine ⟨fun hpe ↦ ?_, fun hpe ↦ ?_⟩
    · exact ((gapPoint_mem_inGap_part hε (hK := hK) (hv := hvM)).1
        ((hagreeM ((X.family.isBordismFamily e).mem_box _ hpe)).1 hpe)).2
    · have hb := hbox (v := fun i ↦ ε * p.1.1 i + 1 / 2) (fun i ↦ hvM e _ hpe i i.isLt)
        (gapPoint_time_castAdd hε p)
      refine (hagreeM hb).2 ((gapPoint_mem_inGap_part hε (hK := hK) (hv := hvM)).2 ⟨?_, hpe⟩)
      rw [hXI] at hb
      exact (Mx.family.intervals.refines_shrink _).mapsTo_box hb

end BordismFamilyOfDim

end Canon.Bordism
