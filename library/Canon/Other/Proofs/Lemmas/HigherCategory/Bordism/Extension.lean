import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.AgreeAt
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Blend
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extending a change of the last interval to a whole family

Let a family over a normal grid restrict, on its last interval in direction `i`, to the pullback of
a family `Q` along a map `α` of parameters. Changing `α` into a map `β` along the segments between
them, in small blend steps on narrow bands below the shrunk last interval, changes the shrunk
family into one restricting there to the pullback of `Q` along `β`, without changing it at the
parameters where `α` and `β` agree.

## Main results

* `Canon.Bordism.StructuredFamily.exists_extension`
-/

open CategoryTheory Set
open scoped ContDiff

namespace Canon.Bordism

/-- The interpolation at time `τ` between two maps of parameters. -/
noncomputable def interpolate {l l' : ℕ} (α β : C(TopologicalSimplex l, TopologicalSimplex l'))
    (τ : unitInterval) : C(TopologicalSimplex l, TopologicalSimplex l') where
  toFun s := segmentPoint (α s) (β s) τ
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

theorem interpolate_zero {l l' : ℕ} (α β : C(TopologicalSimplex l, TopologicalSimplex l')) :
    interpolate α β 0 = α := by
  ext s : 2; simp [interpolate, segmentPoint]

theorem interpolate_one {l l' : ℕ} (α β : C(TopologicalSimplex l, TopologicalSimplex l')) :
    interpolate α β 1 = β := by
  ext s : 2; simp [interpolate, segmentPoint]

theorem interpolate_of_eq {l l' : ℕ} (α β : C(TopologicalSimplex l, TopologicalSimplex l'))
    (τ : unitInterval) {s : TopologicalSimplex l} (h : α s = β s) :
    interpolate α β τ s = α s := by
  apply Subtype.ext
  simp [interpolate, segmentPoint, h, ← add_smul]

theorem dist_interpolate_le {l l' : ℕ} (α β : C(TopologicalSimplex l, TopologicalSimplex l'))
    (τ τ' : unitInterval) (s : TopologicalSimplex l) :
    dist (interpolate α β τ s) (interpolate α β τ' s) ≤ |(τ : ℝ) - τ'| := by
  rw [Subtype.dist_eq]
  refine (dist_pi_le_iff (abs_nonneg _)).2 fun j ↦ ?_
  have h₁ := mem_Icc_of_mem_stdSimplex (α s).2 j
  have h₂ := mem_Icc_of_mem_stdSimplex (β s).2 j
  have h₃ : |(β s).1 j - (α s).1 j| ≤ 1 :=
    abs_sub_le_iff.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₂.1, h₁.2]⟩
  calc dist _ _ = |((τ : ℝ) - τ') * ((β s).1 j - (α s).1 j)| := by
        rw [Real.dist_eq]; congr 1
        simp only [interpolate, segmentPoint, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
    _ ≤ |(τ : ℝ) - τ'| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h₃

namespace StructuredFamily

variable {n m : ℕ} {D : FieldType n} {k k₀ : Fin n → ℕ} {a b : SimplexCategory}

/-- A family whose last interval in direction `i` is the pullback of `Q` along `α` changes into
one on the shrunk intervals whose last interval is the pullback along `β`, keeping its members at
the parameters where `α` and `β` agree and all members at times up to `1/16`. -/
theorem exists_extension (i : Fin n) (g : ∀ j, Fin (k₀ j + 1) →o Fin (k j + 1))
    (hg : ∀ j, j ≠ i → k₀ j = k j ∧ ∀ t, (g j t : ℕ) = t) (hi : k₀ i = 0)
    (hlast : ∀ t, g i t = Fin.last (k i))
    (Q : StructuredFamily (fieldStructure D) m k₀ b)
    (M : StructuredFamily (fieldStructure D) m k a)
    (hQ : Q.family.intervals.IsNormal i 0) (hM : M.family.intervals.IsNormal i (Fin.last (k i)))
    (α β : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (J₀ : IntervalGrid k₀ a.len)
    (hJ₀ : J₀ = M.family.intervals.reindex g (𝟙 a))
    (hα : J₀.Refines Q.family.intervals α)
    (hβ : (J₀.shrink (ContinuousMap.const _ 1)).Refines Q.family.intervals β)
    (hagree : M.reindex some g (𝟙 a) = Q.restrict α J₀ hα) :
    ∃ M' : StructuredFamily (fieldStructure D) m k a,
      M'.reindex some g (𝟙 a) = Q.restrict β (J₀.shrink (ContinuousMap.const _ 1)) hβ ∧
      (∀ (c : SimplexCategory) (f : c ⟶ a),
        (∀ s, α (TopologicalSimplex.map f s) = β (TopologicalSimplex.map f s)) →
        M'.reindex some (fun _ ↦ OrderHom.id) f =
          (M.restrict (ContinuousMap.id _) (M.family.intervals.shrink (ContinuousMap.const _ 1))
            (M.family.intervals.refines_shrink _)).reindex some (fun _ ↦ OrderHom.id) f) ∧
      M'.family.intervals = M.family.intervals.shrink (ContinuousMap.const _ 1) ∧
      ∀ p, timeParam p ∈ M'.family.intervals.box → α p.2 = β p.2 ∨ p.1.2 i ≤ 1 / 16 →
        M'.AgreeAt p M p := by
  set I := M.family.intervals.shrink (ContinuousMap.const _ 1) with hI
  set M₀ := M.restrict (ContinuousMap.id _) I (M.family.intervals.refines_shrink _) with hM₀
  have hg0 : ∀ j, j ≠ i → g j 0 = 0 := fun j hj ↦ Fin.ext ((hg j hj).2 0)
  have hgl : ∀ j, j ≠ i → g j (Fin.last _) = Fin.last _ := fun j hj ↦
    Fin.ext (((hg j hj).2 _).trans (hg j hj).1)
  have hhi : ∀ q ∈ I.box, q.1 i < 3 / 4 := fun q hq ↦ by
    refine (hq i).2.trans_le ?_
    simp only [hI, IntervalGrid.shrink, IntervalFamily.shrink, (hM.2 q.2).1, (hM.2 q.2).2,
      ContinuousMap.const_apply, Set.Icc.coe_one]
    norm_num
  have hJbox : ∀ q ∈ I.box, 0 < q.1 i → q ∈ J₀.box := fun q hq hpos j ↦ by
    subst hJ₀
    rcases eq_or_ne j i with rfl | hj
    · simpa [IntervalGrid.reindex, IntervalFamily.reindex, hlast, (hM.2 q.2).1, (hM.2 q.2).2, hpos]
        using (hhi q hq).trans (by norm_num)
    · simpa [IntervalGrid.reindex, IntervalFamily.reindex, hg0 j hj, hgl j hj] using
        (M.family.intervals.refines_shrink _).mapsTo_box hq j
  have hband : ∀ j, j ≠ i → ∀ t s,
      (I j).lo (g j t) s = (IntervalGrid.band k₀ a.len i j).lo t s ∧
        (I j).hi (g j t) s = (IntervalGrid.band k₀ a.len i j).hi t s := fun j hj t s ↦ by
    simp [hI, IntervalGrid.shrink, IntervalFamily.shrink, IntervalGrid.band_of_ne hj, hM.1 j hj,
      IntervalFamily.standard, (hg j hj).2 t, (hg j hj).1]
  have hrefines : ∀ c : ℝ, 1 / 16 ≤ c →
      I.RefinesOn (IntervalGrid.band k₀ a.len i) {q | c < q.1 i} := fun c hc ↦ by
    refine ⟨fun q hq hcq j ↦ ?_, fun q hq hcq j t ht ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [IntervalGrid.band_self]
        exact ⟨hc.trans_lt hcq, (hhi q hq).trans (by norm_num [IntervalFamily.band])⟩
      · rw [← (hband j hj 0 q.2).1, ← (hband j hj (Fin.last _) q.2).2, hg0 j hj, hgl j hj]
        exact hq j
    · rcases eq_or_ne j i with rfl | hj
      · exact ⟨0, by
          rw [IntervalGrid.band_self]
          exact ⟨hc.trans hcq.le, (hhi q hq).le.trans (by norm_num [IntervalFamily.band])⟩⟩
      · have ht' : g j ⟨t, by have := t.isLt; rw [(hg j hj).1]; exact this⟩ = t :=
          Fin.ext ((hg j hj).2 _)
        exact ⟨_, (hband j hj _ q.2).1 ▸ (hband j hj _ q.2).2 ▸ ht'.symm ▸ ht⟩
  have h₀ : ∀ p : Point n a.len, timeParam p ∈ I.box → M₀.AgreeAt p M p := fun p hp ↦
    agreeAt_restrict M (ContinuousMap.id _) I (M.family.intervals.refines_shrink _) hp
  have hM₀I : M₀.family.intervals = I := rfl
  clear_value M₀
  obtain ⟨δ, hδ, hblend⟩ := exists_blend i hi Q hQ
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
  let N : ℝ := (K : ℝ) + 1
  have hN : 0 < N := by positivity
  let d : ℝ := 1 / (16 * N)
  have hd : 0 < d := by positivity
  let bd : ℕ → ℝ := fun j ↦ 1 / 16 + 2 * d * j
  let τ : ℕ → unitInterval := fun j ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (j / N)
  let γ := fun j ↦ interpolate α β (τ j)
  have key : ∀ j : ℕ, ∃ x : StructuredFamily (fieldStructure D) m k a, x.family.intervals = I ∧
      (∀ p, timeParam p ∈ I.box → bd j < p.1.2 i → x.AgreeAt p Q (p.1, γ j p.2)) ∧
      (∀ p, timeParam p ∈ I.box → α p.2 = β p.2 → x.AgreeAt p M p) ∧
      ∀ p, timeParam p ∈ I.box → p.1.2 i ≤ 1 / 16 → x.AgreeAt p M p := by
    intro j
    induction j with
    | zero =>
      refine ⟨M₀, hM₀I, fun p hp hlt ↦ (h₀ p hp).trans ?_, fun p hp _ ↦ h₀ p hp,
        fun p hp _ ↦ h₀ p hp⟩
      have hp₀ : timeParam p ∈ J₀.box := hJbox _ hp (lt_trans (by norm_num [bd]) hlt)
      have h₁ := agreeAt_reindex M g (𝟙 a) (p := p) (hJ₀ ▸ hp₀)
      rw [hagree] at h₁
      have h₂ := h₁.symm.trans (agreeAt_restrict Q α J₀ hα hp₀)
      have hγ : γ 0 = α := by
        simp [γ, τ, interpolate_zero]
      simpa [hγ] using h₂
    | succ j ih =>
      obtain ⟨x, hx, hxQ, hxM, hxlow⟩ := ih
      have hdist : ∀ s, dist (γ j s) (γ (j + 1) s) < δ := fun s ↦ by
        refine (dist_interpolate_le α β _ _ s).trans_lt (lt_of_le_of_lt ?_ hK)
        refine (abs_projIcc_sub_projIcc zero_le_one).trans (le_of_eq ?_)
        rw [div_sub_div_same, show ((j : ℝ) - ((j + 1 : ℕ) : ℝ)) = -1 by push_cast; ring,
          abs_div, abs_neg, abs_one, abs_of_pos hN]
      obtain ⟨G, hG, hGQ⟩ := hblend a (γ j) (γ (j + 1)) hdist
        (fun t ↦ Real.smoothTransition ((t - (bd j + d)) / d))
        (Real.smoothTransition.contDiff.comp (by fun_prop))
        fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hbd : 1 / 16 ≤ bd j := le_add_of_nonneg_right (by positivity)
      have hbox : ∀ p : Point n a.len, timeParam p ∈ I.box → bd j < p.1.2 i →
          timeParam p ∈ (IntervalGrid.band k₀ a.len i).box := fun p hp hlt ↦
        (hrefines _ hbd).mem_box _ hp hlt
      obtain ⟨z, hz, hzU, hzV⟩ := exists_of_cover x G (J := I)
        (U := {q | q.1 i < bd j + d}) (V := {q | bd j < q.1 i})
        (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const (by fun_prop))
        (fun q _ ↦ (lt_or_ge (q.1 i) (bd j + d)).imp id fun h ↦ lt_of_lt_of_le (by linarith) h)
        (hx ▸ ⟨fun _ h _ ↦ h, fun _ _ _ i t h ↦ ⟨t, h⟩⟩) (hG ▸ hrefines _ hbd)
        fun p hp hpU hpV ↦ (hxQ p hp hpV).trans (AgreeAt.symm (hGQ (γ j) p (hbox p hp hpV)
          (Or.inl ⟨Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_lt hpU)) hd.le), rfl⟩)))
      refine ⟨z, hz, fun p hp hlt ↦ ?_, fun p hp hαβ ↦ ?_, fun p hp hlow ↦
        (hzU p hp (show p.1.2 i < bd j + d by linarith)).trans (hxlow p hp hlow)⟩
      · have hb : bd (j + 1) = bd j + d + d := by simp only [bd]; push_cast; ring
        have hpV : bd j < p.1.2 i := by linarith
        refine (hzV p hp hpV).trans (hGQ (γ (j + 1)) p (hbox p hp hpV) (Or.inr (Or.inl ⟨?_, rfl⟩)))
        refine Real.smoothTransition.one_of_one_le ((one_le_div hd).2 ?_)
        linarith
      · have heq : γ j p.2 = γ (j + 1) p.2 :=
          (interpolate_of_eq α β _ hαβ).trans (interpolate_of_eq α β _ hαβ).symm
        rcases lt_or_ge (p.1.2 i) (bd j + d) with h | h
        · exact (hzU p hp h).trans (hxM p hp hαβ)
        · have hpV : bd j < p.1.2 i := lt_of_lt_of_le (by linarith) h
          refine (hzV p hp hpV).trans (AgreeAt.trans (hGQ (γ j) p (hbox p hp hpV)
            (Or.inr (Or.inr ⟨heq, rfl⟩))) ?_)
          exact (hxQ p hp hpV).symm.trans (hxM p hp hαβ)
  obtain ⟨M', hM', hQ', hM'', hlow'⟩ := key (K + 1)
  refine ⟨M', eq_of_agreeAt ?_ fun p hp ↦ ?_, fun c f hf ↦ eq_of_agreeAt ?_ fun p hp ↦ ?_,
    hM', fun p hp h ↦ h.elim (hM'' p (hM' ▸ hp)) (hlow' p (hM' ▸ hp))⟩
  · change M'.family.intervals.reindex g (𝟙 a) = J₀.shrink _
    rw [hM', hI, IntervalGrid.shrink_reindex, ← hJ₀]
    rfl
  · have hp' : timeParam p ∈ (M'.family.intervals.reindex g (𝟙 a)).box := hp
    have hpI : timeParam p ∈ I.box := by
      simpa [← hM'] using M'.family.intervals.mapsTo_box_reindex g (𝟙 a) hp'
    have hpJ : timeParam p ∈ (J₀.shrink (ContinuousMap.const _ 1)).box := by
      rwa [hM', hI, IntervalGrid.shrink_reindex, ← hJ₀] at hp'
    have hlow : 1 / 4 < p.1.2 i := by
      have h := (hpJ i).1
      subst hJ₀
      simp only [timeParam, IntervalGrid.shrink, IntervalFamily.shrink, IntervalGrid.reindex,
        IntervalFamily.reindex, TopologicalSimplex.map_id, Function.comp_apply,
        ContinuousMap.id_apply, hlast, (hM.2 p.2).1, (hM.2 p.2).2, ContinuousMap.const_apply,
        Set.Icc.coe_one] at h
      linarith
    have hlt : bd (K + 1) < p.1.2 i := by
      refine lt_trans (lt_of_eq_of_lt ?_ (show (3 : ℝ) / 16 < 1 / 4 by norm_num)) hlow
      simp only [bd, d, N]
      push_cast
      field_simp
      norm_num
    have hγ : γ (K + 1) = β := by
      simp [γ, τ, N, show ((K : ℝ) + 1) / ((K : ℝ) + 1) = 1 from div_self (by positivity),
        interpolate_one]
    have h₁ := agreeAt_reindex M' g (𝟙 a) hp'
    have h₂ := hQ' p hpI hlt
    rw [hγ] at h₂
    simpa using (h₁.trans (by simpa using h₂)).trans (agreeAt_restrict Q β _ hβ hpJ).symm
  · change M'.family.intervals.reindex _ f = M₀.family.intervals.reindex _ f
    rw [hM', hM₀I]
  · have hp' : timeParam p ∈ (M'.family.intervals.reindex (fun _ ↦ OrderHom.id) f).box := hp
    have hp₀ : timeParam p ∈ (I.reindex (fun _ ↦ OrderHom.id) f).box := hM' ▸ hp'
    have hpI : timeParam (p.1, TopologicalSimplex.map f p.2) ∈ I.box :=
      I.mapsTo_box_reindex (fun _ ↦ OrderHom.id) f (x := timeParam p) hp₀
    refine ((agreeAt_reindex M' _ f hp').trans ((hM'' _ hpI (hf p.2)).trans ?_))
    exact ((agreeAt_reindex M₀ _ f (hM₀I ▸ hp₀)).trans (h₀ _ hpI)).symm

end StructuredFamily

end Canon.Bordism
