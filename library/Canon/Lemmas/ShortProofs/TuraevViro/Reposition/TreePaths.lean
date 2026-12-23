/-
Curves of paths of edges which share their first steps.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.HoledDisc
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.PathSpine

/-!
# Branching paths

Two paths of edges which share their first `j` steps, the later vertices of the first off the
second, have curves which agree up to the time `j / m` and are apart afterwards.  A path of edges
whose inner points lie off the circles of a planar model, not above the axis, has a lower arc as
its curve.

## Main results

* `IsPathCurve.eqOn_of_shared`, `IsPathCurve.notMem_image_of_shared`: the branch.
* `IsPathCurve.exists_branch`: the branch in the form slides take it.
* `IsPathCurve.isLowerArc`: the lower arc.
-/

open Set Function AbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {X : Type*} [TopologicalSpace X] {n m m' j : ℕ}
  {L : AbstractSimplicialComplex (Fin n)} {h : L.stdRealization ≃ₜ X}
  {v : Fin (m + 1) → Fin n} {α β : ℝ → X}

/-- The curves agree while their paths do. -/
theorem IsPathCurve.eqOn_of_shared {w : Fin (m + 1) → Fin n} (hm : 0 < m)
    (hα : IsPathCurve h v α) (hβ : IsPathCurve h w β)
    (hvw : ∀ a : Fin (m + 1), (a : ℕ) ≤ j → v a = w a) :
    EqOn α β (Icc 0 ((j : ℝ) / m) ∩ Icc 0 1) := by
  rintro t ⟨htj, ht⟩
  obtain ⟨hy, e⟩ := hα t ht
  obtain ⟨hy', e'⟩ := hβ t ht
  refine e.trans ((congrArg h (Subtype.ext ?_)).trans e'.symm)
  obtain ⟨a, s, hs, hts⟩ := exists_param hm ht
  have hle : ((a : ℕ) : ℝ) + s ≤ j := by
    rw [← hts]
    have := htj.2
    rw [le_div_iff₀ (by exact_mod_cast hm)] at this
    linarith
  show pathPoint v t = pathPoint w t
  rw [pathPoint_eq v a hs hts, pathPoint_eq w a hs hts]
  have haj : (a : ℕ) ≤ j := by exact_mod_cast le_trans (le_add_of_nonneg_right hs.1) hle
  rcases haj.eq_or_lt with haj' | haj'
  · obtain rfl : s = 0 := le_antisymm (by
      rw [haj'] at hle
      linarith) hs.1
    simp [hvw a.castSucc (by simpa using haj)]
  · rw [hvw a.castSucc (by simpa using haj), hvw a.succ (by simpa using haj')]

/-- The curve leaves that of a path which has none of its later vertices. -/
theorem IsPathCurve.notMem_image_of_shared {w : Fin (m' + 1) → Fin n} (hm : 0 < m) (hm' : 0 < m')
    (hw : Injective w) (hv : Injective v) (hα : IsPathCurve h v α) (hβ : IsPathCurve h w β)
    (hoff : ∀ a : Fin (m + 1), j < (a : ℕ) → ∀ b, v a ≠ w b) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / m) 1) : α t ∉ β '' Icc 0 1 := by
  rintro ⟨t', ht', e⟩
  have ht0 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans (by positivity) ht.1.le, ht.2.le⟩
  obtain ⟨hy, e₁⟩ := hα t ht0
  obtain ⟨hy', e₂⟩ := hβ t' ht'
  have epp : pathPoint w t' = pathPoint v t :=
    congrArg Subtype.val (h.injective (e₂.symm.trans (e.trans e₁)))
  obtain ⟨a, s, hs, hts⟩ := exists_param hm ht0
  have hlt : (j : ℝ) < (a : ℕ) + s := by
    rw [← hts]
    have := ht.1
    rw [div_lt_iff₀ (by exact_mod_cast hm)] at this
    linarith
  obtain ⟨b, hb, hpos⟩ : ∃ b : Fin (m + 1), j < (b : ℕ) ∧ pathPoint v t (v b) ≠ 0 := by
    rw [pathPoint_eq v a hs hts]
    rcases hs.1.eq_or_lt with rfl | hs0
    · refine ⟨a.castSucc, by exact_mod_cast (by simpa using hlt : (j : ℝ) < (a : ℕ)), ?_⟩
      simp
    · refine ⟨a.succ, ?_, ?_⟩
      · rw [Fin.val_succ]
        have : (j : ℝ) < ((a : ℕ) + 1 : ℕ) := by
          push_cast
          linarith [hs.2]
        exact_mod_cast this
      · simp [hv.eq_iff, Fin.ext_iff, hs0.ne']
  obtain ⟨c, hc⟩ := mem_iUnion.1 ((pathPoint_image hm' hw).subset (mem_image_of_mem _ ht'))
  rw [epp] at hc
  refine hpos (hc.2 _ ?_)
  simp [hoff b hb c.castSucc, hoff b hb c.succ]

/-- **The branch of a path**: up to some time its curve runs in that of the other, afterwards
apart from it. -/
theorem IsPathCurve.exists_branch {w : Fin (m + 1) → Fin n} (hjm : j < m) (hv : Injective v)
    (hw : Injective w) (hα : IsPathCurve h v α) (hβ : IsPathCurve h w β)
    (hvw : ∀ a : Fin (m + 1), (a : ℕ) ≤ j → v a = w a)
    (hoff : ∀ a : Fin (m + 1), j < (a : ℕ) → ∀ b, v a ≠ w b) :
    ∃ t ∈ Ico (0 : ℝ) 1, MapsTo α (Icc 0 t) (β '' Icc 0 1) ∧
      ∀ s ∈ Ioo t 1, α s ∉ β '' Icc 0 1 := by
  have hm : 0 < m := by omega
  have hlt : (j : ℝ) / m < 1 := (div_lt_one (by exact_mod_cast hm)).2 (by exact_mod_cast hjm)
  refine ⟨(j : ℝ) / m, ⟨by positivity, hlt⟩, fun s hs => ?_,
    fun s hs => IsPathCurve.notMem_image_of_shared hm hm hw hv hα hβ hoff hs⟩
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hlt.le⟩
  exact ⟨s, hs1, (IsPathCurve.eqOn_of_shared hm hα hβ hvw ⟨hs, hs1⟩).symm⟩

variable {k : ℕ} {cen rad : Fin k → ℝ} {κ : X → ℂ}

/-- **A lower arc**: the curve of a path whose points other than its ends are off the circles and
not above the axis. -/
theorem IsPathCurve.isLowerArc (hm : 0 < m) (hv : Injective v) (hα : IsPathCurve h v α)
    (hseg : ∀ a : Fin m, ∀ y ∈ (closedFace {v a.castSucc, v a.succ} : Set (Fin n → ℝ)),
      ∀ hy : y ∈ L.stdRealization, y ≠ Pi.single (v 0) 1 → y ≠ Pi.single (v (Fin.last m)) 1 →
        h ⟨y, hy⟩ ∉ rimPoints κ cen rad ∧ (κ (h ⟨y, hy⟩)).im ≤ 0) :
    IsLowerArc κ cen rad (α 0) (α 1) α where
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmem : ∀ t : Icc (0 : ℝ) 1, pathPoint v t ∈ L.stdRealization := fun t => (hα t t.2).1
    refine (h.continuous.comp
      (((continuous_pathPoint v).comp continuous_subtype_val).subtype_mk hmem)).congr fun t => ?_
    exact (hα t t.2).2.symm
  injOn s hs t ht e := by
    obtain ⟨_, e₁⟩ := hα s hs
    obtain ⟨_, e₂⟩ := hα t ht
    exact injOn_pathPoint hv hm hs ht
      (congrArg Subtype.val (h.injective (e₁.symm.trans (e.trans e₂))))
  left := rfl
  right := rfl
  inner t ht := by
    obtain ⟨hy, e⟩ := hα t (Ioo_subset_Icc_self ht)
    obtain ⟨a, ha⟩ := mem_iUnion.1
      ((pathPoint_image hm hv).subset (mem_image_of_mem _ (Ioo_subset_Icc_self ht)))
    rw [e]
    refine hseg a _ ha hy ?_ ?_
    · exact fun e' => ht.1.ne' (injOn_pathPoint hv hm (Ioo_subset_Icc_self ht)
        (left_mem_Icc.2 zero_le_one) (e'.trans (pathPoint_zero v).symm))
    · exact fun e' => ht.2.ne (injOn_pathPoint hv hm (Ioo_subset_Icc_self ht)
        (right_mem_Icc.2 zero_le_one) (e'.trans (pathPoint_one v).symm))

end ShortProofs.TuraevViroExtended
