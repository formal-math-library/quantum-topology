import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Knots
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# A common grid for finitely many grids

Changes of time through knots inside the intervals take each of finitely many grids to a grid
which all of them dominate: its box is the unit cube and its intervals are small neighbourhoods of
equally spaced points. Interpolating with the identity gives a path of such changes.
-/

open CategoryTheory Set
open scoped ContDiff

namespace Canon.Bordism

variable {n m k l : ℕ}

namespace IntervalFamily

/-- Convex combination of two interval families. -/
def combine (I J : IntervalFamily k l) (u : C(TopologicalSimplex l, unitInterval)) :
    IntervalFamily k l where
  lo t s := (1 - (u s : ℝ)) * I.lo t s + u s * J.lo t s
  hi t s := (1 - (u s : ℝ)) * I.hi t s + u s * J.hi t s
  continuous_lo t := by
    have h₁ := I.continuous_lo t
    have h₂ := J.continuous_lo t
    have h₃ : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    fun_prop
  continuous_hi t := by
    have h₁ := I.continuous_hi t
    have h₂ := J.continuous_hi t
    have h₃ : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
    fun_prop
  lo_lt_hi t s := by
    obtain ⟨h₀, h₁⟩ := (u s).2
    rcases h₀.eq_or_lt with h | h
    · simp [← h, I.lo_lt_hi t s]
    · nlinarith [I.lo_lt_hi t s, J.lo_lt_hi t s]
  monotone_lo s t t' h := by
    have h₁ := mul_le_mul_of_nonneg_left (I.monotone_lo s h) (sub_nonneg.2 (u s).2.2)
    have h₂ := mul_le_mul_of_nonneg_left (J.monotone_lo s h) (u s).2.1
    linarith
  monotone_hi s t t' h := by
    have h₁ := mul_le_mul_of_nonneg_left (I.monotone_hi s h) (sub_nonneg.2 (u s).2.2)
    have h₂ := mul_le_mul_of_nonneg_left (J.monotone_hi s h) (u s).2.1
    linarith

/-- A point chosen inside the `t`-th interval, increasing in `t`. -/
noncomputable def innerPoint (I : IntervalFamily k l) (t : Fin (k + 1))
    (s : TopologicalSimplex l) : ℝ :=
  I.lo t s + ((t : ℝ) + 1) / (k + 2) * (I.hi t s - I.lo t s)

theorem innerPoint_mem (I : IntervalFamily k l) (t : Fin (k + 1)) (s : TopologicalSimplex l) :
    I.innerPoint t s ∈ Ioo (I.lo t s) (I.hi t s) := by
  have ht : ((t : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Nat.lt_succ_iff.1 t.2)
  have h0 : 0 < ((t : ℝ) + 1) / (k + 2) := by positivity
  have h1 : ((t : ℝ) + 1) / (k + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have := I.lo_lt_hi t s
  exact ⟨lt_add_of_pos_right _ (mul_pos h0 (sub_pos.2 this)), by
    unfold innerPoint
    nlinarith⟩

theorem strictMono_innerPoint (I : IntervalFamily k l) (s : TopologicalSimplex l) :
    StrictMono fun t ↦ I.innerPoint t s := fun t t' h ↦ by
  set p := ((t : ℝ) + 1) / (k + 2)
  set q := ((t' : ℝ) + 1) / (k + 2)
  have ht : ((t' : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Nat.lt_succ_iff.1 t'.2)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hpq : p < q := div_lt_div_of_pos_right
    (add_lt_add_left (Nat.cast_lt.2 (Fin.lt_def.1 h)) 1) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (I.monotone_lo s h.le) (sub_nonneg.2 hq1)
  have h₂ := mul_le_mul_of_nonneg_left (I.monotone_hi s h.le) hq0
  have h₃ := mul_pos (sub_pos.2 hpq) (sub_pos.2 (I.lo_lt_hi t s))
  show I.lo t s + p * (I.hi t s - I.lo t s) < I.lo t' s + q * (I.hi t' s - I.lo t' s)
  nlinarith

/-- The outer end points and the chosen inner points. -/
noncomputable def knots (I : IntervalFamily k l) (s : TopologicalSimplex l) : Fin (k + 1 + 2) → ℝ :=
  Fin.cons (I.lo 0 s) (Fin.snoc (fun t ↦ I.innerPoint t s) (I.hi (Fin.last k) s))

theorem strictMono_knots (I : IntervalFamily k l) (s : TopologicalSimplex l) :
    StrictMono (I.knots s) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [knots, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    exact (show (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) from rfl) ▸
      (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (I.hi (Fin.last k) s) (fun t ↦ I.innerPoint t s) 0).symm ▸
        (I.innerPoint_mem 0 s).1
  · simp only [knots, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Fin.succ_last, Fin.snoc_last]
      exact (I.innerPoint_mem _ s).2
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      exact I.strictMono_innerPoint s Fin.castSucc_lt_succ

theorem continuous_knots (I : IntervalFamily k l) : Continuous I.knots := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [knots] using I.continuous_lo 0
  · refine Fin.lastCases ?_ (fun t ↦ ?_) j
    · simpa [knots] using I.continuous_hi (Fin.last k)
    · simp only [knots, Fin.cons_succ, Fin.snoc_castSucc, innerPoint]
      exact (I.continuous_lo t).add
        (continuous_const.mul ((I.continuous_hi t).sub (I.continuous_lo t)))

/-- The change of time taking the knots to equally spaced points. -/
noncomputable def straighten (I : IntervalFamily k l) (q : ℝ × TopologicalSimplex l) : ℝ :=
  knotMap (I.knots q.2) q.1

theorem straighten_lo_zero (I : IntervalFamily k l) (s : TopologicalSimplex l) :
    I.straighten (I.lo 0 s, s) = 0 := by
  rw [straighten, show (I.lo 0 s : ℝ) = I.knots s 0 by rw [knots, Fin.cons_zero],
    knotMap_knot (I.strictMono_knots s)]
  simp

theorem straighten_hi_last (I : IntervalFamily k l) (s : TopologicalSimplex l) :
    I.straighten (I.hi (Fin.last k) s, s) = 1 := by
  rw [straighten, show (I.hi (Fin.last k) s : ℝ) = I.knots s (Fin.last _) by
    rw [knots, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last],
    knotMap_knot (I.strictMono_knots s)]
  simp only [Fin.val_last]
  push_cast
  field_simp
  ring

theorem strictMono_straighten (I : IntervalFamily k l) (s : TopologicalSimplex l) :
    StrictMono fun x ↦ I.straighten (x, s) :=
  strictMono_of_deriv_pos fun x ↦ deriv_knotMap_pos (I.strictMono_knots s) x

theorem straighten_lo_lt (I : IntervalFamily k l) (t : Fin (k + 1)) (s : TopologicalSimplex l) :
    I.straighten (I.lo t s, s) < ((t : ℝ) + 1) / (k + 2) ∧
      ((t : ℝ) + 1) / (k + 2) < I.straighten (I.hi t s, s) := by
  have h : I.straighten (I.innerPoint t s, s) = ((t : ℝ) + 1) / (k + 2) := by
    rw [straighten, show I.innerPoint t s = I.knots s t.castSucc.succ by
      rw [knots, Fin.cons_succ, Fin.snoc_castSucc], knotMap_knot (I.strictMono_knots s)]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  rw [← h]
  exact ⟨I.strictMono_straighten s (I.innerPoint_mem t s).1,
    I.strictMono_straighten s (I.innerPoint_mem t s).2⟩

theorem isSmoothAlongFibres_straighten (I : IntervalFamily k l) :
    IsSmoothAlongFibres I.straighten univ :=
  isSmoothAlongFibres_knotMap I.continuous_knots I.strictMono_knots

/-- A positive radius below all gaps between the images of end points and the inner points. -/
noncomputable def radius (I : Fin m → IntervalFamily k l) (s : TopologicalSimplex l) : ℝ :=
  1 / ((k : ℝ) + 2 + ∑ β, ∑ t : Fin (k + 1),
    (1 / (((t : ℝ) + 1) / (k + 2) - (I β).straighten ((I β).lo t s, s)) +
      1 / ((I β).straighten ((I β).hi t s, s) - ((t : ℝ) + 1) / (k + 2))))

theorem radius_spec (I : Fin m → IntervalFamily k l) (s : TopologicalSimplex l) :
    0 < radius I s ∧ radius I s ≤ 1 / ((k : ℝ) + 2) ∧ ∀ β (t : Fin (k + 1)),
      (I β).straighten ((I β).lo t s, s) ≤ ((t : ℝ) + 1) / (k + 2) - radius I s ∧
      ((t : ℝ) + 1) / (k + 2) + radius I s ≤ (I β).straighten ((I β).hi t s, s) := by
  set A : Fin m → Fin (k + 1) → ℝ := fun β t ↦
    ((t : ℝ) + 1) / (k + 2) - (I β).straighten ((I β).lo t s, s)
  set B : Fin m → Fin (k + 1) → ℝ := fun β t ↦
    (I β).straighten ((I β).hi t s, s) - ((t : ℝ) + 1) / (k + 2)
  have hA : ∀ β t, 0 < A β t := fun β t ↦ sub_pos.2 ((I β).straighten_lo_lt t s).1
  have hB : ∀ β t, 0 < B β t := fun β t ↦ sub_pos.2 ((I β).straighten_lo_lt t s).2
  set S := ∑ β, ∑ t, (1 / A β t + 1 / B β t)
  have hS : 0 ≤ S := Finset.sum_nonneg fun β _ ↦ Finset.sum_nonneg fun t _ ↦
    (add_pos (one_div_pos.2 (hA β t)) (one_div_pos.2 (hB β t))).le
  have hr : radius I s = 1 / ((k : ℝ) + 2 + S) := rfl
  refine ⟨hr ▸ one_div_pos.2 (by positivity), hr ▸ one_div_le_one_div_of_le (by positivity)
    (by linarith), fun β t ↦ ?_⟩
  have hterm : 1 / A β t + 1 / B β t ≤ S :=
    (Finset.single_le_sum (f := fun t ↦ 1 / A β t + 1 / B β t)
      (fun t _ ↦ (add_pos (one_div_pos.2 (hA β t)) (one_div_pos.2 (hB β t))).le)
      (Finset.mem_univ t)).trans
      (Finset.single_le_sum (f := fun β ↦ ∑ t, (1 / A β t + 1 / B β t))
        (fun β _ ↦ Finset.sum_nonneg fun t _ ↦
          (add_pos (one_div_pos.2 (hA β t)) (one_div_pos.2 (hB β t))).le) (Finset.mem_univ β))
  have hk : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have hrA : radius I s ≤ A β t := by
    rw [hr, ← one_div_one_div (A β t)]
    exact one_div_le_one_div_of_le (one_div_pos.2 (hA β t))
      (by linarith [(one_div_pos.2 (hB β t)).le])
  have hrB : radius I s ≤ B β t := by
    rw [hr, ← one_div_one_div (B β t)]
    exact one_div_le_one_div_of_le (one_div_pos.2 (hB β t))
      (by linarith [(one_div_pos.2 (hA β t)).le])
  constructor <;> [(have := hrA); (have := hrB)] <;> simp only [A, B] at this <;> linarith

theorem continuous_radius (I : Fin m → IntervalFamily k l) : Continuous (radius I) := by
  have hc : ∀ β, Continuous fun q : ℝ × TopologicalSimplex l ↦ (I β).straighten q := fun β ↦
    continuousOn_univ.1 (I β).isSmoothAlongFibres_straighten.continuousOn
  refine continuous_const.div ?_ fun s h ↦ ?_
  · refine continuous_const.add (continuous_finsetSum _ fun β _ ↦ continuous_finsetSum _ fun t _ ↦
      (continuous_const.div ?_ fun s ↦ (sub_pos.2 ((I β).straighten_lo_lt t s).1).ne').add
        (continuous_const.div ?_ fun s ↦ (sub_pos.2 ((I β).straighten_lo_lt t s).2).ne'))
    · exact continuous_const.sub ((hc β).comp (((I β).continuous_lo t).prodMk continuous_id))
    · exact ((hc β).comp (((I β).continuous_hi t).prodMk continuous_id)).sub continuous_const
  · have h' := (radius_spec I s).1
    rw [radius, h] at h'
    simp at h'

/-- The grid dominated by the straightenings of finitely many interval families. -/
noncomputable def common (I : Fin m → IntervalFamily k l) : IntervalFamily k l where
  lo t s := if t = 0 then 0 else ((t : ℝ) + 1) / (k + 2) - radius I s
  hi t s := if t = Fin.last k then 1 else ((t : ℝ) + 1) / (k + 2) + radius I s
  continuous_lo t := by
    have := continuous_radius I
    split_ifs <;> fun_prop
  continuous_hi t := by
    have := continuous_radius I
    split_ifs <;> fun_prop
  lo_lt_hi t s := by
    obtain ⟨h₀, h₁, -⟩ := radius_spec I s
    have ht : ((t : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Nat.lt_succ_iff.1 t.2)
    have hpos : (0 : ℝ) < ((t : ℝ) + 1) / (k + 2) := by positivity
    have hlt : ((t : ℝ) + 1) / (k + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    split_ifs <;> linarith
  monotone_lo s t t' h := by
    dsimp only
    split_ifs with ha hb hb
    · rfl
    · obtain ⟨-, h₁, -⟩ := radius_spec I s
      have : 1 / ((k : ℝ) + 2) ≤ ((t' : ℝ) + 1) / (k + 2) :=
        div_le_div_of_nonneg_right (by simp) (by positivity)
      linarith
    · exact absurd (le_antisymm (hb ▸ h) (Fin.zero_le t)) ha
    · exact sub_le_sub_right (div_le_div_of_nonneg_right
        (by simpa using Fin.le_def.1 h) (by positivity)) _
  monotone_hi s t t' h := by
    dsimp only
    split_ifs with ha hb hb
    · rfl
    · exact absurd (le_antisymm (Fin.le_last t') (ha ▸ h)) hb
    · obtain ⟨-, h₁, -⟩ := radius_spec I s
      have ht : ((t : ℕ) : ℝ) + 1 ≤ k := by
        exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.1 t.2)
          fun e ↦ ha (Fin.ext e))
      have : ((t : ℝ) + 1) / (k + 2) + 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [← add_div, div_le_one (by positivity)]; linarith
      linarith
    · exact add_le_add_left (div_le_div_of_nonneg_right
        (by simpa using Fin.le_def.1 h) (by positivity)) _ |>.trans_eq rfl

theorem common_spec (I : Fin m → IntervalFamily k l) (s : TopologicalSimplex l) :
    ((common I).lo 0 s = 0 ∧ (common I).hi (Fin.last k) s = 1) ∧ ∀ β t,
      (I β).straighten ((I β).lo t s, s) ≤ (common I).lo t s ∧
      (common I).hi t s ≤ (I β).straighten ((I β).hi t s, s) := by
  refine ⟨⟨by simp [common], by simp [common]⟩, fun β t ↦ ?_⟩
  obtain ⟨-, -, h⟩ := radius_spec I s
  constructor
  · by_cases ht : t = 0
    · subst ht
      simp [common, straighten_lo_zero]
    · simpa [common, ht] using (h β t).1
  · by_cases ht : t = Fin.last k
    · subst ht
      simp [common, straighten_hi_last]
    · simpa [common, ht] using (h β t).2

end IntervalFamily

variable {k : Fin n → ℕ}

/-- The grid dominated by the straightenings of finitely many grids. -/
noncomputable def IntervalGrid.common (I : Fin m → IntervalGrid k l) : IntervalGrid k l :=
  fun i ↦ IntervalFamily.common fun β ↦ I β i

/-- Convex combination of two grids. -/
def IntervalGrid.combine (I J : IntervalGrid k l) (u : C(TopologicalSimplex l, unitInterval)) :
    IntervalGrid k l :=
  fun i ↦ (I i).combine (J i) u

/-- The path of moves from the identity to a straightening. -/
noncomputable def AmbientMove.straighten (I : IntervalGrid k l)
    (u b : C(TopologicalSimplex l, unitInterval)) (w : C(TopologicalSimplex l, ℝ)) :
    AmbientMove n l where
  mix := b
  shift := w
  time i q := (1 - (u q.2 : ℝ)) * q.1 + u q.2 * (I i).straighten q
  smooth_time i := by
    have h₁ : IsSmoothAlongFibres
        (fun q : ℝ × TopologicalSimplex l ↦ (1 - (u q.2 : ℝ)) * q.1) univ :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ ↦ (1 - x.2) * x.1) (by fun_prop)
        (continuous_subtype_val.comp u.continuous) univ
    have hmul : IsSmoothAlongFibres
        (fun q : (ℝ) × TopologicalSimplex l ↦ (u q.2 : ℝ) * q.1) univ :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ ↦ x.2 * x.1) (by fun_prop)
        (continuous_subtype_val.comp u.continuous) univ
    have h₂ : IsSmoothAlongFibres
        (fun q : ℝ × TopologicalSimplex l ↦ (u q.2 : ℝ) * (I i).straighten q) univ :=
      (hmul.comp (I i).isSmoothAlongFibres_straighten isOpen_univ isOpen_univ
        (mapsTo_univ _ _)).congr isOpen_univ fun q _ ↦ rfl
    exact h₁.add h₂
  deriv_time_pos i t s := by
    have hg : DifferentiableAt ℝ (fun r ↦ (I i).straighten (r, s)) t :=
      ((I i).isSmoothAlongFibres_straighten.1 (t, s) trivial).differentiableAt (by simp)
    have h : HasDerivAt (fun r ↦ (1 - (u s : ℝ)) * r + u s * (I i).straighten (r, s))
        ((1 - (u s : ℝ)) + u s * deriv (fun r ↦ (I i).straighten (r, s)) t) t :=
      (((hasDerivAt_id t).const_mul _).congr_deriv (mul_one _)).add (hg.hasDerivAt.const_mul _)
    rw [h.deriv]
    have hp : 0 < deriv (fun r ↦ (I i).straighten (r, s)) t :=
      deriv_knotMap_pos ((I i).strictMono_knots s) t
    obtain ⟨h₀, h₁⟩ := (u s).2
    rcases h₁.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg h₀ hp.le)
    · simp [h, hp]

/-- A straightening path maps each grid to its path towards the common grid. -/
theorem AmbientMove.mapsGrid_straighten (I : Fin m → IntervalGrid k l) (β : Fin m)
    (u b : C(TopologicalSimplex l, unitInterval)) (w : C(TopologicalSimplex l, ℝ)) :
    (AmbientMove.straighten (I β) u b w).MapsGrid (I β)
      ((I β).combine (IntervalGrid.common I) u) := by
  have hs := fun i s ↦ IntervalFamily.common_spec (fun γ ↦ I γ i) s
  refine ⟨fun i s ↦ ?_, fun i s ↦ ?_, fun i j s t _ ht ↦ ?_⟩
  · simp [straighten, IntervalGrid.combine, IntervalFamily.combine, IntervalGrid.common,
      (hs i s).1.1, IntervalFamily.straighten_lo_zero]
  · simp [straighten, IntervalGrid.combine, IntervalFamily.combine, IntervalGrid.common,
      (hs i s).1.2, IntervalFamily.straighten_hi_last]
  · set F := AmbientMove.straighten (I β) u b w
    obtain ⟨hlo, hhi⟩ := (hs i s).2 β j
    obtain ⟨hu₀, -⟩ := (u s).2
    have h₁ := mul_le_mul_of_nonneg_left hlo hu₀
    have h₂ := mul_le_mul_of_nonneg_left hhi hu₀
    constructor
    · refine (F.strictMono_time i s).le_iff_le.1 (le_trans ?_ ht.1)
      simpa [F, straighten, IntervalGrid.combine, IntervalFamily.combine, IntervalGrid.common]
        using h₁
    · refine (F.strictMono_time i s).le_iff_le.1 (le_trans ht.2 ?_)
      simpa [F, straighten, IntervalGrid.combine, IntervalFamily.combine, IntervalGrid.common]
        using h₂

end Canon.Bordism
