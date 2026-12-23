/-
Small moves of the vertices of a closed polygon are piecewise linear isotopies.
-/
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.PiecewiseLinear.AffineSelection
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Moving the vertices of a closed polygon by a piecewise linear isotopy

Space is `Fin 3 → ℝ` with its maximum norm, so that the norm and the distance to a segment are
built from finitely many affine maps by maxima and minima.  A closed polygon through `v 0, …, v n`
is separated with constant `C` when every polygonal path with the same number of vertices is
`C ‖u‖`-Lipschitz as a function of the point of the polygon.  Then a small displacement `u` of
the vertices extends to a map of space that is a piecewise linear function of point and time and
that is the identity plus a contraction at every time.

## Main definitions

* `PiecewiseLinear.IsSeparated v C`: the polygon through `v` is separated with constant `C`.
* `PiecewiseLinear.BoxIsotopic R P Q`: a piecewise linear isotopy of space which moves no point of
  norm at least `R` carries `P` onto `Q`.

## Main results

* `PiecewiseLinear.exists_isSeparated`: simple closed polygons are separated.
* `PiecewiseLinear.exists_boxIsotopic_of_near`: polygons near a simple one are box isotopic.
* `PiecewiseLinear.boxIsotopic_of_continuousOn`: so are the ends of a path of simple polygons.
-/

open Set Metric Knot
open scoped NNReal

namespace PiecewiseLinear

/-! ### The polygonal path as a function of its vertices -/

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The polygonal path depends additively on its vertices. -/
theorem polygonPath_sub (u v : Fin (n + 1) → E) (p : Fin (n + 1) × ℝ) :
    polygonPath (u - v) p = polygonPath u p - polygonPath v p := by
  simp only [polygonPath, AffineMap.lineMap_apply_module, Pi.sub_apply, smul_sub]
  abel

/-- On a simple closed polygon two points of closed edges agree only if the edges are equal or
consecutive. -/
theorem eq_or_succ_of_polygonPath_eq {v : Fin (n + 1) → E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) {i j : Fin (n + 1)} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : polygonPath v (i, s) = polygonPath v (j, t)) : i = j ∨ i + 1 = j ∨ j + 1 = i := by
  rcases hs.2.eq_or_lt with rfl | hs1
  · rcases ht.2.eq_or_lt with rfl | ht1
    · rw [polygonPath_one, polygonPath_one, ← polygonPath_zero v (i + 1),
        ← polygonPath_zero v (j + 1)] at h
      exact Or.inl (add_right_cancel (congrArg Prod.fst
        (hv ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩ h)))
    · rw [polygonPath_one, ← polygonPath_zero v (i + 1)] at h
      exact Or.inr (Or.inl (congrArg Prod.fst
        (hv ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, ht.1, ht1⟩ h)))
  · rcases ht.2.eq_or_lt with rfl | ht1
    · rw [polygonPath_one, ← polygonPath_zero v (j + 1)] at h
      exact Or.inr (Or.inr (congrArg Prod.fst
        (hv ⟨mem_univ _, hs.1, hs1⟩ ⟨mem_univ _, by norm_num⟩ h)).symm)
    · exact Or.inl (congrArg Prod.fst (hv ⟨mem_univ _, hs.1, hs1⟩ ⟨mem_univ _, ht.1, ht1⟩ h))

end Module

/-! ### Separation -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The closed polygon through `v` is separated with constant `C`: for all vertices `u` the
points at the same two places of the path through `u` differ by at most `C ‖u‖` times as much as
those of the path through `v`. -/
def IsSeparated (v : Fin (n + 1) → E) (C : ℝ) : Prop :=
  ∀ u : Fin (n + 1) → E, ∀ i j : Fin (n + 1), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖polygonPath u (i, s) - polygonPath u (j, t)‖ ≤
      C * ‖u‖ * ‖polygonPath v (i, s) - polygonPath v (j, t)‖

/-- The points of a polygon are no longer than its longest vertex. -/
theorem norm_polygonPath_le (u : Fin (n + 1) → E) (i : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖polygonPath u (i, s)‖ ≤ ‖u‖ := by
  have h := (convex_closedBall (0 : E) ‖u‖).lineMap_mem
    (mem_closedBall_zero_iff.2 (norm_le_pi_norm u i))
    (mem_closedBall_zero_iff.2 (norm_le_pi_norm u (i + 1))) hs
  exact mem_closedBall_zero_iff.1 h

/-- The distance between points of two consecutive edges of a simple closed polygon bounds from
above a positive multiple of the sum of their distances along the edges from the common vertex. -/
theorem exists_mul_le_norm_adjacent {v : Fin (n + 1) → E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) {i : Fin (n + 1)} (hi : i + 1 ≠ i) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      κ * ((1 - s) + t) ≤ ‖polygonPath v (i, s) - polygonPath v (i + 1, t)‖ := by
  have hne : ∀ l ∈ Icc (0 : ℝ) 1,
      (1 - l) • (v (i + 1) - v i) + l • (v (i + 1 + 1) - v (i + 1)) ≠ 0 := by
    intro l hl h0
    have e1 : polygonPath v (i, 1 - (1 - l) / 2) = polygonPath v (i + 1, l / 2) := by
      rw [← sub_eq_zero]
      calc polygonPath v (i, 1 - (1 - l) / 2) - polygonPath v (i + 1, l / 2)
          = (-(1 / 2 : ℝ)) • ((1 - l) • (v (i + 1) - v i) +
              l • (v (i + 1 + 1) - v (i + 1))) := by
            simp only [polygonPath, AffineMap.lineMap_apply_module]
            module
        _ = 0 := by rw [h0, smul_zero]
    rcases hl.2.eq_or_lt with rfl | hl1
    · exact (polygonPath_vertex_ne hv (i + 1)).symm (sub_eq_zero.1 (by simpa using h0))
    · exact hi (congrArg Prod.fst (hv ⟨mem_univ _, by linarith [hl.1], by linarith⟩
        ⟨mem_univ _, by linarith [hl.1], by linarith⟩ e1)).symm
  obtain ⟨l₀, hl₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (Continuous.continuousOn (s := Icc (0 : ℝ) 1)
      (f := fun l : ℝ => ‖(1 - l) • (v (i + 1) - v i) + l • (v (i + 1 + 1) - v (i + 1))‖)
      (by fun_prop))
  refine ⟨_, norm_pos_iff.2 (hne l₀ hl₀), fun s hs t ht => ?_⟩
  have hS : 0 ≤ 1 - s + t := by linarith [hs.2, ht.1]
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  have hl : t / (1 - s + t) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hS, (div_le_one hpos).2 (by linarith [hs.2])⟩
  have hmin' := hmin hl
  simp only [mem_ofPred_eq] at hmin'
  have e : polygonPath v (i, s) - polygonPath v (i + 1, t) =
      (-(1 - s + t)) • ((1 - t / (1 - s + t)) • (v (i + 1) - v i) +
        (t / (1 - s + t)) • (v (i + 1 + 1) - v (i + 1))) := by
    rw [smul_add, smul_smul, smul_smul,
      show -(1 - s + t) * (1 - t / (1 - s + t)) = s - 1 by field_simp; ring,
      show -(1 - s + t) * (t / (1 - s + t)) = -t by field_simp]
    simp only [polygonPath, AffineMap.lineMap_apply_module]
    module
  rw [e, norm_smul, norm_neg, Real.norm_of_nonneg hS, mul_comm]
  exact mul_le_mul_of_nonneg_left hmin' hS

/-- Two given edges of a simple closed polygon are separated. -/
theorem exists_separated_pair {v : Fin (n + 1) → E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) (i j : Fin (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin (n + 1) → E, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖polygonPath u (i, s) - polygonPath u (j, t)‖ ≤
        C * ‖u‖ * ‖polygonPath v (i, s) - polygonPath v (j, t)‖ := by
  -- consecutive edges
  have adj : ∀ k : Fin (n + 1), k + 1 ≠ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin (n + 1) → E,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖polygonPath u (k, s) - polygonPath u (k + 1, t)‖ ≤
        C * ‖u‖ * ‖polygonPath v (k, s) - polygonPath v (k + 1, t)‖ := by
    intro k hk
    obtain ⟨κ, hκ, hle⟩ := exists_mul_le_norm_adjacent hv hk
    refine ⟨2 / κ, by positivity, fun u s hs t ht => ?_⟩
    have hd : ∀ l, ‖u (l + 1) - u l‖ ≤ 2 * ‖u‖ := fun l =>
      (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm u l, norm_le_pi_norm u (l + 1)])
    have e : polygonPath u (k, s) - polygonPath u (k + 1, t) =
        (s - 1) • (u (k + 1) - u k) - t • (u (k + 1 + 1) - u (k + 1)) := by
      simp only [polygonPath, AffineMap.lineMap_apply_module]
      module
    calc ‖polygonPath u (k, s) - polygonPath u (k + 1, t)‖
        ≤ (1 - s) * (2 * ‖u‖) + t * (2 * ‖u‖) := by
          rw [e]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
            Real.norm_of_nonpos (by linarith [hs.2] : s - 1 ≤ 0), neg_sub]
          exact add_le_add (mul_le_mul_of_nonneg_left (hd k) (by linarith [hs.2]))
            (mul_le_mul_of_nonneg_left (hd (k + 1)) ht.1)
      _ = 2 / κ * ‖u‖ * (κ * (1 - s + t)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hle s hs t ht) (by positivity)
  rcases eq_or_ne j i with rfl | hji
  · have hd : 0 < ‖v (j + 1) - v j‖ := norm_pos_iff.2 (sub_ne_zero.2 (polygonPath_vertex_ne hv j).symm)
    refine ⟨2 / ‖v (j + 1) - v j‖, by positivity, fun u s _ t _ => ?_⟩
    have e : ∀ w : Fin (n + 1) → E,
        polygonPath w (j, s) - polygonPath w (j, t) = (s - t) • (w (j + 1) - w j) := fun w => by
      simp only [polygonPath, AffineMap.lineMap_apply_module]
      module
    rw [e, e, norm_smul, norm_smul]
    calc ‖s - t‖ * ‖u (j + 1) - u j‖ ≤ ‖s - t‖ * (2 * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (by linarith [norm_le_pi_norm u j, norm_le_pi_norm u (j + 1)])) (norm_nonneg _)
      _ = _ := by field_simp
  · rcases eq_or_ne j (i + 1) with rfl | hj1
    · exact adj i hji
    · rcases eq_or_ne i (j + 1) with rfl | hi1
      · obtain ⟨C, hC, h⟩ := adj j hji.symm
        refine ⟨C, hC, fun u s hs t ht => ?_⟩
        rw [norm_sub_rev, norm_sub_rev (polygonPath v _)]
        exact h u t ht s hs
      · have hpos : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
            0 < ‖polygonPath v (i, p.1) - polygonPath v (j, p.2)‖ := fun p hp => by
          refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
          rcases eq_or_succ_of_polygonPath_eq hv hp.1 hp.2 h with h | h | h
          exacts [hji h.symm, hj1 h.symm, hi1 h.symm]
        obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
          ((nonempty_Icc.2 (zero_le_one (α := ℝ))).prod (nonempty_Icc.2 zero_le_one))
          (Continuous.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
            (f := fun p : ℝ × ℝ => ‖polygonPath v (i, p.1) - polygonPath v (j, p.2)‖)
            (by simp only [polygonPath, AffineMap.lineMap_apply_module]; fun_prop))
        have hδ := hpos p hp
        refine ⟨2 / ‖polygonPath v (i, p.1) - polygonPath v (j, p.2)‖, by positivity,
          fun u s hs t ht => ?_⟩
        calc ‖polygonPath u (i, s) - polygonPath u (j, t)‖ ≤ 2 * ‖u‖ :=
              (norm_sub_le _ _).trans
                (by linarith [norm_polygonPath_le u i hs, norm_polygonPath_le u j ht])
          _ = 2 / ‖polygonPath v (i, p.1) - polygonPath v (j, p.2)‖ * ‖u‖ *
              ‖polygonPath v (i, p.1) - polygonPath v (j, p.2)‖ := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (hmin (mk_mem_prod hs ht)) (by positivity)

/-- A simple closed polygon is separated. -/
theorem exists_isSeparated {v : Fin (n + 1) → E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) : ∃ C : ℝ, 0 < C ∧ IsSeparated v C := by
  choose C hC h using fun p : Fin (n + 1) × Fin (n + 1) => exists_separated_pair hv p.1 p.2
  refine ⟨1 + ∑ p, C p, by linarith [Finset.sum_nonneg (s := Finset.univ) fun p _ => hC p],
    fun u i j s hs t ht => (h (i, j) u s hs t ht).trans ?_⟩
  gcongr
  linarith [Finset.single_le_sum (fun p _ => hC p) (Finset.mem_univ (i, j))]

/-- Separation persists, with a larger constant, when the vertices move little. -/
theorem IsSeparated.perturb {v w : Fin (n + 1) → E} {C : ℝ} (h : IsSeparated v C) (hC : 0 ≤ C)
    (hw : C * ‖w - v‖ ≤ 1 / 2) : IsSeparated w (2 * C) := by
  intro u i j s hs t ht
  have h1 := h (w - v) i j s hs t ht
  have h2 : ‖polygonPath v (i, s) - polygonPath v (j, t)‖ ≤
      2 * ‖polygonPath w (i, s) - polygonPath w (j, t)‖ := by
    have e : polygonPath v (i, s) - polygonPath v (j, t) =
        (polygonPath w (i, s) - polygonPath w (j, t)) -
          (polygonPath (w - v) (i, s) - polygonPath (w - v) (j, t)) := by
      rw [polygonPath_sub, polygonPath_sub]
      abel
    have h3 := norm_sub_le (polygonPath w (i, s) - polygonPath w (j, t))
      (polygonPath (w - v) (i, s) - polygonPath (w - v) (j, t))
    rw [← e] at h3
    nlinarith [norm_nonneg (polygonPath v (i, s) - polygonPath v (j, t))]
  calc ‖polygonPath u (i, s) - polygonPath u (j, t)‖
      ≤ C * ‖u‖ * ‖polygonPath v (i, s) - polygonPath v (j, t)‖ := h u i j s hs t ht
    _ ≤ C * ‖u‖ * (2 * ‖polygonPath w (i, s) - polygonPath w (j, t)‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end Normed

/-! ### Isotopies of space supported in a box -/

/-- `Q` is obtained from `P` by a piecewise linear isotopy of space which moves no point of norm
at least `R`: a continuous selection among finitely many affine maps of point and time, bijective
at each time and the identity at time `0`, carries `P` onto `Q` at time `1`. -/
def BoxIsotopic (R : ℝ) (P Q : Set (Fin 3 → ℝ)) : Prop :=
  ∃ h : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ, Continuous h ∧ IsAffineSelectionOn h univ ∧
    (∀ t, Function.Bijective fun x => h (x, t)) ∧ (∀ x, h (x, 0) = x) ∧
    (∀ x t, R ≤ ‖x‖ → h (x, t) = x) ∧ (fun x => h (x, 1)) '' P = Q

section Selection

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- The composite of two selections among affine maps is one. -/
theorem IsAffineSelectionOn.comp {g : F → G} {f : E → F} {s : Set E} {t : Set F}
    (hg : IsAffineSelectionOn g t) (hf : IsAffineSelectionOn f s) (hst : MapsTo f s t) :
    IsAffineSelectionOn (fun p => g (f p)) s := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨Finset.image₂ (fun b a => b.comp a) B A, fun p hp => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  obtain ⟨b, hb, hgb⟩ := hB (f p) (hst hp)
  exact ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, by simp [hgb, ← hfa]⟩

/-- A finite nonempty maximum of selections among affine maps is one. -/
theorem isAffineSelectionOn_sup' {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {f : ι → E → ℝ}
    {s : Set E} (hf : ∀ i ∈ S, IsAffineSelectionOn (f i) s) :
    IsAffineSelectionOn (fun p => S.sup' hS fun i => f i p) s := by
  classical
  choose A hA using hf
  refine ⟨S.attach.biUnion fun i => A i.1 i.2, fun p hp => ?_⟩
  obtain ⟨i, hi, he⟩ := S.exists_mem_eq_sup' hS fun i => f i p
  obtain ⟨a, ha, hfa⟩ := hA i hi p hp
  exact ⟨a, Finset.mem_biUnion.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, ha⟩, he.trans hfa⟩

/-- A map into a finite power of the line is a selection when its coordinates are. -/
theorem isAffineSelectionOn_pi {d : ℕ} {f : E → Fin d → ℝ} {s : Set E}
    (hf : ∀ k, IsAffineSelectionOn (fun p => f p k) s) : IsAffineSelectionOn f s := by
  classical
  choose A hA using hf
  refine ⟨(Fintype.piFinset A).image AffineMap.pi, fun p hp => ?_⟩
  choose a ha hfa using fun k => hA k p hp
  exact ⟨AffineMap.pi a, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 ha), funext hfa⟩

/-- The norm of `Fin 3 → ℝ` as a maximum of three absolute values. -/
theorem norm_pi_three (x : Fin 3 → ℝ) : ‖x‖ = max (max |x 0| |x 1|) |x 2| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    (max_le (max_le ?_ ?_) ?_)
  · rw [Real.norm_eq_abs]
    fin_cases i <;> simp
  all_goals rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x _

/-- The maximum norm of a selection among affine maps into `Fin 3 → ℝ` is one. -/
theorem IsAffineSelectionOn.norm_pi_three {f : E → Fin 3 → ℝ} {s : Set E}
    (hf : IsAffineSelectionOn f s) : IsAffineSelectionOn (fun p => ‖f p‖) s := by
  have h : ∀ k, IsAffineSelectionOn (fun p => f p k) s := fun k =>
    hf.affine_comp (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).toAffineMap
  exact (((h 0).abs.max (h 1).abs).max (h 2).abs).congr
    fun p _ => PiecewiseLinear.norm_pi_three (f p)

end Selection

/-- A set is box isotopic to itself. -/
theorem BoxIsotopic.refl (R : ℝ) (P : Set (Fin 3 → ℝ)) : BoxIsotopic R P P :=
  ⟨Prod.fst, continuous_fst,
    isAffineSelectionOn_affine (LinearMap.fst ℝ (Fin 3 → ℝ) ℝ).toAffineMap univ,
    fun _ => Function.bijective_id, fun _ => rfl, fun _ _ _ => rfl, by simp⟩

/-- Box isotopies are composed by running them one after the other. -/
theorem BoxIsotopic.trans {R : ℝ} {P Q S : Set (Fin 3 → ℝ)} (h₁ : BoxIsotopic R P Q)
    (h₂ : BoxIsotopic R Q S) : BoxIsotopic R P S := by
  obtain ⟨f, hfc, hfs, hfb, hf0, hfR, hfP⟩ := h₁
  obtain ⟨g, hgc, hgs, hgb, hg0, hgR, hgQ⟩ := h₂
  have hT : IsAffineSelectionOn (fun p : (Fin 3 → ℝ) × ℝ => p.2) univ :=
    isAffineSelectionOn_affine (LinearMap.snd ℝ (Fin 3 → ℝ) ℝ).toAffineMap univ
  have hX : IsAffineSelectionOn (fun p : (Fin 3 → ℝ) × ℝ => p.1) univ :=
    isAffineSelectionOn_affine (LinearMap.fst ℝ (Fin 3 → ℝ) ℝ).toAffineMap univ
  have h1 : IsAffineSelectionOn (fun p : (Fin 3 → ℝ) × ℝ => min 1 (2 * p.2)) univ :=
    ((isAffineSelectionOn_const 1 univ).min (hT.const_smul 2)).congr fun p _ => by simp
  have h2 : IsAffineSelectionOn (fun p : (Fin 3 → ℝ) × ℝ => max 0 (2 * p.2 - 1)) univ :=
    ((isAffineSelectionOn_const 0 univ).max
      ((hT.const_smul 2).sub (isAffineSelectionOn_const 1 univ))).congr fun p _ => by simp
  refine ⟨fun p => g (f (p.1, min 1 (2 * p.2)), max 0 (2 * p.2 - 1)), by fun_prop,
    hgs.comp ((hfs.comp (hX.prodMk h1) (mapsTo_univ _ _)).prodMk h2) (mapsTo_univ _ _),
    fun t => Function.Bijective.comp (g := fun y => g (y, max 0 (2 * t - 1)))
      (f := fun x => f (x, min 1 (2 * t))) (hgb _) (hfb _), fun x => by simp [hf0, hg0], fun x t hx => ?_, ?_⟩
  · simp only [hfR x _ hx, hgR x _ hx]
  · rw [← hgQ, ← hfP, image_image]
    norm_num

/-- The identity plus a map with Lipschitz constant less than one is a bijection of a Banach
space. -/
theorem bijective_id_add {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] {g : V → V}
    {L : ℝ≥0} (hL : L < 1) (hg : LipschitzWith L g) : Function.Bijective fun x => x + g x := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h := hg.dist_le_mul x y
    have e : dist (g x) (g y) = dist x y := by
      have h' : g x - g y = -(x - y) := by
        have h0 : x + g x - (y + g y) = 0 := sub_eq_zero.2 hxy
        rw [← sub_eq_zero, ← h0]
        abel
      rw [dist_eq_norm, dist_eq_norm, h', norm_neg]
    rw [e] at h
    have hL' : (L : ℝ) < 1 := by exact_mod_cast hL
    exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])
  · have hc : ContractingWith L fun x => y - g x := ⟨hL, LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_sub_left]
      exact hg.dist_le_mul a b⟩
    refine ⟨hc.fixedPoint _, ?_⟩
    have := hc.fixedPoint_isFixedPt
    show hc.fixedPoint _ + g (hc.fixedPoint _) = y
    nth_rw 1 [← this.eq]
    abel

/-! ### Extending a displacement of the vertices -/

section Extension

variable {n : ℕ}

/-- A displacement of a separated closed polygon has a piecewise linear extension to space with a
Lipschitz bound that only depends on the constant of separation and the size of the
displacement. -/
theorem exists_extension {w u : Fin (n + 1) → Fin 3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : IsSeparated w C) (k : Fin 3) :
    ∃ φ : (Fin 3 → ℝ) → ℝ, IsAffineSelectionOn φ univ ∧
      (∀ x y, |φ x - φ y| ≤ 3 * (C * ‖u‖) * ‖x - y‖) ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, φ (polygonPath w (i, s)) = polygonPath u (i, s) k := by
  classical
  set M := C * ‖u‖ with hM
  have hM0 : 0 ≤ M := by positivity
  -- a coordinate along which each edge is longest
  have hmax : ∀ i, ∃ l : Fin 3, ∀ l', |w (i + 1) l' - w i l'| ≤ |w (i + 1) l - w i l| := fun i =>
    Finite.exists_max fun l => |w (i + 1) l - w i l|
  choose l hl using hmax
  -- the parameter of a point along an edge, and its foot on the edge
  let c : Fin (n + 1) → (Fin 3 → ℝ) → ℝ := fun i x =>
    max 0 (min 1 ((w (i + 1) (l i) - w i (l i))⁻¹ * (x (l i) - w i (l i))))
  have hc01 : ∀ i x, c i x ∈ Icc (0 : ℝ) 1 := fun i x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let p : Fin (n + 1) → (Fin 3 → ℝ) → Fin 3 → ℝ := fun i x => polygonPath w (i, c i x)
  have hpath : ∀ (z : Fin (n + 1) → Fin 3 → ℝ) i (s : ℝ),
      polygonPath z (i, s) = z i + s • (z (i + 1) - z i) := fun z i s => by
    simp only [polygonPath, AffineMap.lineMap_apply_module]
    module
  have hdnorm : ∀ i, ‖w (i + 1) - w i‖ ≤ |w (i + 1) (l i) - w i (l i)| := fun i =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun l' => hl i l'
  have hp1 : ∀ i x y, ‖p i x - p i y‖ ≤ ‖x - y‖ := fun i x y => by
    simp only [p, hpath]
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    set d := w (i + 1) (l i) - w i (l i)
    have h1 : |c i x - c i y| ≤ |d|⁻¹ * |x (l i) - y (l i)| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, abs_inv]
      rw [sub_sub_sub_cancel_right]
    have h2 : |x (l i) - y (l i)| ≤ ‖x - y‖ := by
      have := norm_le_pi_norm (x - y) (l i)
      rwa [Real.norm_eq_abs, Pi.sub_apply] at this
    calc |c i x - c i y| * ‖w (i + 1) - w i‖ ≤ |d|⁻¹ * |x (l i) - y (l i)| * |d| :=
          mul_le_mul h1 (hdnorm i) (norm_nonneg _) (by positivity)
      _ ≤ |x (l i) - y (l i)| := by
          rcases eq_or_ne d 0 with h0 | h0
          · simp [h0]
          · exact le_of_eq (by field_simp)
      _ ≤ ‖x - y‖ := h2
  have hpfix : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      p i (polygonPath w (i, s)) = polygonPath w (i, s) := fun i s hs => by
    rcases eq_or_ne (w (i + 1) (l i) - w i (l i)) 0 with h0 | h0
    · have hz : w (i + 1) - w i = 0 := norm_le_zero_iff.1 (by simpa [h0] using hdnorm i)
      simp [p, hpath, hz]
    · have : c i (polygonPath w (i, s)) = s := by
        have e : polygonPath w (i, s) (l i) - w i (l i) =
            s * (w (i + 1) (l i) - w i (l i)) := by simp [hpath]
        simp only [c, e]
        rw [mul_comm s, inv_mul_cancel_left₀ h0]
        rw [min_eq_right hs.2, max_eq_right hs.1]
      simp only [p, this]
  -- the candidates, one for each edge
  let ψ : Fin (n + 1) → (Fin 3 → ℝ) → ℝ := fun i x =>
    polygonPath u (i, c i x) k - M * ‖x - p i x‖
  have hdiff : ∀ i x y, |polygonPath u (i, c i x) k - polygonPath u (i, c i y) k| ≤
      M * ‖p i x - p i y‖ := fun i x y => by
    rw [← Pi.sub_apply, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ k).trans (hw u i i _ (hc01 i x) _ (hc01 i y))
  have hψ : ∀ i x y, ψ i x ≤ ψ i y + 3 * M * ‖x - y‖ := fun i x y => by
    have h1 := (abs_le.1 (hdiff i x y)).2
    have h2 : ‖y - p i y‖ ≤ ‖x - p i x‖ + 2 * ‖x - y‖ := by
      calc ‖y - p i y‖ = ‖(x - p i x) - (x - y) + (p i x - p i y)‖ := by congr 1; abel
        _ ≤ ‖x - p i x‖ + ‖x - y‖ + ‖p i x - p i y‖ :=
            (norm_add_le _ _).trans (by linarith [norm_sub_le (x - p i x) (x - y)])
        _ ≤ _ := by linarith [hp1 i x y]
    have h3 := mul_le_mul_of_nonneg_left h2 hM0
    have h4 := mul_le_mul_of_nonneg_left (hp1 i x y) hM0
    simp only [ψ]
    linarith
  refine ⟨fun x => Finset.univ.sup' Finset.univ_nonempty fun i => ψ i x, ?_, fun x y => ?_, ?_⟩
  · refine isAffineSelectionOn_sup' _ fun i _ => ?_
    have hx : ∀ j : Fin 3, IsAffineSelectionOn (fun x : Fin 3 → ℝ => x j) univ := fun j =>
      isAffineSelectionOn_affine
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).toAffineMap univ
    have hc : IsAffineSelectionOn (c i) univ :=
      (isAffineSelectionOn_const 0 univ).max ((isAffineSelectionOn_const 1 univ).min
        ((((hx (l i)).sub (isAffineSelectionOn_const (w i (l i)) univ)).const_smul
          (w (i + 1) (l i) - w i (l i))⁻¹).congr fun x _ => rfl))
    have hz : ∀ z : Fin (n + 1) → Fin 3 → ℝ,
        IsAffineSelectionOn (fun x => polygonPath z (i, c i x)) univ := fun z =>
      (hc.affine_comp (AffineMap.lineMap (z i) (z (i + 1)))).congr fun x _ => rfl
    exact ((hz u).affine_comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).toAffineMap).sub
        ((((isAffineSelectionOn_affine (AffineMap.id ℝ _) univ).sub
          (hz w)).norm_pi_three).const_smul M)
  · have h1 : ∀ a b, (Finset.univ.sup' Finset.univ_nonempty fun i => ψ i a) ≤
        (Finset.univ.sup' Finset.univ_nonempty fun i => ψ i b) + 3 * M * ‖a - b‖ := fun a b =>
      Finset.sup'_le _ _ fun i hi =>
        (hψ i a b).trans (add_le_add_left (Finset.le_sup' (fun i => ψ i b) hi) _)
    rw [abs_sub_le_iff]
    constructor
    · linarith [h1 x y]
    · have := h1 y x
      rw [norm_sub_rev] at this
      linarith
  · intro j t ht
    have hu : polygonPath u (j, c j (polygonPath w (j, t))) = polygonPath u (j, t) := by
      have h := hw u j j _ (hc01 j (polygonPath w (j, t))) t ht
      rw [show polygonPath w (j, c j (polygonPath w (j, t))) = polygonPath w (j, t) from
        hpfix j t ht, sub_self, norm_zero, mul_zero] at h
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_)
      (le_trans ?_ (Finset.le_sup' (fun i => ψ i (polygonPath w (j, t))) (Finset.mem_univ j)))
    · have h1 : |polygonPath u (i, c i (polygonPath w (j, t))) k - polygonPath u (j, t) k| ≤
          M * ‖polygonPath w (j, t) - p i (polygonPath w (j, t))‖ := by
        rw [← Pi.sub_apply, ← Real.norm_eq_abs]
        refine (norm_le_pi_norm _ k).trans ((hw u i j _ (hc01 _ _) t ht).trans ?_)
        rw [norm_sub_rev]
      simp only [ψ]
      linarith [(abs_le.1 h1).2]
    · simp only [ψ, hpfix j t ht, sub_self, norm_zero, mul_zero, sub_zero, hu, le_refl]

/-- Clamping between two opposite bounds does not increase differences beyond those of the
arguments. -/
theorem abs_clamp_sub_le (a b a' b' : ℝ) :
    |max (-b) (min b a) - max (-b') (min b' a')| ≤ max |a - a'| |b - b'| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← neg_sub', abs_neg]
    exact le_max_right _ _
  · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_comm _ _).le

/-- The closed polygons near a simple one are box isotopic to each other. -/
theorem exists_boxIsotopic_of_near {v : Fin (n + 1) → Fin 3 → ℝ}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) {R : ℝ} (hR : ‖v‖ < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w w' : Fin (n + 1) → Fin 3 → ℝ, ‖w - v‖ < ε → ‖w' - v‖ < ε →
      BoxIsotopic R (polygonPath w '' (univ ×ˢ Ico (0 : ℝ) 1))
        (polygonPath w' '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  obtain ⟨C, hC, hsep⟩ := exists_isSeparated hv
  set ε := min ((R - ‖v‖) / 8) (1 / (16 * C)) with hε
  have hεR : ε ≤ (R - ‖v‖) / 8 := min_le_left _ _
  have hεC : C * ε ≤ 1 / 16 := by
    calc C * ε ≤ C * (1 / (16 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 / 16 := by field_simp
  refine ⟨ε, lt_min (by linarith) (by positivity), fun w w' hw hw' => ?_⟩
  have hwsep : IsSeparated w (2 * C) :=
    hsep.perturb hC.le (by linarith [mul_le_mul_of_nonneg_left hw.le hC.le])
  set u := w' - w with hu
  have hun : ‖u‖ ≤ 2 * ε := by
    have h := norm_sub_le (w' - v) (w - v)
    rw [sub_sub_sub_cancel_right, ← hu] at h
    linarith
  have hwn : ∀ p ∈ (univ : Set (Fin (n + 1))) ×ˢ Ico (0 : ℝ) 1,
      ‖polygonPath w p‖ ≤ (R + ‖v‖) / 2 := fun p hp => by
    have h1 := norm_polygonPath_le w p.1 (Ico_subset_Icc_self hp.2)
    have h2 := norm_le_norm_add_norm_sub' w v
    linarith [show ‖polygonPath w p‖ ≤ ‖w‖ from h1]
  choose φ hφs hφl hφ using fun k => exists_extension (u := u) (by positivity) hwsep k
  set τ := ‖u‖ / ((R - ‖v‖) / 2) with hτ
  have hRv : 0 < (R - ‖v‖) / 2 := by linarith
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 / 2 := by
    rw [hτ, div_le_iff₀ hRv]
    linarith
  let Λ : (Fin 3 → ℝ) → ℝ := fun x => max 0 (τ * (R - ‖x‖))
  let δ : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ := fun q k =>
    max (-(‖u‖ * max 0 q.2)) (min (‖u‖ * max 0 q.2) (max (-Λ q.1) (min (Λ q.1) (φ k q.1))))
  have hΛ : ∀ x y, |Λ x - Λ y| ≤ 1 / 2 * ‖x - y‖ := fun x y => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, abs_of_nonneg hτ0]
    refine mul_le_mul hτ1 ?_ (abs_nonneg _) (by norm_num)
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have hlip : ∀ t, LipschitzWith (3 / 4) fun x => δ (x, t) := fun t => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, show ((3 / 4 : ℝ≥0) : ℝ) = 3 / 4 by norm_num]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    refine (abs_clamp_sub_le _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    refine (abs_clamp_sub_le _ _ _ _).trans (max_le ?_ ?_)
    · refine (hφl k x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := mul_le_mul_of_nonneg_left hun hC.le
      linarith
    · linarith [hΛ x y, norm_nonneg (x - y)]
  have hfst : IsAffineSelectionOn (fun q : (Fin 3 → ℝ) × ℝ => q.1) univ :=
    isAffineSelectionOn_affine (LinearMap.fst ℝ (Fin 3 → ℝ) ℝ).toAffineMap univ
  have hsnd : IsAffineSelectionOn (fun q : (Fin 3 → ℝ) × ℝ => ‖u‖ * max 0 q.2) univ :=
    (((isAffineSelectionOn_const 0 univ).max (isAffineSelectionOn_affine
      (LinearMap.snd ℝ (Fin 3 → ℝ) ℝ).toAffineMap univ)).const_smul ‖u‖).congr fun _ _ => rfl
  have hΛs : IsAffineSelectionOn (fun q : (Fin 3 → ℝ) × ℝ => Λ q.1) univ :=
    (isAffineSelectionOn_const 0 univ).max
      ((((isAffineSelectionOn_const R univ).sub hfst.norm_pi_three).const_smul τ).congr
        fun _ _ => rfl)
  have hφc : ∀ k, Continuous (φ k) := fun k =>
    (LipschitzWith.of_dist_le_mul (K := (3 * (2 * C * ‖u‖)).toNNReal) fun x y => by
      rw [Real.dist_eq, dist_eq_norm]
      exact (hφl k x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (norm_nonneg _))).continuous
  refine ⟨fun q => q.1 + δ q, by fun_prop, hfst.add (isAffineSelectionOn_pi fun k =>
      hsnd.neg.max (hsnd.min (hΛs.neg.max (hΛs.min
        ((hφs k).comp hfst (mapsTo_univ _ _)))))),
    fun t => bijective_id_add (by rw [← NNReal.coe_lt_coe]; norm_num) (hlip t),
    fun x => ?_, fun x t hx => ?_, ?_⟩
  · have : δ (x, 0) = 0 := funext fun k => by
      simp only [δ, max_self, mul_zero, neg_zero, Pi.zero_apply]
      exact max_eq_left (min_le_left _ _)
    simp [this]
  · have hΛ0 : Λ x = 0 := max_eq_left (by nlinarith)
    have : δ (x, t) = 0 := funext fun k => by
      simp only [δ, hΛ0, neg_zero, Pi.zero_apply]
      have h : 0 ≤ ‖u‖ * max 0 t := by positivity
      rw [show max 0 (min 0 (φ k x)) = 0 from max_eq_left (min_le_left _ _), min_eq_right h]
      exact max_eq_right (neg_nonpos.2 h)
    simp [this]
  · rw [image_image]
    refine image_congr fun p hp => ?_
    have hu1 : ∀ k, |polygonPath u p k| ≤ ‖u‖ := fun k => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ k).trans (norm_polygonPath_le u p.1 (Ico_subset_Icc_self hp.2))
    have hΛ1 : ‖u‖ ≤ Λ (polygonPath w p) := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
        (show (R - ‖v‖) / 2 ≤ R - ‖polygonPath w p‖ by linarith [hwn p hp]) hτ0).trans
          (le_max_right _ _))
      rw [hτ, div_mul_cancel₀ _ hRv.ne']
    have : δ (polygonPath w p, 1) = polygonPath u p := funext fun k => by
      obtain ⟨h1, h2⟩ := abs_le.1 (hu1 k)
      simp only [δ, max_eq_right (zero_le_one (α := ℝ)), mul_one, hφ k p.1 p.2 (Ico_subset_Icc_self hp.2), Prod.mk.eta]
      rw [min_eq_right (h2.trans hΛ1), max_eq_right (by linarith : -Λ (polygonPath w p) ≤ _),
        min_eq_right h2, max_eq_right h1]
    show polygonPath w p + δ (polygonPath w p, 1) = polygonPath w' p
    rw [this, hu, polygonPath_sub]
    abel

/-- The ends of a path of simple closed polygons in a box are box isotopic. -/
theorem boxIsotopic_of_continuousOn {v : ℝ → Fin (n + 1) → Fin 3 → ℝ} {R : ℝ}
    (hc : ContinuousOn v (Icc 0 1)) (hR : ∀ s ∈ Icc (0 : ℝ) 1, ‖v s‖ < R)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (v s)) (univ ×ˢ Ico (0 : ℝ) 1)) :
    BoxIsotopic R (polygonPath (v 0) '' (univ ×ˢ Ico (0 : ℝ) 1))
      (polygonPath (v 1) '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  refine isPreconnected_Icc.induction₂' (fun a b => BoxIsotopic R
    (polygonPath (v a) '' (univ ×ˢ Ico (0 : ℝ) 1))
    (polygonPath (v b) '' (univ ×ˢ Ico (0 : ℝ) 1))) ?_ ?_ (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  · intro a ha
    obtain ⟨ε, hε, h⟩ := exists_boxIsotopic_of_near (hv a ha) (hR a ha)
    filter_upwards [hc a ha (ball_mem_nhds (v a) hε)] with b hb
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hb
    exact ⟨h _ _ (by simpa using hε) hb, h _ _ hb (by simpa using hε)⟩
  · intro a b c _ _ _
    exact BoxIsotopic.trans

end Extension

end PiecewiseLinear
