import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarTypes
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Sketches of planar grids

A sketch is a planar grid with no banded direction, given by a function of one variable and the
centres of intervals of radius `1/8`. Sketches which can be deformed into one another give one
type of planar grids; so do two sketches by monotone functions which cross the same levels between
the same marks.

## Main definitions

* `Canon.Bordism.IsSketch`: a function and centres fit to be a sketch.
* `Canon.Bordism.sketchType`: the type of a sketch.

## Main results

* `Canon.Bordism.sketchType_eq_of_path`: deformed sketches have one type.
* `Canon.Bordism.sketchType_eq_of_monotone`: so have monotone ones with the same sides at marks.
-/

open CategoryTheory Opposite Set Simplicial
open scoped ContDiff

namespace Canon.Bordism

variable {r : ℕ}

/-- The function `q` and the centres `C`: over the intervals about the marks, which are the centres
in the direction `t`, it keeps `1/4` above or below all levels, which are the centres in the
direction `t'`, and between them it is regular nearer than `1/4` to a level. -/
structure IsSketch {k : Fin (r + 2 + 0) → ℕ} (q : ℝ → ℝ) (C : ∀ i, Fin (k i + 1) → ℝ) : Prop where
  monotone : ∀ i, Monotone (C i)
  regular : ∀ t ∈ Icc (C (planarFst 0 r) 0 - 1 / 8) (C (planarFst 0 r) (Fin.last _) + 1 / 8),
    ∀ j, |q t - C (planarSnd 0 r) j| < 1 / 4 → deriv q t ≠ 0
  side : ∀ i,
    (∀ t ∈ Icc (C (planarFst 0 r) i - 1 / 8) (C (planarFst 0 r) i + 1 / 8),
      ∀ j, C (planarSnd 0 r) j + 1 / 4 ≤ q t) ∨
    ∀ t ∈ Icc (C (planarFst 0 r) i - 1 / 8) (C (planarFst 0 r) i + 1 / 8),
      ∀ j, q t + 1 / 4 ≤ C (planarSnd 0 r) j

theorem IsSketch.reindex {k k' : Fin (r + 2 + 0) → ℕ} {q : ℝ → ℝ}
    {C : ∀ i, Fin (k i + 1) → ℝ} (h : IsSketch q C)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) : IsSketch q fun i p ↦ C i (g i p) where
  monotone i := (h.monotone i).comp (g i).monotone
  regular t ht j := h.regular t
    ⟨le_trans (by gcongr; exact h.monotone _ (Fin.zero_le _)) ht.1,
      ht.2.trans (by gcongr; exact h.monotone _ (Fin.le_last _))⟩ _
  side i := (h.side _).imp (fun H t ht _ ↦ H t ht _) fun H t ht _ ↦ H t ht _

/-- The planar grid of a family of sketches. -/
noncomputable def sketchGrid {k : Fin (r + 2 + 0) → ℕ} {l : ℕ}
    (C : ∀ i, Fin (k i + 1) → C(TopologicalSimplex l, ℝ)) (G : ℝ × ℝ → ℝ) (hG : ContDiff ℝ ∞ G)
    (φ : C(TopologicalSimplex l, ℝ))
    (h : ∀ s, IsSketch (fun t ↦ G (t, φ s)) fun i p ↦ C i p s) : PlanarGrid 0 r k l where
  grid i :=
    { lo := fun p s ↦ C i p s - 1 / 8
      hi := fun p s ↦ C i p s + 1 / 8
      continuous_lo := fun p ↦ (C i p).continuous.sub continuous_const
      continuous_hi := fun p ↦ (C i p).continuous.add continuous_const
      lo_lt_hi := fun p s ↦ by linarith
      monotone_lo := fun s _ _ hp ↦ sub_le_sub_right ((h s).monotone i hp) _
      monotone_hi := fun s _ _ hp ↦ by
        dsimp only
        linarith [(h s).monotone i hp] }
  banded i hi := absurd hi (Nat.not_lt_zero _)
  profile _ :=
    { width := ContinuousMap.const _ (1 / 8)
      fn := fun x ↦ G (x.1, φ x.2)
      width_pos := fun _ ↦ by norm_num
      smooth := IsSmoothAlongFibres.of_contDiff_param hG φ.continuous univ
      regular := fun s t ht j t' ht' hd ↦ by
        refine (h s).regular t ht j ?_
        simp only [ContinuousMap.const_apply, abs_lt, mem_Icc] at hd ht' ⊢
        constructor <;> linarith
      side := fun s i ↦ ((h s).side i).imp
        (fun H t ht ↦ by
          have := H t ht (Fin.last _)
          simp only [ContinuousMap.const_apply] at this ⊢
          linarith)
        fun H t ht ↦ by
          have := H t ht 0
          simp only [ContinuousMap.const_apply] at this ⊢
          linarith }

/-- The type of a sketch. -/
noncomputable def sketchType (v : MultiSimplex (r + 2 + 0)) (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (C : ∀ i, Fin ((v i).len + 1) → ℝ) (h : IsSketch q C) :
    ((planarTypes 0 r).obj (op v)) _⦋0⦌ :=
  SSet.π₀.mk (X := (planarGrids 0 r).obj (op v))
    (sketchGrid (fun i p ↦ ContinuousMap.const _ (C i p)) (fun x ↦ q x.1) (hq.comp contDiff_fst)
      (ContinuousMap.const _ 0) fun _ ↦ h)

/-- Restriction of a sketch moves its centres. -/
theorem map_sketchType {v v' : MultiSimplex (r + 2 + 0)} (u : v' ⟶ v) (q : ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (C : ∀ i, Fin ((v i).len + 1) → ℝ) (h : IsSketch q C) :
    ((planarTypes 0 r).map u.op).app (op ⦋0⦌) (sketchType v q hq C h) =
      sketchType v' q hq (fun i p ↦ C i ((u i).toOrderHom p))
        (h.reindex fun i ↦ (u i).toOrderHom) := by
  refine congrArg SSet.π₀.mk (PlanarGrid.ext (funext fun i ↦ ?_) (fun _ _ ↦ ?_) fun _ _ ↦ ?_)
  · rfl
  · rfl
  · rfl

/-- The last coordinate at the ends of the interval. -/
theorem map_δ_apply_one (i : Fin 2) (s : TopologicalSimplex 0) :
    (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s).1 1 = if i = 0 then 1 else 0 := by
  rw [show s = stdSimplex.vertex 0 from Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _]
  fin_cases i <;> simp [TopologicalSimplex.map, SimplexCategory.toTop₀, SimplexCategory.δ,
    stdSimplex.map_vertex, Pi.single_apply] <;> decide

/-- Sketches joined by a path of sketches have one type. -/
theorem sketchType_eq_of_path {v : MultiSimplex (r + 2 + 0)} {q q' : ℝ → ℝ}
    {hq : ContDiff ℝ ∞ q} {hq' : ContDiff ℝ ∞ q'} {C C' : ∀ i, Fin ((v i).len + 1) → ℝ}
    {h : IsSketch q C} {h' : IsSketch q' C'} (G : ℝ × ℝ → ℝ) (hG : ContDiff ℝ ∞ G)
    (hpath : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsSketch (fun t ↦ G (t, τ)) fun i p ↦ (1 - τ) * C i p + τ * C' i p)
    (h₀ : ∀ t, G (t, 0) = q t) (h₁ : ∀ t, G (t, 1) = q' t) :
    sketchType v q hq C h = sketchType v q' hq' C' h' := by
  let φ : C(TopologicalSimplex 1, ℝ) :=
    ⟨fun s ↦ s.1 1, (continuous_apply 1).comp continuous_subtype_val⟩
  let σ : PlanarGrid 0 r (fun i ↦ (v i).len) 1 :=
    sketchGrid (fun i p ↦ ⟨fun s ↦ (1 - φ s) * C i p + φ s * C' i p,
      ((continuous_const.sub φ.continuous).mul continuous_const).add
        (φ.continuous.mul continuous_const)⟩) G hG φ
      fun s ↦ hpath (φ s) ⟨s.2.1 1, stdSimplex.le_one s 1⟩
  have hv : ∀ (i : Fin 2) (s : TopologicalSimplex 0),
      φ (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) = if i = 0 then 1 else 0 :=
    map_δ_apply_one
  refine SSet.π₀.sound (X := (planarGrids 0 r).obj (op v)) (SSet.Edge.mk σ ?_ ?_)
  · change σ.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1) = _
    refine PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_)
      (funext fun p ↦ funext fun s ↦ ?_)) (fun _ _ ↦ rfl) fun _ _ ↦ funext fun x ↦ ?_
    · simp [σ, sketchGrid, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex, hv]
    · simp [σ, sketchGrid, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex, hv]
    · simp [σ, sketchGrid, PlanarGrid.reindex, PlanarProfile.reindex, hv, h₀]
  · change σ.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0) = _
    refine PlanarGrid.ext (funext fun i ↦ IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_)
      (funext fun p ↦ funext fun s ↦ ?_)) (fun _ _ ↦ rfl) fun _ _ ↦ funext fun x ↦ ?_
    · simp [σ, sketchGrid, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex, hv]
    · simp [σ, sketchGrid, PlanarGrid.reindex, IntervalGrid.reindex, IntervalFamily.reindex, hv]
    · simp [σ, sketchGrid, PlanarGrid.reindex, PlanarProfile.reindex, hv, h₁]

/-- The marks of a sketch pushed out to `N` or `-N`. -/
noncomputable def farCentres {k : Fin (r + 2 + 0) → ℕ} (C : ∀ i, Fin (k i + 1) → ℝ)
    (M : Fin (k (planarFst 0 r) + 1) → ℝ) : ∀ i, Fin (k i + 1) → ℝ :=
  Function.update C (planarFst 0 r) M

/-- Two sketches by functions monotone in the same sense, with the same centres but for the marks
and on the same side at each mark, have one type. -/
theorem sketchType_eq_of_monotone {v : MultiSimplex (r + 2 + 0)} {q q' : ℝ → ℝ}
    {hq : ContDiff ℝ ∞ q} {hq' : ContDiff ℝ ∞ q'} {C C' : ∀ i, Fin ((v i).len + 1) → ℝ}
    {h : IsSketch q C} {h' : IsSketch q' C'} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hm : Monotone fun t ↦ ε * q t) (hm' : Monotone fun t ↦ ε * q' t)
    (hr : ∀ t j, |q t - C (planarSnd 0 r) j| < 1 / 4 → deriv q t ≠ 0)
    (hr' : ∀ t j, |q' t - C (planarSnd 0 r) j| < 1 / 4 → deriv q' t ≠ 0)
    (hC : ∀ i, i ≠ planarFst 0 r → C' i = C i)
    (hs : ∀ i, q (C (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0 ↔
      q' (C' (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0) :
    sketchType v q hq C h = sketchType v q' hq' C' h' := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ i, |C (planarFst 0 r) i| + |C' (planarFst 0 r) i| +
      |C (planarSnd 0 r) 0| + |C (planarSnd 0 r) (Fin.last _)| + 1 ≤ N :=
    ⟨(∑ i, (|C (planarFst 0 r) i| + |C' (planarFst 0 r) i|)) +
      |C (planarSnd 0 r) 0| + |C (planarSnd 0 r) (Fin.last _)| + 1, fun i ↦ by
      gcongr
      exact Finset.single_le_sum (f := fun i ↦ |C (planarFst 0 r) i| + |C' (planarFst 0 r) i|)
        (fun i _ ↦ by positivity) (Finset.mem_univ i)⟩
  let M : Fin ((v (planarFst 0 r)).len + 1) → ℝ := fun i ↦
    if q (C (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0 then -(ε * N) else ε * N
  have hne : planarSnd 0 r ≠ planarFst 0 r := by simp [planarFst, planarSnd]
  -- each of the two equals the linear sketch with marks `M`
  suffices key : ∀ (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (D : ∀ i, Fin ((v i).len + 1) → ℝ)
      (hD : IsSketch p D), Monotone (fun t ↦ ε * p t) →
      (∀ t j, |p t - C (planarSnd 0 r) j| < 1 / 4 → deriv p t ≠ 0) →
      (∀ i, i ≠ planarFst 0 r → D i = C i) →
      (∀ i, p (D (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0 ↔
        q (C (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0) →
      (∀ i, |D (planarFst 0 r) i| + |C (planarSnd 0 r) 0| +
        |C (planarSnd 0 r) (Fin.last _)| + 1 ≤ N) →
      ∃ hl : IsSketch (fun t ↦ ε * t) (farCentres C M),
        sketchType v p hp D hD =
          sketchType v (fun t ↦ ε * t) (contDiff_const.mul contDiff_id) (farCentres C M) hl by
    obtain ⟨hl, e⟩ := key q hq C h hm hr (fun _ _ ↦ rfl) (fun _ ↦ Iff.rfl)
      fun i ↦ by linarith [hN i, abs_nonneg (C' (planarFst 0 r) i)]
    obtain ⟨hl', e'⟩ := key q' hq' C' h' hm' hr' hC (fun i ↦ (hs i).symm)
      fun i ↦ by linarith [hN i, abs_nonneg (C (planarFst 0 r) i)]
    exact e.trans e'.symm
  intro p hp D hD hpm hpr hDC hside hDN
  have hDsnd : D (planarSnd 0 r) = C (planarSnd 0 r) := hDC _ hne
  have hc : ∀ j, C (planarSnd 0 r) 0 ≤ C (planarSnd 0 r) j ∧
      C (planarSnd 0 r) j ≤ C (planarSnd 0 r) (Fin.last _) := fun j ↦
    ⟨hDsnd ▸ hD.monotone _ (Fin.zero_le _), hDsnd ▸ hD.monotone _ (Fin.le_last _)⟩
  -- below at a mark: the values beyond it are below
  have hbelow : ∀ i, q (C (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0 →
      ∀ t, ε * t ≤ ε * D (planarFst 0 r) i + 1 / 8 →
        ∀ j, p t + 1 / 4 ≤ C (planarSnd 0 r) j := by
    intro i hi t ht j
    have hi' := (hside i).2 hi
    rcases hD.side i with H | H
    · have := H (D (planarFst 0 r) i) ⟨by linarith, by linarith⟩ 0
      rw [hDsnd] at this
      linarith
    · rcases hε with rfl | rfl
      · have := H (D (planarFst 0 r) i + 1 / 8) ⟨by linarith, le_rfl⟩ j
        rw [hDsnd] at this
        have := hpm (show t ≤ D (planarFst 0 r) i + 1 / 8 by linarith)
        simp only [one_mul] at this
        linarith
      · have := H (D (planarFst 0 r) i - 1 / 8) ⟨le_rfl, by linarith⟩ j
        rw [hDsnd] at this
        have := hpm (show D (planarFst 0 r) i - 1 / 8 ≤ t by linarith)
        simp only [neg_one_mul, neg_le_neg_iff] at this
        linarith
  have habove : ∀ i, ¬ q (C (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0 →
      ∀ t, ε * D (planarFst 0 r) i - 1 / 8 ≤ ε * t →
        ∀ j, C (planarSnd 0 r) j + 1 / 4 ≤ p t := by
    intro i hi t ht j
    have hi' := mt (hside i).1 hi
    rcases hD.side i with H | H
    · rcases hε with rfl | rfl
      · have := H (D (planarFst 0 r) i - 1 / 8) ⟨le_rfl, by linarith⟩ j
        rw [hDsnd] at this
        have := hpm (show D (planarFst 0 r) i - 1 / 8 ≤ t by linarith)
        simp only [one_mul] at this
        linarith
      · have := H (D (planarFst 0 r) i + 1 / 8) ⟨by linarith, le_rfl⟩ j
        rw [hDsnd] at this
        have := hpm (show t ≤ D (planarFst 0 r) i + 1 / 8 by linarith)
        simp only [neg_one_mul, neg_le_neg_iff] at this
        linarith
    · have := H (D (planarFst 0 r) i) ⟨by linarith, by linarith⟩ 0
      rw [hDsnd] at this
      exact absurd (by linarith) hi'
  -- the order of the new marks
  have hM : Monotone M := by
    intro i i' hii
    have hN0 : 0 ≤ N := by
      linarith [hDN 0, abs_nonneg (D (planarFst 0 r) 0), abs_nonneg (C (planarSnd 0 r) 0),
        abs_nonneg (C (planarSnd 0 r) (Fin.last _))]
    have hmono := hD.monotone (planarFst 0 r) hii
    simp only [M]
    by_cases hi : q (C (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0 <;>
      by_cases hi' : q (C (planarFst 0 r) i') ≤ C (planarSnd 0 r) 0 <;>
      simp only [hi, hi', ↓reduceIte, le_refl] <;> rcases hε with rfl | rfl
    · linarith
    · linarith [habove i' hi' (D (planarFst 0 r) i) (by linarith) 0,
        hbelow i hi (D (planarFst 0 r) i) (by linarith) 0]
    · linarith [habove i hi (D (planarFst 0 r) i') (by linarith) 0,
        hbelow i' hi' (D (planarFst 0 r) i') (by linarith) 0]
    · linarith
  have hfar : ∀ i, i ≠ planarFst 0 r → farCentres C M i = C i := fun i hi ↦
    Function.update_of_ne hi _ _
  have hfarFst : farCentres C M (planarFst 0 r) = M := Function.update_self _ _ _
  have hmono : ∀ i, Monotone (farCentres C M i) := fun i ↦ by
    rcases eq_or_ne i (planarFst 0 r) with rfl | hi
    · rw [hfarFst]; exact hM
    · rw [hfar i hi, ← hDC i hi]; exact hD.monotone i
  -- first the marks move out
  have h₁ : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsSketch p fun i x ↦ (1 - τ) * D i x + τ * farCentres C M i x := by
    intro τ hτ
    refine ⟨fun i ↦ ((hD.monotone i).const_mul (by linarith [hτ.2])).add
      ((hmono i).const_mul hτ.1), fun t _ j hj ↦ ?_, fun i ↦ ?_⟩
    · rw [hDsnd, hfar _ hne] at hj
      exact hpr t j (by convert hj using 3; ring)
    · simp only [hDsnd, hfarFst, hfar _ hne]
      have hiN := hDN i
      by_cases hi : q (C (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0
      · refine Or.inr fun t ht j ↦ (hbelow i hi t ?_ j).trans_eq (by ring)
        simp only [M, if_pos hi, mem_Icc] at ht
        rcases hε with rfl | rfl
        · nlinarith [ht.2, hτ.1, neg_abs_le (D (planarFst 0 r) i),
            abs_nonneg (C (planarSnd 0 r) 0), abs_nonneg (C (planarSnd 0 r) (Fin.last _))]
        · nlinarith [ht.1, hτ.1, le_abs_self (D (planarFst 0 r) i),
            abs_nonneg (C (planarSnd 0 r) 0), abs_nonneg (C (planarSnd 0 r) (Fin.last _))]
      · refine Or.inl fun t ht j ↦ le_trans (le_of_eq (by ring)) (habove i hi t ?_ j)
        simp only [M, if_neg hi, mem_Icc] at ht
        rcases hε with rfl | rfl
        · nlinarith [ht.1, hτ.1, le_abs_self (D (planarFst 0 r) i),
            abs_nonneg (C (planarSnd 0 r) 0), abs_nonneg (C (planarSnd 0 r) (Fin.last _))]
        · nlinarith [ht.2, hτ.1, neg_abs_le (D (planarFst 0 r) i),
            abs_nonneg (C (planarSnd 0 r) 0), abs_nonneg (C (planarSnd 0 r) (Fin.last _))]
  have hp' : IsSketch p (farCentres C M) := by simpa using h₁ 1 (by norm_num)
  -- then the function is made linear
  have h₂ : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsSketch (fun t ↦ (1 - τ) * p t + τ * (ε * t)) (farCentres C M) := by
    intro τ hτ
    refine ⟨hmono, fun t ht j hj ↦ ?_, fun i ↦ ?_⟩
    · rcases hτ.1.eq_or_lt with rfl | hτ'
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at hj ⊢
        exact hp'.regular t ht j hj
      · have hd : HasDerivAt (fun t ↦ (1 - τ) * p t + τ * (ε * t))
            ((1 - τ) * deriv p t + τ * (ε * 1)) t :=
          ((hp.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul _).add
            (((hasDerivAt_id' t).const_mul ε).const_mul τ)
        rw [hd.deriv]
        have hεd : 0 ≤ ε * deriv p t := by
          have := hpm.deriv_nonneg (x := t)
          rwa [deriv_const_mul_field] at this
        have h0 := mul_nonneg (sub_nonneg.2 hτ.2) hεd
        rcases hε with rfl | rfl <;> intro he <;> nlinarith
    · simp only [hfarFst, hfar _ hne]
      have hiN := hDN i
      by_cases hi : q (C (planarFst 0 r) i) ≤ C (planarSnd 0 r) 0
      · refine Or.inr fun t ht j ↦ ?_
        simp only [M, if_pos hi, mem_Icc] at ht
        have hεt : ε * t ≤ -N + 1 / 8 := by
          rcases hε with rfl | rfl <;> linarith [ht.1, ht.2]
        have h₁ := hbelow i hi t (by
          rcases hε with rfl | rfl <;> linarith [neg_abs_le (D (planarFst 0 r) i),
            le_abs_self (D (planarFst 0 r) i), abs_nonneg (C (planarSnd 0 r) 0),
            abs_nonneg (C (planarSnd 0 r) (Fin.last _))]) j
        have h₂ : ε * t + 1 / 4 ≤ C (planarSnd 0 r) j := by
          linarith [(hc j).1, neg_abs_le (C (planarSnd 0 r) 0),
            abs_nonneg (D (planarFst 0 r) i), abs_nonneg (C (planarSnd 0 r) (Fin.last _))]
        nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hτ.2),
          mul_le_mul_of_nonneg_left h₂ hτ.1]
      · refine Or.inl fun t ht j ↦ ?_
        simp only [M, if_neg hi, mem_Icc] at ht
        have hεt : N - 1 / 8 ≤ ε * t := by
          rcases hε with rfl | rfl <;> linarith [ht.1, ht.2]
        have h₁ := habove i hi t (by
          rcases hε with rfl | rfl <;> linarith [neg_abs_le (D (planarFst 0 r) i),
            le_abs_self (D (planarFst 0 r) i), abs_nonneg (C (planarSnd 0 r) 0),
            abs_nonneg (C (planarSnd 0 r) (Fin.last _))]) j
        have h₂ : C (planarSnd 0 r) j + 1 / 4 ≤ ε * t := by
          linarith [(hc j).2, le_abs_self (C (planarSnd 0 r) (Fin.last _)),
            abs_nonneg (D (planarFst 0 r) i), abs_nonneg (C (planarSnd 0 r) 0)]
        nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hτ.2),
          mul_le_mul_of_nonneg_left h₂ hτ.1]
  have hl : IsSketch (fun t ↦ ε * t) (farCentres C M) := by simpa using h₂ 1 (by norm_num)
  refine ⟨hl, (sketchType_eq_of_path (hq' := hp) (h' := hp') (fun x ↦ p x.1)
    (hp.comp contDiff_fst) h₁ (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    (sketchType_eq_of_path (fun x ↦ (1 - x.2) * p x.1 + x.2 * (ε * x.1))
      (((contDiff_const.sub contDiff_snd).mul (hp.comp contDiff_fst)).add
        (contDiff_snd.mul (contDiff_const.mul contDiff_fst))) (fun τ hτ ↦ ?_) (fun t ↦ by simp)
      fun t ↦ by simp)⟩
  convert h₂ τ hτ using 2
  ext x
  ring

end Canon.Bordism
