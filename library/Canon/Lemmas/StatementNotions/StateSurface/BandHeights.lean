/-
The heights of the arcs over a crossing box changed by a vertical homeomorphism.
-/
import Canon.Lemmas.SkeinStructure.StateSurface.LiftHomeo
import Canon.Lemmas.StatementNotions.StateSurface.LineMaps
import Canon.Lemmas.StatementNotions.StateSurface.WideBox

/-!
# Heights of bands

Two half-twisted bands over one box differ by a homeomorphism of space which moves the points on
their vertical lines, keeps the order there and is fixed off the box and over the corner segments.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_heightMap`: one box.
* `StatementNotions.StateSurfaceGuts.exists_heightMaps`: disjoint boxes.
-/

open Set Filter Topology Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface
open scoped ContDiff

noncomputable section

namespace StatementNotions.StateSurfaceGuts

/-- The nearest point of the unit interval. -/
def unitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The nearest point is in the interval. -/
theorem unitClamp_mem (t : ℝ) : unitClamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The points of the interval stay. -/
theorem unitClamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : unitClamp t = t := by
  rw [unitClamp, min_eq_right ht.2, max_eq_right ht.1]

/-- The nearest point depends continuously on the point. -/
theorem continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The nearest point is monotone and does not increase distances. -/
theorem unitClamp_sub_mem {x y : ℝ} (h : x ≤ y) : unitClamp y - unitClamp x ∈ Icc 0 (y - x) := by
  simp only [unitClamp, max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- The affine map of an interval onto another one, continued by translations, is strictly
increasing, and so is its mean with the identity. -/
theorem strictMono_interval {b w δ ε c : ℝ} (hw : 0 < w) (hε : 0 < w + ε) (hc : c ∈ Icc (0 : ℝ) 1) :
    StrictMono fun z => z + c * (δ + ε * unitClamp ((z - b) / w)) := by
  intro z z' h
  obtain ⟨h1, h2⟩ := unitClamp_sub_mem (div_le_div_of_nonneg_right (sub_le_sub_right h.le b) hw.le)
  have h3 : w * (unitClamp ((z' - b) / w) - unitClamp ((z - b) / w)) ≤ z' - z := by
    refine (mul_le_mul_of_nonneg_left h2 hw.le).trans_eq ?_
    field_simp
    ring
  set d := unitClamp ((z' - b) / w) - unitClamp ((z - b) / w)
  have h4 : 0 < z' - z + c * ε * d := by
    rcases le_or_gt 0 ε with h0 | h0
    · linarith [mul_nonneg (mul_nonneg hc.1 h0) h1]
    · rcases h1.eq_or_lt with h5 | h5
      · rw [← h5]
        linarith
      · have h6 : ε * d ≤ c * ε * d := by nlinarith [mul_nonneg (neg_nonneg.2 h0.le) h1, hc.2]
        nlinarith
  have h5 : c * ε * d = c * (ε * unitClamp ((z' - b) / w)) - c * (ε * unitClamp ((z - b) / w)) := by
    simp only [d]
    ring
  simp only []
  linarith

variable {a b a' b' : ℝ → ℝ}

/-- **The change of heights in the model.** A continuous family of increasing maps of the line over
the model plane takes the heights of one band to those of another one. It is the identity off the
slanted square and at its sides. -/
theorem exists_heightShift (ha : Continuous a) (hb : Continuous b) (ha' : Continuous a')
    (hb' : Continuous b') (h1 : ∀ s, |s| = 1 → a s = 0 ∧ b s = 0 ∧ a' s = 0 ∧ b' s = 0)
    (hs : ∀ s ∈ Ioo (-1 : ℝ) 1, (0 < a s ∧ b s < 0) ∧ 0 < a' s ∧ b' s < 0) :
    ∃ f : (ℝ × ℝ) × ℝ → ℝ, Continuous f ∧ (∀ p, StrictMono fun z => f (p, z)) ∧
      (∀ p, ∃ C, ∀ z, |f (p, z) - z| ≤ C) ∧
      (∀ p z, 1 ≤ |p.1 - p.2| ∨ 1 ≤ |p.1 + p.2| → f (p, z) = z) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        f (((1 - u) * s, -(u * s)), (1 - u) * a s + u * b (-s)) = (1 - u) * a' s + u * b' (-s) := by
  let w : ℝ → ℝ := fun s => a s - b (-s)
  let δ : ℝ → ℝ := fun s => b' (-s) - b (-s)
  let ε : ℝ → ℝ := fun s => a' s - b' (-s) - w s
  let c : ℝ × ℝ → ℝ := fun p => unitClamp ((1 - |p.1 + p.2|) / (1 - |p.1 - p.2|))
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p => if |p.1.1 - p.1.2| < 1 then
    p.2 + c p.1 * (δ (p.1.1 - p.1.2) +
      ε (p.1.1 - p.1.2) * unitClamp ((p.2 - b (-(p.1.1 - p.1.2))) / w (p.1.1 - p.1.2)))
    else p.2
  have hw : ∀ s, |s| < 1 → 0 < w s ∧ 0 < w s + ε s := fun s hs' => by
    obtain ⟨h2, h3⟩ := hs s (abs_lt.1 hs')
    obtain ⟨h4, h5⟩ := hs (-s) (abs_lt.1 (by rwa [abs_neg]))
    exact ⟨by simp only [w]; linarith [h2.1, h4.2], by simp only [w, ε]; linarith [h3.1, h5.2]⟩
  have hf1 : ∀ p : ℝ × ℝ, |p.1 - p.2| < 1 → ∀ z, f (p, z) = z + c p * (δ (p.1 - p.2) +
      ε (p.1 - p.2) * unitClamp ((z - b (-(p.1 - p.2))) / w (p.1 - p.2))) := fun p hp z => if_pos hp
  have hf2 : ∀ p : ℝ × ℝ, 1 ≤ |p.1 - p.2| → ∀ z, f (p, z) = z := fun p hp z => if_neg hp.not_gt
  -- the bound
  let r : ℝ → ℝ := fun s => max (-1) (min 1 s)
  let C : ℝ × ℝ → ℝ := fun p => |δ (r (p.1 - p.2))| + |ε (r (p.1 - p.2))|
  have hCc : Continuous C := by fun_prop
  have hC0 : ∀ p : ℝ × ℝ, 1 ≤ |p.1 - p.2| → C p = 0 := fun p hp => by
    have h2 : |r (p.1 - p.2)| = 1 := by
      rcases le_abs.1 hp with h | h
      · simp [r, min_eq_left h]
      · simp [r, min_eq_right (show p.1 - p.2 ≤ 1 by linarith),
          max_eq_left (show p.1 - p.2 ≤ -1 by linarith)]
    obtain ⟨h3, -, h5, -⟩ := h1 _ h2
    obtain ⟨-, h4, -, h6⟩ := h1 (-r (p.1 - p.2)) (by rwa [abs_neg])
    simp [C, δ, ε, w, h3, h4, h5, h6]
  have hCf : ∀ p z, |f (p, z) - z| ≤ C p := fun p z => by
    rcases lt_or_ge |p.1 - p.2| 1 with h | h
    · have h2 : r (p.1 - p.2) = p.1 - p.2 := by
        simp only [r]
        rw [min_eq_right (abs_lt.1 h).2.le, max_eq_right (abs_lt.1 h).1.le]
      rw [hf1 p h, add_sub_cancel_left, abs_mul]
      simp only [C, h2]
      have h3 := unitClamp_mem ((1 - |p.1 + p.2|) / (1 - |p.1 - p.2|))
      have h4 := unitClamp_mem ((z - b (-(p.1 - p.2))) / w (p.1 - p.2))
      calc |c p| * |δ (p.1 - p.2) + ε (p.1 - p.2) *
              unitClamp ((z - b (-(p.1 - p.2))) / w (p.1 - p.2))|
          ≤ 1 * |δ (p.1 - p.2) + ε (p.1 - p.2) *
              unitClamp ((z - b (-(p.1 - p.2))) / w (p.1 - p.2))| :=
            mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [h3.1], h3.2⟩) (abs_nonneg _)
        _ ≤ |δ (p.1 - p.2)| + |ε (p.1 - p.2)| * 1 := by
            rw [one_mul]
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [h4.1], h4.2⟩) (abs_nonneg _)
        _ = _ := by rw [mul_one]
    · rw [hf2 p h, sub_self, abs_zero]
      positivity
  refine ⟨f, continuous_iff_continuousAt.2 fun ⟨p, z⟩ => ?_, fun p => ?_, fun p => ⟨C p, hCf p⟩,
    ?_, ?_⟩
  · rcases lt_or_ge |p.1 - p.2| 1 with h | h
    · have h2 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 (p, z), |q.1.1 - q.1.2| < 1 :=
        (isOpen_lt (f := fun q : (ℝ × ℝ) × ℝ => |q.1.1 - q.1.2|) (by fun_prop)
          continuous_const).mem_nhds h
      refine ContinuousAt.congr ?_ (h2.mono fun q hq => (hf1 q.1 hq q.2).symm)
      have h3 : 1 - |p.1 - p.2| ≠ 0 := by linarith
      have h4 := (hw _ h).1.ne'
      have h5 := continuous_unitClamp
      simp only [c]
      fun_prop (disch := assumption)
    · have h2 : Tendsto (fun q : (ℝ × ℝ) × ℝ => f q - q.2) (𝓝 (p, z)) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun q : (ℝ × ℝ) × ℝ => C q.1) (fun q => hCf q.1 q.2) ?_
        rw [← hC0 p h]
        exact (hCc.comp continuous_fst).tendsto (p, z)
      have h3 := h2.add (continuous_snd.tendsto (p, z))
      simp only [sub_add_cancel, zero_add] at h3
      rwa [ContinuousAt, hf2 p h]
  · rcases lt_or_ge |p.1 - p.2| 1 with h | h
    · simp only [hf1 p h]
      exact strictMono_interval (hw _ h).1 (hw _ h).2 (unitClamp_mem _)
    · simp only [hf2 p h]
      exact strictMono_id
  · intro p z hp
    rcases lt_or_ge |p.1 - p.2| 1 with h | h
    · have h2 : c p = 0 := by
        have h3 := hp.resolve_left h.not_ge
        exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith)))
      rw [hf1 p h, h2, zero_mul, add_zero]
    · exact hf2 p h z
  · intro s hs' u hu
    have e1 : ((1 - u) * s, -(u * s)).1 - ((1 - u) * s, -(u * s)).2 = s := by ring
    rcases (abs_le.2 hs').lt_or_eq with h | h
    · rw [hf1 _ (by rwa [e1]), e1]
      have h2 : c ((1 - u) * s, -(u * s)) = 1 := by
        have h3 : |(1 - u) * s + -(u * s)| ≤ |s| := by
          rw [show (1 - u) * s + -(u * s) = (1 - 2 * u) * s by ring, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        have h4 : 1 ≤ (1 - |(1 - u) * s + -(u * s)|) / (1 - |s|) :=
          (one_le_div (by linarith)).2 (by linarith)
        simp only [c, e1]
        rw [unitClamp, min_eq_left h4, max_eq_right zero_le_one]
      have h3 : ((1 - u) * a s + u * b (-s) - b (-s)) / w s = 1 - u := by
        rw [div_eq_iff (hw s h).1.ne']
        simp only [w]
        ring
      rw [h2, h3, unitClamp_of_mem ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      simp only [δ, ε, w]
      ring
    · rw [hf2 _ (by rw [e1, h])]
      obtain ⟨h3, -, h5, -⟩ := h1 s h
      obtain ⟨-, h4, -, h6⟩ := h1 (-s) (by rwa [abs_neg])
      simp [h3, h4, h5, h6]

/-- A homeomorphism of the product of the plane and the line as a homeomorphism of space. -/
def spaceMap (k : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  liftHomeo.symm.trans (k.trans liftHomeo)

/-- The value at the point over a point of the plane at a height. -/
theorem spaceMap_lift (k : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    spaceMap k (lift q z) = lift (k (q, z)).1 (k (q, z)).2 := by
  have : liftHomeo.symm (lift q z) = (q, z) := liftHomeo.symm_apply_apply (q, z)
  rw [spaceMap, Homeomorph.trans_apply, this]
  rfl

/-- A point of space is over its projection at its height. -/
theorem lift_vertProj (p : EuclideanSpace ℝ (Fin 3)) : lift (vertProj p) (p 2) = p :=
  liftHomeo.apply_symm_apply p

/-- **The change of heights over a box.** -/
theorem exists_heightMap {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsFinBox φ a b)
    (h' : IsFinBox φ a' b') :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ p, vertProj (A p) = vertProj p) ∧
      (∀ p, (∀ q ∈ square, |q.1 - q.2| < 1 → vertProj p ≠ φ q) → A p = p) ∧
      (∀ q z z', z < z' → A (lift q z) 2 < A (lift q z') 2) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        A (lift (φ ((1 - u) * s, -(u * s))) ((1 - u) * a s + u * b (-s))) =
          lift (φ ((1 - u) * s, -(u * s))) ((1 - u) * a' s + u * b' (-s)) := by
  obtain ⟨f, hfc, hfm, hfC, hf0, hfB⟩ := exists_heightShift h.continuous_over h.continuous_under
    h'.continuous_over h'.continuous_under (fun s hs => by
      rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
      exacts [⟨h.over_one, h.under_one, h'.over_one, h'.under_one⟩,
        ⟨h.over_neg_one, h.under_neg_one, h'.over_neg_one, h'.under_neg_one⟩])
    fun s hs => ⟨h.signs s hs, h'.signs s hs⟩
  obtain ⟨B, hB, hBφ, -⟩ := exists_wideChart h.contDiff h.injOn h.det_ne_zero isOpen_univ
    (subset_univ _)
  have hfs : ∀ p ∉ square, ∀ z, f (p, z) = z := fun p hp z => hf0 p z <| by
    by_contra! hn
    obtain ⟨h1, h2⟩ := And.intro (abs_lt.1 hn.1) (abs_lt.1 hn.2)
    exact hp ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  classical
  let g : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun q z =>
    if q ∈ B.target then f (B.symm q, z) else z
  have hg1 : ∀ q ∈ B.target, ∀ z, g q z = f (B.symm q, z) := fun q hq z => if_pos hq
  have hg2 : ∀ q ∉ φ '' square, ∀ z, g q z = z := fun q hq z => by
    by_cases hqt : q ∈ B.target
    · rw [hg1 q hqt, hfs]
      exact fun hs => hq ⟨_, hs, by rw [← hBφ, B.right_inv hqt]⟩
    · exact if_neg hqt
  have hsq : φ '' square ⊆ B.target := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hBφ]
    exact B.map_source (hB hp)
  have hgφ : ∀ p ∈ square, ∀ z, g (φ p) z = f (p, z) := fun p hp z => by
    rw [hg1 _ (hsq ⟨p, hp, rfl⟩), ← hBφ, B.left_inv (hB hp)]
  have hgc : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => g p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.1 ∈ B.target
    · refine ContinuousAt.congr ?_ (((B.open_target.preimage continuous_fst).eventually_mem hp).mono
        fun q hq => (hg1 q.1 hq q.2).symm)
      exact hfc.continuousAt.comp (((B.continuousAt_symm hp).comp continuousAt_fst).prodMk
        continuousAt_snd)
    · have hK : IsClosed (φ '' square) :=
        ((isCompact_Icc.prod isCompact_Icc).image h.contDiff.continuous).isClosed
      exact continuousAt_snd.congr (((hK.isOpen_compl.preimage continuous_fst).eventually_mem
        (show p.1 ∉ φ '' square from fun h => hp (hsq h))).mono fun q hq => (hg2 q.1 hq q.2).symm)
  have hgm : ∀ q, StrictMono (g q) := fun q => by
    by_cases hq : q ∈ B.target
    · exact fun z z' hz => by simpa only [hg1 q hq] using hfm _ hz
    · exact fun z z' hz => by simpa only [hg2 q fun h => hq (hsq h)] using hz
  have hgs : ∀ q, Function.Surjective (g q) := fun q => by
    have hc : Continuous (g q) := hgc.comp (continuous_const.prodMk continuous_id)
    by_cases hq : q ∈ B.target
    · obtain ⟨C, hC⟩ := hfC (B.symm q)
      exact surjective_of_abs_sub_le hc fun z => (hg1 q hq z).symm ▸ hC z
    · exact fun z => ⟨z, hg2 q (fun h => hq (hsq h)) z⟩
  obtain ⟨k, hk⟩ := exists_homeomorph_of_strictMono hgc hgm hgs
  have hA : ∀ q z, spaceMap k (lift q z) = lift q (g q z) := fun q z => by
    rw [spaceMap_lift, hk]
  refine ⟨spaceMap k, fun p => ?_, fun p hp => ?_, fun q z z' hz => ?_, fun s hs u hu => ?_⟩
  · rw [← lift_vertProj p, hA, vertProj_lift, vertProj_lift]
  · rw [← lift_vertProj p, hA]
    congr 1
    by_cases hq : vertProj p ∈ φ '' square
    · obtain ⟨q, hq, he⟩ := hq
      rw [← he, hgφ q hq]
      exact hf0 _ _ (Or.inl (not_lt.1 fun h => hp q hq h he.symm))
    · exact hg2 _ hq _
  · rw [hA, hA]
    simpa [lift] using hgm q hz
  · rw [hA, hgφ _ (model_mem_square hs hu), hfB s hs u hu]

/-- **The change of heights over disjoint boxes.** -/
theorem exists_heightMaps {ι : Type*} [Finite ι] {φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b a' b' : ι → ℝ → ℝ} (h : ∀ x, IsFinBox (φ x) (a x) (b x))
    (h' : ∀ x, IsFinBox (φ x) (a' x) (b' x))
    (hd : Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square)) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ p, vertProj (A p) = vertProj p) ∧
      (∀ p, (∀ x, ∀ q ∈ square, |q.1 - q.2| < 1 → vertProj p ≠ φ x q) → A p = p) ∧
      (∀ q z z', z < z' → A (lift q z) 2 < A (lift q z') 2) ∧
      ∀ x, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        A (lift (φ x ((1 - u) * s, -(u * s))) ((1 - u) * a x s + u * b x (-s))) =
          lift (φ x ((1 - u) * s, -(u * s))) ((1 - u) * a' x s + u * b' x (-s)) := by
  choose A h1 h2 h3 h4 using fun x => exists_heightMap (h x) (h' x)
  let U : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun x =>
    {p | ∃ q ∈ square, |q.1 - q.2| < 1 ∧ vertProj p = φ x q}
  have hU : Pairwise fun x y => Disjoint (U x) (U y) := fun x y hxy =>
    disjoint_left.2 fun p ⟨q, hq, _, he⟩ ⟨r, hr, _, he'⟩ =>
      disjoint_left.1 (hd hxy) ⟨q, hq, he.symm⟩ ⟨r, hr, he'.symm⟩
  have hAU : ∀ x, ∀ p ∉ U x, A x p = p := fun x p hp =>
    h2 x p fun q hq hs he => hp ⟨q, hq, hs, he⟩
  obtain ⟨g, hg1, hg2⟩ := exists_homeomorph_of_disjoint hU A hAU
  have hg : ∀ q, (∃ x, ∀ z, g (lift q z) = A x (lift q z)) ∨ ∀ z, g (lift q z) = lift q z :=
    fun q => by
      by_cases hq : ∃ x, ∃ r ∈ square, |r.1 - r.2| < 1 ∧ q = φ x r
      · obtain ⟨x, r, hr, hs, he⟩ := hq
        exact Or.inl ⟨x, fun z => hg1 x _ ⟨r, hr, hs, (vertProj_lift q z).trans he⟩⟩
      · exact Or.inr fun z => hg2 _ fun x ⟨r, hr, hs, he⟩ =>
          hq ⟨x, r, hr, hs, (vertProj_lift q z).symm.trans he⟩
  refine ⟨g, fun p => ?_, fun p hp => hg2 p fun x ⟨q, hq, hs, he⟩ => hp x q hq hs he,
    fun q z z' hz => ?_, fun x s hs u hu => ?_⟩
  · rw [← lift_vertProj p]
    rcases hg (vertProj p) with ⟨x, hx⟩ | hx
    · rw [hx, h1]
    · rw [hx]
  · rcases hg q with ⟨x, hx⟩ | hx
    · rw [hx, hx]
      exact h3 x q z z' hz
    · rw [hx, hx]
      simpa [lift] using hz
  · rw [← h4 x s hs u hu]
    set p := lift (φ x ((1 - u) * s, -(u * s))) ((1 - u) * a x s + u * b x (-s))
    by_cases hp : p ∈ U x
    · exact hg1 x p hp
    · rw [hAU x p hp, hg2 p fun y hy => ?_]
      by_cases hxy : x = y
      · exact hp (hxy ▸ hy)
      · obtain ⟨q, hq, -, he⟩ := hy
        exact disjoint_left.1 (hd hxy) ⟨_, model_mem_square hs hu, (vertProj_lift _ _).symm⟩
          ⟨q, hq, he.symm⟩

end StatementNotions.StateSurfaceGuts

end
