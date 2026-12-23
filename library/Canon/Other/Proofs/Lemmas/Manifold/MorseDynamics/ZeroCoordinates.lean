import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Topology.Flow.Attractor
import Mathlib.Order.Monotone.Odd

/-!
# A linear zero as a linear rest point

In a linear chart at a zero the flow, run in either direction `d = ±1`, expands the coordinates
with sign `d` and contracts the others. Squashing the space into the chart turns this into
coordinates of a linear rest point.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Topology

namespace Canon.MorseDynamics

/-- An odd increasing bijection of the line onto `(-2r, 2r)` that fixes `[-r, r]`. -/
def squash (r x : ℝ) : ℝ := x * (2 * max 1 (|x| / r) - 1) / max 1 (|x| / r) ^ 2

/-- The squashing map fixes the interval. -/
theorem squash_of_abs_le {r x : ℝ} (hr : 0 < r) (h : |x| ≤ r) : squash r x = x := by
  rw [squash, max_eq_left ((div_le_one hr).2 h)]
  ring

/-- The squashing map lands in the doubled interval. -/
theorem abs_squash_lt {r : ℝ} (hr : 0 < r) (x : ℝ) : |squash r x| < 2 * r := by
  have hm : 1 ≤ max 1 (|x| / r) := le_max_left _ _
  have hx : |x| ≤ max 1 (|x| / r) * r := (div_le_iff₀ hr).1 (le_max_right _ _)
  rw [squash, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * max 1 (|x| / r) - 1),
    abs_of_pos (by positivity : (0 : ℝ) < max 1 (|x| / r) ^ 2), div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0 : ℝ) ≤ 2 * max 1 (|x| / r) - 1)]

/-- The squashing map is increasing. -/
theorem strictMono_squash {r : ℝ} (hr : 0 < r) : StrictMono (squash r) := by
  refine strictMono_of_odd_strictMonoOn_nonneg (fun x => by simp [squash, neg_mul, neg_div]) ?_
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  have big : ∀ {z : ℝ}, r ≤ z → squash r z = r * (2 - r / z) := fun {z} hz => by
    have hz0 : 0 < z := hr.trans_le hz
    rw [squash, abs_of_pos hz0, max_eq_right ((one_le_div hr).2 hz)]
    field_simp
  rcases le_or_gt y r with hyr | hyr
  · rwa [squash_of_abs_le hr (by rw [abs_of_nonneg hx]; linarith),
      squash_of_abs_le hr (by rwa [abs_of_nonneg hy])]
  have hy1 : r / y < 1 := (div_lt_one (hr.trans hyr)).2 hyr
  rcases le_or_gt x r with hxr | hxr
  · rw [squash_of_abs_le hr (by rwa [abs_of_nonneg hx]), big hyr.le]
    nlinarith
  · rw [big hxr.le, big hyr.le]
    have := div_lt_div_of_pos_left hr (hr.trans hxr) hxy
    gcongr

/-- The squashing map is an open embedding. -/
theorem isOpenEmbedding_squash {r : ℝ} (hr : 0 < r) : IsOpenEmbedding (squash r) := by
  have hc : Continuous (squash r) :=
    ((continuous_id.mul (((continuous_const.max (continuous_abs.div_const r)).const_mul 2).sub
      continuous_const)).div ((continuous_const.max (continuous_abs.div_const r)).pow 2))
      fun x => (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) 2).ne'
  have hm := strictMono_squash hr
  refine ⟨hm.isEmbedding_of_ordConnected (isPreconnected_range hc).ordConnected, ?_⟩
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := hy
  refine mem_of_superset (Ioo_mem_nhds (hm (sub_one_lt x)) (hm (lt_add_one x))) ?_
  exact (intermediate_value_Ioo (by linarith) hc.continuousOn).trans (image_subset_range _ _)

variable {n : ℕ}

/-- The coordinates that the flow in the direction `d` expands. -/
abbrev Expanded (n i : ℕ) (d : ℝ) := {l : Fin n // morseSign i l = d} → ℝ

/-- The coordinates that the flow in the direction `d` contracts. -/
abbrev Contracted (n i : ℕ) (d : ℝ) := {l : Fin n // ¬morseSign i l = d} → ℝ

/-- The vector with the given expanded and contracted coordinates. -/
def glue {i : ℕ} {d : ℝ} (q : Expanded n i d × Contracted n i d) (l : Fin n) : ℝ :=
  (Homeomorph.piEquivPiSubtypeProd (fun l : Fin n => morseSign i l = d) fun _ => ℝ).symm q l

/-- An expanded coordinate of the glued vector. -/
theorem glue_of_eq {i : ℕ} {d : ℝ} (q : Expanded n i d × Contracted n i d) {l : Fin n}
    (h : morseSign i l = d) : glue q l = q.1 ⟨l, h⟩ := by
  simp [glue, Homeomorph.piEquivPiSubtypeProd, h]

/-- A contracted coordinate of the glued vector. -/
theorem glue_of_ne {i : ℕ} {d : ℝ} (q : Expanded n i d × Contracted n i d) {l : Fin n}
    (h : ¬morseSign i l = d) : glue q l = q.2 ⟨l, h⟩ := by
  simp [glue, Homeomorph.piEquivPiSubtypeProd, h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The squashed coordinates of a chart. -/
def chartCoords {i : ℕ} {d : ℝ} (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    (q : Expanded n i d × Contracted n i d) : M :=
  φ.symm (WithLp.toLp 2 fun l => squash r (glue q l))

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- The squashed coordinates are an open embedding. -/
theorem isOpenEmbedding_chartCoords {i : ℕ} {d : ℝ}
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 0 < r)
    (hsub : coordBox (2 * r) ⊆ φ.target) :
    IsOpenEmbedding (chartCoords φ r : Expanded n i d × Contracted n i d → M) := by
  have h₁ : IsOpenEmbedding fun q : Expanded n i d × Contracted n i d =>
      WithLp.toLp 2 fun l => squash r (glue q l) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isOpenEmbedding.comp
      ((IsOpenEmbedding.piMap fun _ => isOpenEmbedding_squash hr).comp
        (Homeomorph.piEquivPiSubtypeProd _ fun _ : Fin n => ℝ).symm.isOpenEmbedding)
  have hmem : ∀ q : Expanded n i d × Contracted n i d,
      (WithLp.toLp 2 fun l => squash r (glue q l)) ∈ φ.target :=
    fun q => hsub fun l => (abs_squash_lt hr _).le
  have h₂ : IsOpenEmbedding (φ.target.codRestrict
      (fun q : Expanded n i d × Contracted n i d => WithLp.toLp 2 fun l => squash r (glue q l))
      hmem) :=
    IsOpenEmbedding.of_comp _ φ.open_target.isOpenEmbedding_subtypeVal h₁
  exact φ.symm.isOpenEmbedding_restrict.comp h₂

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i : ℕ}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {flow : ℝ → M → M} {r d : ℝ}

/-- The flow of a field, run in the direction `d`. -/
def directedFlow (hF : IsFlowOf flow X) (d : ℝ) : Flow ℝ M where
  toFun t x := flow (d * t) x
  cont' := hF.continuous.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  map_add' s t x := by rw [mul_add, hF.map_add]
  map_zero' x := by rw [mul_zero, hF.map_zero]

omit [T2Space M] in
/-- The flow in the direction `d` at a time. -/
@[simp]
theorem directedFlow_apply (hF : IsFlowOf flow X) (d t : ℝ) (x : M) :
    directedFlow hF d t x = flow (d * t) x := rfl

/-- A linear zero is a linear rest point of the flow in either direction. -/
def linearRestPoint (hc : IsLinearChart X p i φ) (hF : IsFlowOf flow X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hd : d = 1 ∨ d = -1) (hr : 0 < r) (hsub : coordBox (2 * r) ⊆ φ.target) :
    FlowAttractor.LinearRestPoint (directedFlow hF d) p (Expanded n i d) (Contracted n i d) where
  toFun := chartCoords φ r
  radius := r
  radius_pos := hr
  isOpenEmbedding := isOpenEmbedding_chartCoords hr hsub
  map_zero := by
    have : (WithLp.toLp 2 fun l => squash r (glue (0 : Expanded n i d × Contracted n i d) l)) =
        (0 : EuclideanSpace ℝ (Fin n)) := by
      ext l
      by_cases h : morseSign i l = d
      · simp [glue_of_eq _ h, squash]
      · simp [glue_of_ne _ h, squash]
    rw [chartCoords, this, ← hc.map_center, φ.left_inv hc.mem_source]
  map_flow a b t ht ha hb := by
    have hsmall : ∀ l, |glue (a, b) l| ≤ r ∧
        |glue (Real.exp t • a, Real.exp (-t) • b) l| ≤ r ∧
        Real.exp (morseSign i l * (d * t)) * glue (a, b) l =
          glue (Real.exp t • a, Real.exp (-t) • b) l := fun l => by
      by_cases h : morseSign i l = d
      · have hdd : d * d = 1 := by rcases hd with e | e <;> simp [e]
        have hal : |a ⟨l, h⟩| ≤ ‖a‖ := norm_le_pi_norm a ⟨l, h⟩
        rw [glue_of_eq _ h, glue_of_eq _ h, h, ← mul_assoc, hdd, one_mul]
        refine ⟨?_, ?_, rfl⟩
        · exact hal.trans ((le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ht)).trans ha)
        · dsimp only
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.abs_exp, mul_comm]
          exact (mul_le_mul_of_nonneg_right hal (Real.exp_pos _).le).trans ha
      · have hs : morseSign i l * d = -1 := by
          rcases morseSign_eq_or i l with e | e <;> rcases hd with e' | e' <;>
            simp [e, e'] at h ⊢
        have hbl : |b ⟨l, h⟩| ≤ r := (norm_le_pi_norm b ⟨l, h⟩).trans hb
        rw [glue_of_ne _ h, glue_of_ne _ h, ← mul_assoc, hs, neg_mul, one_mul]
        refine ⟨hbl, ?_, rfl⟩
        dsimp only
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.abs_exp]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans hbl
    have e : ∀ q : Expanded n i d × Contracted n i d, (∀ l, |glue q l| ≤ r) →
        chartCoords φ r q = φ.symm (WithLp.toLp 2 (glue q)) := fun q hq =>
      congrArg (fun f => φ.symm (WithLp.toLp 2 f)) (funext fun l => squash_of_abs_le hr (hq l))
    have e' : linFlow i (d * t) (WithLp.toLp 2 (glue (a, b))) =
        WithLp.toLp 2 (glue (Real.exp t • a, Real.exp (-t) • b)) := by
      ext l
      exact (hsmall l).2.2
    rw [e _ fun l => (hsmall l).1, e _ fun l => (hsmall l).2.1, directedFlow_apply,
      hc.flow_symm hF hX hsub (fun l => (hsmall l).1.trans (by linarith))
        (e' ▸ fun l => (hsmall l).2.1.trans (by linarith)), e']

end Canon.MorseDynamics
