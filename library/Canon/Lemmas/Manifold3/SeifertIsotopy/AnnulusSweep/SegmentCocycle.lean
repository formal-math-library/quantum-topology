/-
Cocycles off a core of Seifert blocks from elements on the segments between the ends.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.Manifold3.SeifertIsotopy.BlocksFibration

/-!
# Segment cocycles

The real line cuts the pants of Seifert blocks into an upper and a lower half, which meet along
three segments, the `m`-th missing the `m`-th end. Elements `a m` of a group, one for each
segment, give a cocycle on the pants times the circle: its value on a path is read off the
segments which the path crosses. It extends over the solid torus of an end when the product of
the two elements at this end is killed by the multiplicity of the end.

## Main results

* `Manifold3.SeifertBlocks.exists_segmentCocycle`: the cocycle off the `i`-th core.
* `Manifold3.SeifertBlocks.mem_subgroup_of_segmentCocycle`: its values off some segments.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The segment of the real line between the ends other than the `m`-th. -/
def segment (m : Fin 3) : Set ℝ :=
  ![Ioo 0 (3 / 4), Ioo (3 / 4) 4, Ioo (-4) 0] m

/-- The pants slit along the segments other than the `m`-th. -/
def slitDomain (m : Fin 3) : Set ℂ :=
  {z | z ∈ domain ∧ (z.im = 0 → z.re ∈ segment m)}

/-- The slit pants are open. -/
theorem isOpen_slitDomain (m : Fin 3) : IsOpen (slitDomain m) := by
  have h : slitDomain m =
      domain ∩ ({z | z.im ≠ 0} ∪ Complex.re ⁻¹' segment m) := by
    ext z
    simp only [slitDomain, mem_ofPred_eq, mem_inter_iff, mem_union, mem_preimage]
    tauto
  rw [h]
  refine isOpen_domain.inter ((isOpen_ne_fun Complex.continuous_im continuous_const).union
    (IsOpen.preimage Complex.continuous_re ?_))
  fin_cases m <;> exact isOpen_Ioo

/-- Every point of the pants lies in some slit pants. -/
theorem exists_mem_slitDomain {z : ℂ} (hz : z ∈ domain) : ∃ m, z ∈ slitDomain m := by
  by_cases h : z.im = 0
  · have hr : z.re < 4 ∧ -4 < z.re := by
      have h1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz.1)
      exact ⟨(abs_lt.1 h1).2, (abs_lt.1 h1).1⟩
    rcases lt_trichotomy z.re 0 with h0 | h0 | h0
    · exact ⟨2, hz, fun _ => ⟨hr.2, h0⟩⟩
    · exact absurd (Or.inl (Complex.ext h0 h)) hz.2
    · rcases lt_trichotomy z.re (3 / 4) with h1 | h1 | h1
      · exact ⟨0, hz, fun _ => ⟨h0, h1⟩⟩
      · exact absurd (Or.inr (Complex.ext (by simp [h1]) (by simp [h]))) hz.2
      · exact ⟨1, hz, fun _ => ⟨h1, hr.1⟩⟩
  · exact ⟨0, hz, fun h' => absurd h' h⟩

/-- The segments are disjoint. -/
theorem eq_of_mem_segment {x : ℝ} {m n : Fin 3} (hm : x ∈ segment m) (hn : x ∈ segment n) :
    m = n := by
  fin_cases m <;> fin_cases n <;>
    simp only [segment, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mem_Ioo] at hm hn <;>
    first
      | rfl
      | (exfalso; linarith [hm.1, hm.2, hn.1, hn.2])

/-- The sign of the angle round an end, counter-clockwise in the plane. -/
def ringSign (l : Fin 3) : ℤ :=
  ![1, -1, -1] l

/-- The centre of the circles round an end. -/
def ringCentre (l : Fin 3) : ℝ :=
  ![0, 0, 3 / 4] l

/-- The radius of the circles round an end. -/
def ringRadius (l : Fin 3) (u : ℝ) : ℝ :=
  ![outerRadius u, innerRadius u, innerRadius u] l

/-- The segment crossed on the left of an end. -/
def leftSegment (l : Fin 3) : Fin 3 :=
  ![2, 2, 0] l

/-- The segment crossed on the right of an end. -/
def rightSegment (l : Fin 3) : Fin 3 :=
  ![1, 0, 1] l

/-- The circles round the ends in real coordinates. -/
theorem ring_re_im (l : Fin 3) (u χ : ℝ) :
    (ring l u χ).re = ringCentre l + ringRadius l u * Real.cos (ringSign l * χ) ∧
      (ring l u χ).im = ringRadius l u * Real.sin (ringSign l * χ) := by
  fin_cases l <;>
    simp [ring, ringCentre, ringRadius, ringSign, Complex.exp_re, Complex.exp_im]

/-- The radius is positive. -/
theorem ringRadius_pos (l : Fin 3) (u : ℝ) : 0 < ringRadius l u := by
  have h1 := outerRadius_mem u
  have h2 := innerRadius_mem u
  fin_cases l
  · show (0 : ℝ) < outerRadius u
    linarith [h1.1]
  · exact h2.1
  · exact h2.1

/-- A circle round an end crosses the real line in its two segments. -/
theorem eq_segment_of_ring_mem {l m : Fin 3} {u χ : ℝ} (h0 : Real.sin (ringSign l * χ) = 0)
    (h : (ring l u χ).re ∈ segment m) :
    (Real.cos (ringSign l * χ) = -1 ∧ m = leftSegment l) ∨
      (Real.cos (ringSign l * χ) = 1 ∧ m = rightSegment l) := by
  rw [(ring_re_im l u χ).1] at h
  have h1 := outerRadius_mem u
  have h2 := innerRadius_mem u
  rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with hc | hc <;> rw [hc] at h ⊢
  · refine Or.inr ⟨rfl, eq_of_mem_segment h ?_⟩
    fin_cases l <;>
      simp only [segment, rightSegment, ringCentre, ringRadius, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, mem_Ioo] <;>
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · refine Or.inl ⟨rfl, eq_of_mem_segment h ?_⟩
    fin_cases l <;>
      simp only [segment, leftSegment, ringCentre, ringRadius, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, mem_Ioo] <;>
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A circle round an end misses the segment opposite to it. -/
theorem ring_mem_slitDomain (l : Fin 3) (u χ : ℝ) :
    ∃ m, m ≠ l ∧ ring l u χ ∈ slitDomain m := by
  obtain ⟨m, hm⟩ := exists_mem_slitDomain (ring_mem_domain l u χ)
  by_cases h : (ring l u χ).im = 0
  · refine ⟨m, ?_, hm⟩
    have h0 : Real.sin (ringSign l * χ) = 0 := by
      rw [(ring_re_im l u χ).2] at h
      exact (mul_eq_zero.1 h).resolve_left (ringRadius_pos l u).ne'
    rcases eq_segment_of_ring_mem h0 (hm.2 h) with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      fin_cases l <;> decide
  · exact ⟨l + 1, by fin_cases l <;> decide, ring_mem_domain l u χ, fun h' => absurd h' h⟩

section Word

variable {H : Type*} [Group H]

/-- The value of a point on a slit pants: `1` above, the element of the segment below. -/
def sideValue (c : H) (z : ℂ) : H :=
  if 0 ≤ z.im then 1 else c

/-- The letters read on the way to an angle round an end with left element `c`, right `d`. -/
def turnWord (c d : H) (ψ : ℝ) : H :=
  (c * d⁻¹) ^ ⌊ψ / (2 * π)⌋ * if 0 ≤ Real.sin ψ then 1 else c

/-- Whole turns act on the left. -/
theorem turnWord_add_int (c d : H) (ψ : ℝ) (k : ℤ) :
    turnWord c d (ψ + k * (2 * π)) = (c * d⁻¹) ^ k * turnWord c d ψ := by
  have h : (ψ + k * (2 * π)) / (2 * π) = ψ / (2 * π) + k := by
    field_simp
  rw [turnWord, turnWord, h, Int.floor_add_intCast, Real.sin_add_int_mul_two_pi, ← mul_assoc,
    ← zpow_add, add_comm k]

/-- Near an angle the turns agree, up to a constant on the left, with the value of the slit pants
of a segment crossed there. -/
theorem eventually_turnWord (c d e : H) (ψ₀ : ℝ)
    (hl : Real.cos ψ₀ = -1 → e = c) (hr : Real.cos ψ₀ = 1 → e = d) :
    ∀ᶠ ψ in 𝓝 ψ₀, turnWord c d ψ * (if 0 ≤ Real.sin ψ then 1 else e)⁻¹ =
      turnWord c d ψ₀ * (if 0 ≤ Real.sin ψ₀ then 1 else e)⁻¹ := by
  have hπ := Real.pi_pos
  obtain ⟨n, r, hr0, hr1, rfl⟩ :
      ∃ (n : ℤ) (r : ℝ), 0 ≤ r ∧ r < 2 * π ∧ ψ₀ = r + n * (2 * π) := by
    refine ⟨⌊ψ₀ / (2 * π)⌋, ψ₀ - ⌊ψ₀ / (2 * π)⌋ * (2 * π), ?_, ?_, by ring⟩
    · have := Int.floor_le (ψ₀ / (2 * π))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    · have := Int.lt_floor_add_one (ψ₀ / (2 * π))
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
  rw [Real.cos_add_int_mul_two_pi] at hl hr
  have htend : Tendsto (fun ψ => ψ - n * (2 * π)) (𝓝 (r + n * (2 * π))) (𝓝 r) := by
    simpa using
      (tendsto_id (x := 𝓝 (r + n * (2 * π)))).sub_const ((n : ℝ) * (2 * π))
  suffices key : ∀ᶠ s in 𝓝 r, turnWord c d s * (if 0 ≤ Real.sin s then 1 else e)⁻¹ =
      turnWord c d r * (if 0 ≤ Real.sin r then 1 else e)⁻¹ by
    filter_upwards [htend.eventually key] with ψ hψ
    obtain ⟨s, rfl⟩ : ∃ s, ψ = s + n * (2 * π) := ⟨ψ - n * (2 * π), by ring⟩
    rw [add_sub_cancel_right] at hψ
    simp only [turnWord_add_int, Real.sin_add_int_mul_two_pi, mul_assoc, hψ]
  have hfloor : ∀ {s : ℝ}, 0 ≤ s → s < 2 * π → ⌊s / (2 * π)⌋ = 0 := fun h1 h2 => by
    rw [Int.floor_eq_zero_iff]
    exact ⟨by positivity, by rwa [div_lt_one (by positivity)]⟩
  have hup : ∀ {s : ℝ}, 0 ≤ s → s ≤ π →
      turnWord c d s * (if 0 ≤ Real.sin s then 1 else e)⁻¹ = 1 := fun h1 h2 => by
    simp [turnWord, hfloor h1 (by linarith), Real.sin_nonneg_of_nonneg_of_le_pi h1 h2]
  have hneg : ∀ {s : ℝ}, π < s → s < 2 * π → Real.sin s < 0 := fun h1 h2 => by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hdown : ∀ {s : ℝ}, π < s → s < 2 * π →
      turnWord c d s * (if 0 ≤ Real.sin s then 1 else e)⁻¹ = c * e⁻¹ := fun h1 h2 => by
    simp [turnWord, hfloor (show 0 ≤ _ by linarith) h2, not_le.2 (hneg h1 h2)]
  rcases eq_or_lt_of_le hr0 with rfl | h0
  · have he : e = d := hr Real.cos_zero
    filter_upwards [Ioo_mem_nhds (show -π < (0 : ℝ) by linarith) hπ] with s hs
    rw [hup le_rfl hπ.le]
    rcases le_or_gt 0 s with h1 | h1
    · exact hup h1 hs.2.le
    · have hfl : ⌊s / (2 * π)⌋ = -1 := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ (by positivity)]
          push_cast
          linarith [hs.1]
        · rw [div_lt_iff₀ (by positivity)]
          push_cast
          linarith
      simp [turnWord, hfl, not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt h1 hs.1), he]
  rcases lt_trichotomy r π with h1 | rfl | h1
  · filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    rw [hup h0.le h1.le, hup hs.1.le hs.2.le]
  · have he : e = c := hl Real.cos_pi
    filter_upwards [Ioo_mem_nhds hπ hr1] with s hs
    rw [hup hπ.le le_rfl]
    rcases le_or_gt s π with h2 | h2
    · exact hup hs.1.le h2
    · rw [hdown h2 hs.2, he, mul_inv_cancel]
  · filter_upwards [Ioo_mem_nhds h1 hr1] with s hs
    rw [hdown h1 hr1, hdown hs.1 hs.2]

end Word

/-- The angle of a point of the circle counted from the point opposite to `e`. -/
def angleFrom (e v : Circle) : ℝ :=
  Complex.arg ((e⁻¹ * v : Circle) : ℂ) + Complex.arg (e : ℂ)

/-- It is an angle. -/
theorem exp_angleFrom (e v : Circle) : Circle.exp (angleFrom e v) = v := by
  rw [angleFrom, Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_comm, mul_inv_cancel_left]

/-- It is continuous off the opposite point. -/
theorem continuousAt_angleFrom {e v : Circle} (h : (v : ℂ) ≠ -(e : ℂ)) :
    ContinuousAt (angleFrom e) v := by
  refine ContinuousAt.add ?_ continuousAt_const
  refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) (by fun_prop)
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun hπ => h ?_, Circle.coe_ne_zero _⟩
  have h1 : Circle.exp π = e⁻¹ * v := by rw [← hπ, Circle.exp_arg]
  have h2 : v = e * Circle.exp π := by rw [h1, mul_inv_cancel_left]
  rw [h2, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

open Classical in
/-- The base coordinate of a point of the pants. -/
def baseCoord (x : M) : ℂ :=
  if h : ∃ φ, ∃ z ∈ domain, B.pants (φ, z) = x then h.choose_spec.choose else 0

/-- It reads the base. -/
theorem baseCoord_pants (φ : ℝ) {z : ℂ} (hz : z ∈ domain) : B.baseCoord (B.pants (φ, z)) = z := by
  have h : ∃ φ', ∃ z' ∈ domain, B.pants (φ', z') = B.pants (φ, z) := ⟨φ, z, hz, rfl⟩
  rw [baseCoord, dif_pos h]
  obtain ⟨hz', he⟩ := h.choose_spec.choose_spec
  exact ((B.pants_eq_iff _ _ _ _ hz' hz).1 he).1

/-- The circles over a set of the base. -/
def pantsPart (S : Set ℂ) : Set M :=
  B.pants '' (univ ×ˢ S)

/-- Over a disc of the pants they are the image of a disc times the circle. -/
theorem pants_mem_image_openPants {φ : ℝ} {z : ℂ} (hz : z ∈ domain) (ρ : ℝ) :
    B.openPants z ρ (0, Circle.exp φ) = B.pants (φ, z) := by
  rw [openPants, discMap_zero]
  refine (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
  exact ⟨m, by linarith⟩

/-- A property of the base coordinate near a point holds of the points near a circle. -/
theorem eventually_baseCoord {φ : ℝ} {z : ℂ} (hz : z ∈ domain) {P : ℂ → Prop}
    (hP : ∀ᶠ w in 𝓝 z, P w) : ∀ᶠ y in 𝓝 (B.pants (φ, z)), P (B.baseCoord y) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_domain z hz
  rw [← B.pants_mem_image_openPants hz ρ,
    ← (B.isOpenEmbedding_openPants hρ hball).map_nhds_eq, eventually_map]
  have hc : Continuous fun c : ℂ × Circle => discMap z ρ c.1 :=
    (isOpenEmbedding_discMap z hρ).continuous.comp continuous_fst
  have ht := hc.tendsto (0, Circle.exp φ)
  rw [discMap_zero] at ht
  filter_upwards [ht.eventually hP] with c hc
  rwa [openPants, B.baseCoord_pants _ (hball (discMap_mem_ball z hρ _))]

/-- The circles over an open set of the pants form an open set. -/
theorem isOpen_pantsPart {S : Set ℂ} (hS : IsOpen S) (hSd : S ⊆ domain) :
    IsOpen (B.pantsPart S) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨φ, z⟩, ⟨-, hz⟩, rfl⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hS z hz
  rw [← B.pants_mem_image_openPants (hSd hz) ρ]
  refine mem_of_superset ((B.isOpenEmbedding_openPants hρ (hball.trans hSd)).isOpen_range.mem_nhds
    ⟨_, rfl⟩) ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨(_, _), ⟨trivial, hball (discMap_mem_ball z hρ _)⟩, rfl⟩

/-- The circles over the pants miss the cores. -/
theorem pantsPart_subset_compl (i : Fin 3) {S : Set ℂ} (hS : S ⊆ domain) :
    B.pantsPart S ⊆ (range fun t => B.torus i (t, 0))ᶜ := by
  rintro _ ⟨⟨φ, z⟩, ⟨-, hz⟩, rfl⟩ ⟨t, ht⟩
  exact B.torus_zero_ne i t φ z (hS hz) ht

/-- A point of a solid torus off the core, in the pants. -/
theorem baseCoord_openTorus (l : Fin 3) {w : ℂ} (hw : w ≠ 0) {v : Circle} {θ t : ℝ}
    (hθ : Complex.exp ((θ : ℂ) * Complex.I) = w / (‖w‖ : ℂ)) (ht : Circle.exp t = v) :
    B.baseCoord (B.openTorus l (w, v)) =
      ring l (Real.log ‖w‖) ((β l : ℝ) * θ + (b l : ℝ) * t) := by
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have hw' : w = Complex.exp ((Real.log ‖w‖ : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw), hθ,
      mul_div_cancel₀ _ hn]
  nth_rewrite 1 [hw']
  rw [← ht, openTorus_exp, B.torus_exp, B.baseCoord_pants _ (ring_mem_domain _ _ _)]

section Cocycle

variable {H : Type*} [Group H] (c : Fin 3 → H)

/-- The letters of a point of a solid torus, with the angle along the core counted from `-e`. -/
def torusWord (l : Fin 3) (e : Circle) (p : ℂ × Circle) : H :=
  turnWord (c (leftSegment l)) (c (rightSegment l))
    (ringSign l * ((β l : ℝ) * Complex.arg p.1 + (b l : ℝ) * angleFrom e p.2))

/-- The letters of a point of the manifold in a solid torus. -/
def torusValue (l : Fin 3) (e : Circle) (x : M) : H :=
  torusWord (β := β) (b := b) c l e (invFun (B.openTorus l) x)

/-- They read the coordinates. -/
theorem torusValue_openTorus (l : Fin 3) (e : Circle) (p : ℂ × Circle) :
    B.torusValue c l e (B.openTorus l p) = torusWord (β := β) (b := b) c l e p := by
  rw [torusValue, leftInverse_invFun (B.isOpenEmbedding_openTorus l).injective p]

/-- A half of a solid torus. -/
def torusPart (l : Fin 3) (e : Circle) : Set M :=
  B.openTorus l '' {p | (p.2 : ℂ) ≠ -(e : ℂ)}

/-- It is open. -/
theorem isOpen_torusPart (l : Fin 3) (e : Circle) : IsOpen (B.torusPart l e) :=
  (B.isOpenEmbedding_openTorus l).isOpenMap _
    (isOpen_ne_fun (continuous_subtype_val.comp continuous_snd) continuous_const)

/-- Pants and half a solid torus agree up to constants. -/
theorem eventually_torusValue_mul_inv_sideValue {l m : Fin 3} {e : Circle}
    (hl : (c (leftSegment l) * (c (rightSegment l))⁻¹) ^ β l = 1) {x : M}
    (hm : x ∈ B.pantsPart (slitDomain m)) (he : x ∈ B.torusPart l e) :
    ∀ᶠ y in 𝓝 x, B.torusValue c l e y * (sideValue (c m) (B.baseCoord y))⁻¹ =
      B.torusValue c l e x * (sideValue (c m) (B.baseCoord x))⁻¹ := by
  obtain ⟨⟨w₀, v₀⟩, hv₀, rfl⟩ := he
  obtain ⟨⟨φ, z⟩, ⟨-, hz⟩, hφ⟩ := hm
  have hw₀ : w₀ ≠ 0 := by
    rintro rfl
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v₀
    exact B.torus_zero_ne l t φ z hz.1 (by rw [hφ, openTorus_exp])
  have hbz : B.baseCoord (B.openTorus l (w₀, v₀)) = z := by rw [← hφ, B.baseCoord_pants _ hz.1]
  let θ : ℂ → ℝ := fun w => Complex.arg (w / w₀) + Complex.arg w₀
  let ψ : ℂ × Circle → ℝ := fun p => ringSign l * ((β l : ℝ) * θ p.1 + (b l : ℝ) * angleFrom e p.2)
  have hθexp : ∀ {w : ℂ}, w ≠ 0 → Complex.exp ((θ w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
    intro w hw
    have h : ∀ {u : ℂ}, u ≠ 0 → Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u / (‖u‖ : ℂ) :=
      fun {u} hu => by
        rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)), mul_comm,
          Complex.norm_mul_exp_arg_mul_I]
    have hn : (‖w₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw₀)
    simp only [θ]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, h (div_ne_zero hw hw₀), h hw₀, norm_div,
      Complex.ofReal_div]
    field_simp
  -- the letters do not see the jump of the argument
  have hword : ∀ {p : ℂ × Circle}, p.1 ≠ 0 →
      torusWord (β := β) (b := b) c l e p = turnWord (c (leftSegment l)) (c (rightSegment l)) (ψ p) := by
    intro p hp
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hθexp hp).trans (show p.1 / (‖p.1‖ : ℂ) = Complex.exp ((Complex.arg p.1 : ℂ) * Complex.I) by
        rw [eq_comm, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)), mul_comm,
          Complex.norm_mul_exp_arg_mul_I]))
    have hk' : θ p.1 = Complex.arg p.1 + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    rw [show ψ p = ringSign l * ((β l : ℝ) * Complex.arg p.1 + (b l : ℝ) * angleFrom e p.2) +
        ((ringSign l * β l * k : ℤ) : ℝ) * (2 * π) by simp only [ψ, hk']; push_cast; ring,
      turnWord_add_int, show ringSign l * β l * k = β l * (ringSign l * k) by ring, zpow_mul, hl,
      one_zpow, one_mul, torusWord]
  have hside : ∀ {p : ℂ × Circle}, p.1 ≠ 0 →
      sideValue (c m) (B.baseCoord (B.openTorus l p)) =
        if 0 ≤ Real.sin (ψ p) then 1 else c m := by
    rintro ⟨w, v⟩ hp
    rw [B.baseCoord_openTorus l hp (hθexp hp) (exp_angleFrom e v), sideValue, (ring_re_im _ _ _).2]
    simp only [ψ, mul_nonneg_iff_of_pos_left (ringRadius_pos _ _)]
  have hzero : Real.sin (ψ (w₀, v₀)) = 0 →
      (Real.cos (ψ (w₀, v₀)) = -1 ∧ m = leftSegment l) ∨
        (Real.cos (ψ (w₀, v₀)) = 1 ∧ m = rightSegment l) := fun h0 => by
    rw [B.baseCoord_openTorus l hw₀ (hθexp hw₀) (exp_angleFrom e v₀)] at hbz
    refine eq_segment_of_ring_mem (u := Real.log ‖w₀‖) h0 ?_
    rw [hbz]
    refine hz.2 ?_
    rw [← hbz, (ring_re_im _ _ _).2]
    exact mul_eq_zero_of_right _ h0
  have hpm : Real.cos (ψ (w₀, v₀)) = -1 ∨ Real.cos (ψ (w₀, v₀)) = 1 →
      Real.sin (ψ (w₀, v₀)) = 0 := fun h => Real.sin_eq_zero_iff_cos_eq.2 h.symm
  have hturn := eventually_turnWord (c (leftSegment l)) (c (rightSegment l)) (c m) (ψ (w₀, v₀))
    (fun h => by
      rcases hzero (hpm (Or.inl h)) with ⟨-, rfl⟩ | ⟨h', -⟩
      · rfl
      · linarith)
    (fun h => by
      rcases hzero (hpm (Or.inr h)) with ⟨h', -⟩ | ⟨-, rfl⟩
      · linarith
      · rfl)
  have hψ : ContinuousAt ψ (w₀, v₀) := by
    refine continuousAt_const.mul ((continuousAt_const.mul ?_).add (continuousAt_const.mul ?_))
    · refine ContinuousAt.add ?_ continuousAt_const
      refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) (by fun_prop)
      simp [div_self hw₀]
    · exact ContinuousAt.comp (g := angleFrom e) (continuousAt_angleFrom hv₀) continuousAt_snd
  rw [← (B.isOpenEmbedding_openTorus l).map_nhds_eq, eventually_map]
  filter_upwards [hψ.eventually hturn,
    (continuous_fst.tendsto (w₀, v₀)).eventually (isOpen_ne.mem_nhds hw₀)] with p hp hp0
  rw [torusValue_openTorus, torusValue_openTorus, hword hp0, hword (p := (w₀, v₀)) hw₀, hside hp0,
    hside (p := (w₀, v₀)) hw₀]
  exact hp

/-- Two halves of a solid torus agree up to constants. -/
theorem eventually_torusValue_mul_inv {l : Fin 3} {e e' : Circle} {x : M}
    (he : x ∈ B.torusPart l e) (he' : x ∈ B.torusPart l e') :
    ∀ᶠ y in 𝓝 x, B.torusValue c l e' y * (B.torusValue c l e y)⁻¹ =
      B.torusValue c l e' x * (B.torusValue c l e x)⁻¹ := by
  obtain ⟨p₀, hp₀, rfl⟩ := he
  obtain ⟨p', hp', hpp⟩ := he'
  obtain rfl := (B.isOpenEmbedding_openTorus l).injective hpp
  have hk : ∀ v : Circle, ∃ k : ℤ, angleFrom e' v = angleFrom e v + k * (2 * π) := fun v =>
    Circle.exp_eq_exp.1 ((exp_angleFrom e' v).trans (exp_angleFrom e v).symm)
  choose k hk using hk
  have hev : ∀ᶠ p in 𝓝 p', k p.2 = k p'.2 := by
    have hc : ContinuousAt (fun p : ℂ × Circle => angleFrom e' p.2 - angleFrom e p.2) p' :=
      (ContinuousAt.comp (g := angleFrom e') (continuousAt_angleFrom hp') continuousAt_snd).sub
        (ContinuousAt.comp (g := angleFrom e) (continuousAt_angleFrom hp₀) continuousAt_snd)
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)] with p hp
    simp only [Real.dist_eq] at hp
    rw [hk, hk,
      show angleFrom e p.2 + k p.2 * (2 * π) - angleFrom e p.2 -
        (angleFrom e p'.2 + k p'.2 * (2 * π) - angleFrom e p'.2) =
          ((k p.2 - k p'.2 : ℤ) : ℝ) * (2 * π) by push_cast; ring, abs_mul,
      abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos, ← Int.cast_abs,
      ← Int.cast_one, Int.cast_lt] at hp
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 hp)
  have hval : ∀ p : ℂ × Circle, torusWord (β := β) (b := b) c l e' p *
      (torusWord (β := β) (b := b) c l e p)⁻¹ =
        (c (leftSegment l) * (c (rightSegment l))⁻¹) ^ (ringSign l * b l * k p.2) := fun p => by
    rw [torusWord, torusWord, hk, show (ringSign l : ℝ) * ((β l : ℝ) * Complex.arg p.1 +
        (b l : ℝ) * (angleFrom e p.2 + k p.2 * (2 * π))) =
      (ringSign l : ℝ) * ((β l : ℝ) * Complex.arg p.1 + (b l : ℝ) * angleFrom e p.2) +
        ((ringSign l * b l * k p.2 : ℤ) : ℝ) * (2 * π) by push_cast; ring, turnWord_add_int,
      mul_inv_cancel_right]
  rw [← (B.isOpenEmbedding_openTorus l).map_nhds_eq, eventually_map]
  filter_upwards [hev] with p hp
  simp only [torusValue_openTorus, hval, hp]

/-- **The segment cocycle.** If at every end but the `i`-th the two elements have product killed
by the multiplicity, some cocycle on the paths off the `i`-th core has on the paths over each
slit pants the increments of the values of the sides. -/
theorem exists_segmentCocycle (i : Fin 3)
    (hc : ∀ l ≠ i, (c (leftSegment l) * (c (rightSegment l))⁻¹) ^ β l = 1) :
    ∃ Ψ : ∀ x y : M, Path x y → H,
      VanKampen.IsCocycleOn (range fun t => B.torus i (t, 0))ᶜ Ψ ∧
        ∀ m {x y : M} (p : Path x y), (∀ t, p t ∈ B.pantsPart (slitDomain m)) →
          Ψ _ _ p = (sideValue (c m) (B.baseCoord x))⁻¹ * sideValue (c m) (B.baseCoord y) := by
  classical
  let e : Bool → Circle := fun j => cond j 1 (Circle.exp π)
  let U : Fin 3 ⊕ {l : Fin 3 // l ≠ i} × Bool → Set M :=
    Sum.elim (fun m => B.pantsPart (slitDomain m)) fun p => B.torusPart p.1 (e p.2)
  let f : Fin 3 ⊕ {l : Fin 3 // l ≠ i} × Bool → M → H :=
    Sum.elim (fun m y => sideValue (c m) (B.baseCoord y)) fun p => B.torusValue c p.1 (e p.2)
  have hU : ∀ j, IsOpen (U j) := by
    rintro (m | p)
    · exact B.isOpen_pantsPart (isOpen_slitDomain m) fun z hz => hz.1
    · exact B.isOpen_torusPart _ _
  obtain ⟨Ψ, hΨ, hΨU⟩ := VanKampen.exists_isCocycleOn_iUnion hU f (by
    rintro (m | ⟨⟨l, hl⟩, j⟩) (n | ⟨⟨l', hl'⟩, j'⟩) x ⟨hx, hx'⟩
    · obtain ⟨⟨φ, z⟩, ⟨-, hz⟩, rfl⟩ := hx
      obtain ⟨⟨φ', z'⟩, ⟨-, hz'⟩, he⟩ := hx'
      obtain rfl := ((B.pants_eq_iff _ _ _ _ hz'.1 hz.1).1 he).1
      by_cases h0 : z'.im = 0
      · obtain rfl := eq_of_mem_segment (hz.2 h0) (hz'.2 h0)
        exact .of_forall fun y => by simp [f]
      · have hev : ∀ᶠ w in 𝓝 z', (0 ≤ w.im ↔ 0 ≤ z'.im) := by
          rcases lt_or_gt_of_ne h0 with h1 | h1
          · filter_upwards [(Complex.continuous_im.tendsto z').eventually
              (eventually_lt_nhds h1)] with w hw
            simp [not_le.2 h1, not_le.2 hw]
          · filter_upwards [(Complex.continuous_im.tendsto z').eventually
              (eventually_gt_nhds h1)] with w hw
            simp [h1.le, hw.le]
        filter_upwards [B.eventually_baseCoord hz.1 hev] with y hy
        simp only [f, Sum.elim_inl, sideValue, B.baseCoord_pants _ hz.1, hy]
    · exact B.eventually_torusValue_mul_inv_sideValue c (hc l' hl') hx hx'
    · filter_upwards [B.eventually_torusValue_mul_inv_sideValue c (hc l hl) hx' hx] with y hy
      simpa [f] using congrArg Inv.inv hy
    · obtain rfl : l' = l := by
        obtain ⟨p, -, rfl⟩ := hx
        obtain ⟨p', -, he⟩ := hx'
        exact ((B.torus_eq_iff _ _ _ _ _ _).1 he).1
      exact B.eventually_torusValue_mul_inv c hx hx')
  refine ⟨Ψ, hΨ.mono ?_, fun m x y p hp => hΨU (Sum.inl m) p hp⟩
  intro x hx
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨l, t, rfl⟩
  · obtain ⟨m, hm⟩ := exists_mem_slitDomain hz
    exact mem_iUnion.2 ⟨Sum.inl m, ⟨_, ⟨trivial, hm⟩, rfl⟩⟩
  · have hl : l ≠ i := by
      rintro rfl
      exact hx ⟨t, rfl⟩
    have hj : ∃ j, (Circle.exp t : ℂ) ≠ -(e j : ℂ) := by
      by_contra h
      push Not at h
      have h1 := h true
      rw [h false] at h1
      simp [e, Circle.coe_exp] at h1
      norm_num at h1
    obtain ⟨j, hj⟩ := hj
    exact mem_iUnion.2 ⟨Sum.inr (⟨l, hl⟩, j), (0, Circle.exp t), hj, B.openTorus_exp l 0 t⟩

/-- **The values off some segments.** Inside the slit pants of segments whose elements lie in a
subgroup the cocycle takes its values there. -/
theorem mem_subgroup_of_segmentCocycle {i : Fin 3} {Ψ : ∀ x y : M, Path x y → H}
    (hΨ : VanKampen.IsCocycleOn (range fun t => B.torus i (t, 0))ᶜ Ψ)
    (hΨc : ∀ m {x y : M} (p : Path x y), (∀ t, p t ∈ B.pantsPart (slitDomain m)) →
      Ψ _ _ p = (sideValue (c m) (B.baseCoord x))⁻¹ * sideValue (c m) (B.baseCoord y))
    (S : Subgroup H) {x y : M} (p : Path x y)
    (hp : ∀ t, ∃ m, c m ∈ S ∧ p t ∈ B.pantsPart (slitDomain m)) : Ψ _ _ p ∈ S := by
  classical
  let W : {m // c m ∈ S} → Set M := fun m => B.pantsPart (slitDomain m)
  let f : {m // c m ∈ S} → M → S := fun m y => ⟨sideValue (c m) (B.baseCoord y), by
    unfold sideValue
    split_ifs
    exacts [one_mem S, m.2]⟩
  have hW : ∀ m, IsOpen (W m) := fun m => B.isOpen_pantsPart (isOpen_slitDomain _) fun z hz => hz.1
  obtain ⟨Θ, hΘ, hΘW⟩ := VanKampen.exists_isCocycleOn_iUnion hW f (by
    rintro m n x ⟨hx, hx'⟩
    obtain ⟨⟨φ, z⟩, ⟨-, hz⟩, rfl⟩ := hx
    obtain ⟨⟨φ', z'⟩, ⟨-, hz'⟩, he⟩ := hx'
    obtain rfl := ((B.pants_eq_iff _ _ _ _ hz'.1 hz.1).1 he).1
    by_cases h0 : z'.im = 0
    · obtain rfl := Subtype.ext (eq_of_mem_segment (hz.2 h0) (hz'.2 h0))
      exact .of_forall fun y => by simp [f]
    · have hev : ∀ᶠ w in 𝓝 z', (0 ≤ w.im ↔ 0 ≤ z'.im) := by
        rcases lt_or_gt_of_ne h0 with h1 | h1
        · filter_upwards [(Complex.continuous_im.tendsto z').eventually
            (eventually_lt_nhds h1)] with w hw
          simp [not_le.2 h1, not_le.2 hw]
        · filter_upwards [(Complex.continuous_im.tendsto z').eventually
            (eventually_gt_nhds h1)] with w hw
          simp [h1.le, hw.le]
      filter_upwards [B.eventually_baseCoord hz.1 hev] with y hy
      simp only [f, sideValue, B.baseCoord_pants _ hz.1, hy])
  let Θ' : ∀ x y : M, Path x y → H := fun x y q => (Θ x y q : H)
  have hΘ' : VanKampen.IsCocycleOn (⋃ m, W m) Θ' :=
    ⟨fun q r hq hr => by simp [Θ', hΘ.1 q r hq hr], fun q r hq hr h => by
      simp [Θ', hΘ.2 q r hq hr h]⟩
  have hsub : (⋃ m, W m) ⊆ (range fun t => B.torus i (t, 0))ᶜ :=
    iUnion_subset fun m => B.pantsPart_subset_compl i fun z hz => hz.1
  rw [show Ψ _ _ p = Θ' _ _ p from (hΨ.mono hsub).eq_of_forall_mem hW hΘ' Subset.rfl
    (fun m x y q hq hqm => by simp [Θ', hΘW m q hqm, hΨc m q hqm, f]) p fun t => by
      obtain ⟨m, hm, ht⟩ := hp t
      exact mem_iUnion.2 ⟨⟨m, hm⟩, ht⟩]
  exact (Θ x y p).2

end Cocycle

end Manifold3.SeifertBlocks

end
