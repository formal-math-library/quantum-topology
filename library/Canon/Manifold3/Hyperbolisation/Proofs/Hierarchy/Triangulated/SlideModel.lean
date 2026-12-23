/-
The plane model of the slide of an arc across a square.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Arcs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Crosscut

/-!
# The plane model of a slide

The square of half side `r` has two rays leaving the middles of its bottom and top.  A
piecewise-affine bijection of a slightly larger parallelogram, fixed on the rim, carries the right
half of the rim of the square with the rays to the left half of the rim of a square of half side
`r + t` with the outer parts of the rays.

## Main definitions and results

* `Manifold3.Hyperbolisation.slideArc`: such arcs.
* `Manifold3.Hyperbolisation.exists_slideModel`: the bijection.
-/

open Set Function Topology Metric Canon

namespace Manifold3.Hyperbolisation

/-- The half `σ` of an arc: down the ray of slope `s` from height `r + T` to `r + t`, along the
square of half side `r + t` to its side `w`, and down that side to the middle. -/
def slideHalf (s r T t w σ : ℝ) : Set (Fin 2 → ℝ) :=
  segment ℝ ![s * T, σ * (r + T)] ![s * t, σ * (r + t)] ∪
    (segment ℝ ![s * t, σ * (r + t)] ![w * (r + t), σ * (r + t)] ∪
      segment ℝ ![w * (r + t), σ * (r + t)] ![w * (r + t), 0])

/-- The arc with the halves `-1` and `1`, between the ends of the two rays. -/
def slideArc (sa sb r T t w : ℝ) : Set (Fin 2 → ℝ) :=
  slideHalf sa r T t w (-1) ∪ slideHalf sb r T t w 1

variable {s sa sb r T t w σ : ℝ} {x : Fin 2 → ℝ}

/-- A segment on a line, in a parameter of the line. -/
theorem mem_segment_of_line {u v : Fin 2 → ℝ} {a b : ℝ} :
    x ∈ segment ℝ (fun i => u i + a * v i) (fun i => u i + b * v i) ↔
      ∃ τ ∈ uIcc a b, ∀ i, x i = u i + τ * v i := by
  have h := image_segment ℝ (AffineMap.lineMap (k := ℝ) u (u + v)) a b
  have he : ∀ τ : ℝ, AffineMap.lineMap u (u + v) τ = fun i => u i + τ * v i := fun τ => by
    funext i
    simp [AffineMap.lineMap_apply, add_comm]
  rw [he, he, segment_eq_uIcc] at h
  rw [← h]
  simp only [mem_image, he, funext_iff]
  exact exists_congr fun τ => and_congr_right fun _ => ⟨fun hx i => (hx i).symm, fun hx i => (hx i).symm⟩

/-- The points of a half: on the ray, on the level side, or on the upright side. -/
theorem mem_slideHalf (hσ : σ = 1 ∨ σ = -1) (htT : t ≤ T) (hrt : 0 ≤ r + t) :
    x ∈ slideHalf s r T t w σ ↔
      (∃ τ ∈ Icc t T, x 0 = s * τ ∧ σ * x 1 = r + τ) ∨
      (σ * x 1 = r + t ∧ x 0 ∈ uIcc (s * t) (w * (r + t))) ∨
      (x 0 = w * (r + t) ∧ σ * x 1 ∈ Icc 0 (r + t)) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcancel : ∀ {y z : ℝ}, y = σ * z ↔ σ * y = z := fun {y z} => by
    constructor
    · rintro rfl; rw [← mul_assoc, hσ2, one_mul]
    · rintro rfl; rw [← mul_assoc, hσ2, one_mul]
  have hpt : ∀ (u₀ u₁ v₀ v₁ τ : ℝ),
      (fun i => ![u₀, u₁] i + τ * ![v₀, v₁] i) = ![u₀ + τ * v₀, u₁ + τ * v₁] := fun _ _ _ _ _ =>
    funext fun i => by fin_cases i <;> simp
  have h₁ := @mem_segment_of_line x ![0, σ * r] ![s, σ] T t
  have h₂ := @mem_segment_of_line x ![0, σ * (r + t)] ![1, 0] (s * t) (w * (r + t))
  have h₃ := @mem_segment_of_line x ![w * (r + t), 0] ![0, σ] (r + t) 0
  simp only [hpt, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
    mul_one, mul_zero, add_zero, zero_mul] at h₁ h₂ h₃
  rw [uIcc_of_ge htT] at h₁
  rw [uIcc_of_ge hrt] at h₃
  simp only [slideHalf, mem_union]
  rw [show σ * (r + T) = σ * r + T * σ by ring, show s * T = T * s by ring, show (![s * t, σ * (r + t)] : Fin 2 → ℝ) = ![t * s, σ * r + t * σ] from funext fun i => by fin_cases i <;> simp <;> ring, h₁]
  rw [show (![t * s, σ * r + t * σ] : Fin 2 → ℝ) = ![s * t, σ * (r + t)] from
    funext fun i => by fin_cases i <;> simp <;> ring, h₂]
  rw [show (![w * (r + t), σ * (r + t)] : Fin 2 → ℝ) = ![w * (r + t), (r + t) * σ] from
    funext fun i => by fin_cases i <;> simp [mul_comm], h₃]
  refine or_congr (exists_congr fun τ => and_congr_right fun _ => ?_) (or_congr ?_ ?_)
  · rw [show σ * r + τ * σ = σ * (r + τ) by ring, hcancel, mul_comm τ s]
  · constructor
    · rintro ⟨τ, hτ, hx0, hx1⟩
      exact ⟨hcancel.1 hx1, hx0 ▸ hτ⟩
    · exact fun h => ⟨x 0, h.2, rfl, hcancel.2 h.1⟩
  · constructor
    · rintro ⟨τ, hτ, hx0, hx1⟩
      rw [mul_comm τ σ, hcancel] at hx1
      exact ⟨hx0, hx1.symm ▸ hτ⟩
    · exact fun h => ⟨σ * x 1, h.2, h.1, by rw [mul_comm (σ * x 1) σ, ← mul_assoc, hσ2, one_mul]⟩

/-- A half lies on one side of the middle, within the height of its top. -/
theorem slideHalf_bounds (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (ht : 0 ≤ t) (htT : t ≤ T)
    (hs : |s| * T < r) (hw : |w| ≤ 1) (hx : x ∈ slideHalf s r T t w σ) :
    0 ≤ σ * x 1 ∧ σ * x 1 ≤ r + T ∧ |x 0| ≤ r + T ∧ (σ * x 1 = r + T → t < T → x 0 = s * T) := by
  have hst : ∀ τ ∈ Icc (0 : ℝ) T, |s * τ| < r := fun τ hτ => by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg s)).trans_lt hs
  have hwr : |w * (r + t)| ≤ r + t := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < r + t)]
    exact mul_le_of_le_one_left (by linarith) hw
  rcases (mem_slideHalf hσ htT (by linarith)).1 hx with ⟨τ, hτ, h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩
  · refine ⟨by linarith [hτ.1], by linarith [hτ.2], ?_, fun h _ => ?_⟩
    · linarith [h0 ▸ hst τ ⟨ht.trans hτ.1, hτ.2⟩]
    · rw [h0, show τ = T by linarith]
  · refine ⟨by linarith, by linarith, ?_, fun h h' => absurd h (by linarith)⟩
    have := hst t ⟨ht, htT⟩
    rw [abs_le]
    rcases mem_uIcc.1 h0 with h | h <;> constructor <;>
      linarith [abs_lt.1 this, abs_le.1 hwr, h.1, h.2]
  · exact ⟨h1.1, by linarith [h1.2], by linarith [h0 ▸ hwr],
      fun h h' => absurd h (by linarith [h1.2])⟩

/-- A half is an arc. -/
theorem isPLCell_slideHalf (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (ht : 0 ≤ t) (htT : t < T)
    (hs : |s| * T < r) (hw : |w| = 1) :
    Ends.IsPLCell 0 (slideHalf s r T t w σ) {![s * T, σ * (r + T)], ![w * (r + t), 0]} := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hst : ∀ τ ∈ Icc (0 : ℝ) T, |s * τ| < r := fun τ hτ => by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg s)).trans_lt hs
  have hne : ∀ τ ∈ Icc (0 : ℝ) T, s * τ ≠ w * (r + t) := fun τ hτ h => by
    have h' := hst τ hτ
    rw [h, abs_mul, hw, one_mul, abs_of_pos (by linarith : 0 < r + t)] at h'
    linarith
  have hray : ∀ {y : Fin 2 → ℝ}, y ∈ segment ℝ ![s * T, σ * (r + T)] ![s * t, σ * (r + t)] →
      ∃ τ ∈ Icc t T, y 0 = s * τ ∧ y 1 = σ * (r + τ) := fun {y} hy => by
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    refine ⟨T + θ * (t - T), ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩, ?_, ?_⟩ <;>
      simp <;> ring
  have hflat : ∀ {y : Fin 2 → ℝ}, y ∈ segment ℝ ![s * t, σ * (r + t)] ![w * (r + t), σ * (r + t)] →
      y 1 = σ * (r + t) := fun {y} hy => by
    rw [segment_eq_image'] at hy
    obtain ⟨θ, -, rfl⟩ := hy
    simp
  have hside : ∀ {y : Fin 2 → ℝ}, y ∈ segment ℝ ![w * (r + t), σ * (r + t)] ![w * (r + t), 0] →
      y 0 = w * (r + t) := fun {y} hy => by
    rw [segment_eq_image'] at hy
    obtain ⟨θ, -, rfl⟩ := hy
    simp
  have hbc : (![s * t, σ * (r + t)] : Fin 2 → ℝ) ≠ ![w * (r + t), σ * (r + t)] := fun h =>
    hne t ⟨ht, htT.le⟩ (by simpa using congrFun h 0)
  have hcd : (![w * (r + t), σ * (r + t)] : Fin 2 → ℝ) ≠ ![w * (r + t), 0] := fun h => by
    have h' := congrFun h 1
    simp at h'
    rcases h' with h' | h'
    · rw [h'] at hσ2; norm_num at hσ2
    · linarith
  have hab : (![s * T, σ * (r + T)] : Fin 2 → ℝ) ≠ ![s * t, σ * (r + t)] := fun h => by
    have h' := congrArg (σ * ·) (congrFun h 1)
    simp [← mul_assoc, hσ2] at h'
    linarith
  have hbd : (![s * t, σ * (r + t)] : Fin 2 → ℝ) ≠ ![w * (r + t), 0] := fun h =>
    hne t ⟨ht, htT.le⟩ (by simpa using congrFun h 0)
  have h₂ := GluingSpines.isPLCell_union_arcs (GluingSpines.isPLCell_segment hbc)
    (GluingSpines.isPLCell_segment hcd) hbc (mem_insert _ _) (fun y ⟨hy, hy'⟩ =>
      funext fun i => by
        fin_cases i
        · simpa using hside hy'
        · simpa using hflat hy)
  rw [insert_sdiff_self_of_notMem (by simpa using hcd)] at h₂
  have h₁ := GluingSpines.isPLCell_union_arcs (GluingSpines.isPLCell_segment hab) h₂ hab
    (mem_insert _ _) (fun y ⟨hy, hy'⟩ => by
      obtain ⟨τ, hτ, h0, h1⟩ := hray hy
      rcases hy' with hy' | hy'
      · have h : r + τ = r + t := by
          have := congrArg (σ * ·) (h1.symm.trans (hflat hy'))
          simpa [← mul_assoc, hσ2] using this
        refine funext fun i => ?_
        fin_cases i
        · simp [h0, show τ = t by linarith]
        · simpa using hflat hy'
      · exact absurd (h0.symm.trans (hside hy')) (hne τ ⟨ht.trans hτ.1, hτ.2⟩))
  rwa [insert_sdiff_self_of_notMem (by simpa using hbd)] at h₁

/-- The arc is an arc. -/
theorem isPLCell_slideArc (hr : 0 < r) (ht : 0 ≤ t) (htT : t < T) (hsa : |sa| * T < r)
    (hsb : |sb| * T < r) (hw : |w| = 1) :
    Ends.IsPLCell 0 (slideArc sa sb r T t w) {![sa * T, -(r + T)], ![sb * T, r + T]} := by
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := .inr rfl
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  have hA := isPLCell_slideHalf hm hr ht htT hsa hw
  have hB := isPLCell_slideHalf hp hr ht htT hsb hw
  rw [neg_one_mul] at hA
  rw [one_mul, pair_comm] at hB
  have h := GluingSpines.isPLCell_union_arcs hA hB (fun h => by
    have := congrFun h 1
    simp at this
    linarith) (mem_insert _ _) (fun y ⟨hy, hy'⟩ => by
      have h1 := (slideHalf_bounds hm hr ht htT.le hsa hw.le hy).1
      have h2 := (slideHalf_bounds hp hr ht htT.le hsb hw.le hy').1
      have hy1 : y 1 = 0 := by linarith
      rcases (mem_slideHalf hp htT.le (by linarith)).1 hy' with ⟨τ, hτ, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · linarith [hτ.1]
      · linarith
      · exact funext fun i => by fin_cases i <;> simp [h, hy1])
  rwa [insert_sdiff_self_of_notMem (fun h => by
    have := congrFun (mem_singleton_iff.1 h) 1
    simp at this
    linarith)] at h

/-- **The plane model of the slide.** -/
theorem exists_slideModel (sa sb : ℝ) (hr : 0 < r) (ht : 0 < t) (htT : t < T)
    (hsa : |sa| * T < r) (hsb : |sb| * T < r) :
    ∃ φ h : (Fin 2 → ℝ) → Fin 2 → ℝ,
      IsPiecewiseAffineBijOn φ (plBall 2) (φ '' plBall 2) ∧
      IsPiecewiseAffineBijOn h (plBall 2) (plBall 2) ∧ EqOn h id (plSphere 1) ∧
      φ '' plBall 2 ⊆ closedBall 0 (r + 2 * (2 + |sa| + |sb|) * T) ∧
      (∀ y ∈ φ '' plBall 2, |y 1| ≤ r + T) ∧
      slideArc sa sb r T 0 1 ⊆ φ '' plBall 2 ∧ slideArc sa sb r T t (-1) ⊆ φ '' plBall 2 ∧
      (∀ y, ‖y‖ ≤ r + t → φ '' plBall 2 ∈ 𝓝 y) ∧
      ∀ p ∈ plBall 2,
        (φ (h p) ∈ slideArc sa sb r T t (-1) ↔ φ p ∈ slideArc sa sb r T 0 1) := by
  have hT : 0 < r + T := by linarith
  set k := 2 + |sa| + |sb|
  set c := r + k * T with hc_def
  set e := (sa + sb) * T / 2
  set f := (sb - sa) * T / (2 * (r + T))
  have hc : 0 < c := by nlinarith [abs_nonneg sa, abs_nonneg sb]
  have he : ∀ z, |z| ≤ r + T → |e + f * z| ≤ (|sa| + |sb|) * T := fun z hz => by
    have h1 : |e| ≤ (|sa| + |sb|) * T / 2 := by
      simp only [e, abs_div, abs_mul, abs_two, abs_of_pos (by linarith : 0 < T)]
      nlinarith [abs_add_le sa sb]
    have h2 : |f * z| ≤ (|sa| + |sb|) * T / 2 := by
      simp only [f, abs_mul, abs_div, abs_two, abs_of_pos hT, abs_of_pos (by linarith : 0 < T)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hz
        (mul_nonneg (abs_nonneg (sb - sa)) (by linarith : (0 : ℝ) ≤ T)),
        mul_le_mul_of_nonneg_right (abs_sub sb sa) (by nlinarith : (0 : ℝ) ≤ T * (r + T))]
    linarith [abs_add_le e (f * z)]
  let L : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
    { toFun := fun p => ![c * p 0 + f * (r + T) * p 1, (r + T) * p 1]
      map_add' := fun p q => funext fun i => by fin_cases i <;> simp <;> ring
      map_smul' := fun a p => funext fun i => by fin_cases i <;> simp <;> ring }
  let φ : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ :=
    (LinearMap.toContinuousLinearMap L).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ ![e, 0]
  let L' : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
    { toFun := fun y => ![(y 0 - f * y 1) / c, y 1 / (r + T)]
      map_add' := fun p q => funext fun i => by fin_cases i <;> simp <;> ring
      map_smul' := fun a p => funext fun i => by fin_cases i <;> simp <;> ring }
  let ψ : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ :=
    (LinearMap.toContinuousLinearMap L').toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ ![-e / c, 0]
  have hφ : ∀ p, φ p = ![c * p 0 + f * (r + T) * p 1 + e, (r + T) * p 1] := fun p =>
    funext fun i => by fin_cases i <;> simp [φ, L]
  have hψ : ∀ y, ψ y = ![(y 0 - f * y 1 - e) / c, y 1 / (r + T)] := fun y =>
    funext fun i => by
      fin_cases i
      · simp [ψ, L']; ring
      · simp [ψ, L']
  have hφψ : ∀ y, φ (ψ y) = y := fun y => by
    rw [hφ, hψ]
    funext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp
  have hψφ : ∀ p, ψ (φ p) = p := fun p => by
    rw [hψ, hφ]
    funext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp
  have hφi : Injective φ := LeftInverse.injective hψφ
  have himg : φ '' plBall 2 = {y | |y 0 - f * y 1 - e| ≤ c ∧ |y 1| ≤ r + T} := by
    rw [image_eq_preimage_of_inverse hψφ hφψ]
    ext y
    simp [plBall, hψ, abs_div, abs_of_pos hc, abs_of_pos hT, div_le_one hc, div_le_one hT]
  have hopen : IsOpen {y : Fin 2 → ℝ | |y 0 - f * y 1 - e| < c ∧ |y 1| < r + T} := by
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  have hin : ∀ y : Fin 2 → ℝ, |y 0| ≤ r + T → |y 1| ≤ r + T → |y 0 - f * y 1 - e| < c :=
    fun y h0 h1 => by
      have := abs_sub (y 0) (e + f * y 1)
      rw [show y 0 - f * y 1 - e = y 0 - (e + f * y 1) by ring]
      nlinarith [he _ h1, abs_nonneg sa, abs_nonneg sb]
  -- the arcs in the square
  have hend : ψ '' {![sa * T, -(r + T)], ![sb * T, r + T]} = {![0, -1], ![0, 1]} := by
    rw [image_pair, hψ, hψ]
    congr 1 <;> [skip; congr 1] <;>
      funext i <;> fin_cases i <;> simp [e, f, hc.ne'] <;> grind
  have hbounds : ∀ τ w, 0 ≤ τ → τ < T → |w| = 1 → ∀ y ∈ slideArc sa sb r T τ w,
      |y 0| ≤ r + T ∧ |y 1| ≤ r + T ∧
        (|y 1| = r + T → y ∈ ({![sa * T, -(r + T)], ![sb * T, r + T]} : Set (Fin 2 → ℝ))) := by
    intro τ w h0 hτ hw y hy
    rcases hy with hy | hy
    · obtain ⟨h1, h2, h3, h4⟩ := slideHalf_bounds (.inr rfl) hr h0 hτ.le hsa hw.le hy
      refine ⟨h3, by rw [abs_le]; constructor <;> linarith, fun h => .inl ?_⟩
      rw [abs_of_nonpos (by linarith)] at h
      exact funext fun i => by
        fin_cases i
        · simp [h4 (by linarith) hτ]
        · simp; linarith
    · obtain ⟨h1, h2, h3, h4⟩ := slideHalf_bounds (.inl rfl) hr h0 hτ.le hsb hw.le hy
      refine ⟨h3, by rw [abs_le]; constructor <;> linarith, fun h => .inr ?_⟩
      rw [abs_of_nonneg (by linarith)] at h
      exact funext fun i => by
        fin_cases i
        · simp [h4 (by linarith) hτ]
        · simp; linarith
  have hsub : ∀ τ w, 0 ≤ τ → τ < T → |w| = 1 → slideArc sa sb r T τ w ⊆ φ '' plBall 2 :=
    fun τ w h0 hτ hw y hy => by
      obtain ⟨h0', h1', -⟩ := hbounds τ w h0 hτ hw y hy
      rw [himg]
      exact ⟨(hin y h0' h1').le, h1'⟩
  have hstraight : ∀ τ w, 0 ≤ τ → τ < T → |w| = 1 →
      ∃ g, IsPiecewiseAffineBijOn g (plBall 2) (plBall 2) ∧ EqOn g id (plSphere 1) ∧
        g '' segment ℝ ![0, -1] ![0, 1] = ψ '' slideArc sa sb r T τ w := fun τ w h0 hτ hw => by
    obtain ⟨j, hj, hjR⟩ := isPLCell_slideArc hr h0 hτ hsa hsb hw
    refine MarkedSphere.exists_straighten_crosscut ⟨ψ ∘ j,
      (IsPiecewiseAffineBijOn.of_affine ψ ((LeftInverse.injective hφψ).injOn.bijOn_image
        (s := slideArc sa sb r T τ w))).comp hj, by rw [image_comp, hjR, hend]⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h0', h1', hend'⟩ := hbounds τ w h0 hτ hw y hy
    rcases h1'.lt_or_eq with h | h
    · refine .inl (interior_maximal (t := ψ '' {y | |y 0 - f * y 1 - e| < c ∧ |y 1| < r + T}) ?_ ?_
        (mem_image_of_mem ψ ⟨hin y h0' h1', h⟩))
      · rintro _ ⟨u, hu, rfl⟩
        have : u ∈ φ '' plBall 2 := himg ▸ ⟨hu.1.le, hu.2.le⟩
        obtain ⟨p, hp, rfl⟩ := this
        rwa [hψφ]
      · rw [image_eq_preimage_of_inverse hφψ hψφ]
        exact hopen.preimage φ.continuous
    · exact .inr (hend ▸ mem_image_of_mem ψ (hend' h))
  obtain ⟨g₁, hg₁, hg₁r, hg₁s⟩ := hstraight 0 1 le_rfl (ht.trans htT) abs_one
  obtain ⟨g₂, hg₂, hg₂r, hg₂s⟩ := hstraight t (-1) ht.le htT (by simp)
  obtain ⟨q, hq, hqinv⟩ :=
    (MarkedSphere.IsConvexUnion.of_convex (convex_plBall 2) (isCompact_plBall 2)).exists_inverse hg₁
  refine ⟨φ, g₂ ∘ q, IsPiecewiseAffineBijOn.of_affine φ hφi.injOn.bijOn_image, hg₂.comp hq,
    fun x hx => ?_, fun y hy => ?_, fun y hy => (himg ▸ hy :).2, hsub 0 1 le_rfl (ht.trans htT)
      abs_one, hsub t (-1) ht.le htT (by simp), fun y hy => ?_, fun p hp => ?_⟩
  · have hx' := plSphere_subset_plBall 1 hx
    have : q x = x := by
      conv_lhs => rw [← show g₁ x = x from hg₁r hx]
      exact hqinv.1 hx'
    rw [comp_apply, this, hg₂r hx]
  · rw [himg] at hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by nlinarith [abs_nonneg sa, abs_nonneg sb]),
      Fin.forall_fin_two]
    simp only [Real.norm_eq_abs]
    refine ⟨?_, by nlinarith [hy.2, abs_nonneg sa, abs_nonneg sb]⟩
    have := abs_add_le (y 0 - f * y 1 - e) (e + f * y 1)
    rw [show y 0 - f * y 1 - e + (e + f * y 1) = y 0 by ring] at this
    nlinarith [he _ hy.2, hy.1, abs_nonneg sa, abs_nonneg sb]
  · refine Filter.mem_of_superset (hopen.mem_nhds ⟨?_, ?_⟩)
      (himg ▸ fun u hu => ⟨hu.1.le, hu.2.le⟩)
    · exact hin y (by linarith [(norm_le_pi_norm y 0).trans hy, Real.norm_eq_abs (y 0)])
        (by linarith [(norm_le_pi_norm y 1).trans hy, Real.norm_eq_abs (y 1)])
    · linarith [(norm_le_pi_norm y 1).trans hy, Real.norm_eq_abs (y 1)]
  · have hψmem : ∀ (u : Fin 2 → ℝ) (A : Set (Fin 2 → ℝ)), u ∈ ψ '' A ↔ φ u ∈ A := fun u A => by
      rw [image_eq_preimage_of_inverse hφψ hψφ, mem_preimage]
    have hseg : segment ℝ (![0, -1] : Fin 2 → ℝ) ![0, 1] ⊆ plBall 2 :=
      (convex_plBall 2).segment_subset (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp)
    rw [← hψmem, ← hψmem, ← hg₁s, ← hg₂s]
    constructor
    · rintro ⟨u, hu, h⟩
      rw [comp_apply] at h
      rw [← hqinv.2 hp]
      exact mem_image_of_mem g₁ (hg₂.bijOn.injOn (hseg hu) (hq.bijOn.mapsTo hp) h ▸ hu)
    · rintro ⟨u, hu, rfl⟩
      rw [comp_apply, hqinv.1 (hseg hu)]
      exact mem_image_of_mem g₂ hu

end Manifold3.Hyperbolisation
