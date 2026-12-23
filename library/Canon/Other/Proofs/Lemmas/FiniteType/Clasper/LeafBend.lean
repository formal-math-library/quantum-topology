import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SegmentPush
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bending the lines under a horizontal leaf

Vertical lines to the west of a leaf span are moved sideways, pushed along the span and sheared
down, so that a stretch of each becomes a horizontal segment under the whole span, one height for
each line, while the rest stays clear of the span at low heights. The inverse of the isotopy
makes the horizontal leaf meet the lines as a vertical one.

## Main results

* `Canon.LeafFrame.exists_bend`
-/

noncomputable section

open Set
open Real (smoothTransition)
open scoped ContDiff

namespace Canon

/-- Space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The room for a bend: a window `(j₀, j₁)` of lines between `x₅` and `x₄`, the span `[x₀, x₁]`
of the leaf further east, the width `[ya, yb]` of the sheet of lines, its shift `shift`, and
heights `zc < zt < top` and a height `high` over which the way back must pass. -/
structure LeafFrame where
  x₅ : ℝ
  j₀ : ℝ
  j₁ : ℝ
  x₄ : ℝ
  x₀ : ℝ
  x₁ : ℝ
  xR : ℝ
  ya' : ℝ
  ya : ℝ
  yb : ℝ
  yb' : ℝ
  shift : ℝ
  zc : ℝ
  zt : ℝ
  top : ℝ
  high : ℝ
  le_j₀ : x₅ ≤ j₀
  j₀_lt : j₀ < j₁
  j₁_le : j₁ ≤ x₄
  x₄_lt : x₄ < x₀
  x₀_lt : x₀ < x₁
  x₁_lt : x₁ < xR
  ya'_lt : ya' < ya
  ya_le : ya ≤ yb
  yb_lt : yb < yb'
  zc_lt : zc < zt
  zt_lt : zt < top
  zc_lt_high : zc < high
  high_room : high - zc < top - zt

/-- The box that a bend moves. -/
def LeafFrame.box (F : LeafFrame) : Set V :=
  {p | p 0 ∈ Ioo F.x₅ F.xR ∧ p 1 ∈ Ioo (F.ya' + min F.shift 0) (F.yb' + max F.shift 0) ∧
    p 2 ∈ Ioo F.zc F.top}

/-- The width available to the window of lines and to both ends of the span. -/
def LeafFrame.width (F : LeafFrame) : ℝ :=
  min ((F.j₁ - F.j₀) / 2) (min ((F.x₀ - F.x₄) / 4) ((F.xR - F.x₁) / 4))

/-- An isotopy whose inverse takes the line over `(X, y + shift)`, for `X ∈ [Xlo, Xhi]`, to the
curve `Z ↦ (X + φ Z, y + shift * (1 - κ Z), Z - ψ (X + φ Z))`. For `Z ∈ [Za, Zb]` this curve runs
eastwards under the span at the height `low + (Xhi - X) / β`, which covers `[z₀, z₁]`. -/
structure LeafFrame.Bend (F : LeafFrame) (z₀ z₁ : ℝ) where
  φ : ℝ → ℝ
  κ : ℝ → ℝ
  ψ : ℝ → ℝ
  β : ℝ
  low : ℝ
  Xlo : ℝ
  Xhi : ℝ
  xa : ℝ
  xb : ℝ
  Za : ℝ
  Zb : ℝ
  Zc : ℝ
  Zd : ℝ
  isotopy : AmbientIsotopy
  contDiff_φ : ContDiff ℝ ∞ φ
  contDiff_κ : ContDiff ℝ ∞ κ
  contDiff_ψ : ContDiff ℝ ∞ ψ
  β_pos : 0 < β
  Xlo_lt : Xlo < Xhi
  Icc_subset : Icc Xlo Xhi ⊆ Ioo F.j₀ F.j₁
  lt_low : F.zc < low
  low_lt : low < z₀
  z₁_lt : z₁ < low + (Xhi - Xlo) / β
  high_lt : low + (Xhi - Xlo) / β < F.zt
  lt_high : low + (Xhi - Xlo) / β < F.high
  xa_mem : xa ∈ Ioo F.x₄ F.x₀
  xb_mem : xb ∈ Ioo F.x₁ F.xR
  zt_lt_Za : F.zt < Za
  Za_lt : Za < Zb
  Zb_le : Zb ≤ Zc
  Zc_lt : Zc < Zd
  Zd_lt : Zd < F.top
  φ_eq_zero : ∀ Z ∉ Ioo F.zt F.top, φ Z = 0
  κ_eq_zero : ∀ Z ∉ Ioo F.zt F.top, κ Z = 0
  φ_nonneg : ∀ Z, 0 ≤ φ Z
  κ_mem : ∀ Z, κ Z ∈ Icc (0 : ℝ) 1
  κ_eq_one : ∀ Z, φ Z ≠ 0 → κ Z = 1
  ψ_nonneg : ∀ x, 0 ≤ ψ x
  ψ_eq_zero : ∀ x ≤ F.x₄, ψ x = 0
  φ_window : ∀ Z ∈ Icc Za Zb, φ Z = φ Za + β * (Z - Za)
  κ_window : ∀ Z ∈ Icc Za Zb, κ Z = 1
  φ_flat : ∀ Z ∈ Icc Zc Zd, φ Z = φ Zc
  κ_flat : ∀ Z ∈ Icc Zc Zd, κ Z = 1
  monotoneOn_φ : MonotoneOn φ (Iic Zc)
  antitoneOn_φ : AntitoneOn φ (Ici Zc)
  x_mem : ∀ X ∈ Icc Xlo Xhi, ∀ Z, X + φ Z ∈ Ioo F.x₅ F.xR
  z_mem : ∀ X ∈ Icc Xlo Xhi, ∀ Z ∈ Ioo F.zt F.top, Z - ψ (X + φ Z) ∈ Ioo F.zc F.top
  level_eq : ∀ X ∈ Icc Xlo Xhi, ∀ Z ∈ Icc Za Zb, Z - ψ (X + φ Z) = low + (Xhi - X) / β
  span_covered : ∀ X ∈ Icc Xlo Xhi, X + φ Za ≤ xa ∧ xb ≤ X + φ Zb
  clear_of_span : ∀ X ∈ Icc Xlo Xhi, ∀ Z, X + φ Z ∈ Icc xa xb →
    Z ∈ Icc Za Zb ∨ (Zd < Z ∧ F.high < Z - ψ (X + φ Z))
  invFun_line : ∀ X ∈ Icc Xlo Xhi, ∀ y ∈ Icc F.ya F.yb, ∀ Z,
    isotopy.invFun 1 !₂[X, y + F.shift, Z] =
      !₂[X + φ Z, y + F.shift * (1 - κ Z), Z - ψ (X + φ Z)]
  exists_support : ∃ C, IsCompact C ∧ C ⊆ F.box ∧
    ∀ p ∉ C, ∀ t, isotopy.toFun t p = p ∧ isotopy.invFun t p = p

/-- A push that is the identity on `[p, q]`, rests at `H` on `[H, H + R]` and vanishes outside
`(0, H + R + 1)`. -/
private def push (p q H R u : ℝ) : ℝ :=
  (u * smoothTransition (u / p) +
    (H - u * smoothTransition (u / p)) * smoothTransition ((u - q) / (H - q))) *
      (1 - smoothTransition (u - (H + R)))

private lemma push_props {p q H R : ℝ} (hp : 0 < p) (hpq : p < q) (hqH : q < H) (hR : 0 ≤ R) :
    ContDiff ℝ ∞ (push p q H R) ∧ (∀ u, push p q H R u ∈ Icc 0 H) ∧
      (∀ u, u ≤ 0 ∨ H + R + 1 ≤ u → push p q H R u = 0) ∧
      (∀ u, u ≤ q → push p q H R u ≤ max u 0) ∧ (∀ u ∈ Icc p q, push p q H R u = u) ∧
      (∀ u ∈ Icc H (H + R), push p q H R u = H) ∧
      MonotoneOn (push p q H R) (Iic H) ∧ AntitoneOn (push p q H R) (Ici H) := by
  set g : ℝ → ℝ := fun u => u * smoothTransition (u / p) with hg
  set t : ℝ → ℝ := fun u => smoothTransition ((u - q) / (H - q)) with ht
  set r : ℝ → ℝ := fun u => smoothTransition (u - (H + R)) with hr
  have hd : 0 < H - q := sub_pos.2 hqH
  have ht0 : ∀ u, 0 ≤ t u := fun u => smoothTransition.nonneg _
  have ht1 : ∀ u, t u ≤ 1 := fun u => smoothTransition.le_one _
  have hr0 : ∀ u, 0 ≤ r u := fun u => smoothTransition.nonneg _
  have hr1 : ∀ u, r u ≤ 1 := fun u => smoothTransition.le_one _
  have tq : ∀ u ≤ q, t u = 0 := fun u hu =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have tH : ∀ u, H ≤ u → t u = 1 := fun u hu =>
    smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  have rH : ∀ u ≤ H + R, r u = 0 := fun u hu => smoothTransition.zero_of_nonpos (by linarith)
  have g0 : ∀ u ≤ 0, g u = 0 := fun u hu => by
    simp [hg, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu hp.le)]
  have gnn : ∀ u, 0 ≤ g u := fun u => (le_total u 0).elim (fun hu => (g0 u hu).ge)
    fun hu => mul_nonneg hu (smoothTransition.nonneg _)
  have gle : ∀ u, g u ≤ max u 0 := fun u => (le_total u 0).elim
    (fun hu => (g0 u hu).trans_le (le_max_right _ _))
    fun hu => (mul_le_of_le_one_right hu (smoothTransition.le_one _)).trans (le_max_left _ _)
  have gmono : Monotone g := fun u v huv => by
    rcases le_total u 0 with hu | hu
    · exact (g0 u hu).trans_le (gnn v)
    · exact mul_le_mul huv (smoothTransition.monotone (by gcongr)) (smoothTransition.nonneg _)
        (hu.trans huv)
  have gH : ∀ u ≤ H, g u ≤ H := fun u hu => (gle u).trans (max_le hu (by linarith))
  have eq : ∀ u, push p q H R u = (g u + (H - g u) * t u) * (1 - r u) := fun u => rfl
  have high : ∀ u, H ≤ u → push p q H R u = H * (1 - r u) := fun u hu => by
    rw [eq, tH u hu]; ring
  have low : ∀ u ≤ H, push p q H R u = g u + (H - g u) * t u := fun u hu => by
    rw [eq, rH u (by linarith)]; ring
  refine ⟨?_, fun u => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
  · exact ((((contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_id.div_const _)))).add
      ((contDiff_const.sub (contDiff_id.mul (smoothTransition.contDiff.comp
        (contDiff_id.div_const _)))).mul (smoothTransition.contDiff.comp
          ((contDiff_id.sub contDiff_const).div_const _)))).mul
      (contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))))
  · rcases le_total u H with hu | hu
    · rw [low u hu]
      constructor <;> nlinarith [gnn u, gH u hu, ht0 u, ht1 u]
    · rw [high u hu]
      constructor <;> nlinarith [hr0 u, hr1 u]
  · rcases hu with hu | hu
    · rw [low u (by linarith), g0 u hu, tq u (by linarith)]; ring
    · rw [high u (by linarith),
        show r u = 1 from smoothTransition.one_of_one_le (by linarith)]
      ring
  · rw [low u (by linarith), tq u hu]
    simpa using gle u
  · rw [low u (by linarith [hu.2]), tq u hu.2]
    simp [hg, smoothTransition.one_of_one_le ((one_le_div hp).2 hu.1)]
  · rw [high u hu.1, rH u hu.2]; ring
  · rw [low u hu, low v hv]
    have h1 := gmono huv
    have h2 : t u ≤ t v := smoothTransition.monotone (by gcongr)
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (gH v hv)),
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (ht1 u))]
  · rw [high u hu, high v hv]
    have h2 : r u ≤ r v := smoothTransition.monotone (by linarith)
    nlinarith

/-- The pushes sideways, along and down bend the lines of a window in the box. -/
private lemma exists_bendIsotopy (F : LeafFrame) {φ κ ψ : ℝ → ℝ} (hφsm : ContDiff ℝ ∞ φ)
    (hκsm : ContDiff ℝ ∞ κ) (hψsm : ContDiff ℝ ∞ ψ) {X₀ X₁ Zm Zp : ℝ}
    (hZr : Icc Zm Zp ⊆ Ioo F.zt F.top)
    (hoff : ∀ Z ∉ Icc Zm Zp, φ Z = 0 ∧ κ Z = 0) (hκmem : ∀ Z, κ Z ∈ Icc (0 : ℝ) 1)
    (hφnn : ∀ Z, 0 ≤ φ Z) (hψnn : ∀ x, 0 ≤ ψ x)
    (hψX : ∀ X ∈ Icc X₀ X₁, ψ X = 0)
    (hx : ∀ X ∈ Icc X₀ X₁, ∀ Z, F.x₅ < X ∧ X + φ Z < F.xR)
    (hz : ∀ X ∈ Icc X₀ X₁, ∀ Z ∈ Ioo F.zt F.top, F.zc < Z - ψ (X + φ Z)) :
    ∃ W : AmbientIsotopy, (∀ X ∈ Icc X₀ X₁, ∀ y ∈ Icc F.ya F.yb, ∀ Z,
      W.invFun 1 !₂[X, y + F.shift, Z] =
        !₂[X + φ Z, y + F.shift * (1 - κ Z), Z - ψ (X + φ Z)]) ∧
      ∃ C, IsCompact C ∧ C ⊆ F.box ∧
        ∀ p ∉ C, ∀ t, W.toFun t p = p ∧ W.invFun t p = p := by
  obtain ⟨x₅, j₀, j₁, x₄, x₀, x₁, xR, ya', ya, yb, yb', L, zc, zt, top, high, h5, hJ, hj, h40,
    h01, h1R, hya, hyab, hyb, hzc, hzt, hhigh, hroom⟩ := F
  dsimp only at hZr hx hz ⊢
  have hrange : ∀ Z ∈ Icc Zm Zp, Z ∈ Ioo zt top := fun Z hZ => hZr hZ
  set O : Set V :=
    {v | v 0 ∈ Ioo x₅ xR ∧ v 1 ∈ Ioo (ya' + min L 0) (yb' + max L 0) ∧ v 2 ∈ Ioo zc top} with hO
  have hOopen : IsOpen O := by
    have h : ∀ (i : Fin 3) (a c : ℝ), IsOpen {v : V | v i ∈ Ioo a c} := fun i a c =>
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    exact (h 0 _ _).inter ((h 1 _ _).inter (h 2 _ _))
  set Q : Set (ℝ × ℝ × ℝ) := Icc X₀ X₁ ×ˢ (Icc ya yb ×ˢ Icc Zm Zp) with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set P₁ := (fun v : ℝ × ℝ × ℝ => !₂[v.1, v.2.1 + L, v.2.2]) '' Q
  set P₂ := (fun v : ℝ × ℝ × ℝ => !₂[v.1, v.2.1 + L * (1 - κ v.2.2), v.2.2]) '' Q
  set P₃ := (fun v : ℝ × ℝ × ℝ =>
    !₂[v.1 + φ v.2.2, v.2.1 + L * (1 - κ v.2.2), v.2.2]) '' Q
  have hcont : Continuous κ ∧ Continuous φ := ⟨hκsm.continuous, hφsm.continuous⟩
  have hvec : ∀ {a b c : V → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ c →
      ContDiff ℝ ∞ fun v => (!₂[a v, b v, c v] : V) := fun ha hb hc =>
    contDiff_euclidean.2 fun i => by fin_cases i <;> simpa
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : V => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hy' : ∀ y ∈ Icc ya yb, ∀ c ∈ Icc (0 : ℝ) 1,
      y + L * c ∈ Ioo (ya' + min L 0) (yb' + max L 0) := fun y hy c hc => by
    rcases le_total 0 L with h | h
    · rw [min_eq_right h, max_eq_left h]
      constructor <;> nlinarith [hy.1, hy.2, mul_nonneg h hc.1, mul_le_of_le_one_right h hc.2]
    · rw [min_eq_left h, max_eq_right h]
      constructor <;> nlinarith [hy.1, hy.2, mul_nonpos_of_nonpos_of_nonneg h hc.1,
        mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hc.2)]
  obtain ⟨A, hA, hA0, CA, hCA, hCAO, hCA0⟩ := AmbientIsotopy.exists_segmentPush
    (D := fun v => !₂[0, -(L * κ (v 2)), 0])
    (hvec contDiff_const (contDiff_const.mul (hκsm.comp (hcoord 2))).neg contDiff_const)
    (fun v s => by simp)
    (P := P₁) (O := O) (hQc.image (by fun_prop)) hOopen (by
      rintro _ ⟨⟨X, y, Z⟩, ⟨hXm, hy, hZ⟩, rfl⟩ s hs
      obtain ⟨a1, a2⟩ := hκmem Z
      have hsk : s * κ Z ≤ 1 := mul_le_one₀ hs.2 a1 a2
      obtain ⟨e1, e2⟩ := hrange Z hZ
      refine ⟨?_, ?_, ?_⟩ <;> simp
      · exact ⟨(hx X hXm Z).1, by linarith [(hx X hXm Z).2, hφnn Z]⟩
      · have := hy' y hy (1 - s * κ Z) ⟨by linarith, by nlinarith [mul_nonneg hs.1 a1]⟩
        constructor <;> linarith [this.1, this.2]
      · exact ⟨by linarith, e2⟩)
  obtain ⟨B, hB, hB0, CB, hCB, hCBO, hCB0⟩ := AmbientIsotopy.exists_segmentPush
    (D := fun v => !₂[φ (v 2), 0, 0])
    (hvec (hφsm.comp (hcoord 2)) contDiff_const contDiff_const)
    (fun v s => by simp)
    (P := P₂) (O := O) (hQc.image (by fun_prop)) hOopen (by
      rintro _ ⟨⟨X, y, Z⟩, ⟨hXm, hy, hZ⟩, rfl⟩ s hs
      obtain ⟨a1, a2⟩ := hκmem Z
      obtain ⟨e1, e2⟩ := hrange Z hZ
      have hb0 := hφnn Z
      have h2 : s * φ Z ≤ φ Z := mul_le_of_le_one_left hb0 hs.2
      refine ⟨?_, ?_, ?_⟩ <;> simp
      · exact ⟨by nlinarith [(hx X hXm Z).1, mul_nonneg hs.1 hb0], by linarith [(hx X hXm Z).2]⟩
      · have := hy' y hy (1 - κ Z) ⟨by linarith, by linarith⟩
        constructor <;> linarith [this.1, this.2]
      · exact ⟨by linarith, e2⟩)
  obtain ⟨C, hC, hC0, CC, hCC, hCCO, hCC0⟩ := AmbientIsotopy.exists_segmentPush
    (D := fun v => !₂[0, 0, -ψ (v 0)])
    (hvec contDiff_const contDiff_const (hψsm.comp (hcoord 0)).neg)
    (fun v s => by simp)
    (P := P₃) (O := O) (hQc.image (by fun_prop)) hOopen (by
      rintro _ ⟨⟨X, y, Z⟩, ⟨hXm, hy, hZ⟩, rfl⟩ s hs
      obtain ⟨a1, a2⟩ := hκmem Z
      obtain ⟨e1, e2⟩ := hrange Z hZ
      have h2 := hz X hXm Z (hrange Z hZ)
      have h3 : s * ψ (X + φ Z) ≤ ψ (X + φ Z) := mul_le_of_le_one_left (hψnn _) hs.2
      refine ⟨?_, ?_, ?_⟩ <;> simp
      · exact ⟨by linarith [(hx X hXm Z).1, hφnn Z],
          (hx X hXm Z).2⟩
      · have := hy' y hy (1 - κ Z) ⟨by linarith, by linarith⟩
        constructor <;> linarith [this.1, this.2]
      · exact ⟨by linarith, by nlinarith [mul_nonneg hs.1 (hψnn (X + φ Z))]⟩)
  have hinv : ∀ (W : AmbientIsotopy) v t, W.toFun t v = v → W.invFun t v = v := fun W v t h => by
    conv_lhs => rw [← h]
    exact W.left_inv t v
  refine ⟨((A.trans B).trans C).symm, fun X hXm y hy Z => ?_,
    CA ∪ CB ∪ CC, (hCA.union hCB).union hCC,
    union_subset (union_subset hCAO hCBO) hCCO, fun v hv t => ?_⟩
  · show C.toFun 1 (B.toFun 1 (A.toFun 1 _)) = _
    by_cases hZ : Z ∈ Icc Zm Zp
    · have hm : (X, y, Z) ∈ Q := ⟨hXm, hy, hZ⟩
      have e₁ : A.toFun 1 !₂[X, y + L, Z] = !₂[X, y + L * (1 - κ Z), Z] := by
        rw [hA _ ⟨_, hm, rfl⟩]
        ext i; fin_cases i <;> simp
        ring
      have e₂ : B.toFun 1 !₂[X, y + L * (1 - κ Z), Z] =
          !₂[X + φ Z, y + L * (1 - κ Z), Z] := by
        rw [hB _ ⟨_, hm, rfl⟩]
        ext i; fin_cases i <;> simp
      rw [e₁, e₂, hC _ ⟨_, hm, rfl⟩]
      ext i; fin_cases i <;> simp [sub_eq_add_neg]
    · obtain ⟨e, e'⟩ := hoff Z hZ
      rw [hA0 _ (by ext i; fin_cases i <;> simp [e']), hB0 _ (by ext i; fin_cases i <;> simp [e]),
        hC0 _ (by ext i; fin_cases i <;> simp [hψX X hXm])]
      simp [e, e', hψX X hXm]
  · simp only [mem_union, not_or] at hv
    obtain ⟨⟨v1, v2⟩, v3⟩ := hv
    have h : (((A.trans B).trans C)).toFun t v = v := by
      show C.toFun t (B.toFun t (A.toFun t v)) = v
      rw [hCA0 v v1, hCB0 v v2, hCC0 v v3]
    exact ⟨hinv _ v t h, h⟩



private lemma step_mul_mem (a b : ℝ) :
    smoothTransition a * (1 - smoothTransition b) ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg a) (sub_nonneg.2 (smoothTransition.le_one b)),
    mul_le_one₀ (smoothTransition.le_one a) (sub_nonneg.2 (smoothTransition.le_one b))
      (by linarith [smoothTransition.nonneg b])⟩

/-- The profiles of the push along the span and of the push sideways, in the time `Z`. -/
private lemma exists_profiles {α Z₀ p q H R : ℝ} (hα : 0 < α) (hp : 0 < p) (hpq : p < q)
    (hqH : q < H) (hR : 0 ≤ R) :
    ∃ φ κ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ κ ∧ (∀ Z, φ Z ∈ Icc 0 H) ∧
      (∀ Z, κ Z ∈ Icc (0 : ℝ) 1) ∧
      (∀ Z ∉ Icc (Z₀ + -1 / α) (Z₀ + (H + R + 2) / α), φ Z = 0 ∧ κ Z = 0) ∧
      (∀ Z, φ Z ≠ 0 → κ Z = 1) ∧ (∀ Z ∈ Icc Z₀ (Z₀ + (H + R) / α), κ Z = 1) ∧
      (∀ Z ≤ Z₀ + q / α, φ Z ≤ max (α * (Z - Z₀)) 0) ∧
      (∀ Z ∈ Icc (Z₀ + p / α) (Z₀ + q / α), φ Z = α * (Z - Z₀)) ∧
      (∀ Z ∈ Icc (Z₀ + H / α) (Z₀ + (H + R) / α), φ Z = H) ∧
      MonotoneOn φ (Iic (Z₀ + H / α)) ∧ AntitoneOn φ (Ici (Z₀ + H / α)) := by
  obtain ⟨hsm, hmem, hzero, hle, hid, hflat, hmono, hanti⟩ := push_props hp hpq hqH hR
  set U : ℝ → ℝ := fun Z => α * (Z - Z₀)
  have hU : ContDiff ℝ ∞ U := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have le : ∀ c Z, U Z ≤ c ↔ Z ≤ Z₀ + c / α := fun c Z => by
    rw [← sub_le_iff_le_add', le_div_iff₀ hα, mul_comm]
  have ge : ∀ c Z, c ≤ U Z ↔ Z₀ + c / α ≤ Z := fun c Z => by
    rw [← le_sub_iff_add_le', div_le_iff₀ hα, mul_comm]
  set κ : ℝ → ℝ := fun Z =>
    smoothTransition (U Z + 1) * (1 - smoothTransition (U Z - (H + R + 1))) with hκ
  have one : ∀ Z, 0 ≤ U Z → U Z ≤ H + R + 1 → κ Z = 1 := fun Z h h' => by
    simp [hκ, smoothTransition.one_of_one_le (x := U Z + 1) (by linarith),
      smoothTransition.zero_of_nonpos (x := U Z - (H + R + 1)) (by linarith)]
  refine ⟨fun Z => push p q H R (U Z), κ, hsm.comp hU,
    (smoothTransition.contDiff.comp (hU.add contDiff_const)).mul
      (contDiff_const.sub (smoothTransition.contDiff.comp (hU.sub contDiff_const))),
    fun Z => hmem _, fun Z => step_mul_mem _ _, fun Z hZ => ?_, fun Z hne => ?_,
    fun Z hZ => one Z ((ge 0 Z).2 (by simpa using hZ.1))
      (((le (H + R) Z).2 hZ.2).trans (by linarith)),
    fun Z hZ => hle _ ((le q Z).2 hZ),
    fun Z hZ => hid _ ⟨(ge p Z).2 hZ.1, (le q Z).2 hZ.2⟩,
    fun Z hZ => hflat _ ⟨(ge H Z).2 hZ.1, (le (H + R) Z).2 hZ.2⟩,
    fun u hu v hv huv => hmono ((le H u).2 hu) ((le H v).2 hv)
      (mul_le_mul_of_nonneg_left (by linarith) hα.le),
    fun u hu v hv huv => hanti ((ge H u).2 hu) ((ge H v).2 hv)
      (mul_le_mul_of_nonneg_left (by linarith) hα.le)⟩
  · simp only [mem_Icc, not_and_or, not_le] at hZ
    rcases hZ with h | h
    · have := (le (-1) Z).2 h.le
      exact ⟨hzero _ (.inl (by linarith)),
        by simp [hκ, smoothTransition.zero_of_nonpos (x := U Z + 1) (by linarith)]⟩
    · have := (ge (H + R + 2) Z).2 h.le
      exact ⟨hzero _ (.inr (by linarith)),
        by simp [hκ, smoothTransition.one_of_one_le (x := U Z - (H + R + 1)) (by linarith)]⟩
  · refine one Z (le_of_not_ge fun h => hne (hzero _ (.inl h))) ?_
    exact le_of_not_ge fun h => hne (hzero _ (.inr h))

/-- The shear: linear on `[x₄ + w, b]`, no steeper function lies below it, zero up to `x₄`. -/
private lemma exists_shear {α c X₁ x₄ w b δ : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (hX : X₁ ≤ x₄)
    (hw : 0 < w) (hb : x₄ ≤ b) (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x ≤ x₄, ψ x = 0) ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x u, x₄ ≤ x → x ≤ u → ψ x ≤ c + (u - X₁) / α) ∧
      (∀ x, ψ x ≤ c + (b + δ - X₁) / α) ∧
      ∀ x ∈ Icc (x₄ + w) b, ψ x = c + (x - X₁) / α := by
  set ψ : ℝ → ℝ := fun x => (c + (x - X₁) / α) *
    (smoothTransition ((x - x₄) / w) * (1 - smoothTransition ((x - b) / δ))) with hψ
  have pos : ∀ x, x₄ ≤ x → 0 ≤ c + (x - X₁) / α := fun x hx =>
    add_nonneg hc (div_nonneg (by linarith) hα.le)
  have hcut : ∀ x, smoothTransition ((x - x₄) / w) *
      (1 - smoothTransition ((x - b) / δ)) ∈ Icc (0 : ℝ) 1 := fun x => step_mul_mem _ _
  have zero : ∀ x ≤ x₄, ψ x = 0 := fun x hx => by
    simp [hψ, smoothTransition.zero_of_nonpos (x := (x - x₄) / w)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)]
  have le : ∀ x u, x₄ ≤ x → x ≤ u → ψ x ≤ c + (u - X₁) / α := fun x u hx hxu =>
    (mul_le_of_le_one_right (pos x hx) (hcut x).2).trans (by gcongr)
  refine ⟨ψ, (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const α)).mul
      ((smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const w)).mul
        (contDiff_const.sub
          (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))),
    zero, fun x => ?_, le, fun x => ?_, fun x hx => ?_⟩
  · rcases le_total x x₄ with hx | hx
    · exact (zero x hx).ge
    · exact mul_nonneg (pos x hx) (hcut x).1
  · rcases le_total x x₄ with hx | hx
    · exact (zero x hx).trans_le (pos _ (by linarith))
    rcases le_total x (b + δ) with hxb | hxb
    · exact le x _ hx hxb
    · have : ψ x = 0 := by
        simp [hψ, smoothTransition.one_of_one_le (x := (x - b) / δ)
          ((one_le_div hδ).2 (by linarith))]
      exact this.trans_le (pos _ (by linarith))
  · simp [hψ, smoothTransition.one_of_one_le (x := (x - x₄) / w)
      ((one_le_div hw).2 (by linarith [hx.1])),
      smoothTransition.zero_of_nonpos (x := (x - b) / δ)
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ.le)]

/-- Lines can be bent under the span at the heights of `[z₀, z₁]` if the room between `zt` and
`top` is large enough for them. -/
theorem LeafFrame.exists_bend (F : LeafFrame) {z₀ z₁ : ℝ} (hz₀ : F.zc < z₀) (hz : z₀ < z₁)
    (hz₁h : z₁ < F.high) (hz₁t : z₁ < F.zt)
    (hwide : (z₁ - F.zc) * (F.xR - F.x₅ + 5) < F.width * (F.top - F.zt - (F.high - F.zc))) :
    Nonempty (F.Bend z₀ z₁) := by
  have ⟨h5, hJ, hj, h40, h01, h1R, hzc, hzt, hhigh, hroom⟩ :=
    And.intro F.le_j₀ <| And.intro F.j₀_lt <| And.intro F.j₁_le <| And.intro F.x₄_lt <|
      And.intro F.x₀_lt <| And.intro F.x₁_lt <| And.intro F.zc_lt <| And.intro F.zt_lt <|
        And.intro F.zc_lt_high F.high_room
  -- the constants that do not depend on the heights
  obtain ⟨X₁, hX₁⟩ : ∃ v, v = (F.j₀ + F.j₁) / 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ v, v = (F.x₄ + F.x₀) / 2 - X₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ v, v = F.xR - F.x₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ v, v = F.x₁ + 3 / 4 * d := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ v, v = b - X₁ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ v, v = q + d / 8 := ⟨_, rfl⟩
  have hp0 : 0 < p := by linarith
  have hpq : p < q := by linarith
  have hqH : q < H := by linarith
  -- the rest of the way over the span is long, the other stretches are short
  obtain ⟨e, he⟩ : ∃ v, v = F.top - F.zt - (F.high - F.zc) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ v, v = (H + 5) / e := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact div_pos (by linarith) (by linarith)
  obtain ⟨R, hR⟩ : ∃ v, v = α * (F.high - F.zc) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ mul_nonneg hα0.le (by linarith)
  have hRα : R / α = F.high - F.zc := by rw [hR, mul_div_cancel_left₀ _ hα0.ne']
  obtain ⟨Z₀, hZ₀⟩ : ∃ v, v = F.zt + 2 / α := ⟨_, rfl⟩
  have htop : Z₀ + (H + R + 3) / α = F.top := by
    have e₁ : (H + 5) / α = e := by rw [hα, div_div_cancel₀ (by linarith)]
    have e₂ : Z₀ + (H + R + 3) / α = F.zt + ((H + 5) / α + R / α) := by rw [hZ₀]; ring
    rw [e₂, e₁, hRα, he]
    ring
  obtain ⟨w₀, hw₀⟩ : ∃ v, v = (F.x₀ - F.x₄) / 4 := ⟨_, rfl⟩
  obtain ⟨wm, hwm⟩ : ∃ v, v = min (X₁ - F.j₀) (min w₀ (d / 4)) := ⟨_, rfl⟩
  obtain ⟨hwj, hw0', hwd⟩ : wm ≤ X₁ - F.j₀ ∧ wm ≤ w₀ ∧ wm ≤ d / 4 := by
    simpa only [le_min_iff] using hwm.le
  have hwm0 : 0 < wm := by
    rw [hwm]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨ε, hε⟩ : ∃ v, v = min (F.high - F.zc) (min (wm / α) (F.zt - F.zc)) := ⟨_, rfl⟩
  obtain ⟨hε₁, hε₂, hε₃⟩ : ε ≤ F.high - F.zc ∧ ε ≤ wm / α ∧ ε ≤ F.zt - F.zc := by
    simpa only [le_min_iff] using hε.le
  have hz₁ : z₁ < F.zc + ε := by
    have hw : F.width = wm := by rw [hwm, hw₀, hd, hX₁, LeafFrame.width]; ring_nf
    have h1 : (z₁ - F.zc) * (H + 5) ≤ (z₁ - F.zc) * (F.xR - F.x₅ + 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : z₁ - F.zc < wm / α := by
      rw [hw, ← he] at hwide
      rw [hα, div_div_eq_mul_div, lt_div_iff₀ (by linarith)]
      linarith
    rw [← sub_lt_iff_lt_add', hε]
    exact lt_min (by linarith) (lt_min h2 (by linarith))
  obtain ⟨zl, hzl⟩ : ∃ v, v = (F.zc + z₀) / 2 := ⟨_, rfl⟩
  obtain ⟨zh, hzh⟩ : ∃ v, v = (z₁ + F.zc + ε) / 2 := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ v, v = X₁ - α * (zh - zl) := ⟨_, rfl⟩
  have hw : α * (zh - zl) < wm :=
    (lt_div_iff₀' hα0).1 ((show zh - zl < ε by linarith).trans_le hε₂)
  have hw' : 0 < α * (zh - zl) := mul_pos hα0 (by linarith)
  have hzl1 : zl + (X₁ - X₀) / α = zh := by rw [hX₀]; field_simp; ring
  have h2α : 0 < 2 / α := by positivity
  obtain ⟨φ, κ, hφsm, hκsm, hφmem, hκmem, hoff, hκφ, hκ1, hφle, hφid, hφH, hmono, hanti⟩ :=
    exists_profiles (Z₀ := Z₀) hα0 hp0 hpq hqH hR0
  obtain ⟨ψ, hψsm, hψ4, hψnn, hψle, hψmax, hψlin⟩ := exists_shear (c := Z₀ - zl)
    (δ := α * (zl - F.zc) / 2) hα0 (by linarith) (show X₁ ≤ F.x₄ by linarith)
    (show 0 < w₀ by linarith) (show F.x₄ ≤ b by linarith)
    (div_pos (mul_pos hα0 (by linarith)) two_pos)
  have hpα : 0 < p / α := by positivity
  have hqα : p / α < q / α := by gcongr
  have hHα : q / α < H / α := by gcongr
  have h1α : H / α < (H + R) / α := by
    gcongr; linarith [show 0 < R by rw [hR]; exact mul_pos hα0 (by linarith)]
  have hφp : φ (Z₀ + p / α) = p := by
    rw [hφid _ ⟨le_rfl, by linarith⟩]; field_simp; ring
  have hφq : φ (Z₀ + q / α) = q := by
    rw [hφid _ ⟨by linarith, le_rfl⟩]; field_simp; ring
  have hX : ∀ X ∈ Icc X₀ X₁, F.j₀ < X ∧ X < F.j₁ ∧ X < F.x₄ := fun X hX =>
    ⟨by linarith [hX.1], by linarith [hX.2], by linarith [hX.2]⟩
  have hXR : ∀ X ∈ Icc X₀ X₁, ∀ Z, F.x₅ < X ∧ X + φ Z < F.xR := fun X hXm Z =>
    ⟨h5.trans_lt (hX X hXm).1, by linarith [(hφmem Z).2, hXm.2]⟩
  have hzmem : ∀ X ∈ Icc X₀ X₁, ∀ Z ∈ Ioo F.zt F.top, F.zc < Z - ψ (X + φ Z) := by
    intro X hXm Z hZ
    rcases le_total (X + φ Z) F.x₄ with hx | hx
    · rw [hψ4 _ hx]; linarith [hZ.1]
    rcases le_total Z (Z₀ + q / α) with hu | hu
    · have h2 : φ Z ≤ α * (Z - Z₀) := (le_max_iff.1 (hφle Z hu)).resolve_right
        (not_le.2 (by linarith [(hX X hXm).2.2, hXm.2]))
      have h3 := hψle _ (X + α * (Z - Z₀)) hx (by linarith)
      have e : Z₀ - zl + (X + α * (Z - Z₀) - X₁) / α = Z - zl - (X₁ - X) / α := by
        field_simp; ring
      linarith [div_nonneg (show 0 ≤ X₁ - X by linarith [hXm.2]) hα0.le]
    · have h3 := hψmax (X + φ Z)
      have e : Z₀ - zl + (b + α * (zl - F.zc) / 2 - X₁) / α =
          Z₀ + q / α - zl + (zl - F.zc) / 2 := by
        rw [hq]; field_simp; ring
      linarith
  have hrange : Icc (Z₀ + -1 / α) (Z₀ + (H + R + 2) / α) ⊆ Ioo F.zt F.top := by
    have e₁ : Z₀ + -1 / α = F.zt + 1 / α := by rw [hZ₀]; ring
    have e₂ : (H + R + 3) / α = (H + R + 2) / α + 1 / α := by ring
    have : 0 < 1 / α := by positivity
    exact fun Z hZ => ⟨by linarith [hZ.1], by linarith [hZ.2]⟩
  obtain ⟨W, hWline, hWsupp⟩ := exists_bendIsotopy F hφsm hκsm hψsm hrange hoff hκmem
    (fun Z => (hφmem Z).1) hψnn (fun X hXm => hψ4 X (hX X hXm).2.2.le) hXR hzmem
  refine ⟨⟨φ, κ, ψ, α, zl, X₀, X₁, ((F.x₄ + F.x₀) / 2 + F.x₀) / 2, (F.x₁ + F.xR) / 2,
    Z₀ + p / α, Z₀ + q / α, Z₀ + H / α, Z₀ + (H + R) / α, W, hφsm, hκsm, hψsm, hα0,
    by linarith, fun X hXm => ⟨(hX X hXm).1, (hX X hXm).2.1⟩, by linarith, by linarith,
    by linarith, by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith, by linarith, by linarith, ?_,
    fun Z hZ => (hoff Z fun h => hZ (hrange h)).1, fun Z hZ => (hoff Z fun h => hZ (hrange h)).2,
    fun Z => (hφmem Z).1, hκmem, hκφ, hψnn, hψ4, ?_,
    fun Z hZ => hκ1 Z ⟨by linarith [hZ.1], by linarith [hZ.2]⟩, ?_,
    fun Z hZ => hκ1 Z ⟨by linarith [hZ.1], hZ.2⟩, hmono, hanti,
    fun X hXm Z => ⟨by linarith [(hXR X hXm Z).1, (hφmem Z).1], (hXR X hXm Z).2⟩,
    fun X hXm Z hZ => ⟨hzmem X hXm Z hZ, by linarith [hψnn (X + φ Z), hZ.2]⟩, ?_, ?_, ?_,
    hWline, hWsupp⟩⟩
  · -- the last flat point is below the top
    calc _ < Z₀ + (H + R + 3) / α := by
          linarith [div_lt_div_of_pos_right (show H + R < H + R + 3 by linarith) hα0]
      _ = F.top := htop
  · intro Z hZ
    rw [hφid Z hZ, hφp]
    field_simp
    ring
  · intro Z hZ
    rw [hφH Z hZ, hφH _ ⟨le_rfl, by linarith⟩]
  · intro X hXm Z hZ
    have hb₁ : p ≤ α * (Z - Z₀) :=
      (div_le_iff₀' hα0).1 (by linarith [hZ.1] : p / α ≤ Z - Z₀)
    have hb₂ : α * (Z - Z₀) ≤ q :=
      (le_div_iff₀' hα0).1 (by linarith [hZ.2] : Z - Z₀ ≤ q / α)
    rw [hφid Z hZ, hψlin _ ⟨by linarith [hXm.1], by linarith [hXm.2]⟩]
    field_simp
    ring
  · intro X hXm
    exact ⟨by linarith [hXm.2], by linarith [hXm.1]⟩
  · intro X hXm Z hx
    rcases lt_or_ge Z (Z₀ + p / α) with hu | hu
    · linarith [hmono (show Z ≤ Z₀ + H / α by linarith) (show Z₀ + p / α ≤ Z₀ + H / α by linarith)
        hu.le, hx.1, hXm.2]
    rcases le_or_gt Z (Z₀ + q / α) with hu' | hu'
    · exact .inl ⟨hu, hu'⟩
    rcases le_or_gt Z (Z₀ + (H + R) / α) with hu'' | hu''
    · have : q ≤ φ Z := by
        rcases le_total Z (Z₀ + H / α) with h | h
        · exact hφq.ge.trans (hmono (show Z₀ + q / α ≤ Z₀ + H / α by linarith) h hu'.le)
        · rw [hφH Z ⟨h, hu''⟩]; linarith
      linarith [hx.2, hXm.1]
    · refine .inr ⟨hu'', ?_⟩
      have h1 := hψle (X + φ Z) b (by linarith [hx.1]) (by linarith [hx.2])
      have e : (b - X₁) / α = q / α := by rw [hq]
      have h3 : q / α + R / α < (H + R) / α := by
        rw [← add_div]; gcongr
      linarith

end Canon

end
