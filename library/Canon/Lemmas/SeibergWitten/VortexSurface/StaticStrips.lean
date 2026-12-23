/-
Strips of a holomorphic curve that do not move at late times.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallSlice
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.ShiftedChart
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSheets

/-!
# Strips that come to rest

If the strips of a holomorphic curve do not move at late times, then their last places are strips of
a curve that never moves.

## Main results

* `SeibergWitten.VortexSurface.IsSurfaceChart.static`: the last places of a chart.
* `SeibergWitten.VortexSurface.AreStrips.static`: **the last places of strips with walls**.
-/

open Complex Manifold Set Topology
open scoped ComplexConjugate ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {v₀ : Y → Fin 3 → ℝ} {K ς t s : ℝ}

/-- **The last places of a chart** that does not move at late times. -/
theorem IsSurfaceChart.static {J : Set ℝ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsSurfaceChart he v K {z | z.re ∈ J} F E A A' C) (hK : 0 ≤ K)
    (ht : t ≠ 0) (hς : |ς| = 1)
    (hF : ∀ z : ℂ, z.re ∈ J → s ≤ ς * z.im → let z₀ : ℂ := ⟨z.re, ς * s⟩
      F z = (t * z.im, (F z₀).2) ∧ E z = E z₀ ∧ A z = A z₀ ∧ A' z = A' z₀ ∧ C z = C z₀)
    (hv : ∀ z : ℂ, z.re ∈ J → s ≤ ς * z.im → ∀ᶠ p in 𝓝 (F z), v₀ p.2 = v p.1 p.2) :
    let z₀ (z : ℂ) : ℂ := ⟨z.re, ς * s⟩
    IsSurfaceChart he (fun _ => v₀) K {z | z.re ∈ J} (fun z => (t * z.im, (F (z₀ z)).2))
      (fun z => E (z₀ z)) (fun z => A (z₀ z)) (fun z => A' (z₀ z)) fun z => C (z₀ z) := by
  intro z₀
  have hςς : ς * ς = 1 := by rw [← abs_mul_abs_self, hς, one_mul]
  have hz₀ (z : ℂ) : (z₀ z).re = z.re ∧ (z₀ z).im = ς * s := ⟨rfl, rfl⟩
  have hlate (z : ℂ) : s ≤ ς * (z₀ z).im := by rw [(hz₀ z).2, ← mul_assoc, hςς, one_mul]
  let V : Set ℂ := {z | z.re ∈ J ∧ s < ς * z.im}
  have hV : IsOpen V :=
    h.isOpen.inter (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  have h1 : IsSurfaceChart he (fun _ => v₀) K V F E A A' C :=
    (h.mono hV (fun z hz => hz.1) le_rfl).congr_field fun z hz =>
      (hv z hz.1 hz.2.le).mono fun p hp => ⟨hp, fun _ => rfl⟩
  -- the chart at other times
  have h2 (b : ℝ) : IsSurfaceChart he (fun _ => v₀) K {z | z + b * I ∈ V}
      (fun z => (t * z.im, (F (z₀ z)).2)) (fun z => E (z₀ z)) (fun z => A (z₀ z))
      (fun z => A' (z₀ z)) fun z => C (z₀ z) := by
    have h3 := (h1.affine (τ := 1) (l := 1) (k := 1) (one_pow 2) one_pos (b * I) one_ne_zero hK
      (by simp) (by simp)).add_time (-(t * b))
    have hw (x : ℂ) : (b * I : ℂ) + (1 : ℝ) * reSign 1 x = x + b * I := by
      rw [reSign_apply]
      apply Complex.ext <;> simp [add_comm]
    simp only [hw, one_mul] at h3
    refine h3.congr fun z hz => ?_
    have h4 : z₀ (z + b * I) = z₀ z := by simp [z₀]
    obtain ⟨h5, h6, h7, h8, h9⟩ := hF (z + b * I) hz.1 hz.2.le
    change F _ = (_, (F (z₀ (z + b * I))).2) at h5
    change E _ = E (z₀ (z + b * I)) at h6
    change A _ = A (z₀ (z + b * I)) at h7
    change A' _ = A' (z₀ (z + b * I)) at h8
    change C _ = C (z₀ (z + b * I)) at h9
    rw [h4] at h5 h6 h7 h8 h9
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h5]
      exact Prod.ext (by simp; ring) rfl
    all_goals ext1 b; simp [*]
  have h3 (z : ℂ) (hz : z.re ∈ J) : z + (ς * (s + 1) - z.im : ℝ) * I ∈ V := by
    refine ⟨by simpa using hz, ?_⟩
    have h4 : ς * (z + (ς * (s + 1) - z.im : ℝ) * I).im = s + 1 := by
      simp [← mul_assoc, hςς]
    linarith
  refine ⟨h.isOpen, fun z hz z' hz' hzz => ?_, fun z hz => ?_, fun z hz =>
    (h2 _).norm_le z (h3 z hz)⟩
  · obtain ⟨h4, h5⟩ := Prod.ext_iff.1 hzz
    have h6 (z : ℂ) (hz : z.re ∈ J) : F (z₀ z) = (t * (ς * s), (F (z₀ z)).2) := by
      have h7 := (hF (z₀ z) (by rwa [(hz₀ z).1]) (hlate z)).1
      rw [(hz₀ z).2] at h7
      exact Prod.ext (congrArg Prod.fst h7) rfl
    have h7 := h.injOn (show (z₀ z).re ∈ J by rwa [(hz₀ z).1])
      (show (z₀ z').re ∈ J by rwa [(hz₀ z').1]) ((h6 z hz).trans ((congrArg (Prod.mk _) h5).trans
        (h6 z' hz').symm))
    exact Complex.ext (by rw [← (hz₀ z).1, h7, (hz₀ z').1]) (mul_left_cancel₀ ht h4)
  · obtain ⟨N, G, J₁, hG, hzN, hN⟩ := (h2 _).exists_isComplexChart z (h3 z hz)
    exact ⟨N, G, J₁, hG, hzN, fun x hx => ⟨by simpa using (hN x hx).1.1, (hN x hx).2⟩⟩

/-- **The last places of strips** that do not move at late times. -/
theorem AreStrips.static {g : ℕ} {κ h r : ℝ} {τ : Fin g ≃ Fin g} {p : Fin g → ℂ}
    {x q q' : Fin g → Bool → ℝ} {F : Fin g → ℂ → ℝ × Y} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {B : Fin g → Set ℝ} {m c : Fin g → ℂ → ℝ} {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ}
    (hF : AreStrips he v K κ h r τ p x q q' F E B m c A A' C) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : 0 < r)
    (ht : t ≠ 0) (hς : |ς| = 1)
    (hF₀ : ∀ i, ∀ z : ℂ, z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r) → s ≤ ς * z.im →
      let z₀ : ℂ := ⟨z.re, ς * s⟩
      F i z = (t * z.im, (F i z₀).2) ∧ E i z = E i z₀ ∧ A i z = A i z₀ ∧ A' i z = A' i z₀ ∧
        C i z = C i z₀)
    (hv : ∀ i, ∀ z : ℂ, z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r) → s ≤ ς * z.im →
      ∀ᶠ y in 𝓝 (F i z), v₀ y.2 = v y.1 y.2) :
    let z₀ (z : ℂ) : ℂ := ⟨z.re, ς * s⟩
    AreStrips he (fun _ => v₀) K κ h r τ p x q q' (fun i z => (t * z.im, (F i (z₀ z)).2))
      (fun i z => E i (z₀ z)) B (fun i z => m i (z₀ z)) (fun i z => c i (z₀ z))
      (fun i z => A i (z₀ z)) (fun i z => A' i (z₀ z)) fun i z => C i (z₀ z) := by
  intro z₀
  have hςς : ς * ς = 1 := by rw [← abs_mul_abs_self, hς, one_mul]
  have hlate (z : ℂ) : s ≤ ς * (z₀ z).im := by
    change s ≤ ς * (ς * s)
    rw [← mul_assoc, hςς, one_mul]
  have hz₀ (z : ℂ) : (z.re + (ς * s : ℝ) * I : ℂ) = z₀ z := (mk_eq_add_mul_I _ _).symm
  have h0 (i : Fin g) : 1 - (1 - q' i true) + 2 * r = q' i true + 2 * r := by rw [sub_sub_cancel]
  have h1 (x : ℝ) (z : ℂ) : z₀ (x + z.im * I) = x + (z₀ 0).im * I := by
    apply Complex.ext <;> simp [z₀]
  have h2 (x : ℝ) (z : ℂ) : z₀ (1 - conj (x + z.im * I)) = 1 - conj (x + (z₀ 0).im * I) := by
    apply Complex.ext <;> simp [z₀]
  have h3 (i : Fin g) (z : ℂ) (hz : z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r)) :
      F i (z₀ z) = (t * (ς * s), (F i (z₀ z)).2) :=
    Prod.ext (congrArg Prod.fst (hF₀ i (z₀ z) hz (hlate z)).1) rfl
  refine ⟨fun i => ?_, fun i j z z' hz hz' hzz => ?_, hF.lt_place, ?_, fun i z hz =>
    ⟨rfl, (hF.left i (z₀ z) hz).2⟩, fun i z hz => ⟨rfl, (hF.right i (z₀ z) hz).2⟩⟩
  · obtain ⟨h4, h5, h6, h7⟩ := hF.isWalledStrip i
    rw [h0] at h4
    have h8 := h5.slice (s := ς * s) isOpen_univ (fun _ => mem_univ _) hK hκ hr
    simp only [hz₀] at h8
    refine ⟨?_, h8, ⟨h6.le, h6.nonpos, h6.disjoint, fun z _ => ?_, fun z _ => ?_⟩,
      ⟨h7.le, h7.nonpos, h7.disjoint, fun z _ => ?_, fun z _ => ?_⟩⟩
    · rw [h0]
      exact h4.static hK ht hς (hF₀ i) (hv i)
    · simpa only [h1] using h6.le_integral (z₀ 0) (mem_univ _)
    · simpa only [h1] using h6.log_le_integral (z₀ 0) (mem_univ _)
    · simpa only [h2] using h7.le_integral (z₀ 0) (mem_univ _)
    · simpa only [h2] using h7.log_le_integral (z₀ 0) (mem_univ _)
  · obtain ⟨h4, h5⟩ := Prod.ext_iff.1 hzz
    obtain ⟨rfl, h6⟩ := hF.eq_of_eq i j (z₀ z) (z₀ z') hz hz' ((h3 i z hz).trans
      ((congrArg (Prod.mk _) h5).trans (h3 j z' hz').symm))
    have h7 := congrArg re h6
    exact ⟨rfl, Complex.ext h7 (mul_left_cancel₀ ht h4)⟩
  · obtain ⟨M, hM⟩ := hF.exists_bound
    exact ⟨M, fun i z hz => hM i (z₀ z) hz⟩

end SeibergWitten.VortexSurface
