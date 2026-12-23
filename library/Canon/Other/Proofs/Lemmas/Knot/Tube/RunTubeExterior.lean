import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.LatticeCurve
import Canon.Other.Proofs.Lemmas.Knot.Tube.Slanted
import Canon.Other.Proofs.Lemmas.Knot.SmoothTubeIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tube.Star
import Canon.Other.Proofs.Lemmas.Knot.Tube.Uniqueness
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Narrowing

/-!
# The tube of a lattice polygon is a tube of its knot

The tube of axis-parallel runs along a lattice polygon, made thin, meets each slanted disc of a
smooth tube round the rounded polygon in a set star-shaped about the centre. So its exterior is
that of every smooth tube about a knot of the type of the polygon.

## Main results

* `Canon.RunTube.nonempty_homeomorph_knotExterior`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace

namespace Canon

open GridExterior GridPoint LatticePolygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A vector small in every coordinate is short. -/
private theorem norm_le_two_mul {e : E} {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ i, |e i| ≤ ε) :
    ‖e‖ ≤ 2 * ε := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
  have hsq : ∀ i, ‖e i‖ ^ 2 ≤ ε ^ 2 := fun i => pow_le_pow_left₀ (norm_nonneg _) (he i) 2
  nlinarith [hsq 0, hsq 1, hsq 2]

namespace IsLatticePolygon

variable {L : List (ℤ × ℤ × ℤ)} (h : IsLatticePolygon L) {δ : ℝ}
include h

/-- A vector small in every coordinate has small product with a step. -/
private theorem abs_inner_edge_le {e : E} {ε : ℝ} (he : ∀ i, |e i| ≤ ε) (k : ℤ) :
    |⟪e, edge L k⟫| ≤ ε := by
  obtain ⟨a, u, hu, -, hd⟩ := h.exists_edge k
  have hu' : |(u : ℝ)| = 1 := by exact_mod_cast hu
  simp only [PiLp.inner_apply, hd, RCLike.inner_apply, conj_trivial]
  fin_cases a <;> simp [abs_mul, hu', he]

/-- A vector which is small along a step and off it is small in every coordinate. -/
private theorem abs_le_of_along {Y e : E} {ε μ : ℝ} {k : ℤ} (he : ∀ i, |e i| ≤ ε)
    (hY : Y = e + μ • edge L k) (hk : |⟪Y, edge L k⟫| ≤ ε) (i : Fin 3) : |Y i| ≤ ε := by
  obtain ⟨a, u, hu, -, hd⟩ := h.exists_edge k
  have hu' : |(u : ℝ)| = 1 := by exact_mod_cast hu
  rcases eq_or_ne i a with rfl | hi
  · simp only [PiLp.inner_apply, hd, RCLike.inner_apply, conj_trivial] at hk
    fin_cases i <;> simpa [Fin.sum_univ_three, abs_mul, hu'] using hk
  · rw [hY, PiLp.add_apply, PiLp.smul_apply, hd, if_neg hi, smul_zero, add_zero]
    exact he i

variable (hδ : 0 < δ) (hδn : δ * L.length ≤ 1 / 16)
include hδ hδn

/-- Along a time interval spent near a point the slices advance past it. -/
private theorem slices_advance {y : E} {a b r : ℝ} (hab : a ≤ b)
    (hy : ∀ τ ∈ Icc a b, ‖y - roundedCurve L δ τ‖ ≤ r) :
    ⟪y - roundedCurve L δ b, slantNormal L b⟫ - ⟪y - roundedCurve L δ a, slantNormal L a⟫ ≤
      -(1 - 5 * r) * (b - a) := by
  have hd : ∀ τ, HasDerivAt (fun τ => ⟪y - roundedCurve L δ τ, slantNormal L τ⟫)
      (⟪y - roundedCurve L δ τ, deriv (slantNormal L) τ⟫ +
        ⟪-deriv (roundedCurve L δ) τ, slantNormal L τ⟫) τ := fun τ =>
    ((h.norm_deriv_roundedCurve_le hδ hδn τ).1.hasDerivAt.const_sub y).inner ℝ
      ((contDiff_slantNormal.differentiable (by simp)) τ).hasDerivAt
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun τ _ => (hd τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hd τ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_) a
    (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  rw [(hd τ).deriv, inner_neg_left]
  nlinarith [h.one_le_inner_deriv hδ hδn τ, real_inner_le_norm (y - roundedCurve L δ τ)
    (deriv (slantNormal L) τ), hy τ (interior_subset hτ), h.norm_deriv_slantNormal_le τ,
    norm_nonneg (y - roundedCurve L δ τ), norm_nonneg (deriv (slantNormal L) τ)]

/-- The rounded curve moves no faster than time. -/
private theorem norm_sub_le (s t : ℝ) :
    ‖roundedCurve L δ s - roundedCurve L δ t‖ ≤ |s - t| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (h.norm_deriv_roundedCurve_le hδ hδn x).1)
    (fun x _ => (h.norm_deriv_roundedCurve_le hδ hδn x).2) (mem_univ t) (mem_univ s)

/-- A point is in at most one slice near it. -/
private theorem slice_unique (hδ' : δ * L.length ≤ 1 / 4096) {y : E} {s t : ℝ}
    (hs : ‖y - roundedCurve L δ s‖ < 1 / 32) (ht : ‖y - roundedCurve L δ t‖ < 1 / 32)
    (es : ⟪y - roundedCurve L δ s, slantNormal L s⟫ = 0)
    (et : ⟪y - roundedCurve L δ t, slantNormal L t⟫ = 0)
    (hC : ∀ (x : ℝ) (m : ℤ), roundedCurve L δ (x + m * L.length) = roundedCurve L δ x) :
    ∃ m : ℤ, t = s + m * L.length := by
  have hd : ‖polygonPoint L s - polygonPoint L t‖ ≤ 7 / 100 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (polygonPoint L s) (roundedCurve L δ s)
        (polygonPoint L t), norm_sub_le_norm_sub_add_norm_sub (roundedCurve L δ s)
        (roundedCurve L δ t) (polygonPoint L t), norm_sub_le_norm_sub_add_norm_sub
        (roundedCurve L δ s) y (roundedCurve L δ t), h.norm_roundedCurve_sub_le hδ hδn s,
      h.norm_roundedCurve_sub_le hδ hδn t, norm_sub_rev (polygonPoint L s) (roundedCurve L δ s),
      norm_sub_rev (roundedCurve L δ s) y]
  obtain ⟨m, hm⟩ := h.near_time (by norm_num) hd
  rw [← hC t m] at ht et
  rw [← slantNormal_add_mul t m] at et
  set t' := t + (m : ℝ) * L.length
  have hnear : ∀ τ, |τ - s| ≤ |t' - s| → ‖y - roundedCurve L δ τ‖ ≤ 3 / 16 := fun τ hτ => by
    linarith [norm_sub_le_norm_sub_add_norm_sub y (roundedCurve L δ s) (roundedCurve L δ τ),
      h.norm_sub_le hδ hδn s τ, abs_sub_comm s τ]
  have : t' = s := by
    rcases le_total s t' with hle | hle
    · have := h.slices_advance hδ hδn hle fun τ hτ => hnear τ (by
        rw [abs_of_nonneg (sub_nonneg.2 hτ.1), abs_of_nonneg (sub_nonneg.2 hle)]; linarith [hτ.2])
      linarith
    · have := h.slices_advance hδ hδn hle fun τ hτ => hnear τ (by
        rw [abs_of_nonpos (sub_nonpos.2 hτ.2), abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hτ.1])
      linarith
  exact ⟨-m, by simp only [t'] at this; push_cast; linarith⟩

/-- A point very near the polygon is in a slice near it. -/
private theorem exists_slice (hδ' : δ * L.length ≤ 1 / 4096) {y : E} {s : ℝ}
    (hy : ∀ i, |y i - polygonPoint L s i| ≤ 1 / 1024) :
    ∃ τ, ‖y - roundedCurve L δ τ‖ < 1 / 32 ∧
      ⟪y - roundedCurve L δ τ, slantNormal L τ⟫ = 0 := by
  have h1 : ‖y - polygonPoint L s‖ ≤ 2 * (1 / 1024) :=
    norm_le_two_mul (by norm_num) fun i => by simpa using hy i
  have h2 : ‖y - roundedCurve L δ s‖ ≤ 1 / 384 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub y (polygonPoint L s) (roundedCurve L δ s),
      h.norm_roundedCurve_sub_le hδ hδn s, norm_sub_rev (polygonPoint L s) (roundedCurve L δ s)]
  have hnear : ∀ τ, |τ - s| ≤ 1 / 64 → ‖y - roundedCurve L δ τ‖ ≤ 1 / 384 + 1 / 64 := fun τ hτ => by
    linarith [norm_sub_le_norm_sub_add_norm_sub y (roundedCurve L δ s) (roundedCurve L δ τ),
      h.norm_sub_le hδ hδn s τ, abs_sub_comm s τ]
  set φ := fun τ => ⟪y - roundedCurve L δ τ, slantNormal L τ⟫
  have hup : φ (s + 1 / 64) - φ s ≤ -(1 - 5 * (1 / 384 + 1 / 64)) * (s + 1 / 64 - s) :=
    h.slices_advance hδ hδn (by norm_num) fun τ hτ =>
      hnear τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hdown : φ s - φ (s - 1 / 64) ≤ -(1 - 5 * (1 / 384 + 1 / 64)) * (s - (s - 1 / 64)) :=
    h.slices_advance hδ hδn (by norm_num) fun τ hτ =>
      hnear τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hs : |φ s| ≤ 1 / 128 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [h.norm_slantNormal_le s, norm_nonneg (slantNormal L s),
      norm_nonneg (y - roundedCurve L δ s)]
  rw [abs_le] at hs
  have hhi : φ (s + 1 / 64) ≤ 0 := by linarith
  have hlo : 0 ≤ φ (s - 1 / 64) := by linarith
  have hc : Continuous φ :=
    (continuous_const.sub (Differentiable.continuous fun u =>
      (h.norm_deriv_roundedCurve_le hδ hδn u).1)).inner contDiff_slantNormal.continuous
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' (by linarith) hc.continuousOn ⟨hhi, hlo⟩
  exact ⟨τ, (hnear τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).trans_lt (by norm_num),
    hτ0⟩

/-- In a slice the points very near the polygon are very near the step of the centre. -/
private theorem exists_near_in_step (hδ' : δ * L.length ≤ 1 / 4096) {y : E} {s s₀ : ℝ}
    (hy : ∀ i, |y i - polygonPoint L s₀ i| ≤ 1 / 1024) (hs : ‖y - roundedCurve L δ s‖ < 1 / 32)
    (es : ⟪y - roundedCurve L δ s, slantNormal L s⟫ = 0) :
    ∃ q ∈ segment ℝ (vertex L ⌊s⌋) (vertex L (⌊s⌋ + 1)), ∀ i, |y i - q i| ≤ 1 / 1024 := by
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, vertex L ⌊s⌋ + r • edge L ⌊s⌋ ∈
      segment ℝ (vertex L ⌊s⌋) (vertex L (⌊s⌋ + 1)) := fun r hr => by
    rw [segment_eq_image']
    exact ⟨r, hr, rfl⟩
  have hd : ‖polygonPoint L s - polygonPoint L s₀‖ ≤ 1 / 25 := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (polygonPoint L s) (roundedCurve L δ s)
        (polygonPoint L s₀), norm_sub_le_norm_sub_add_norm_sub (roundedCurve L δ s) y
        (polygonPoint L s₀), h.norm_roundedCurve_sub_le hδ hδn s,
      norm_le_two_mul (e := y - polygonPoint L s₀) (by norm_num : (0 : ℝ) ≤ 1 / 1024)
        (fun i => by simpa using hy i),
      norm_sub_rev (polygonPoint L s) (roundedCurve L δ s), norm_sub_rev (roundedCurve L δ s) y]
  obtain ⟨m, hm⟩ := h.near_time (by norm_num) hd
  rw [← polygonPoint_add_mul s₀ m] at hy
  set t := s₀ + (m : ℝ) * L.length
  obtain ⟨hm1, hm2⟩ := abs_le.1 hm
  set k := ⌊s⌋
  have hk0 := Int.fract_nonneg s
  have hk1 := Int.fract_lt_one s
  have hks : s = k + Int.fract s := (Int.floor_add_fract s).symm
  set e : E := y - polygonPoint L t with he
  have he' : ∀ i, |e i| ≤ 1 / 1024 := fun i => by simpa [he] using hy i
  have perp : ∀ (j : ℤ) (x : ℝ), |x| ≤ 1 / 4 → s = j + x →
      ⟪y - vertex L j, edge L (j - 1)⟫ + ⟪y - vertex L j, edge L j⟫ =
        x * (1 + ⟪edge L (j - 1), edge L j⟫) := fun j x hx hj => by
    rw [← inner_add_right, ← slantNormal_corner j hx, ← h.inner_roundedCurve_sub_vertex hδ hδn j hx,
      ← sub_eq_zero, ← inner_sub_left, sub_sub_sub_cancel_right, ← hj]
    exact es
  rcases lt_or_ge t k with ht | ht
  · -- the near point is on the step before
    have hx : |Int.fract s| ≤ 1 / 4 := by rw [abs_of_nonneg hk0]; linarith
    have hP := perp k _ hx hks
    refine ⟨vertex L k, left_mem_segment ℝ _ _, fun i => ?_⟩
    have hY : y - vertex L k = e + (t - k) • edge L (k - 1) := by
      rw [he, show polygonPoint L t = vertex L (k - 1) + (t - k + 1) • edge L (k - 1) by
        rw [show t = ((k - 1 : ℤ) : ℝ) + (t - k + 1) by push_cast; ring,
          polygonPoint_intCast_add _ ⟨by linarith, by linarith⟩]
        congr 2; push_cast; ring,
        show vertex L k = vertex L (k - 1) + edge L (k - 1) by
          rw [edge, sub_add_cancel, add_sub_cancel]]
      module
    refine h.abs_le_of_along he' hY (abs_le.2 ?_) i
    obtain ⟨ha1, ha2⟩ := abs_le.1 (h.abs_inner_edge_le he' (k - 1))
    obtain ⟨hb1, hb2⟩ := abs_le.1 (h.abs_inner_edge_le he' k)
    rw [hY] at hP ⊢
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.norm_edge,
      one_pow, mul_one] at hP ⊢
    rcases h.inner_edge_succ k with c0 | ⟨c1, hEq⟩
    · rw [c0] at hP
      constructor <;> linarith
    · rw [c1, ← hEq] at hP
      constructor <;> linarith
  rcases lt_or_ge t (k + 1) with ht' | ht'
  · refine ⟨_, hseg (t - k) ⟨by linarith, by linarith⟩, fun i => ?_⟩
    rw [← polygonPoint_intCast_add k ⟨by linarith, by linarith⟩, add_sub_cancel]
    exact hy i
  · -- the near point is on the step after
    have hx : |Int.fract s - 1| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    have hP := perp (k + 1) _ hx (by push_cast; linarith)
    rw [add_sub_cancel_right] at hP
    refine ⟨vertex L (k + 1), right_mem_segment ℝ _ _, fun i => ?_⟩
    have hY : y - vertex L (k + 1) = e + (t - (k + 1)) • edge L (k + 1) := by
      rw [he, show polygonPoint L t = vertex L (k + 1) + (t - (k + 1)) • edge L (k + 1) by
        rw [show t = ((k + 1 : ℤ) : ℝ) + (t - (k + 1)) by push_cast; ring,
          polygonPoint_intCast_add _ ⟨by linarith, by linarith⟩]
        congr 2; push_cast; ring]
      module
    refine h.abs_le_of_along he' hY (abs_le.2 ?_) i
    obtain ⟨ha1, ha2⟩ := abs_le.1 (h.abs_inner_edge_le he' k)
    obtain ⟨hb1, hb2⟩ := abs_le.1 (h.abs_inner_edge_le he' (k + 1))
    rw [hY] at hP ⊢
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.norm_edge,
      one_pow, mul_one, real_inner_comm (edge L k) (edge L (k + 1))] at hP ⊢
    have hc := h.inner_edge_succ (k + 1)
    rw [add_sub_cancel_right] at hc
    rcases hc with c0 | ⟨c1, hEq⟩
    · rw [c0] at hP
      constructor <;> linarith
    · rw [c1, hEq] at hP
      constructor <;> linarith

end IsLatticePolygon

namespace RunTube

/-- The exterior of the tube of axis-parallel runs along a lattice polygon is the exterior of
every smooth tube about a knot of the type of the polygon. -/
theorem nonempty_homeomorph_knotExterior {R : List Run} {L : List (ℤ × ℤ × ℤ)}
    (hR : ∀ r ∈ R, IsAxisParallel r) (hL : IsLatticePolygon L)
    (hp : Polygon.IsEmbedded L.length fun k => latticePoint (coord (point L k)))
    (hbody : body R = ⋃ k ∈ Finset.range L.length,
      segment ℝ (latticePoint (coord (point L k))) (latticePoint (coord (point L (k + 1)))))
    (K : Knot) (hK : K.type = Polygon.type _ hp) {τ : SolidTorus → SphereThree}
    (hs : IsSmoothTube τ) (hc : tubeCore τ = K.1.sphereImage) :
    Nonempty (knotExterior τ ≃ₜ exterior R) := by
  have hn : (0 : ℝ) < L.length := by exact_mod_cast hL.length_pos
  obtain ⟨δ₀, hδ₀, hsm⟩ :=
    Polygon.exists_knot_type hp (Polygon.isTimed_uniformTime hp.pos hp.closed)
  set δ := min (δ₀ / 2) (1 / (4096 * L.length)) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  have hδ' : δ * L.length ≤ 1 / 4096 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le).trans_eq ?_
    field_simp
  have hδn : δ * L.length ≤ 1 / 16 := hδ'.trans (by norm_num)
  obtain ⟨K₀, hK₀, hK₀t⟩ :=
    hsm δ ⟨hδ, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩
  set C := roundedCurve L δ with hCdef
  have hCK : ∀ s, C s = K₀.curve (s / L.length) := fun s => (congrFun hK₀ _).symm
  have hCper : ∀ (s : ℝ) (m : ℤ), C (s + m * L.length) = C s := fun s m => by
    rw [hCK, hCK, add_div, mul_div_cancel_right₀ _ hn.ne']
    exact (K₀.periodic_curve.int_mul m (s / L.length)).symm.trans (by rw [mul_one]) |>.symm
  have hCd : ContDiff ℝ ∞ C := by
    rw [funext hCK]; exact K₀.contDiff_curve.comp (contDiff_id.div_const _)
  obtain ⟨f, hf, hfs, hf0, hfr, hfd⟩ := exists_slantedTube (T := L.length) (R := 1 / 32) hn
    (by norm_num) hCd contDiff_slantNormal (fun s => by simpa using hCper s 1)
    (fun s => by simpa using slantNormal_add_mul (L := L) s 1) (v := !₂[1, 1, 1])
    hL.diagonal_ne_smul (fun y s hy => by
      have h5 := hL.norm_deriv_slantNormal_le s
      nlinarith [hL.one_le_inner_deriv hδ hδn s, real_inner_le_norm (y - C s)
        (deriv (slantNormal L) s), norm_nonneg (y - C s),
        norm_nonneg (deriv (slantNormal L) s)])
    fun y s t hs ht es et => hL.slice_unique hδ hδn hδ' hs ht es et hCper
  -- the polygon
  have hseg : ∀ k : ℤ, segment ℝ (vertex L k) (vertex L (k + 1)) ⊆ body R := fun k x hx => by
    rw [hbody]
    refine mem_iUnion₂.2 ⟨(k % L.length).toNat, Finset.mem_range.2 ?_, ?_⟩
    · have := Int.emod_lt_of_pos k (show (0 : ℤ) < L.length by exact_mod_cast hL.length_pos)
      have := hL.length_pos
      omega
    · have hk : k = ((k % L.length).toNat : ℤ) + k / L.length * L.length := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.2 hL.length_pos.ne')),
          Int.emod_add_ediv_mul]
      rw [hk, vertex_add_mul, add_right_comm, vertex_add_mul, ← Nat.cast_add_one,
        vertex_natCast, vertex_natCast] at hx
      exact hx
  have hpt : ∀ q ∈ body R, ∃ s, polygonPoint L s = q := fun q hq => by
    rw [hbody] at hq
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hq
    rw [segment_eq_image'] at hk
    obtain ⟨r, hr, rfl⟩ := hk
    refine ⟨(k : ℤ) + r, ?_⟩
    rw [polygonPoint_intCast_add _ hr, edge, ← Nat.cast_add_one, vertex_natCast, vertex_natCast]
  have hbc : IsCompact (body R) := by
    simp only [hbody, segment_eq_image']
    exact (Finset.range L.length).isCompact_biUnion fun k _ =>
      isCompact_Icc.image (by fun_prop)
  -- the thin open and closed tubes in the coordinates of the slanted tube
  set U : Set E := {x | ∃ q ∈ body R, ∀ i, |x i - q i| < 1 / 1024}
  set A : Set E := {x | ∃ q ∈ body R, ∀ i, |x i - q i| ≤ 1 / 1024}
  have hA : IsCompact A := by
    let B : Set E := {e | ∀ i, |e i| ≤ 1 / 1024}
    have hB : IsCompact B := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 (2 * (1 / 1024))) ?_
        fun e he => mem_closedBall_zero_iff.2 (norm_le_two_mul (by norm_num) he)
      simp only [B, ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const
    have : A = (fun p : E × E => p.1 + p.2) '' (body R ×ˢ B) := by
      ext x
      refine ⟨fun ⟨q, hq, hx⟩ => ⟨(q, x - q), ⟨hq, fun i => by simpa using hx i⟩, by simp⟩, ?_⟩
      rintro ⟨⟨q, e⟩, ⟨hq, he⟩, rfl⟩
      exact ⟨q, hq, fun i => by simpa using he i⟩
    rw [this]
    exact (hbc.prod hB).image continuous_add
  have hU : IsOpen U := by
    have : U = ⋃ q ∈ body R, ⋂ i, {x : E | |x i - q i| < 1 / 1024} := by
      ext x; simp only [U, mem_ofPred_eq, mem_iUnion₂, mem_iInter]; aesop
    rw [this]
    exact isOpen_biUnion fun q _ => isOpen_iInter_of_finite fun i => isOpen_lt
      (continuous_abs.comp ((PiLp.continuous_apply 2 _ i).sub continuous_const)) continuous_const
  have hUA : U ⊆ A := fun x ⟨q, hq, hx⟩ => ⟨q, hq, fun i => (hx i).le⟩
  have hAf : A ⊆ range f := fun y ⟨q, hq, hy⟩ => by
    obtain ⟨s, rfl⟩ := hpt q hq
    obtain ⟨t, ht, et⟩ := hL.exists_slice hδ hδn hδ' hy
    exact hfr y t ht et
  have hcentre : ∀ s i, |C s i - polygonPoint L s i| ≤ 1 / 2048 := fun s i => by
    have := (PiLp.norm_apply_le (C s - polygonPoint L s) i).trans
      (hL.norm_roundedCurve_sub_le hδ hδn s)
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    linarith
  have hfloor : ∀ s, polygonPoint L s ∈ segment ℝ (vertex L ⌊s⌋) (vertex L (⌊s⌋ + 1)) := fun s => by
    rw [segment_eq_image']
    exact ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩
  obtain ⟨e₁⟩ := nonempty_homeomorph_knotExterior_of_starShaped hf (U := f ⁻¹' U) (A := f ⁻¹' A)
    (hU.preimage hf.continuous) (hf.isEmbedding.isCompact_preimage_iff hAf |>.2 hA)
    (preimage_mono hUA) (fun z => by
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
        ⟨(z : ℂ).arg / (2 * π), by simp [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]⟩
      rw [mem_preimage, hf0]
      exact ⟨_, hseg _ (hfloor (L.length * t)), fun i =>
        (hcentre (L.length * t) i).trans_lt (by norm_num)⟩)
    (fun p hp r hr => by
      obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = p.1 :=
        ⟨(p.1 : ℂ).arg / (2 * π), by simp [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]⟩
      obtain ⟨hR', hi, hray⟩ := hfd t p.2
      obtain ⟨l, hl, el⟩ := hray r hr
      rw [mem_preimage, ← Prod.mk.eta (p := p), ← ht] at hp
      obtain ⟨q₀, hq₀, hy⟩ := hp
      obtain ⟨s₀, rfl⟩ := hpt q₀ hq₀
      obtain ⟨q, hq, hyq⟩ := hL.exists_near_in_step hδ hδn hδ' hy hR' hi
      rw [mem_preimage, ← ht, el]
      refine ⟨(1 - l) • polygonPoint L (L.length * t) + l • q,
        hseg _ ((convex_segment _ _) (hfloor _) hq (by linarith [hl.2]) hl.1 (by ring)),
        fun i => ?_⟩
      have h1 := abs_le.1 (hcentre (L.length * t) i)
      have h2 := abs_le.1 (hyq i)
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1 h2 ⊢
      rw [abs_lt]
      constructor <;> nlinarith [hl.1, hl.2])
  rw [image_preimage_eq_of_subset (hUA.trans hAf)] at e₁
  obtain ⟨H, hH⟩ := exists_homeomorph_narrow hR (ε := 1 / 1024) (by norm_num) (by norm_num)
  let e₂ : exterior R ≃ₜ ((toSphereThree '' U)ᶜ : Set SphereThree) :=
    (H.image (exterior R)).trans (Homeomorph.setCongr hH)
  -- the knot
  set τ₀ : SolidTorus → SphereThree := fun p => toSphereThree (f (p.1, p.2))
  have hcore₀ : tubeCore τ₀ = K₀.1.sphereImage := by
    have hr : range (fun z => f (z, (0 : ℂ))) = range K₀.curve := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨(z : ℂ).arg / (2 * π), ?_⟩
        have e := hf0 ((z : ℂ).arg / (2 * π))
        rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg, hCK,
          mul_div_cancel_left₀ _ hn.ne'] at e
        exact e.symm
      · rintro ⟨t, rfl⟩
        refine ⟨Circle.exp (2 * π * t), ?_⟩
        show f _ = _
        rw [hf0, hCK, mul_div_cancel_left₀ _ hn.ne']
    have : Nonempty (Fin K₀.1.numComponents) := ⟨⟨0, Nat.one_pos.trans_eq K₀.2.symm⟩⟩
    rw [Link.sphereImage, Link.image]
    simp only [Knot.curve_apply, iUnion_const, ← hr, ← range_comp]
    simp [τ₀, tubeCore, SolidTorus.core, Function.comp_def]
  obtain ⟨g, -, hg⟩ :=
    (Knot.type_eq_iff.1 (hK₀t.trans hK.symm)).isIsotopicUnoriented.exists_diffeomorph
  have hcore₁ : tubeCore τ = tubeCore (g.toHomeomorph ∘ τ₀) := by
    rw [hc, ← hg, ← hcore₀, tubeCore_homeomorph_comp]
    rfl
  have hfs₀ : IsSmoothTube (g ∘ τ₀) := IsSmoothTube.diffeomorph_comp hfs g
  obtain ⟨f', hf', -, -, hfτ'⟩ := hfs
  obtain ⟨e₃, -⟩ := IsTube.exists_exteriorHomeomorph ⟨f', hf', hfτ'⟩ g.toHomeomorph
  obtain ⟨e₄⟩ := nonempty_homeomorph_knotExterior_of_smooth
    hfs₀ hs hcore₁
  exact ⟨e₄.symm.trans (e₃.symm.trans (e₁.trans e₂.symm))⟩

end RunTube

end Canon

end
