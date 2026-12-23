import Canon.Lemmas.SurfaceSubgroups.Model.Nearness
import Canon.Lemmas.SurfaceSubgroups.Model.Stabilizer
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.EndPoint

/-!
# Developing glued pants along the plane model

Every frame of the plane is within a bounded distance of a position on a translate of a half cuff
under the model group; the frame changes of glued pants then develop it into a frame of space.
When nearby positions have nearby changes this is a nearly isometric frame map, equivariant under
the stabiliser of the base foot, which moves every frame into a bounded set.

## Main results

* `SurfaceSubgroups.GluedPants.exists_chart`: a position near each frame of the plane.
* `SurfaceSubgroups.GluedPants.signNear_chartFrame`: nearby frames develop nearly isometrically.
* `SurfaceSubgroups.GluedPants.exists_development`: the frame map, the representation of the
  stabiliser of a foot and the cocompactness bound.
* `SurfaceSubgroups.GluedPants.exists_development_of_isGood`: the same for good glued pants, with
  the finiteness of the bounded part of the stabiliser.
-/

open scoped MatrixGroups Matrix.Norms.Frobenius
open Matrix UpperHalfPlane Hyperbolic.GoodPants

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (complexify realTranslation size SignNear IsNearlyFrameMap)

/-- The axis starts at `I`. -/
theorem axisPoint_zero : axisPoint 0 = UpperHalfPlane.I :=
  UpperHalfPlane.ext_re_im (by simp) (by simp)

/-- The distance of two positions on two lines bounded by the frame between them. -/
theorem dist_axisPoint_le (g : SL(2, ℝ)) (a b : ℝ) :
    dist (axisPoint a) (g • axisPoint b) ≤
      size (realTranslation (-a) * g * realTranslation b) ^ 2 / 2 := by
  rw [← dist_smul (realTranslation (-a)) (axisPoint a), ← mul_smul,
    realTranslation_smul_axisPoint, neg_add_cancel,
    show axisPoint b = realTranslation b • axisPoint 0 by
      rw [realTranslation_smul_axisPoint, add_zero],
    ← mul_smul, size_sq_eq_cosh_dist, mul_div_cancel_left₀ _ two_ne_zero]
  exact ((Real.self_le_sinh_iff.2 dist_nonneg).trans (Real.sinh_lt_cosh _).le)

/-- A short move along the normal followed by a rotation is bounded. -/
theorem size_normalMove_mul_le {t : ℝ} (ht : |t| ≤ 1) {k : SL(2, ℝ)}
    (hk : k • UpperHalfPlane.I = UpperHalfPlane.I) : size (normalMove t * k) ≤ 3 := by
  have h2 : size k ^ 2 = 2 := by
    have := size_sq_eq_cosh_dist k
    rw [axisPoint_zero, hk, dist_self, Real.cosh_zero] at this
    linarith
  have h1 : size (normalMove t) ^ 2 = 2 * Real.cosh t := by
    rw [NearlyFuchsian.size_sq]
    have e := Real.cosh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at e
    simp [Real.norm_eq_abs, sq_abs]
    linarith
  have h3 : Real.cosh t ≤ 2 := by
    refine (Real.cosh_le_cosh.2 (show |t| ≤ |(1 : ℝ)| by simpa using ht)).trans ?_
    rw [Real.cosh_eq]
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith [Real.exp_one_lt_d9]
  refine (NearlyFuchsian.size_mul_le _ _).trans (nonneg_le_nonneg_of_sq_le_sq (by norm_num) ?_)
  nlinarith

namespace GluedPants

variable {Γ : Subgroup SL(2, ℂ)} (S : GluedPants Γ) {R : ℝ}

/-- Every frame of the plane is at bounded distance from a position on a translated half cuff. -/
theorem exists_chart (hR : 20 ≤ R) (m : SL(2, ℝ)) :
    ∃ δ ∈ S.modelGroup R, ∃ (g : SL(2, ℝ)) (p : ℝ),
      toPSL g = δ.1 ∧ |p| ≤ R ∧ size ((g * realTranslation p)⁻¹ * m) ≤ 3 := by
  obtain ⟨M, hM, x, hx, t, ht, hz⟩ := exists_moves_eq hR (m • UpperHalfPlane.I)
  obtain ⟨δ, hδ, h1⟩ := S.toPSL_mem_map_fst R hM
  refine ⟨δ, hδ, M, x, h1.symm, abs_le.2 ⟨hx.1, hx.2.trans (by linarith)⟩, ?_⟩
  have hk : ((M * realTranslation x * normalMove t)⁻¹ * m) • UpperHalfPlane.I =
      UpperHalfPlane.I := by rw [mul_smul, hz, inv_smul_smul]
  rw [show (M * realTranslation x)⁻¹ * m =
    normalMove t * ((M * realTranslation x * normalMove t)⁻¹ * m) by group]
  exact size_normalMove_mul_le ht hk

/-- The frame of space over a frame `m` of the plane, read from the position `p` on the half cuff
`g`, whose frame change from the base frame `F` is `M`. -/
def chartFrame (F M : SL(2, ℂ)) (g : SL(2, ℝ)) (p : ℝ) (m : SL(2, ℝ)) : SL(2, ℂ) :=
  F * M * axisShift p * complexify ((g * realTranslation p)⁻¹ * m)

/-- Moving a chart by a move moves its frame. -/
theorem chartFrame_mul (F K M : SL(2, ℂ)) (k g : SL(2, ℝ)) (p : ℝ) (m : SL(2, ℝ)) :
    chartFrame F (K * M) (k * g) p (k * m) = F * K * F⁻¹ * chartFrame F M g p m := by
  rw [chartFrame, chartFrame, show (k * g * realTranslation p)⁻¹ * (k * m) =
    (g * realTranslation p)⁻¹ * m by group]
  group

/-- Frames of the plane at distance at most ten develop nearly isometrically, when short segments
between positions have nearly the frame changes of the model. -/
theorem signNear_chartFrame {η : ℝ}
    (hnear : ∀ δ ∈ S.modelGroup R, ∀ (x : S.Foot) (g : SL(2, ℝ)) (M : SL(2, ℂ)),
      toPSL g = δ.1 → toPSL M = δ.change x → ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      dist (axisPoint a) (g • axisPoint b) ≤ 4050 →
      SignNear (axisShift (-a) * M * axisShift b)
        (complexify (realTranslation (-a) * g * realTranslation b)) η)
    (F : SL(2, ℂ)) {x : S.Foot} {δ δ' : Moves S.Foot} (hδ : δ ∈ S.modelGroup R)
    (hδ' : δ' ∈ S.modelGroup R) {g g' : SL(2, ℝ)} (hg : toPSL g = δ.1) (hg' : toPSL g' = δ'.1)
    {M M' : SL(2, ℂ)} (hM : toPSL M = δ.change x) (hM' : toPSL M' = δ'.change x)
    {p p' : ℝ} (hp : |p| ≤ R) (hp' : |p'| ≤ R) {m m' : SL(2, ℝ)}
    (hu : size ((g * realTranslation p)⁻¹ * m) ≤ 3)
    (hu' : size ((g' * realTranslation p')⁻¹ * m') ≤ 3) (hmm : size (m⁻¹ * m') ≤ 10) :
    SignNear ((chartFrame F M g p m)⁻¹ * chartFrame F M' g' p' m')
      (complexify (m⁻¹ * m')) (9 * η) := by
  have hs : ∀ u : SL(2, ℝ), 0 ≤ size u := fun u => NearlyFuchsian.size_nonneg u
  set u := (g * realTranslation p)⁻¹ * m with hudef
  set u' := (g' * realTranslation p')⁻¹ * m' with hudef'
  have hX : realTranslation (-p) * (g⁻¹ * g') * realTranslation p' = u * (m⁻¹ * m') * u'⁻¹ := by
    rw [hudef, hudef', NearlyFuchsian.realTranslation_neg]; group
  have hd : dist (axisPoint p) ((g⁻¹ * g') • axisPoint p') ≤ 4050 := by
    refine (dist_axisPoint_le _ _ _).trans ?_
    have h90 : size (u * (m⁻¹ * m') * u'⁻¹) ≤ 3 * 10 * 3 := by
      refine (NearlyFuchsian.size_mul_le _ _).trans ?_
      rw [NearlyFuchsian.size_inv]
      exact mul_le_mul ((NearlyFuchsian.size_mul_le _ _).trans
        (mul_le_mul hu hmm (hs _) (by norm_num))) hu' (hs _) (by norm_num)
    rw [hX]
    nlinarith [hs (u * (m⁻¹ * m') * u'⁻¹)]
  have hε : δ⁻¹ * δ' ∈ S.modelGroup R := mul_mem (inv_mem hδ) hδ'
  have h1 : toPSL (g⁻¹ * g') = (δ⁻¹ * δ').1 := by
    rw [Prod.fst_mul, Prod.fst_inv, ← hg, ← hg']; rfl
  have h2 : toPSL (M⁻¹ * M') = (δ⁻¹ * δ').change (δ.next x) := by
    have e := Moves.change_mul δ (δ⁻¹ * δ') x
    rw [mul_inv_cancel_left, ← hM, ← hM'] at e
    rw [eq_comm, ← eq_inv_mul_iff_mul_eq] at e
    rw [e]; rfl
  have key := ((hnear _ hε (δ.next x) _ _ h1 h2 p p' hp hp' hd).mul_left
    (complexify u)⁻¹).mul_right (complexify u')
  rw [hX] at key
  have hη : 0 ≤ η := (hnear _ hε (δ.next x) _ _ h1 h2 p p' hp hp' hd).nonneg
  have e1 : axisShift (-(p : ℂ)) = (axisShift (p : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← axisShift_add, neg_add_cancel, axisShift_zero])
  have e2 : (chartFrame F M g p m)⁻¹ * chartFrame F M' g' p' m' =
      (complexify u)⁻¹ * (axisShift (-p) * (M⁻¹ * M') * axisShift p') * complexify u' := by
    rw [chartFrame, chartFrame, ← hudef, ← hudef', e1]; group
  have e3 : (complexify u)⁻¹ * complexify (u * (m⁻¹ * m') * u'⁻¹) * complexify u' =
      complexify (m⁻¹ * m') := by
    simp only [map_mul, map_inv]; group
  rw [e2, ← e3]
  refine key.mono ?_
  rw [NearlyFuchsian.size_inv, NearlyFuchsian.size_complexify, NearlyFuchsian.size_complexify]
  calc size u * η * size u' ≤ 3 * η * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hu hη) hu' (hs _) (by positivity)
    _ = 9 * η := by ring

/-- A foot of the model that is fixed gives an element of the group. -/
theorem conj_change_mem {δ : Moves S.Foot} (hδ : δ ∈ S.modelGroup R) {x : S.Foot}
    (hx : δ.next x = x) {M : SL(2, ℂ)} (hM : toPSL M = δ.change x) :
    S.footFrame x * M * (S.footFrame x)⁻¹ ∈ Γ := by
  have h := Γ.inv_mem (S.frame_mul_inv_mem R hδ x hM)
  rw [hx] at h
  convert h using 1
  group

/-- The real matrices of the stabiliser of a foot in the model group. -/
def stabiliserSet (R : ℝ) (x : S.Foot) : Set SL(2, ℝ) :=
  {k | ∃ δ ∈ S.footStabilizer R x, toPSL k = δ.1}

/-- The bounded parts of the stabiliser are finite. -/
theorem finite_stabiliserSet_bounded (hR : 20 ≤ R) (hhex : S.ClosesUp) (x : S.Foot) (B : ℝ) :
    {k ∈ S.stabiliserSet R x | size k ≤ B}.Finite := by
  set E := {k : SL(2, ℝ) | ∃ δ ∈ S.modelGroup R, toPSL k = δ.1 ∧
    dist (axisPoint 0) (k • axisPoint 0) ≤ 1}
  have hE : E.Finite := by
    refine (((S.finite_setOf_dist_le hR hhex).image Prod.fst).biUnion (t := fun q =>
      toPSL ⁻¹' {q}) fun q _ => ?_).subset fun k ⟨δ, hδ, hk, hd⟩ =>
        Set.mem_biUnion ⟨δ, ⟨hδ, k, hk, hd⟩, rfl⟩ hk
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (Set.toFinite {g, -g}).subset fun h hh => toPSL_eq_iff.1 hh
  obtain ⟨t, -, ht, hcover⟩ := (isCompact_closedBall (axisPoint 0) (B ^ 2 / 2)).finite_cover_balls
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine (ht.biUnion (t := fun c => {k ∈ S.stabiliserSet R x |
    dist (k • axisPoint 0) c < 1 / 2}) fun c _ => ?_).subset fun k ⟨hk, hkB⟩ => ?_
  · rcases Set.eq_empty_or_nonempty {k ∈ S.stabiliserSet R x |
      dist (k • axisPoint 0) c < 1 / 2} with h | ⟨k₀, ⟨δ₀, hδ₀, hk₀⟩, hd₀⟩
    · rw [h]; exact Set.finite_empty
    · refine (hE.image (k₀ * ·)).subset fun k ⟨⟨δ, hδ, hk⟩, hd⟩ => ⟨k₀⁻¹ * k, ?_, ?_⟩
      · refine ⟨δ₀⁻¹ * δ, mul_mem (inv_mem hδ₀.1) hδ.1, ?_, ?_⟩
        · rw [Prod.fst_mul, Prod.fst_inv, ← hk₀, ← hk]; rfl
        · rw [← dist_smul k₀, ← mul_smul, mul_inv_cancel_left, dist_comm]
          exact (dist_triangle_right _ _ c).trans (by linarith)
      · exact mul_inv_cancel_left k₀ k
  · have hball : k • axisPoint 0 ∈ Metric.closedBall (axisPoint 0) (B ^ 2 / 2) := by
      have h := dist_axisPoint_le k 0 0
      simp only [neg_zero, NearlyFuchsian.realTranslation_zero, one_mul, mul_one] at h
      rw [Metric.mem_closedBall, dist_comm]
      refine h.trans ?_
      nlinarith [NearlyFuchsian.size_nonneg k]
    obtain ⟨c, hc, hkc⟩ := Set.mem_iUnion₂.1 (hcover hball)
    exact Set.mem_biUnion hc ⟨hk, hkc⟩

/-- The stabiliser moves every frame of the plane into a bounded set. -/
theorem exists_cocompact_bound (hR : 20 ≤ R) (x : S.Foot) :
    ∃ B, ∀ m, ∃ k ∈ S.stabiliserSet R x, size (k⁻¹ * m) ≤ B := by
  classical
  have hfin : Finite S.Foot := inferInstance
  have := Fintype.ofFinite S.Foot
  have hrep : ∀ y : S.Foot, ∃ g : SL(2, ℝ), ∀ δ ∈ S.modelGroup R, δ.next x = y →
      ∃ ε ∈ S.modelGroup R, ε.next x = y ∧ toPSL g = ε.1 := fun y => by
    by_cases h : ∃ δ ∈ S.modelGroup R, δ.next x = y
    · obtain ⟨δ, hδ, hy⟩ := h
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective δ.1
      exact ⟨g, fun _ _ _ => ⟨δ, hδ, hy, hg⟩⟩
    · exact ⟨1, fun δ hδ hy => absurd ⟨δ, hδ, hy⟩ h⟩
  choose G hG using hrep
  have hT : ∀ p : ℝ, |p| ≤ R → size (realTranslation p) ≤ 2 * Real.exp R := fun p hp => by
    have h1 := Real.one_le_exp (show 0 ≤ R by linarith)
    have h2 : size (realTranslation p) ^ 2 = Real.exp p + Real.exp (-p) := by
      rw [NearlyFuchsian.size_sq]
      simp [Real.norm_eq_abs, ← Real.exp_nat_mul]
      ring_nf
    nlinarith [NearlyFuchsian.size_nonneg (realTranslation p),
      Real.exp_le_exp.2 (abs_le.1 hp).2, Real.exp_le_exp.2 (neg_le.1 (abs_le.1 hp).1)]
  refine ⟨(∑ y, size (G y)) * (2 * Real.exp R) * 3, fun m => ?_⟩
  obtain ⟨δ, hδ, g, p, hg, hp, hu⟩ := S.exists_chart hR m
  obtain ⟨ε, hε, hy, hgy⟩ := hG (δ.next x) δ hδ rfl
  refine ⟨g * (G (δ.next x))⁻¹, ⟨δ * ε⁻¹,
    (S.mem_footStabilizer R).2 ⟨mul_mem hδ (inv_mem hε), ?_⟩, ?_⟩, ?_⟩
  · rw [Moves.next_mul]
    nth_rw 1 [← hy]
    rw [← Moves.next_mul, mul_inv_cancel, Moves.next_one]
  · rw [Prod.fst_mul, Prod.fst_inv, ← hg, ← hgy]; rfl
  · rw [show (g * (G (δ.next x))⁻¹)⁻¹ * m =
      G (δ.next x) * realTranslation p * ((g * realTranslation p)⁻¹ * m) by group]
    have hs : ∀ u : SL(2, ℝ), 0 ≤ size u := fun u => NearlyFuchsian.size_nonneg u
    refine (NearlyFuchsian.size_mul_le _ _).trans (mul_le_mul ?_ hu (hs _) ?_)
    · exact (NearlyFuchsian.size_mul_le _ _).trans (mul_le_mul
        (Finset.single_le_sum (f := fun y => size (G y)) (fun y _ => hs _) (Finset.mem_univ _))
        (hT p hp) (hs _) (Finset.sum_nonneg fun y _ => hs _))
    · exact mul_nonneg (Finset.sum_nonneg fun y _ => hs _) (by positivity)

/-- **The development of glued pants.**  When short segments between positions have nearly the
frame changes of the model, there are a nearly isometric frame map through the frame of a foot and
an equivariant representation in `Γ` of the stabiliser of that foot. -/
theorem exists_development (hR : 20 ≤ R) {η : ℝ}
    (hnear : ∀ δ ∈ S.modelGroup R, ∀ (x : S.Foot) (g : SL(2, ℝ)) (M : SL(2, ℂ)),
      toPSL g = δ.1 → toPSL M = δ.change x → ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
      dist (axisPoint a) (g • axisPoint b) ≤ 4050 →
      SignNear (axisShift (-a) * M * axisShift b)
        (complexify (realTranslation (-a) * g * realTranslation b)) η)
    (x : S.Foot) :
    ∃ (Φ : SL(2, ℝ) → SL(2, ℂ)) (ρ : SL(2, ℝ) → SL(2, ℂ)),
      IsNearlyFrameMap Φ (9 * η) ∧
      SignNear ((S.footFrame x)⁻¹ * Φ 1) 1 (9 * η) ∧
      (∀ k ∈ S.stabiliserSet R x, ρ k ∈ Γ ∧
        (∀ n, SignNear ((Φ (k * n))⁻¹ * ρ k * Φ n) 1 (9 * η)) ∧
        ∃ δ ∈ S.footStabilizer R x, toPSL k = δ.1 ∧ ∃ M, toPSL M = δ.change x ∧
          ρ k = S.footFrame x * M * (S.footFrame x)⁻¹) ∧
      ∃ B, ∀ m, ∃ k ∈ S.stabiliserSet R x, size (k⁻¹ * m) ≤ B := by
  choose δ hδ g p hg hp hu using fun m => S.exists_chart hR m
  choose N hN using fun m => QuotientGroup.mk_surjective ((δ m).change x)
  set F := S.footFrame x with hF
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : SL(2, ℝ) → SL(2, ℂ),
      ∀ m, Φ m = chartFrame F (N m) (g m) (p m) m := ⟨_, fun _ => rfl⟩
  have hk : ∀ k ∈ S.stabiliserSet R x, ∃ M, ∃ ε ∈ S.modelGroup R,
      ε.next x = x ∧ toPSL k = ε.1 ∧ toPSL M = ε.change x := by
    rintro k ⟨ε, hε', hk⟩
    obtain ⟨hε, hx⟩ := (S.mem_footStabilizer R).1 hε'
    obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ε.change x)
    exact ⟨M, ε, hε, hx, hk, hM⟩
  choose Mk εk hεk hxk hkk hMk using hk
  classical
  refine ⟨Φ, fun k => if h : k ∈ S.stabiliserSet R x then F * Mk k h * F⁻¹ else 1,
    fun m n hmn => ?_, ?_, fun k hk => ?_, S.exists_cocompact_bound hR x⟩
  · rw [hΦ, hΦ]
    exact S.signNear_chartFrame hnear F (hδ m) (hδ n) (hg m) (hg n) (hN m) (hN n) (hp m) (hp n)
      (hu m) (hu n) hmn
  · have h1 : size ((1 : SL(2, ℝ)) * realTranslation 0)⁻¹ ≤ 3 := by
      rw [one_mul, NearlyFuchsian.realTranslation_zero, inv_one]
      linarith [NearlyFuchsian.size_one_le (𝕜 := ℝ)]
    have h := S.signNear_chartFrame hnear F (x := x) (one_mem _) (hδ 1)
      (g := 1) rfl (hg 1) (M := 1) rfl (hN 1) (p := 0) (by simpa using (by linarith : 0 ≤ R))
      (hp 1) (m := 1) (m' := 1) (by simpa using h1) (hu 1)
      (by simpa using (NearlyFuchsian.size_one_le (𝕜 := ℝ)).trans (by norm_num))
    rw [hΦ]
    simpa [chartFrame, NearlyFuchsian.realTranslation_zero, axisShift_zero] using h
  · simp only [dif_pos hk]
    refine ⟨S.conj_change_mem (hεk k hk) (hxk k hk) (hMk k hk), fun n => ?_,
      εk k hk, (S.mem_footStabilizer R).2 ⟨hεk k hk, hxk k hk⟩, hkk k hk, Mk k hk, hMk k hk, rfl⟩
    have hu' : size ((k * g n * realTranslation (p n))⁻¹ * (k * n)) ≤ 3 := by
      rw [show (k * g n * realTranslation (p n))⁻¹ * (k * n) =
        (g n * realTranslation (p n))⁻¹ * n by group]
      exact hu n
    have h := S.signNear_chartFrame hnear F (hδ (k * n)) (mul_mem (hεk k hk) (hδ n))
      (hg (k * n)) (g' := k * g n) (by rw [Prod.fst_mul, ← hkk k hk, ← hg n]; rfl)
      (hN (k * n)) (M' := Mk k hk * N n)
      (by rw [Moves.change_mul, hxk k hk, ← hMk k hk, ← hN n]; rfl)
      (hp (k * n)) (hp n) (hu (k * n)) hu'
      (by rw [inv_mul_cancel]; linarith [NearlyFuchsian.size_one_le (𝕜 := ℝ)])
    rw [chartFrame_mul, ← hΦ, ← hΦ, ← mul_assoc, inv_mul_cancel, map_one] at h
    exact h

/-- **Good glued pants develop.**  For every `η`, good enough glued pants with short seams and
closed hexagons give at each foot a frame map nearly isometric up to `η` through the frame of the
foot, equivariant under a representation in `Γ` of the stabiliser, which is cocompact with finite
bounded parts. -/
theorem exists_development_of_isGood {C₀ η : ℝ} (hC₀ : 0 ≤ C₀) (hη : 0 < η) :
    ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ ∀ (Γ : Subgroup SL(2, ℂ)) (S : GluedPants Γ) (R ε : ℝ),
      R₀ ≤ R → 0 ≤ ε → ε ≤ ε₀ → S.IsGood R ε →
      S.SeamsWithin R (C₀ * ε * Real.sinh (halfSeam R)) → S.ClosesUp → ∀ x : S.Foot,
      ∃ (Φ : SL(2, ℝ) → SL(2, ℂ)) (ρ : SL(2, ℝ) → SL(2, ℂ)),
        IsNearlyFrameMap Φ η ∧ SignNear ((S.footFrame x)⁻¹ * Φ 1) 1 η ∧
        (∀ k ∈ S.stabiliserSet R x, ρ k ∈ Γ ∧
          (∀ n, SignNear ((Φ (k * n))⁻¹ * ρ k * Φ n) 1 η) ∧
          ∃ δ ∈ S.footStabilizer R x, toPSL k = δ.1 ∧ ∃ M, toPSL M = δ.change x ∧
            ρ k = S.footFrame x * M * (S.footFrame x)⁻¹) ∧
        (∃ B, ∀ m, ∃ k ∈ S.stabiliserSet R x, size (k⁻¹ * m) ≤ B) ∧
        ∀ B, {k ∈ S.stabiliserSet R x | size k ≤ B}.Finite := by
  obtain ⟨C, R₀, hC⟩ := signNear_of_dist_le hC₀ (show (0 : ℝ) ≤ 4050 by norm_num)
  set K := 9 * max C 1 with hK
  have hK9 : 9 ≤ K := by rw [hK]; linarith [le_max_right C 1]
  refine ⟨min (η / K) (1 / K), max R₀ 20, lt_min (by positivity) (by positivity),
    fun Γ S R ε hR hε hεle hgood hseam hhex x => ?_⟩
  have h1 : ε * K ≤ η := (le_div_iff₀ (by linarith)).1 (hεle.trans (min_le_left _ _))
  have h2 : ε * K ≤ 1 := (le_div_iff₀ (by linarith)).1 (hεle.trans (min_le_right _ _))
  have h3 : C * ε ≤ max C 1 * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε
  have h4 : 0 ≤ max C 1 * ε := mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hε
  rw [hK] at h1 h2
  have hR20 : 20 ≤ R := (le_max_right _ _).trans hR
  obtain ⟨Φ, ρ, hΦ, hF, hρ, hB⟩ := S.exists_development hR20 (η := max C 1 * ε)
    (fun δ hδ y g M hg hM a b ha hb hd => (hC Γ S R ε ((le_max_left _ _).trans hR) hε
      (by linarith) hgood hseam hhex δ hδ y g M hg hM a b (by linarith) (by linarith) hd).mono h3) x
  have h5 : 9 * (max C 1 * ε) ≤ η := by linarith
  exact ⟨Φ, ρ, fun m n hmn => (hΦ m n hmn).mono h5, hF.mono h5,
    fun k hk => ⟨(hρ k hk).1, fun n => ((hρ k hk).2.1 n).mono h5, (hρ k hk).2.2⟩, hB,
    S.finite_stabiliserSet_bounded hR20 hhex x⟩

end GluedPants

end SurfaceSubgroups
