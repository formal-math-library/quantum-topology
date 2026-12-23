/-
Families of maps which become linear near a point.
-/
import Canon.Lemmas.Manifold.C1Limit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strict limits

The differences of the maps `f a` at the points of `S` near `x₀` are, for late `a`, those of a
linear map up to a small multiple of the distance of the points.  Such families can be composed and
glued along a hyperplane, and they take the value `0` exactly once near `x₀` if the linear map is
bijective.

## Main definitions

* `Manifold.StrictLimit`: the differences tend to those of a linear map.

## Main results

* `Manifold.TendstoC1At.strictLimit`: convergence with tangent maps, read in charts.
* `Manifold.StrictLimit.glue`: gluing along a hyperplane.
* `Manifold.StrictLimit.exists_eventually_existsUnique`: the zero.
-/

open Set Filter Function Metric Asymptotics
open scoped Topology Manifold NNReal

noncomputable section

namespace Manifold

variable {Λ : Type*} {l : Filter Λ} {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The differences of the maps `f a` at points of `S` near `x₀` tend to those of `L`. -/
def StrictLimit (l : Filter Λ) (f : Λ → V → W) (L : V →L[ℝ] W) (S : Set V) (x₀ : V) : Prop :=
  (fun p : Λ × V × V => f p.1 p.2.1 - f p.1 p.2.2 - L (p.2.1 - p.2.2))
    =o[l ×ˢ (𝓝[S] x₀ ×ˢ 𝓝[S] x₀)] fun p => p.2.1 - p.2.2

namespace StrictLimit

variable {f g : Λ → V → W} {L M : V →L[ℝ] W} {S T : Set V} {x₀ : V}

/-- The estimate on small balls. -/
theorem exists_forall_le (h : StrictLimit l f L S x₀) {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ᶠ a in l, ∀ x ∈ closedBall x₀ r ∩ S, ∀ y ∈ closedBall x₀ r ∩ S,
      ‖f a x - f a y - L (x - y)‖ ≤ c * ‖x - y‖ := by
  obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 (h.def hc)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hpz
  obtain ⟨r, hr, hrz⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hA hB)
  refine ⟨r / 2, half_pos hr, hpa.mono fun a ha x hx y hy => ?_⟩
  have hs : closedBall x₀ (r / 2) ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
  exact hp ha (hAB (mk_mem_prod (hrz ⟨hs hx.1, hx.2⟩).1 (hrz ⟨hs hy.1, hy.2⟩).2))

/-- The estimates on small balls are enough. -/
theorem of_forall (h : ∀ c > 0, ∃ r > 0, ∀ᶠ a in l, ∀ x ∈ closedBall x₀ r ∩ S,
    ∀ y ∈ closedBall x₀ r ∩ S, ‖f a x - f a y - L (x - y)‖ ≤ c * ‖x - y‖) :
    StrictLimit l f L S x₀ := by
  refine IsLittleO.of_bound fun c hc => ?_
  obtain ⟨r, hr, ha⟩ := h c hc
  have hb : closedBall x₀ r ∩ S ∈ 𝓝[S] x₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)) self_mem_nhdsWithin
  filter_upwards [ha.prod_mk (prod_mem_prod hb hb)] with p hp
  exact hp.1 _ hp.2.1 _ hp.2.2

theorem sub (hf : StrictLimit l f L S x₀) (hg : StrictLimit l g M S x₀) :
    StrictLimit l (fun a x => f a x - g a x) (L - M) S x₀ :=
  (IsLittleO.sub hf hg).congr_left fun p => by
    simp only [sub_apply]
    abel

theorem mono (h : StrictLimit l f L S x₀) (hT : T ⊆ S) : StrictLimit l f L T x₀ :=
  IsLittleO.mono h (prod_mono le_rfl (prod_mono (nhdsWithin_mono _ hT) (nhdsWithin_mono _ hT)))

/-- Only the values near the point matter. -/
theorem congr' (h : StrictLimit l f L S x₀)
    (he : ∀ᶠ p : Λ × V in l ×ˢ 𝓝[S] x₀, f p.1 p.2 = g p.1 p.2) : StrictLimit l g L S x₀ := by
  refine IsLittleO.congr' h ?_ EventuallyEq.rfl
  filter_upwards [(tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)).eventually he,
    (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)).eventually he] with p h1 h2
  exact congrArg (· - _) (congrArg₂ (· - ·) h1 h2)

/-- Compositions. -/
theorem comp {k : Λ → W → U} {K : W →L[ℝ] U} {T : Set W} {y₀ : W} (hk : StrictLimit l k K T y₀)
    (hf : StrictLimit l f L S x₀)
    (ht : Tendsto (fun p : Λ × V => f p.1 p.2) (l ×ˢ 𝓝[S] x₀) (𝓝[T] y₀)) :
    StrictLimit l (fun a x => k a (f a x)) (K.comp L) S x₀ := by
  have hlim : Tendsto (fun p : Λ × V × V => (p.1, f p.1 p.2.1, f p.1 p.2.2))
      (l ×ˢ (𝓝[S] x₀ ×ˢ 𝓝[S] x₀)) (l ×ˢ (𝓝[T] y₀ ×ˢ 𝓝[T] y₀)) :=
    tendsto_fst.prodMk ((ht.comp (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))).prodMk
      (ht.comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd))))
  have hO : (fun p : Λ × V × V => f p.1 p.2.1 - f p.1 p.2.2)
      =O[l ×ˢ (𝓝[S] x₀ ×ˢ 𝓝[S] x₀)] fun p => p.2.1 - p.2.2 :=
    (hf.isBigO.add (L.isBigO_comp _ _)).congr_left fun p => sub_add_cancel _ _
  refine (((IsLittleO.comp_tendsto hk hlim).trans_isBigO hO).add
    ((K.isBigO_comp _ _).trans_isLittleO hf)).congr_left fun p => ?_
  simp only [comp_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- A map with a strict derivative, as a constant family. -/
theorem of_hasStrictFDerivAt {f : V → W} (h : HasStrictFDerivAt f L x₀) :
    StrictLimit l (fun _ => f) L S x₀ := by
  refine IsLittleO.mono (IsLittleO.comp_tendsto h.isLittleO
    (k := fun p : Λ × V × V => p.2) tendsto_snd) (prod_mono le_rfl ?_)
  rw [nhds_prod_eq]
  exact prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds

/-- **Gluing along a hyperplane** of two families which agree there. -/
theorem glue {ℓ : V →L[ℝ] ℝ} {t₀ : ℝ} (hf : StrictLimit l f L {x | ℓ x ≤ t₀} x₀)
    (hg : StrictLimit l g L {x | t₀ ≤ ℓ x} x₀)
    (he : ∀ᶠ p : Λ × V in l ×ˢ 𝓝 x₀, ℓ p.2 = t₀ → f p.1 p.2 = g p.1 p.2) {h : Λ → V → W}
    (h1 : ∀ a x, ℓ x < t₀ → h a x = f a x) (h2 : ∀ a x, t₀ ≤ ℓ x → h a x = g a x) :
    StrictLimit l h L univ x₀ := by
  refine of_forall fun c hc => ?_
  obtain ⟨r₁, hr₁, ha₁⟩ := hf.exists_forall_le hc
  obtain ⟨r₂, hr₂, ha₂⟩ := hg.exists_forall_le hc
  obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 he
  obtain ⟨r₃, hr₃, hr₃z⟩ := nhds_basis_closedBall.mem_iff.1 hpz
  refine ⟨min r₁ (min r₂ r₃), by positivity, ?_⟩
  filter_upwards [ha₁, ha₂, hpa] with a h₁ h₂ h₃
  set b := closedBall x₀ (min r₁ (min r₂ r₃))
  have hb1 : b ⊆ closedBall x₀ r₁ := closedBall_subset_closedBall (min_le_left _ _)
  have hb2 : b ⊆ closedBall x₀ r₂ :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
  have hb3 : b ⊆ closedBall x₀ r₃ :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
  have hh : ∀ x ∈ b, ℓ x ≤ t₀ → h a x = f a x := fun x hx hxt => by
    rcases hxt.lt_or_eq with hlt | heq
    · exact h1 a x hlt
    · exact (h2 a x heq.ge).trans (hp h₃ (hr₃z (hb3 hx)) heq).symm
  -- points on both sides
  have hmix : ∀ x ∈ b, ∀ y ∈ b, ℓ x < t₀ → t₀ ≤ ℓ y →
      ‖h a x - h a y - L (x - y)‖ ≤ c * ‖x - y‖ := fun x hx y hy hxt hyt => by
    have hpos : 0 < ℓ y - ℓ x := by linarith
    set s := (t₀ - ℓ x) / (ℓ y - ℓ x) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
    have hs1 : s ≤ 1 := (div_le_one hpos).2 (by linarith)
    set z := x + s • (y - x) with hz
    have hzb : z ∈ b := (convex_closedBall _ _).add_smul_sub_mem hx hy ⟨hs0, hs1⟩
    have hzt : ℓ z = t₀ := by
      rw [hz, map_add, map_smul, map_sub, smul_eq_mul, hs, div_mul_cancel₀ _ hpos.ne']
      ring
    have e1 := h₁ x ⟨hb1 hx, hxt.le⟩ z ⟨hb1 hzb, hzt.le⟩
    have e2 := h₂ z ⟨hb2 hzb, hzt.ge⟩ y ⟨hb2 hy, hyt⟩
    rw [← h1 a x hxt, ← hh z hzb hzt.le] at e1
    rw [← h2 a z hzt.ge, ← h2 a y hyt] at e2
    have n1 : ‖x - z‖ = s * ‖x - y‖ := by
      rw [hz, show x - (x + s • (y - x)) = s • (x - y) by rw [smul_sub, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg hs0]
    have n2 : ‖z - y‖ = (1 - s) * ‖x - y‖ := by
      rw [hz, show x + s • (y - x) - y = (1 - s) • (x - y) by
        rw [sub_smul, one_smul, smul_sub, smul_sub]; abel, norm_smul,
        Real.norm_of_nonneg (by linarith)]
    calc ‖h a x - h a y - L (x - y)‖
        = ‖(h a x - h a z - L (x - z)) + (h a z - h a y - L (z - y))‖ := by
          congr 1
          simp only [map_sub]
          abel
      _ ≤ c * (s * ‖x - y‖) + c * ((1 - s) * ‖x - y‖) :=
          (norm_add_le _ _).trans (add_le_add (n1 ▸ e1) (n2 ▸ e2))
      _ = c * ‖x - y‖ := by ring
  rintro x ⟨hx, -⟩ y ⟨hy, -⟩
  rcases lt_or_ge (ℓ x) t₀ with hxt | hxt <;> rcases lt_or_ge (ℓ y) t₀ with hyt | hyt
  · rw [h1 a x hxt, h1 a y hyt]
    exact h₁ x ⟨hb1 hx, hxt.le⟩ y ⟨hb1 hy, hyt.le⟩
  · exact hmix x hx y hy hxt hyt
  · have := hmix y hy x hx hyt hxt
    rw [← norm_neg, norm_sub_rev x y]
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    simp only [map_sub]
    abel
  · rw [h2 a x hxt, h2 a y hyt]
    exact h₂ x ⟨hb2 hx, hxt⟩ y ⟨hb2 hy, hyt⟩

/-- **The zero.**  If the linear map is bijective and the values at `x₀` tend to `0`, then late maps
have exactly one zero in a ball about `x₀`, and it tends to `x₀`. -/
theorem exists_eventually_existsUnique [CompleteSpace V] {A : V ≃L[ℝ] W}
    (h : StrictLimit l f (A : V →L[ℝ] W) univ x₀) (h0 : Tendsto (fun a => f a x₀) l (𝓝 0)) :
    ∃ r > 0, ∀ O ∈ 𝓝 x₀, ∀ᶠ a in l, ∃ x ∈ O, f a x = 0 ∧
      ∀ y ∈ closedBall x₀ r, f a y = 0 → y = x := by
  set N : ℝ≥0 := ‖(A.symm : W →L[ℝ] V)‖₊ with hN
  set c : ℝ≥0 := (2 * (N + 1))⁻¹ with hc
  have hcpos : (0 : ℝ) < c := by rw [hc]; positivity
  have hcN : (c : ℝ) * N ≤ 1 / 2 := by
    rw [hc, NNReal.coe_inv, inv_mul_le_iff₀ (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ N := N.coe_nonneg
    linarith
  obtain ⟨r, hr, ha⟩ := h.exists_forall_le hcpos
  have hlow : ∀ v : V, ‖v‖ ≤ N * ‖A v‖ := fun v => by
    have := (A.symm : W →L[ℝ] V).le_opNorm (A v)
    rwa [show (A.symm : W →L[ℝ] V) (A v) = v from A.symm_apply_apply v] at this
  refine ⟨r, hr, fun O hO => ?_⟩
  obtain ⟨ρ, hρ, hρO⟩ := nhds_basis_closedBall.mem_iff.1 hO
  set ε := min ρ r with hε
  have hε0 : 0 < ε := lt_min hρ hr
  have hsmall : ∀ᶠ a in l, ‖f a x₀‖ < (ε / (2 * (N + 1))) := by
    have := h0.norm.eventually (gt_mem_nhds (show ‖(0 : W)‖ < ε / (2 * (N + 1)) by
      rw [norm_zero]; positivity))
    exact this
  filter_upwards [ha, hsmall] with a ha has
  have happ : ApproximatesLinearOn (f a) (A : V →L[ℝ] W) (closedBall x₀ r) c :=
    fun x hx y hy => ha x ⟨hx, trivial⟩ y ⟨hy, trivial⟩
  have hinj : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, f a x = f a y → x = y :=
    fun x hx y hy hxy => by
      have h1 := ha x ⟨hx, trivial⟩ y ⟨hy, trivial⟩
      rw [hxy, sub_self, zero_sub, norm_neg] at h1
      have h2 := (hlow (x - y)).trans (mul_le_mul_of_nonneg_left h1 N.coe_nonneg)
      have h3 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  have hex : ∃ x ∈ closedBall x₀ ε, f a x = 0 := by
    rcases eq_or_ne (N : ℝ) 0 with hN0 | hN0
    · refine ⟨x₀, mem_closedBall_self hε0.le, ?_⟩
      have := (A.symm : W →L[ℝ] V).le_opNorm (f a x₀)
      rw [show ‖(A.symm : W →L[ℝ] V)‖ = N from rfl, hN0, zero_mul, norm_le_zero_iff] at this
      exact A.symm.injective (by simpa using this)
    · have hNp : (0 : ℝ) < N := lt_of_le_of_ne N.coe_nonneg hN0.symm
      refine happ.surjOn_closedBall_of_nonlinearRightInverse A.toNonlinearRightInverse hε0.le
        (closedBall_subset_closedBall (min_le_right _ _)) (mem_closedBall.2 ?_)
      rw [dist_eq_norm, zero_sub, norm_neg]
      refine has.le.trans ?_
      change _ ≤ ((N : ℝ)⁻¹ - c) * ε
      have h1 : (2 * (N + 1) : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ - c := by
        rw [hc, NNReal.coe_inv]
        push_cast
        rw [le_sub_iff_add_le, ← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero,
          one_mul]
        exact inv_anti₀ hNp (by linarith)
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right h1 hε0.le
  obtain ⟨x, hx, hx0⟩ := hex
  exact ⟨x, hρO (closedBall_subset_closedBall (min_le_left _ _) hx), hx0, fun y hy hy0 =>
    hinj y hy x (closedBall_subset_closedBall (min_le_right _ _) hx) (hy0.trans hx0.symm)⟩

end StrictLimit

section Charts

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

/-- Convergence with tangent maps, read in charts. -/
theorem TendstoC1At.strictLimit {h : Λ → A → N} {u : A → N} {q₀ : A}
    (H : TendstoC1At IA IN l h u q₀) :
    StrictLimit l (fun a => extChartAt IN (u q₀) ∘ h a ∘ (extChartAt IA q₀).symm)
      (show EA →L[ℝ] EN from mfderiv IA IN u q₀) (range IA) (extChartAt IA q₀ q₀) := by
  refine StrictLimit.of_forall fun c hc => ?_
  obtain ⟨r, hr, hr0⟩ :=
    ((H.eventually_norm_fderivWithin_sub_le hc).and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, hr.mono fun a ha x hx y hy => ?_⟩
  exact ((convex_closedBall _ r).inter
    IA.convex_range).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (ha z hz).1.mono inter_subset_right) (fun z hz => (ha z hz).2) hy hx

end Charts

end Manifold
