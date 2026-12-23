import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.BirthHandle.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stabilisation
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Transplant
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The bend of a birth is a standard stabilisation

In the coordinates of a birth the side with an upper half torus over its flat boundary is carried
onto the bent side by a homeomorphism of space fixed outside a box. Carried to the manifold, it
takes a standard stabilisation to the bent side.

## Main results

* `IsBirthBend.exists_isStabilisation`.
-/

noncomputable section

open Set Filter Topology Metric Real
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

open BirthModel (Space flat height flatCoord cubicRoot)

/-- Space with its last two coordinates exchanged. -/
def swapCoord : Space ≃ₜ Space where
  toFun p := !₂[p 0, p 2, p 1]
  invFun p := !₂[p 0, p 2, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem norm_sq_space (p : Space) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem flat_eq_flatHeight (p : Space) : flat 1 (-1) p = flatHeight (p 0, p 2) (p 1 ^ 2) := by
  simp only [flat, flatHeight]
  ring

theorem height_eq_bentHeight (p : Space) :
    height 1 (-1) 0 p = bentHeight (p 0, p 2) (p 1 ^ 2) := by
  simp only [height, BirthModel.coeff, BirthModel.cutoff, bentHeight, flatHeight, norm_sq_space,
    max_eq_left (sq_nonneg (p 1))]
  ring

/-- Moving down the line of the first coordinate lowers the function without critical points. -/
theorem mem_closure_flat_neg {p : Space} (hp : flat 1 (-1) p = 0) :
    p ∈ closure {q : Space | flat 1 (-1) q < 0} := by
  have hc : Tendsto (fun d : ℝ => (!₂[p 0 - d, p 1, p 2] : Space)) (𝓝[>] 0) (𝓝 p) := by
    refine (Continuous.tendsto' (by fun_prop) 0 p ?_).mono_left nhdsWithin_le_nhds
    ext i
    fin_cases i <;> simp
  refine mem_closure_of_tendsto hc (eventually_nhdsWithin_of_forall fun d hd => ?_)
  have h := BirthModel.strictMono_cubic (show p 0 - d < p 0 from sub_lt_self _ hd)
  simp only [flat, Fin.isValue] at hp
  show flat 1 (-1) (!₂[p 0 - d, p 1, p 2] : Space) < 0
  simp [flat]
  simp only at h
  linarith

/-- Moving away from the plane `w = 0` lowers the function of the birth. -/
theorem mem_closure_height_neg {p : Space} (hp : height 1 (-1) 0 p = 0) :
    p ∈ closure {q : Space | height 1 (-1) 0 q < 0} := by
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 ≤ e * p 2 := by
    rcases le_total 0 (p 2) with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hc : Tendsto (fun d : ℝ => (!₂[p 0, p 1, p 2 + e * d] : Space)) (𝓝[>] 0) (𝓝 p) := by
    refine (Continuous.tendsto' (by fun_prop) 0 p ?_).mono_left nhdsWithin_le_nhds
    ext i
    fin_cases i <;> simp
  refine mem_closure_of_tendsto hc (eventually_nhdsWithin_of_forall fun d hd => ?_)
  show height 1 (-1) 0 (!₂[p 0, p 1, p 2 + e * d] : Space) < 0
  rw [height_eq_bentHeight] at hp ⊢
  have hd0 : 0 < d := hd
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hq : p 2 ^ 2 < (p 2 + e * d) ^ 2 := by nlinarith [mul_nonneg he' hd0.le, pow_pos hd0 2]
  simp only [bentHeight, flatHeight, max_eq_left (sq_nonneg (p 1)),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp ⊢
  set q := (p 2 + e * d) ^ 2
  set x := 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / 1024
  set x' := 2 - (p 0 ^ 2 + p 1 ^ 2 + q) / 1024
  obtain ⟨h0, h1⟩ := smoothTransition_sub_le (show x' ≤ x by simp only [x, x']; linarith)
  rcases le_or_gt |p 0| 46 with hu | hu
  · obtain ⟨hu₀, hu₁⟩ := abs_le.1 hu
    have hxx : x - x' = (q - p 2 ^ 2) / 1024 := by simp only [x, x']; ring
    nlinarith
  · have hsq : 2116 ≤ p 0 ^ 2 := by rw [← sq_abs]; nlinarith
    rw [smoothTransition.zero_of_nonpos (x := x) (by
      simp only [x]; linarith [sq_nonneg (p 1), sq_nonneg (p 2)])] at hp
    rw [smoothTransition.zero_of_nonpos (x := x') (by
      simp only [x']; linarith [sq_nonneg (p 1), sq_nonneg (p 2 + e * d)])]
    linarith

variable {M : Type*} [TopologicalSpace M]

/-- A set which is a sublevel set in a chart has the closed sublevel set as closure there. -/
theorem mem_closure_iff_chart {ψ : OpenPartialHomeomorph M Space} {U : Set M} {g : Space → ℝ}
    (hg : Continuous g) (hzero : ∀ p, g p = 0 → p ∈ closure {q | g q < 0})
    (hU : ∀ x ∈ ψ.source, x ∈ U ↔ g (ψ x) < 0) {x : M} (hx : x ∈ ψ.source) :
    x ∈ closure U ↔ g (ψ x) ≤ 0 := by
  have hcl : ψ x ∈ closure {q | g q < 0} ↔ g (ψ x) ≤ 0 :=
    ⟨fun h => closure_lt_subset_le hg continuous_const h, fun h =>
      h.lt_or_eq.elim (fun h => subset_closure h) (hzero _)⟩
  rw [← hcl, mem_closure_iff_frequently, mem_closure_iff_frequently, ← ψ.map_nhds_eq hx,
    frequently_map]
  refine frequently_congr ?_
  filter_upwards [ψ.open_source.mem_nhds hx] with y hy using hU y hy

/-- The identity on `[-3, 3]`, squeezed beyond into `(-4, 4)`. -/
def squeezeLine (x : ℝ) : ℝ :=
  max (-3) (min x 3) + (x - max (-3) (min x 3)) / (1 + |x - max (-3) (min x 3)|)

theorem squeezeLine_spec :
    Continuous squeezeLine ∧ StrictMono squeezeLine ∧
      (∀ x, |x| ≤ 3 → squeezeLine x = x) ∧ ∀ x, |squeezeLine x| < 4 := by
  set r : ℝ → ℝ := fun a => a / (1 + |a|)
  have hr : StrictMono r := fun a b hab => by
    have ha : (0 : ℝ) < 1 + |a| := by positivity
    have hb : (0 : ℝ) < 1 + |b| := by positivity
    simp only [r]
    rw [div_lt_div_iff₀ ha hb]
    rcases le_total 0 a with h | h <;> rcases le_total 0 b with h' | h' <;>
      simp [abs_of_nonneg, abs_of_nonpos, h, h'] <;> nlinarith
  have hr1 : ∀ a, |r a| < 1 := fun a => by
    simp only [r]
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + |a| by positivity), div_lt_one (by positivity)]
    linarith
  refine ⟨?_, fun x y hxy => ?_, fun x hx => ?_, fun x => ?_⟩
  · unfold squeezeLine
    fun_prop (disch := exact fun x => (show (0 : ℝ) < _ by positivity).ne')
  · have hm : max (-3) (min x 3) ≤ max (-3) (min y 3) :=
      max_le_max le_rfl (min_le_min_right _ hxy.le)
    have hd : x - max (-3) (min x 3) ≤ y - max (-3) (min y 3) := by
      rcases le_total x 3 with h1 | h1 <;> rcases le_total y 3 with h2 | h2 <;>
        rcases le_total x (-3) with h3 | h3 <;> rcases le_total y (-3) with h4 | h4 <;>
        simp [h1, h2, h3, h4] <;> linarith
    show max (-3) (min x 3) + r (x - max (-3) (min x 3)) <
      max (-3) (min y 3) + r (y - max (-3) (min y 3))
    rcases hm.lt_or_eq with h | h
    · linarith [hr.monotone hd]
    · rw [h]
      linarith [hr (show x - max (-3) (min y 3) < y - max (-3) (min y 3) by linarith)]
  · obtain ⟨h1, h2⟩ := abs_le.1 hx
    rw [squeezeLine, min_eq_left h2, max_eq_right h1]
    simp
  · obtain ⟨h1, h2⟩ := abs_lt.1 (hr1 (x - max (-3) (min x 3)))
    have h3 : -3 ≤ max (-3) (min x 3) := le_max_left _ _
    have h4 : max (-3) (min x 3) ≤ 3 := max_le (by norm_num) (min_le_right _ _)
    exact abs_lt.2 ⟨show -4 < max (-3) (min x 3) + r _ by linarith,
      show max (-3) (min x 3) + r _ < 4 by linarith⟩

/-- The parametrisation of a neighbourhood of the handle in the coordinates of a birth. -/
def handleCoord (z : Space) : Space :=
  (flatCoord 1 (-1)).symm
    !₂[squeezeLine (z 2), squeezeLine (z 1) / 4, √(8 / 27) * squeezeLine (z 0)]

/-- The parametrisation is injective, lies in the ball of radius `128`, has the height as third
coordinate and carries the handle onto the points over the flat boundary inside the torus. -/
theorem handleCoord_spec :
    Continuous handleCoord ∧ Function.Injective handleCoord ∧
      (∀ z, handleCoord z ∈ closedBall (0 : Space) 128) ∧
      (∀ z, flat 1 (-1) (handleCoord z) = squeezeLine (z 2)) ∧
      ∀ p : Space, p ∈ handleCoord '' unknottedHandle ↔
        0 ≤ flat 1 (-1) p ∧ torusHeight (p 0, p 2) (p 1 ^ 2) ≤ 0 := by
  obtain ⟨hc, hm, hid, hb⟩ := squeezeLine_spec
  have hk : (0 : ℝ) < √(8 / 27) := sqrt_pos.2 (by norm_num)
  have hk2 : √(8 / 27 : ℝ) ^ 2 = 8 / 27 := sq_sqrt (by norm_num)
  set F := flatCoord 1 (-1)
  have hF : ∀ z, F (handleCoord z) =
      !₂[squeezeLine (z 2), squeezeLine (z 1) / 4, √(8 / 27) * squeezeLine (z 0)] :=
    fun z => F.apply_symm_apply _
  have h0 : ∀ z, flat 1 (-1) (handleCoord z) = squeezeLine (z 2) := fun z => by
    have := congrArg (fun q : Space => q 0) (hF z)
    simpa [F] using this
  have h1 : ∀ z, handleCoord z 1 = squeezeLine (z 1) / 4 := fun z => by
    have := congrArg (fun q : Space => q 1) (hF z)
    simpa [F] using this
  have h2 : ∀ z, handleCoord z 2 = √(8 / 27) * squeezeLine (z 0) := fun z => by
    have := congrArg (fun q : Space => q 2) (hF z)
    simpa [F] using this
  refine ⟨?_, fun z z' h => ?_, fun z => ?_, h0, fun p => ?_⟩
  · unfold handleCoord
    exact F.symm.continuous.comp (by fun_prop)
  · ext i
    fin_cases i
    · exact hm.injective (mul_left_cancel₀ hk.ne' ((h2 z).symm.trans ((h ▸ h2 z' :))))
    · exact hm.injective (mul_left_injective₀ (inv_ne_zero (four_ne_zero' ℝ))
        ((h1 z).symm.trans ((h ▸ h1 z' :))))
    · exact hm.injective ((h0 z).symm.trans ((h ▸ h0 z' :)))
  · refine mem_closedBall_zero_iff.2 ?_
    have b2 := abs_lt.1 (hb (z 2))
    have q1 : (squeezeLine (z 1) / 4) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (squeezeLine (z 1)), hb (z 1), abs_nonneg (squeezeLine (z 1))]
    have q0 : (√(8 / 27) * squeezeLine (z 0)) ^ 2 ≤ 5 := by
      rw [mul_pow, hk2]
      nlinarith [sq_abs (squeezeLine (z 0)), hb (z 0), abs_nonneg (squeezeLine (z 0))]
    have e := h0 z
    simp only [flat] at e
    rw [h1, h2] at e
    have hu : handleCoord z 0 ^ 2 ≤ 100 := by
      have l : -10 ≤ handleCoord z 0 := by
        by_contra! h
        have := BirthModel.strictMono_cubic h
        norm_num at this
        nlinarith
      have l' : handleCoord z 0 ≤ 10 := by
        by_contra! h
        have := BirthModel.strictMono_cubic h
        norm_num at this
        nlinarith
      nlinarith
    have := norm_sq_space (handleCoord z)
    rw [h1, h2] at this
    nlinarith [norm_nonneg (handleCoord z)]
  constructor
  · rintro ⟨z, ⟨hz2, hz⟩, rfl⟩
    have hz1 : z 1 ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (√(z 0 ^ 2 + z 2 ^ 2) - 2)]
    have hR : √(z 0 ^ 2 + z 2 ^ 2) ≤ 5 / 2 := by
      nlinarith [sq_nonneg (z 1), sqrt_nonneg (z 0 ^ 2 + z 2 ^ 2)]
    have hz0 : z 0 ^ 2 + z 2 ^ 2 ≤ 25 / 4 := by
      have := (sqrt_le_left (by norm_num)).1 hR
      linarith
    have i0 := hid (z 0) (abs_le_of_sq_le_sq (by nlinarith) (by norm_num))
    have i1 := hid (z 1) (abs_le_of_sq_le_sq (by nlinarith) (by norm_num))
    have i2 := hid (z 2) (abs_le_of_sq_le_sq (by nlinarith) (by norm_num))
    refine ⟨by rw [h0, i2]; exact hz2, ?_⟩
    have e : flatHeight (handleCoord z 0, handleCoord z 2) (handleCoord z 1 ^ 2) = z 2 := by
      rw [← flat_eq_flatHeight, h0, i2]
    simp only [torusHeight, e, max_eq_left hz2]
    rw [h1, h2, i0, i1, mul_pow, hk2, show 27 / 8 * (8 / 27 * z 0 ^ 2) = z 0 ^ 2 by ring]
    linarith
  · rintro ⟨hp0, hp⟩
    set z : Space := !₂[p 2 / √(8 / 27), 4 * p 1, flat 1 (-1) p]
    have hz0 : z 0 = p 2 / √(8 / 27) := by simp [z]
    have hz1 : z 1 = 4 * p 1 := by simp [z]
    have hz2 : z 2 = flat 1 (-1) p := by simp [z]
    simp only [torusHeight, ← flat_eq_flatHeight, max_eq_left hp0] at hp
    have e : z 0 ^ 2 + z 2 ^ 2 = 27 / 8 * p 2 ^ 2 + flat 1 (-1) p ^ 2 := by
      rw [hz0, hz2, div_pow, hk2]
      ring
    rw [← e] at hp
    have hmem : z ∈ unknottedHandle := ⟨hz2 ▸ hp0, by rw [hz1]; nlinarith⟩
    refine ⟨z, hmem, F.injective ((hF z).trans ?_)⟩
    have hR : √(z 0 ^ 2 + z 2 ^ 2) ≤ 5 / 2 := by
      nlinarith [sq_nonneg (p 1), sqrt_nonneg (z 0 ^ 2 + z 2 ^ 2)]
    have hs : z 0 ^ 2 + z 2 ^ 2 ≤ 25 / 4 := by
      have := (sqrt_le_left (by norm_num)).1 hR
      linarith
    have hs1 : z 1 ^ 2 ≤ 1 / 4 := by
      rw [hz1]; nlinarith [sq_nonneg (√(z 0 ^ 2 + z 2 ^ 2) - 2)]
    rw [hid _ (abs_le_of_sq_le_sq (show z 0 ^ 2 ≤ (3 : ℝ) ^ 2 by nlinarith) (by norm_num)),
      hid _ (abs_le_of_sq_le_sq (show z 1 ^ 2 ≤ (3 : ℝ) ^ 2 by nlinarith) (by norm_num)),
      hid _ (abs_le_of_sq_le_sq (show z 2 ^ 2 ≤ (3 : ℝ) ^ 2 by nlinarith) (by norm_num)),
      hz0, hz1, hz2]
    ext i
    fin_cases i
    · simp [F]
    · simp [F]
    · simpa [F] using mul_div_cancel₀ (p 2) hk.ne'

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A bend of a birth is, after a positive homeomorphism, a standard stabilisation. -/
theorem _root_.Canon.IsBirthBend.exists_isStabilisation [T2Space M] [PreconnectedSpace M]
    (o : ManifoldOrientation (𝓡 3) M) {U V : Set M} (h : IsBirthBend U V)
    (hU : closure (closure U)ᶜ = Uᶜ) :
    ∃ φ : M ≃ₜ M, IsTopologicallyOrientationPreserving o o φ ∧
      ∃ U₁ V₁, IsStabilisation (closure U) Uᶜ U₁ V₁ ∧ φ '' U₁ = closure V ∧
        φ '' V₁ = closure (closure V)ᶜ := by
  -- coordinates with the signs `1`, `-1`
  obtain ⟨ψ, hball, hin, hout⟩ : ∃ ψ : OpenPartialHomeomorph M Space,
      closedBall 0 128 ⊆ ψ.target ∧ (∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
        (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)) ∧ ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U) := by
    obtain ⟨ψ, s, s', hs, hs', hne, hball, hin, hout⟩ := h
    rcases sq_eq_one_iff.1 hs with rfl | rfl <;> rcases sq_eq_one_iff.1 hs' with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨ψ, hball, hin, hout⟩
    · have hn : ∀ p, ‖swapCoord p‖ = ‖p‖ := fun p =>
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
          simp [norm_sq_space, swapCoord]; ring)
      refine ⟨ψ.transHomeomorph swapCoord, fun p hp => hball ?_, fun x hx => ?_, hout⟩
      · rw [mem_closedBall_zero_iff] at hp ⊢
        exact (hn p).le.trans hp
      · have e1 : flat 1 (-1) (swapCoord (ψ x)) = flat (-1) 1 (ψ x) := by
          simp [flat, swapCoord]; ring
        have e2 : height 1 (-1) 0 (swapCoord (ψ x)) = height (-1) 1 0 (ψ x) := by
          simp only [height, BirthModel.coeff, BirthModel.cutoff, hn]
          simp [swapCoord]; ring
        simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, e1, e2]
        exact hin x hx
    · exact absurd rfl hne
  have hclU : ∀ x ∈ ψ.source, x ∈ closure U ↔ flat 1 (-1) (ψ x) ≤ 0 := fun x hx =>
    mem_closure_iff_chart (BirthModel.contDiff_flat 1 (-1)).continuous
      (fun _ => mem_closure_flat_neg) (fun y hy => (hin y hy).1) hx
  have hclV : ∀ x ∈ ψ.source, x ∈ closure V ↔ height 1 (-1) 0 (ψ x) ≤ 0 := fun x hx =>
    mem_closure_iff_chart (BirthModel.contDiff_height 1 (-1) 0).continuous
      (fun _ => mem_closure_height_neg) (fun y hy => (hin y hy).2) hx
  -- the handle
  obtain ⟨hjc, hji, hjb, hjf, hjh⟩ := handleCoord_spec
  set j : Space → M := fun z => ψ.symm (handleCoord z)
  have hjt : ∀ z, handleCoord z ∈ ψ.target := fun z => hball (hjb z)
  have hjs : ∀ z, j z ∈ ψ.source := fun z => ψ.map_target (hjt z)
  have hψj : ∀ z, ψ (j z) = handleCoord z := fun z => ψ.right_inv (hjt z)
  have hjopen : IsOpenEmbedding handleCoord :=
    .of_continuous_injective_isOpenMap hjc hji fun O hO =>
      isOpen_image_of_continuousOn_injOn hO hjc.continuousOn hji.injOn
  have hj : IsOpenEmbedding j := by
    refine .of_continuous_injective_isOpenMap
      (ψ.continuousOn_symm.comp_continuous hjc hjt) (fun z z' h => hji ?_) fun O hO => ?_
    · rw [← hψj, ← hψj z', h]
    · rw [show j '' O = ψ.symm '' (handleCoord '' O) from image_comp _ _ _]
      exact ψ.isOpen_image_symm_of_subset_target (hjopen.isOpenMap O hO)
        (image_subset_iff.2 fun z _ => hjt z)
  have hzero : squeezeLine 0 = 0 := squeezeLine_spec.2.2.1 0 (by norm_num)
  have hpre : j ⁻¹' closure U = {v | v 2 ≤ 0} ∧ j ⁻¹' Uᶜ = {v | 0 ≤ v 2} := by
    constructor <;> ext z
    · show j z ∈ closure U ↔ z 2 ≤ 0
      rw [hclU _ (hjs z), hψj, hjf, ← hzero, squeezeLine_spec.2.1.le_iff_le]
      rw [hzero]
    · show ¬j z ∈ U ↔ 0 ≤ z 2
      rw [(hin _ (hjs z)).1, hψj, hjf, not_lt, ← hzero, squeezeLine_spec.2.1.le_iff_le]
      rw [hzero]
  set Hd := j '' unknottedHandle
  have hHd : IsCompact Hd := by
    refine IsCompact.image ((isCompact_closedBall (0 : Space) 3).of_isClosed_subset ?_ ?_)
      hj.continuous
    · exact (isClosed_le continuous_const (show Continuous fun v : Space => v 2 by fun_prop)).inter
        (isClosed_le (show Continuous fun v : Space =>
          (√(v 0 ^ 2 + v 2 ^ 2) - 2) ^ 2 + v 1 ^ 2 by fun_prop) continuous_const)
    · rintro v ⟨-, hv⟩
      rw [mem_closedBall_zero_iff]
      have hR : √(v 0 ^ 2 + v 2 ^ 2) ≤ 5 / 2 := by
        nlinarith [sq_nonneg (v 1), sqrt_nonneg (v 0 ^ 2 + v 2 ^ 2)]
      have := (sqrt_le_left (by norm_num)).1 hR
      nlinarith [norm_sq_space v, norm_nonneg v, sq_nonneg (√(v 0 ^ 2 + v 2 ^ 2) - 2)]
  have hmemHd : ∀ x ∈ ψ.source,
      x ∈ Hd ↔ 0 ≤ flat 1 (-1) (ψ x) ∧ torusHeight (ψ x 0, ψ x 2) (ψ x 1 ^ 2) ≤ 0 := fun x hx => by
    rw [← hjh]
    refine ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, by rw [← e, hψj]⟩, fun ⟨z, hz, e⟩ => ⟨z, hz, ?_⟩⟩
    show ψ.symm (handleCoord z) = x
    rw [e, ψ.left_inv hx]
  set U₁ := closure U ∪ Hd
  set V₁ := closure (Uᶜ \ Hd)
  have hV₁ : V₁ = closure U₁ᶜ := by
    refine subset_antisymm (closure_minimal (fun x hx => ?_) isClosed_closure)
      (closure_mono fun x hx => ?_)
    · have h1 : x ∈ closure (closure U)ᶜ := hU.symm ▸ hx.1
      have := hHd.isClosed.isOpen_compl.inter_closure ⟨hx.2, h1⟩
      refine closure_mono ?_ this
      rintro y ⟨hy, hy'⟩ (h' | h')
      exacts [hy' h', hy h']
    · simp only [U₁, mem_compl_iff, mem_union, not_or] at hx
      exact ⟨fun h' => hx.1 (subset_closure h'), hx.2⟩
  -- the straightening, carried to the manifold
  obtain ⟨H, hHout, hH⟩ := exists_straighten
  set C := closedBall (0 : Space) 100
  have hCt : C ⊆ ψ.target := (closedBall_subset_closedBall (by norm_num)).trans hball
  have hC : ∀ p ∉ C, H p = p := fun p hp => hHout p (by
    by_contra! hb
    obtain ⟨b0, b1, b2⟩ := hb
    refine hp (mem_closedBall_zero_iff.2 ?_)
    nlinarith [norm_sq_space p, norm_nonneg p, sq_abs (p 0), sq_abs (p 1), sq_abs (p 2),
      abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)])
  have hC' : ∀ p ∉ C, H.symm p = p := fun p hp => by
    conv_lhs => rw [← hC p hp]
    exact H.symm_apply_apply p
  have hcont : ∀ G : Space ≃ₜ Space, (∀ p ∉ C, G p = p) →
      Continuous (transplant ψ.symm G) := fun G hG => continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ ψ.source
    · refine ContinuousAt.congr (f := fun z => ψ.symm (G (ψ z))) ?_
        ((ψ.open_source.eventually_mem hy).mono fun y' hy' => ?_)
      · exact (ψ.continuousAt_symm (by
          exact apply_mem_source (e := ψ.symm) hCt (g := G.symm) (fun p hp => by
            conv_lhs => rw [← hG p hp]
            exact G.symm_apply_apply p) G.symm_apply_apply (ψ.map_source hy))).comp
          (G.continuous.continuousAt.comp (ψ.continuousAt hy))
      · exact (transplant_apply (e := ψ.symm) (f := G) (ψ.map_source hy')).symm.trans
          (congrArg _ (ψ.left_inv hy'))
    · have hK : IsClosed (ψ.symm '' C) :=
        ((isCompact_closedBall (0 : Space) 100).image_of_continuousOn
          (ψ.continuousOn_symm.mono hCt)).isClosed
      have hyK : y ∉ ψ.symm '' C := fun ⟨p, hp, e⟩ => hy (e ▸ ψ.map_target (hCt hp))
      refine ContinuousAt.congr continuousAt_id ((hK.isOpen_compl.eventually_mem hyK).mono ?_)
      exact fun y' hy' => (transplant_of_notMem (e := ψ.symm) hG hy').symm
  let φ : M ≃ₜ M :=
    { toFun := transplant ψ.symm H
      invFun := transplant ψ.symm H.symm
      left_inv := transplant_transplant hCt hC' H.symm_apply_apply
      right_inv := transplant_transplant hCt hC H.apply_symm_apply
      continuous_toFun := hcont H hC
      continuous_invFun := hcont H.symm hC' }
  have hφψ : ∀ x ∈ ψ.source, φ x ∈ ψ.source ∧ ψ (φ x) = H (ψ x) := fun x hx => by
    have e : φ x = ψ.symm (H (ψ x)) := by
      show transplant ψ.symm H x = _
      conv_lhs => rw [← ψ.left_inv hx]
      exact transplant_apply (e := ψ.symm) (ψ.map_source hx)
    have ht : H (ψ x) ∈ ψ.target :=
      apply_mem_source (e := ψ.symm) hCt hC' H.symm_apply_apply (ψ.map_source hx)
    exact ⟨e ▸ ψ.map_target ht, e ▸ ψ.right_inv ht⟩
  have hφout : ∀ x ∉ ψ.source, φ x = x := fun x hx =>
    if_neg (show x ∉ ψ.symm.target from hx)
  -- off a compact set the two sides agree
  set K := ψ.symm '' closedBall (0 : Space) 46
  have hKt : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hoff : ∀ x ∉ K, x ∈ V ↔ x ∈ U := fun x hx => by
    by_cases hs : x ∈ ψ.source
    · rw [(hin x hs).1, (hin x hs).2, BirthModel.height_zero_eq_flat]
      by_contra! hlt
      exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (ψ x)]), ψ.left_inv hs⟩
    · exact hout x hs
  have hclout : ∀ x ∉ ψ.source, x ∈ closure V ↔ x ∈ closure U := fun x hx => by
    have hK : IsClosed K := ((isCompact_closedBall (0 : Space) 46).image_of_continuousOn
      (ψ.continuousOn_symm.mono hKt)).isClosed
    have hxK : x ∉ K := fun ⟨p, hp, e⟩ => hx (e ▸ ψ.map_target (hKt hp))
    rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
    exact frequently_congr ((hK.isOpen_compl.eventually_mem hxK).mono hoff)
  have hUV : φ '' U₁ = closure V := by
    have key : ∀ x, x ∈ U₁ ↔ φ x ∈ closure V := fun x => by
      by_cases hx : x ∈ ψ.source
      · obtain ⟨hs, hv⟩ := hφψ x hx
        rw [hclV _ hs, hv, height_eq_bentHeight, ← hH, mem_union, hclU x hx, hmemHd x hx,
          handleHeight, min_le_iff, ← flat_eq_flatHeight]
        constructor
        · rintro (h' | ⟨-, h'⟩)
          exacts [.inl h', .inr h']
        · rintro (h' | h')
          · exact .inl h'
          · rcases le_or_gt (flat 1 (-1) (ψ x)) 0 with hF | hF
            exacts [.inl hF, .inr ⟨hF.le, h'⟩]
      · rw [hφout x hx, hclout x hx, mem_union]
        exact or_iff_left fun ⟨z, _, e⟩ => hx (e ▸ hjs z)
    ext y
    refine ⟨fun ⟨x, hx, e⟩ => e ▸ (key x).1 hx, fun hy =>
      ⟨φ.symm y, (key _).2 ((φ.apply_symm_apply y).symm ▸ hy), φ.apply_symm_apply y⟩⟩
  refine ⟨φ, ?_, U₁, V₁, ⟨j, hj, hpre.1, hpre.2, rfl, rfl⟩, hUV, ?_⟩
  · -- it is the identity near a point
    set p₀ : Space := EuclideanSpace.single 0 (110 : ℝ)
    have hp₀ : p₀ ∈ ψ.target := hball (by simp [p₀]; norm_num)
    have hK : IsClosed (ψ.symm '' C) :=
      ((isCompact_closedBall (0 : Space) 100).image_of_continuousOn
        (ψ.continuousOn_symm.mono hCt)).isClosed
    have hx₀ : ψ.symm p₀ ∉ ψ.symm '' C := fun ⟨p, hp, e⟩ => by
      rw [ψ.symm.injOn (hCt hp) hp₀ e, mem_closedBall_zero_iff] at hp
      norm_num [p₀] at hp
    refine isTopologicallyOrientationPreserving_of_at φ.continuous φ.injective (x := ψ.symm p₀)
      (IsTopologicallyOrientationPreservingAt.congr (f := id)
        ((hK.isOpen_compl.eventually_mem hx₀).mono fun y hy =>
          (transplant_of_notMem (e := ψ.symm) hC hy).symm) ?_)
    have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
    exact (isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
      (isOrientationPreserving_id _)).at _
  · rw [hV₁, φ.image_closure, image_compl_eq φ.bijective, hUV]

end Canon.CassonHeegaard
