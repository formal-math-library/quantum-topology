/-
The standard pair of pants as a smooth surface with boundary.
-/
import Canon.Lemmas.Surface.CircleDomain
import Canon.Surface.PlanarModel

/-!
# The standard pair of pants as a surface

The disc of radius `2` with holes of radius `1/2` about `-1` and `1` is a circle domain with
connected interior; each of its three circles has one lowest point.

## Main results

* `Surface.PantsModel.pants`, `Surface.PantsModel.lift`: the surface and the map of the plane.
* `Surface.PantsModel.isPreconnected_inner`, `Surface.PantsModel.existsUnique_vertex`.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Surface.PantsModel

/-- The circles of the standard pair of pants. -/
def pants : CircleDomain 3 where
  centre := ![0, -1, 1]
  radius := ![2, 1 / 2, 1 / 2]
  side := ![1, -1, -1]
  radius_pos k := by fin_cases k <;> simp
  side_eq k := by fin_cases k <;> simp
  separated k j hkj z hz := by
    have h1 := norm_add_le (z - 1) (1 : ℂ)
    have h2 := norm_add_le (z + 1) (-1 : ℂ)
    have h3 := norm_sub_norm_le z (1 : ℂ)
    have h4 := norm_sub_norm_le z (-1 : ℂ)
    have h5 : ‖(2 : ℂ)‖ ≤ ‖z + 1‖ + ‖z - 1‖ := by
      have h := norm_sub_le (z + 1) (z - 1)
      rwa [show z + 1 - (z - 1) = (2 : ℂ) by ring] at h
    simp only [sub_neg_eq_add, norm_neg, norm_one, sub_add_cancel, add_neg_cancel_right,
      Complex.norm_ofNat] at h1 h2 h3 h4 h5
    fin_cases k <;> fin_cases j <;> (try exact absurd rfl hkj) <;>
      simp at hz ⊢ <;> nlinarith [norm_nonneg z, norm_nonneg (z - 1), norm_nonneg (z + 1)]

/-- The pair of pants. -/
abbrev Pants : Type := pants.carrier

theorem carrier_eq : pants.carrier = Planar.holedDisc 2 Planar.pantsHoles := by
  ext z
  simp only [CircleDomain.carrier, CircleDomain.defining, pants, Planar.holedDisc,
    Planar.pantsHoles, mem_ofPred_eq, Fin.forall_fin_succ, Finset.mem_insert,
    Finset.mem_singleton, mem_sdiff, mem_closedBall, mem_iUnion, exists_prop,
    mem_ball, dist_eq_norm]
  simp [sq_le_sq₀, norm_nonneg]
  intro _
  rw [← inv_pow, sq_le_sq₀ (by norm_num) (norm_nonneg _), sq_le_sq₀ (by norm_num) (norm_nonneg _)]

theorem inner_eq : pants.inner = Planar.openHoledDisc 2 Planar.pantsHoles := by
  ext z
  simp only [CircleDomain.inner, CircleDomain.defining, pants, Planar.openHoledDisc,
    Planar.pantsHoles, mem_ofPred_eq, Fin.forall_fin_succ, Finset.mem_insert,
    Finset.mem_singleton, mem_sdiff, mem_ball, mem_iUnion, exists_prop,
    mem_closedBall, dist_eq_norm]
  simp [sq_lt_sq₀, norm_nonneg]
  intro _
  rw [← inv_pow, sq_lt_sq₀ (by norm_num) (norm_nonneg _), sq_lt_sq₀ (by norm_num) (norm_nonneg _)]

theorem circles_eq : Planar.circles 2 Planar.pantsHoles =
    range fun k => sphere (pants.centre k) (pants.radius k) := by
  ext C
  simp [Planar.circles, Planar.pantsHoles, pants, Fin.exists_fin_succ, eq_comm]

theorem vertices_eq : Planar.vertices 2 Planar.pantsHoles =
    {Planar.outerPoint, Planar.leftPoint, Planar.rightPoint} := by
  ext z
  simp [Planar.vertices, Planar.pantsHoles, Planar.outerPoint, Planar.leftPoint,
    Planar.rightPoint, eq_comm]

theorem vertices_subset : Planar.vertices 2 Planar.pantsHoles ⊆ pants.carrier \ pants.inner := by
  rw [vertices_eq]
  intro z hz
  refine pants.mem_sdiff_inner.2 ?_
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp [pants, Planar.outerPoint]⟩
  · exact ⟨1, by
      simp [pants, Planar.leftPoint]
      rw [show (-1 - Complex.I / 2 + 1 : ℂ) = -(Complex.I / 2) by ring]
      simp⟩
  · exact ⟨2, by simp [pants, Planar.rightPoint]⟩

/-- A map of the plane onto the pair of pants which is the identity on it. -/
def lift (z : ℂ) : Pants :=
  open Classical in
  if h : z ∈ pants.carrier then ⟨z, h⟩
  else ⟨Planar.outerPoint, (vertices_subset (by simp [vertices_eq])).1⟩

theorem val_lift {z : ℂ} (hz : z ∈ pants.carrier) : (lift z : ℂ) = z := by
  simp [lift, hz]

theorem lift_val (p : Pants) : lift p = p :=
  Subtype.ext (val_lift p.2)

theorem lift_image {A : Set ℂ} (hA : A ⊆ pants.carrier) :
    lift '' A = Subtype.val ⁻¹' A := by
  ext p
  refine ⟨?_, fun hp => ⟨p, hp, lift_val p⟩⟩
  rintro ⟨z, hz, rfl⟩
  rwa [mem_preimage, val_lift (hA hz)]

theorem injOn_lift : InjOn lift pants.carrier := fun z hz w hw h => by
  rw [← val_lift hz, ← val_lift hw, h]

theorem continuousOn_lift : ContinuousOn lift pants.carrier :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (continuousOn_id.congr fun _ hz => val_lift hz)

/-- The interior of the standard pair of pants is preconnected. -/
theorem isPreconnected_inner : IsPreconnected pants.inner := by
  let lo : ℝ → ℝ := fun x => Real.sqrt (1 / 4 - (|x| - 1) ^ 2)
  let up : ℝ → ℝ := fun x => Real.sqrt (4 - x ^ 2)
  let F : ℝ × ℝ → ℂ := fun p =>
     (p.1 : ℂ) + ((lo p.1 + p.2 * (up p.1 - lo p.1) : ℝ) : ℂ) * Complex.I
  have hlt : ∀ x ∈ Ioo (-2 : ℝ) 2, lo x < up x := by
    intro x hx
    refine Real.sqrt_lt_sqrt_iff_of_pos ?_ |>.2 ?_
    · nlinarith [hx.1, hx.2]
    · have : |x| < 2 := abs_lt.2 hx
      nlinarith [sq_abs x]
  have hmem : ∀ z : ℂ, z ∈ pants.inner ↔
      ‖z‖ ^ 2 < 4 ∧ 1 / 4 < ‖z + 1‖ ^ 2 ∧ 1 / 4 < ‖z - 1‖ ^ 2 := by
    intro z
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  set up₀ : Set ℂ := pants.inner ∩ {z | 0 < z.im} with hup
  have hup_eq : up₀ = F '' (Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) := by
    ext z
    simp only [hup, mem_inter_iff, hmem, Complex.sq_norm, Complex.normSq_apply, mem_ofPred_eq,
      mem_image, mem_prod, mem_Ioo, Prod.exists]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, him⟩
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, add_zero, sub_zero] at h1 h2
      have hx1 : -2 < z.re := by nlinarith
      have hx2 : z.re < 2 := by nlinarith
      have hl := hlt z.re ⟨hx1, hx2⟩
      have hlo : lo z.re < z.im := (Real.sqrt_lt' him).2 (by
        rcases le_total 0 z.re with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_nonpos h]; nlinarith)
      have hu : z.im < up z.re := (Real.lt_sqrt him.le).2 (by nlinarith)
      refine ⟨z.re, (z.im - lo z.re) / (up z.re - lo z.re), ⟨⟨hx1, hx2⟩, ?_, ?_⟩, ?_⟩
      · exact div_pos (sub_pos.2 hlo) (sub_pos.2 hl)
      · rw [div_lt_one (sub_pos.2 hl)]; linarith
      · simp only [F, div_mul_cancel₀ _ (sub_pos.2 hl).ne', add_sub_cancel]
        exact Complex.re_add_im z
    · rintro ⟨x, t, ⟨⟨hx1, hx2⟩, ht0, ht1⟩, rfl⟩
      have hl := hlt x ⟨hx1, hx2⟩
      have hl0 : 0 ≤ lo x := Real.sqrt_nonneg _
      set y := lo x + t * (up x - lo x) with hy
      have hy1 : lo x < y := by nlinarith
      have hy2 : y < up x := by nlinarith
      have hyu : y ^ 2 < 4 - x ^ 2 := (Real.lt_sqrt (hl0.trans hy1.le)).1 hy2
      have hyl : 1 / 4 - (|x| - 1) ^ 2 < y ^ 2 := (Real.sqrt_lt' (hl0.trans_lt hy1)).1 hy1
      simp only [F, ← hy, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, zero_add,
        add_zero, sub_self]
      refine ⟨⟨by nlinarith, ?_, ?_⟩, hl0.trans_lt hy1⟩ <;>
        rcases le_total 0 x with h | h <;>
        first
        | (rw [abs_of_nonneg h] at hyl; nlinarith)
        | (rw [abs_of_nonpos h] at hyl; nlinarith)
  have hU : IsPreconnected up₀ := hup_eq ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image F
    (by fun_prop)
  let A : Set ℂ := pants.inner ∩ {z | 0 ≤ z.im}
  have hA : IsPreconnected A := by
    refine hU.subset_closure (inter_subset_inter_right _ fun z (hz : 0 < z.im) => hz.le) ?_
    rintro z ⟨hz, him⟩
    refine mem_closure_iff.2 fun o ho hzo => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ho.inter pants.isOpen_inner) z ⟨hzo, hz⟩
    have hw : z + (ε / 2 : ℝ) * Complex.I ∈ ball z ε := by
      simp [dist_eq_norm, abs_of_pos hε, hε]
    exact ⟨_, (hball hw).1, (hball hw).2, by
      change 0 < (z + (ε / 2 : ℝ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im, Complex.I_re]
      have : 0 ≤ z.im := him
      linarith⟩
  have hB : IsPreconnected (starRingEnd ℂ '' A) := hA.image _ (by fun_prop)
  have hconj : ∀ z, z ∈ pants.inner → starRingEnd ℂ z ∈ pants.inner := by
    intro z hz
    rw [hmem] at hz ⊢
    simpa [Complex.sq_norm, Complex.normSq_apply] using hz
  have h0 : (0 : ℂ) ∈ A := ⟨(hmem 0).2 (by norm_num), le_refl (0 : ℝ)⟩
  have hcover : pants.inner = A ∪ starRingEnd ℂ '' A := by
    ext z
    constructor
    · intro hz
      rcases le_total 0 z.im with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨starRingEnd ℂ z, ⟨hconj z hz, by simpa using h⟩, Complex.conj_conj z⟩
    · rintro (⟨hz, -⟩ | ⟨w, ⟨hw, -⟩, rfl⟩)
      · exact hz
      · exact hconj w hw
  rw [hcover]
  exact hA.union 0 h0 ⟨0, h0, map_zero _⟩ hB

/-- The boundary of the pair of pants. -/
theorem boundary_eq :
    (𝓡∂ 2).boundary Pants = Subtype.val ⁻¹' (pants.carrier \ pants.inner) :=
  pants.boundary_eq

/-- Each boundary circle of the pair of pants has exactly one of the lowest points. -/
theorem existsUnique_vertex (p : Pants) (hp : p ∈ (𝓡∂ 2).boundary Pants) :
    ∃! q : Pants, q ∈ Subtype.val ⁻¹' Planar.vertices 2 Planar.pantsHoles ∧
      q ∈ connectedComponentIn ((𝓡∂ 2).boundary Pants) p := by
    obtain ⟨k, hk⟩ := pants.mem_boundary.1 hp
    rw [pants.connectedComponentIn_boundary hk]
    have hv : ∃! v, v ∈ Planar.vertices 2 Planar.pantsHoles ∧
        v ∈ sphere (pants.centre k) (pants.radius k) := by
      rw [vertices_eq]
      refine ⟨![Planar.outerPoint, Planar.leftPoint, Planar.rightPoint] k, ⟨?_, ?_⟩, ?_⟩
      · fin_cases k <;> simp
      · fin_cases k <;> simp [pants, Planar.outerPoint, Planar.leftPoint, Planar.rightPoint]
        rw [show (-1 - Complex.I / 2 + 1 : ℂ) = -(Complex.I / 2) by ring]
        simp
      · rintro v ⟨hv, hs⟩
        have hne : ∀ u : ℂ, ∀ r : ℝ, 0 ≤ r → ‖u‖ = r → ‖u‖ ^ 2 = r ^ 2 := fun u r _ h => by rw [h]
        rw [mem_sphere, dist_eq_norm] at hs
        have h := hne _ _ (pants.radius_pos k).le hs
        rcases hv with rfl | rfl | rfl <;> fin_cases k <;> first
          | rfl
          | (exfalso; simp [pants, Planar.outerPoint, Planar.leftPoint, Planar.rightPoint,
              Complex.sq_norm, Complex.normSq_apply] at h; norm_num at h)
    obtain ⟨v, ⟨hv1, hv2⟩, huniq⟩ := hv
    refine ⟨⟨v, (vertices_subset hv1).1⟩, ⟨hv1, hv2⟩, fun q hq => Subtype.ext (huniq q ⟨hq.1, hq.2⟩)⟩

end Surface.PantsModel
