/-
Thinning tunnels: squeezing their charts towards the axes.
-/
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold3.TunnelFilling.Basic
import Canon.Manifold3.TunnelNumber

/-!
# Thinning tunnels

A neighbourhood `S ∪ ⋃ φ i '' tunnelModel` of a set `S` with tunnels, given by charts `φ i` in
which `S` is `1 ≤ |z|`, is carried by a diffeomorphism of the manifold preserving `S` onto the
neighbourhood with the tunnels made thin by any factor.

## Main results

* `Manifold3.TunnelFilling.exists_diffeomorph_squeeze`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold3.TunnelFilling

/-- The part of the tunnel model strictly between the planes `|z| = 1`. -/
def tunnelPiece : Set E3 := tunnelModel ∩ {q | |q 2| < 1}

/-- The tunnel piece lies in the open cylinder of radius one. -/
theorem sq_add_sq_lt_one_of_mem_tunnelPiece {q : E3} (h : q ∈ tunnelPiece) :
    q 0 ^ 2 + q 1 ^ 2 < 1 := by
  obtain ⟨h1, h2⟩ := h
  by_contra hq
  rw [not_lt] at hq
  rw [tunnelModel, mem_ofPred_eq, Real.smoothTransition.one_of_one_le hq, sub_self, mul_zero,
    add_zero, one_le_sq_iff_one_le_abs] at h1
  exact absurd h2 (not_lt.2 h1)

/-- The tunnel model is the union of `1 ≤ |z|` and the tunnel piece. -/
theorem tunnelModel_eq : tunnelModel = {q : E3 | 1 ≤ |q 2|} ∪ tunnelPiece := by
  ext q
  constructor
  · intro h
    rcases lt_or_ge |q 2| 1 with h' | h'
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl h'
  · rintro (h | h)
    · have := Real.smoothTransition.le_one (q 0 ^ 2 + q 1 ^ 2)
      rw [tunnelModel, mem_ofPred_eq]
      nlinarith [one_le_sq_iff_one_le_abs (q 2) |>.2 h]
    · exact h.1

/-- A set with tunnels is the set with the tunnel pieces. -/
theorem union_tunnelModel_eq {ι M : Type*} {φ : ι → E3 → M} {S : Set M}
    (hS : ∀ i, φ i ⁻¹' S = {q | 1 ≤ |q 2|}) :
    S ∪ ⋃ i, φ i '' tunnelModel = S ∪ ⋃ i, φ i '' tunnelPiece := by
  simp only [tunnelModel_eq, image_union, iUnion_union_distrib, ← union_assoc]
  congr 1
  refine union_eq_left.2 (iUnion_subset fun i => ?_)
  rw [← hS i]
  exact image_preimage_subset _ _

/-- The radial factor of the squeeze. -/
def squeezeFactor (δ : ℝ) (q : E3) : ℝ :=
  1 - Real.smoothTransition ((16 - q 2 ^ 2) / 7) * (1 - δ) *
    (1 - Real.smoothTransition ((q 0 ^ 2 + q 1 ^ 2 - 4) / 5))

/-- The squeeze: it multiplies the first two coordinates by `δ` near the segment `|z| ≤ 3` of the
axis and is the identity away from it. -/
def squeeze (δ : ℝ) (q : E3) : E3 :=
  WithLp.toLp 2 ![squeezeFactor δ q * q 0, squeezeFactor δ q * q 1, q 2]

/-- The linear squeeze `(x, y, z) ↦ (δ x, δ y, z)`. -/
def thin (δ : ℝ) (q : E3) : E3 := WithLp.toLp 2 ![δ * q 0, δ * q 1, q 2]

variable {δ : ℝ}

/-- The first coordinate of the squeeze. -/
@[simp] theorem squeeze_zero (q : E3) : squeeze δ q 0 = squeezeFactor δ q * q 0 := rfl

/-- The second coordinate of the squeeze. -/
@[simp] theorem squeeze_one (q : E3) : squeeze δ q 1 = squeezeFactor δ q * q 1 := rfl

/-- The squeeze keeps the third coordinate. -/
@[simp] theorem squeeze_two (q : E3) : squeeze δ q 2 = q 2 := rfl

/-- Near the segment the squeeze is linear. -/
theorem squeeze_eq_thin {q : E3} (h : q 0 ^ 2 + q 1 ^ 2 ≤ 4) (hz : |q 2| ≤ 3) :
    squeeze δ q = thin δ q := by
  have hz' : q 2 ^ 2 ≤ 9 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (q 2)]
  have hg : squeezeFactor δ q = δ := by
    rw [squeezeFactor, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
      <;> linarith
  simp [squeeze, thin, hg]

/-- Away from the segment the squeeze is the identity. -/
theorem squeeze_eq_self {q : E3} (h : q ∉ Metric.closedBall (0 : E3) 5) : squeeze δ q = q := by
  rw [mem_closedBall_zero_iff, not_le, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.lt_sqrt (by norm_num)] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have hg : squeezeFactor δ q = 1 := by
    rcases le_or_gt 16 (q 2 ^ 2) with h2 | h2
    · rw [squeezeFactor, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    · rw [squeezeFactor, Real.smoothTransition.one_of_one_le
        (show 1 ≤ (q 0 ^ 2 + q 1 ^ 2 - 4) / 5 by linarith)]
      ring
  ext i
  fin_cases i <;> simp [hg]

/-- The squeeze is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ (squeeze δ) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hg : ContDiff ℝ ∞ (squeezeFactor δ) :=
    contDiff_const.sub (((Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((hc 2).pow 2)).div_const 7)).mul contDiff_const).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (((((hc 0).pow 2).add ((hc 1).pow 2)).sub contDiff_const).div_const 5))))
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact hg.mul (hc 0)
  · exact hg.mul (hc 1)
  · exact hc 2

/-- The radial factor, as a function of the squared distance to the axis and the height. -/
def squeezeProfile (δ u z : ℝ) : ℝ :=
  1 - Real.smoothTransition ((16 - z ^ 2) / 7) * (1 - δ) *
    (1 - Real.smoothTransition ((u - 4) / 5))

/-- The squared distance to the axis grows strictly under the squeeze. -/
theorem strictMonoOn_profile (hδ : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ) :
    StrictMonoOn (fun u => squeezeProfile δ u z ^ 2 * u) (Ici 0) ∧
      ∀ u, δ ≤ squeezeProfile δ u z := by
  have hβ := Real.smoothTransition.nonneg ((16 - z ^ 2) / 7)
  have hβ1 := Real.smoothTransition.le_one ((16 - z ^ 2) / 7)
  have hb : ∀ u, δ ≤ squeezeProfile δ u z := fun u => by
    have h1 := Real.smoothTransition.nonneg ((u - 4) / 5)
    have h2 := Real.smoothTransition.le_one ((u - 4) / 5)
    unfold squeezeProfile
    nlinarith [mul_le_mul hβ1 (show 1 - Real.smoothTransition ((u - 4) / 5) ≤ 1 by linarith)
      (by linarith) zero_le_one]
  refine ⟨fun a ha b hb' hab => ?_, hb⟩
  have hmono : squeezeProfile δ a z ≤ squeezeProfile δ b z := by
    have := Real.smoothTransition.monotone (show (a - 4) / 5 ≤ (b - 4) / 5 by linarith)
    unfold squeezeProfile
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hδ1)]
  have h1 : squeezeProfile δ a z ^ 2 ≤ squeezeProfile δ b z ^ 2 :=
    pow_le_pow_left₀ (hδ.le.trans (hb a)) hmono 2
  have h2 : 0 < squeezeProfile δ b z ^ 2 := pow_pos (hδ.trans_le (hb b)) 2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 ha) (mul_lt_mul_of_pos_left hab h2)

/-- The squeeze is a bijection of space. -/
theorem bijective_squeeze (hδ : 0 < δ) (hδ1 : δ ≤ 1) : Bijective (squeeze δ) := by
  constructor
  · intro p q h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 : p 2 = q 2 := congrArg (· 2) h
    simp only [squeeze_zero, squeeze_one] at h0 h1
    obtain ⟨hm, hb⟩ := strictMonoOn_profile hδ hδ1 (q 2)
    have hu : p 0 ^ 2 + p 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
      refine hm.injOn (by simp; positivity) (by simp; positivity) ?_
      show squeezeProfile δ (p 0 ^ 2 + p 1 ^ 2) (q 2) ^ 2 * _ =
        squeezeProfile δ (q 0 ^ 2 + q 1 ^ 2) (q 2) ^ 2 * _
      have e0 := congrArg (· ^ 2) h0
      have e1 := congrArg (· ^ 2) h1
      simp only [squeezeFactor, h2] at e0 e1
      simp only [squeezeProfile]
      linear_combination e0 + e1
    have hg : squeezeFactor δ p = squeezeFactor δ q := by simp only [squeezeFactor, hu, h2]
    have hne : squeezeFactor δ q ≠ 0 := (hδ.trans_le (hb _)).ne'
    rw [hg] at h0 h1
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hne h0
    · exact mul_left_cancel₀ hne h1
    · exact h2
  · intro p
    obtain ⟨-, hb⟩ := strictMonoOn_profile hδ hδ1 (p 2)
    set U := p 0 ^ 2 + p 1 ^ 2 with hU
    have hU0 : 0 ≤ U := by positivity
    have hc : Continuous fun u => squeezeProfile δ u (p 2) ^ 2 * u := by
      unfold squeezeProfile
      exact ((continuous_const.sub (continuous_const.mul (continuous_const.sub
        (Real.smoothTransition.continuous.comp
          ((continuous_id.sub continuous_const).div_const 5))))).pow 2).mul continuous_id
    obtain ⟨u, ⟨hu0, -⟩, hu⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ U / δ ^ 2 by positivity)
      hc.continuousOn (show U ∈ Icc _ _ from ⟨by simpa using hU0, by
        have h1 := pow_le_pow_left₀ hδ.le (hb (U / δ ^ 2)) 2
        calc U = δ ^ 2 * (U / δ ^ 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)⟩)
    set g := squeezeProfile δ u (p 2)
    have hg : g ≠ 0 := (hδ.trans_le (hb u)).ne'
    simp only at hu
    refine ⟨WithLp.toLp 2 ![p 0 / g, p 1 / g, p 2], ?_⟩
    have hF : squeezeFactor δ (WithLp.toLp 2 ![p 0 / g, p 1 / g, p 2]) = g := by
      have hu' : (p 0 / g) ^ 2 + (p 1 / g) ^ 2 = u := by
        rw [div_pow, div_pow, ← add_div, ← hU, ← hu, mul_div_cancel_left₀ _ (pow_ne_zero 2 hg)]
      show squeezeProfile δ ((p 0 / g) ^ 2 + (p 1 / g) ^ 2) (p 2) = g
      rw [hu']
    ext i
    fin_cases i <;> simp [hF, mul_div_cancel₀ _ hg]

/-- The differential of the squeeze is bijective. -/
theorem bijective_fderiv_squeeze (hδ : 0 < δ) (hδ1 : δ ≤ 1) (q : E3) :
    Bijective (fderiv ℝ (squeeze δ) q) := by
  refine (LinearMap.injective_iff_surjective (f := (fderiv ℝ (squeeze δ) q).toLinearMap)).1 ?_ |>
    fun hs => ⟨?_, hs⟩
  on_goal 2 => exact (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (squeeze δ) q).toLinearMap)).2 hs
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hd : Differentiable ℝ (squeeze δ) := contDiff_squeeze.differentiable (by simp)
  have hline : HasDerivAt (fun t : ℝ => squeeze δ (q + t • v)) (fderiv ℝ (squeeze δ) q v) 0 := by
    have h1 : HasFDerivAt (squeeze δ) (fderiv ℝ (squeeze δ) q) (q + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hd q).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q)
    rwa [one_smul] at h2
  have hv' : fderiv ℝ (squeeze δ) q v = 0 := hv
  rw [hv'] at hline
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => squeeze δ (q + t • v) i) 0 0 := fun i => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [map_zero] at h
    exact h
  have hlin : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (q + t • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (q i)
  have hv2 : v 2 = 0 := (hlin 2).unique (hcomp 2)
  set u : ℝ := q 0 ^ 2 + q 1 ^ 2
  set β := Real.smoothTransition ((16 - q 2 ^ 2) / 7)
  set d := deriv Real.smoothTransition ((u - 4) / 5)
  set g := squeezeFactor δ q with hg
  have hd0 : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
  set w := q 0 * v 0 + q 1 * v 1
  have hfac : HasDerivAt (fun t : ℝ => squeezeFactor δ (q + t • v))
      (β * (1 - δ) * (d * (2 * w / 5))) 0 := by
    have hu : HasDerivAt
        (fun t : ℝ => ((q + t • v) 0 ^ 2 + (q + t • v) 1 ^ 2 - 4) / 5) (2 * w / 5) 0 := by
      refine (((((hlin 0).pow 2).add ((hlin 1).pow 2)).sub_const 4).div_const 5).congr_deriv ?_
      simp [w]
      ring
    have hS : HasDerivAt Real.smoothTransition d
        (((q + (0 : ℝ) • v) 0 ^ 2 + (q + (0 : ℝ) • v) 1 ^ 2 - 4) / 5) := by
      simpa [d, u] using
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h2 := ((hS.comp 0 hu).const_sub 1).const_mul (β * (1 - δ))
    refine ((h2.const_sub 1).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [squeezeFactor, β, hv2]
  have key : ∀ i : Fin 3, i ≠ 2 →
      β * (1 - δ) * (d * (2 * w / 5)) * q i + g * v i = 0 := fun i hi => by
    refine HasDerivAt.unique ?_ (hcomp i)
    have h := hfac.mul (hlin i)
    simp only [zero_smul, add_zero] at h
    fin_cases i
    · exact h
    · exact h
    · exact absurd rfl hi
  have hw : w = 0 := by
    have h0 := key 0 (by decide)
    have h1 := key 1 (by decide)
    have hgpos : δ ≤ g := (strictMonoOn_profile hδ hδ1 (q 2)).2 u
    have hcoef : 0 < g + β * (1 - δ) * (d * (2 / 5)) * u := by
      have h1 := Real.smoothTransition.nonneg ((16 - q 2 ^ 2) / 7)
      have h2 : 0 ≤ u := by positivity
      have h3 : 0 ≤ β * (1 - δ) := mul_nonneg h1 (sub_nonneg.2 hδ1)
      have h4 : 0 ≤ β * (1 - δ) * (d * (2 / 5)) * u := by positivity
      linarith
    have hz : (g + β * (1 - δ) * (d * (2 / 5)) * u) * w = 0 := by
      simp only [u, w] at h0 h1 ⊢
      linear_combination q 0 * h0 + q 1 * h1
    exact (mul_eq_zero.1 hz).resolve_left hcoef.ne'
  have hg0 : g ≠ 0 := (hδ.trans_le ((strictMonoOn_profile hδ hδ1 (q 2)).2 u)).ne'
  ext i
  fin_cases i
  · simpa [hw, hg0] using key 0 (by decide)
  · simpa [hw, hg0] using key 1 (by decide)
  · simpa using hv2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]

omit [T2Space M] in
/-- An injective local diffeomorphism of space has a left inverse which is smooth on its image. -/
theorem exists_leftInverse {φ : E3 → M} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) : ∃ g : M → E3, LeftInverse g φ ∧
      ∀ x ∈ range φ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x := by
  refine ⟨invFun φ, leftInverse_invFun hinj, ?_⟩
  rintro _ ⟨q, rfl⟩
  obtain ⟨Φ, hq, hΦ⟩ := hφ q
  have hmem : φ q ∈ Φ.target := hΦ hq ▸ Φ.map_source' hq
  refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds hmem] with y hy
  have h1 : φ (Φ.invFun y) = y := by
    rw [hΦ (Φ.map_target' hy)]
    exact Φ.right_inv' hy
  conv_lhs => rw [← h1]
  exact leftInverse_invFun hinj _

/-- The squeeze in the chart `φ`, extended by the identity. -/
theorem exists_diffeomorph_squeeze_one {φ : E3 → M} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Ξ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ q, Ξ (φ q) = φ (squeeze δ q)) ∧
      ∀ x, x ∉ range φ → Ξ x = x := by
  obtain ⟨g, hg, hgs⟩ := exists_leftInverse hφ hinj
  obtain ⟨F, hF⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (contDiff_squeeze (δ := δ)).contMDiff (bijective_squeeze hδ hδ1)
    (fun q => by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_squeeze hδ hδ1 q)
  obtain ⟨Φ, -, hΦ⟩ := Manifold.exists_diffeomorph_implant (V := ℝ) (I := 𝓡 3) hφ.contMDiff
    hφ.isOpen_range hg hgs (isCompact_closedBall (0 : E3) 5)
    (h := fun p => squeeze δ p.2) (contDiff_squeeze.comp contDiff_snd)
    (fun _ q hq => squeeze_eq_self hq)
    (fun _ => ⟨F.symm, F.symm.contMDiff.contDiff, fun q => by
      show F.symm (squeeze δ q) = q
      rw [← congrFun hF q]; exact F.symm_apply_apply q,
      fun q => by
        show squeeze δ (F.symm q) = q
        rw [← congrFun hF (F.symm q)]; exact F.apply_symm_apply q⟩)
  exact ⟨Φ 0, fun q => by rw [hΦ, Manifold.implant_apply hg],
    fun x hx => by rw [hΦ, Manifold.implant_of_notMem _ hx]⟩

/-- The squeezes in finitely many charts with disjoint images. -/
theorem exists_diffeomorph_squeeze_finset {t : ℕ} {φ : Fin t → E3 → M}
    (hφ : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ i) ∧ Injective (φ i))
    (hdisj : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A : Finset (Fin t)) :
    ∃ Ξ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, (∀ i ∈ A, ∀ q, Ξ (φ i q) = φ i (squeeze δ q)) ∧
      ∀ x, (∀ i ∈ A, x ∉ range (φ i)) → Ξ x = x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, by simp, fun _ _ => rfl⟩
  | insert a A ha ih =>
    obtain ⟨Ξ, hΞ, hΞ'⟩ := ih
    obtain ⟨Φ, hΦ, hΦ'⟩ := exists_diffeomorph_squeeze_one (hφ a).1 (hφ a).2 hδ hδ1
    refine ⟨Ξ.trans Φ, fun i hi q => ?_, fun x hx => ?_⟩
    · rw [Diffeomorph.coe_trans, comp_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [hΞ' _ fun j hj h => (hdisj (ne_of_mem_of_not_mem hj ha)).le_bot ⟨h, mem_range_self q⟩,
          hΦ]
      · rw [hΞ i hi', hΦ' _ fun h =>
          (hdisj (ne_of_mem_of_not_mem hi' ha)).le_bot ⟨mem_range_self _, h⟩]
    · rw [Diffeomorph.coe_trans, comp_apply, hΞ' x fun i hi => hx i (Finset.mem_insert_of_mem hi),
        hΦ' x (hx a (Finset.mem_insert_self a A))]

/-- **Thinning the tunnels.**  A diffeomorphism of the manifold preserves `S` and carries `S` with
tunnels to `S` with the tunnels thinned by the factor `δ`. -/
theorem exists_diffeomorph_squeeze {t : ℕ} {φ : Fin t → E3 → M}
    (hφ : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ i) ∧ Injective (φ i))
    (hdisj : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) {S : Set M}
    (hS : ∀ i, φ i ⁻¹' S = {q | 1 ≤ |q 2|}) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Ξ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Ξ '' (S ∪ ⋃ i, φ i '' tunnelModel) =
      S ∪ ⋃ i, φ i '' (thin δ '' tunnelPiece) := by
  obtain ⟨Ξ, hΞ, hΞ'⟩ := exists_diffeomorph_squeeze_finset hφ hdisj hδ hδ1 Finset.univ
  refine ⟨Ξ, ?_⟩
  have hmem : ∀ x, Ξ x ∈ S ↔ x ∈ S := by
    intro x
    by_cases h : ∃ i, x ∈ range (φ i)
    · obtain ⟨i, q, rfl⟩ := h
      rw [hΞ i (Finset.mem_univ i)]
      change squeeze δ q ∈ φ i ⁻¹' S ↔ q ∈ φ i ⁻¹' S
      simp [hS i]
    · rw [hΞ' x fun i _ hi => h ⟨i, hi⟩]
  have hS' : Ξ '' S = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).2 hx
    · intro hy
      obtain ⟨x, rfl⟩ := Ξ.surjective y
      exact ⟨x, (hmem x).1 hy, rfl⟩
  rw [union_tunnelModel_eq hS, image_union, hS', image_iUnion]
  congr 1
  refine iUnion_congr fun i => ?_
  simp only [image_image]
  refine image_congr fun q hq => ?_
  rw [hΞ i (Finset.mem_univ i), squeeze_eq_thin ((sq_add_sq_lt_one_of_mem_tunnelPiece hq).le.trans
    (by norm_num)) ((show |q 2| ≤ 1 from le_of_lt hq.2).trans (by norm_num))]

end Manifold3.TunnelFilling
