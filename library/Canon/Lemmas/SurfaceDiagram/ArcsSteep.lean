/-
Link diagrams on a surface: a steep strand pushed across the neck of two arcs.
-/
import Canon.Lemmas.SurfaceDiagram.GraphPictureReparam
import Canon.Lemmas.SurfaceDiagram.LinesCrossing
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# A steep strand pushed across the neck of two arcs

In plane coordinates `(u, v)` let two arcs be the graphs `v = -roundedAbsAt μ u` and
`v = roundedAbsAt μ u`: away from the origin they are the lines `v = ∓|u|`, and they stay at
distance `1 / μ` from the `u`-axis.  A strand `v = k u` of slope larger than `1` which stays
outside the disc of radius `3 / μ` about the origin meets each arc exactly once, on the left of
the neck if it passes above the origin and on the right if it passes below.  Two such strands
which agree away from the neck give isotopic link diagrams.

## Main results

* `Skein.SurfaceDiagram.exists_sign_steep_of_pos_zero`,
  `Skein.SurfaceDiagram.exists_sign_steep_of_neg_zero`: the two abscissae over which a steep
  strand meets the arcs, with the signs of the differences and the slopes of the arcs there.
* `Skein.SurfaceDiagram.IsGraphPicture.isotopic_of_steep_of_arcs`: the graph pictures of the two
  arcs and of a steep strand on either side of the neck are isotopic.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-- A strictly increasing function of the line changes the sign of a difference as its
argument does. -/
theorem sign_sub_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (a b : ℝ) :
    SignType.sign (f a - f b) = SignType.sign (a - b) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [sign_neg (sub_neg.2 (hf h)), sign_neg (sub_neg.2 h)]
  · rw [h, sub_self, sub_self]
  · rw [sign_pos (sub_pos.2 (hf h)), sign_pos (sub_pos.2 h)]

/-- **A steep strand above the origin meets the two arcs on the left of the neck.**  Let `k`
have derivative larger than `1` everywhere, with `0 < k 0` and `k (-r) < -r`, and let its graph
stay outside the disc of radius `3 / μ` about the origin.  Then the graph meets the lower arc
`v = -roundedAbsAt μ u` over exactly one abscissa `u₁` and the upper arc `v = roundedAbsAt μ u`
over exactly one abscissa `u₂`, with `-r < u₁ < u₂ < 0`: the sums and differences have the signs
of `u - u₁` and `u - u₂`; near both abscissae the arcs are lines of slope `∓1`. -/
theorem exists_sign_steep_of_pos_zero {μ r : ℝ} (hμ : 0 < μ) {k : ℝ → ℝ}
    (hkd : ∀ u, 1 < deriv k u) (hk0 : 0 < k 0) (hkr : k (-r) < -r)
    (hk : ∀ u, 9 < (μ * u) ^ 2 + (μ * k u) ^ 2) :
    ∃ u₁ u₂ : ℝ, -r < u₁ ∧ u₁ < u₂ ∧ u₂ < 0 ∧
      (∀ u, SignType.sign (k u + roundedAbsAt μ u) = SignType.sign (u - u₁)) ∧
      (∀ u, SignType.sign (k u - roundedAbsAt μ u) = SignType.sign (u - u₂)) ∧
      deriv (roundedAbsAt μ) u₁ = -1 ∧ deriv (roundedAbsAt μ) u₂ = -1 := by
  have hdiff : Differentiable ℝ k := fun u =>
    differentiableAt_of_deriv_ne_zero (by linarith [hkd u])
  have hcont : Continuous k := hdiff.continuous
  have hmono : StrictMono k := strictMono_of_deriv_pos fun u => by linarith [hkd u]
  have hP : StrictMono fun u => k u + u := hmono.add_monotone monotone_id
  have hQ : StrictMono fun u => k u - u := by
    refine strictMono_of_deriv_pos fun u => ?_
    have h1 : deriv (fun u => k u - u) u = deriv k u - 1 :=
      ((hdiff u).hasDerivAt.sub (hasDerivAt_id u)).deriv
    rw [h1]
    linarith [hkd u]
  -- in the neck the strand is above the axis
  have hneck0 : ∀ u, (μ * u) ^ 2 < 2 → 0 < k u := by
    intro u hu
    by_contra hcon
    push Not at hcon
    rcases le_or_gt 0 u with h0 | h0
    · linarith [hmono.monotone h0]
    · obtain ⟨t, ht, hkt⟩ := intermediate_value_Icc h0.le hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (k u) (k 0) from ⟨hcon, hk0.le⟩)
      have h1 := hk t
      rw [hkt] at h1
      have a : μ * u ≤ μ * t := mul_le_mul_of_nonneg_left ht.1 hμ.le
      have b : μ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ.le ht.2
      nlinarith
  have hρsq : ∀ u, (μ * roundedAbsAt μ u) ^ 2 ≤ (μ * u) ^ 2 + 1 := by
    intro u
    have h := roundedAbsAt_sq_le hμ u
    have hμ2 : 0 < μ ^ 2 := by positivity
    have h1 : μ ^ 2 * roundedAbsAt μ u ^ 2 ≤ μ ^ 2 * (u ^ 2 + 1 / μ ^ 2) :=
      mul_le_mul_of_nonneg_left h hμ2.le
    have h2 : μ ^ 2 * (u ^ 2 + 1 / μ ^ 2) = (μ * u) ^ 2 + 1 := by
      field_simp
    rw [h2] at h1
    calc (μ * roundedAbsAt μ u) ^ 2 = μ ^ 2 * roundedAbsAt μ u ^ 2 := by ring
      _ ≤ _ := h1
  -- in the neck the strand is above both arcs
  have hneck : ∀ u, (μ * u) ^ 2 < 2 → roundedAbsAt μ u < k u := by
    intro u hu
    have h1 := hneck0 u hu
    have h2 := hk u
    have h3 := hρsq u
    have h4 := roundedAbsAt_pos hμ u
    by_contra hcon
    push Not at hcon
    have h5 : (μ * k u) ^ 2 ≤ (μ * roundedAbsAt μ u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hcon hμ.le) 2
    linarith
  have hout : ∀ u, 2 ≤ (μ * u) ^ 2 → roundedAbsAt μ u = |u| := fun u hu =>
    roundedAbsAt_eq_abs hμ (by rw [← sq]; exact hu)
  -- to the right of the origin the strand is above both arcs
  have hpos : ∀ u, 0 ≤ u → roundedAbsAt μ u < k u := by
    intro u hu
    rcases lt_or_ge ((μ * u) ^ 2) 2 with h | h
    · exact hneck u h
    · rw [hout u h, abs_of_nonneg hu]
      have h6 : k 0 - 0 ≤ k u - u := hQ.monotone hu
      linarith
  have hr : 0 < r := by
    by_contra hcon
    push Not at hcon
    have h6 : k 0 - 0 ≤ k (-r) - -r := hQ.monotone (by linarith)
    linarith
  -- the two abscissae
  obtain ⟨u₂, hu₂, hPu₂⟩ := intermediate_value_Ioo (f := fun u => k u + u)
    (by linarith : -r ≤ 0) (hcont.add continuous_id).continuousOn
    (show (0 : ℝ) ∈ Ioo (k (-r) + -r) (k 0 + 0) from ⟨by linarith, by linarith⟩)
  obtain ⟨u₁, hu₁, hQu₁⟩ := intermediate_value_Ioo (f := fun u => k u - u)
    (by linarith : -r ≤ 0) (hcont.sub continuous_id).continuousOn
    (show (0 : ℝ) ∈ Ioo (k (-r) - -r) (k 0 - 0) from ⟨by linarith, by linarith⟩)
  have hku₁ : k u₁ = u₁ := by
    have h : k u₁ - u₁ = 0 := hQu₁
    linarith
  have hku₂ : k u₂ = -u₂ := by
    have h : k u₂ + u₂ = 0 := hPu₂
    linarith
  have hu₁₂ : u₁ < u₂ := by
    refine hP.lt_iff_lt.1 ?_
    show k u₁ + u₁ < k u₂ + u₂
    linarith [hu₁.2]
  have h2u₁ : 4 < (μ * u₁) ^ 2 := by
    have h := hk u₁
    rw [hku₁] at h
    linarith
  have h2u₂ : 4 < (μ * u₂) ^ 2 := by
    have h := hk u₂
    have e : (μ * -u₂) ^ 2 = (μ * u₂) ^ 2 := by ring
    rw [hku₂, e] at h
    linarith
  -- the slope of the arcs on the left of the neck
  have hderiv : ∀ t, t < 0 → 2 < (μ * t) ^ 2 → deriv (roundedAbsAt μ) t = -1 := by
    intro t ht h2
    have hev : roundedAbsAt μ =ᶠ[𝓝 t] fun u => -u := by
      have hc : Continuous fun u : ℝ => (μ * u) ^ 2 := by fun_prop
      have hopen : IsOpen {u : ℝ | u < 0 ∧ 2 < (μ * u) ^ 2} :=
        (isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const hc)
      filter_upwards [hopen.mem_nhds ⟨ht, h2⟩] with u hu
      rw [hout u hu.2.le, abs_of_neg hu.1]
    rw [hev.deriv_eq]
    exact (hasDerivAt_neg t).deriv
  refine ⟨u₁, u₂, hu₁.1, hu₁₂, hu₂.2, fun u => ?_, fun u => ?_,
    hderiv u₁ hu₁.2 (by linarith), hderiv u₂ hu₂.2 (by linarith)⟩
  · rcases le_or_gt 0 u with h0 | h0
    · have h1 := hpos u h0
      have h2 := roundedAbsAt_pos hμ u
      rw [sign_pos (by linarith), sign_pos (by linarith [hu₁.2])]
    · rcases lt_or_ge ((μ * u) ^ 2) 2 with h | h
      · have h1 := hneck u h
        have h2 := roundedAbsAt_pos hμ u
        have h3 : u₁ < u := by
          by_contra hcon
          push Not at hcon
          have a : μ * u ≤ μ * u₁ := mul_le_mul_of_nonneg_left hcon hμ.le
          have b : μ * u₁ < 0 := mul_neg_of_pos_of_neg hμ hu₁.2
          nlinarith
        rw [sign_pos (by linarith), sign_pos (by linarith)]
      · rw [hout u h, abs_of_neg h0]
        have h1 := sign_sub_of_strictMono hQ u u₁
        have e : k u + -u = (fun u => k u - u) u - (fun u => k u - u) u₁ := by
          show k u + -u = (k u - u) - (k u₁ - u₁)
          linarith
        rw [e]
        exact h1
  · rcases le_or_gt 0 u with h0 | h0
    · have h1 := hpos u h0
      rw [sign_pos (by linarith), sign_pos (by linarith [hu₂.2])]
    · rcases lt_or_ge ((μ * u) ^ 2) 2 with h | h
      · have h1 := hneck u h
        have h3 : u₂ < u := by
          by_contra hcon
          push Not at hcon
          have a : μ * u ≤ μ * u₂ := mul_le_mul_of_nonneg_left hcon hμ.le
          have b : μ * u₂ < 0 := mul_neg_of_pos_of_neg hμ hu₂.2
          nlinarith
        rw [sign_pos (by linarith), sign_pos (by linarith)]
      · rw [hout u h, abs_of_neg h0]
        have h1 := sign_sub_of_strictMono hP u u₂
        have e : k u - -u = (fun u => k u + u) u - (fun u => k u + u) u₂ := by
          show k u - -u = (k u + u) - (k u₂ + u₂)
          linarith
        rw [e]
        exact h1

/-- **A steep strand below the origin meets the two arcs on the right of the neck.**  Let `k`
have derivative larger than `1` everywhere, with `k 0 < 0` and `r < k r`, and let its graph stay
outside the disc of radius `3 / μ` about the origin.  Then the graph meets the lower arc
`v = -roundedAbsAt μ u` over exactly one abscissa `w₁` and the upper arc `v = roundedAbsAt μ u`
over exactly one abscissa `w₂`, with `0 < w₁ < w₂ < r`: the sums and differences have the signs
of `u - w₁` and `u - w₂`; near both abscissae the arcs are lines of slope `±1`. -/
theorem exists_sign_steep_of_neg_zero {μ r : ℝ} (hμ : 0 < μ) {k : ℝ → ℝ}
    (hkd : ∀ u, 1 < deriv k u) (hk0 : k 0 < 0) (hkr : r < k r)
    (hk : ∀ u, 9 < (μ * u) ^ 2 + (μ * k u) ^ 2) :
    ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ w₁ < w₂ ∧ w₂ < r ∧
      (∀ u, SignType.sign (k u + roundedAbsAt μ u) = SignType.sign (u - w₁)) ∧
      (∀ u, SignType.sign (k u - roundedAbsAt μ u) = SignType.sign (u - w₂)) ∧
      deriv (roundedAbsAt μ) w₁ = 1 ∧ deriv (roundedAbsAt μ) w₂ = 1 := by
  -- the strand turned by half a turn about the origin
  have hkd' : ∀ u, 1 < deriv (fun u => -k (-u)) u := by
    intro u
    have h1 : deriv (fun u => -k (-u)) u = deriv k (-u) := by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    rw [h1]
    exact hkd _
  obtain ⟨u₁, u₂, h1, h12, h2, hs1, hs2, hd1, hd2⟩ := exists_sign_steep_of_pos_zero (r := r) hμ
    hkd' (by rw [neg_zero]; linarith) (by rw [neg_neg]; linarith) fun u => by
      have h := hk (-u)
      have e : (μ * -k (-u)) ^ 2 = (μ * k (-u)) ^ 2 := by ring
      have e' : (μ * -u) ^ 2 = (μ * u) ^ 2 := by ring
      rw [e]
      rw [e'] at h
      exact h
  have hdn : ∀ t, deriv (roundedAbsAt μ) (-t) = -deriv (roundedAbsAt μ) t := by
    intro t
    have h := deriv_comp_neg (roundedAbsAt μ) (-t)
    have e : (fun x => roundedAbsAt μ (-x)) = roundedAbsAt μ :=
      funext fun x => roundedAbsAt_neg μ x
    rw [e, neg_neg] at h
    exact h
  refine ⟨-u₂, -u₁, by linarith, by linarith, by linarith, fun u => ?_, fun u => ?_, ?_, ?_⟩
  · have h := hs2 (-u)
    rw [neg_neg, roundedAbsAt_neg] at h
    have e : k u + roundedAbsAt μ u = -(-k u - roundedAbsAt μ u) := by ring
    have e' : u - -u₂ = -(-u - u₂) := by ring
    rw [e, e', Left.sign_neg, Left.sign_neg, h]
  · have h := hs1 (-u)
    rw [neg_neg, roundedAbsAt_neg] at h
    have e : k u - roundedAbsAt μ u = -(-k u + roundedAbsAt μ u) := by ring
    have e' : u - -u₁ = -(-u - u₁) := by ring
    rw [e, e', Left.sign_neg, Left.sign_neg, h]
  · rw [hdn, hd2, neg_neg]
  · rw [hdn, hd1, neg_neg]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- **A steep strand pushed across the neck of two arcs.**  In a window of smooth plane
coordinates `(u, v)` centred at the origin let `D` be the graph picture of the two arcs
`v = -roundedAbsAt μ u`, `v = roundedAbsAt μ u` and of a steep strand `v = k u`, and `D'` the
graph picture of the same arcs and of a steep strand `v = k' u`, with the same signs; the two
strands have derivative larger than `1`, agree for `r ≤ |u|`, stay outside the disc of radius
`3 / μ` about the origin and pass on the two sides of the origin.  If `D` and `D'` agree outside
the open window, they are isotopic. -/
theorem IsGraphPicture.isotopic_of_steep_of_arcs [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (he : IsSmoothChart (𝓡 2) e) {μ r r₁ r₂ : ℝ} (hμ : 0 < μ) (hr₁ : r < r₁)
    (hW : {z | |z 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0| ≤ r₁ ∧
      |z 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ r₂} ⊆ e.target)
    {k k' : ℝ → ℝ} (hkd : ∀ u, 1 < deriv k u) (hkd' : ∀ u, 1 < deriv k' u)
    (hside : ∀ u, r ≤ |u| → k u = k' u) (hk0 : 0 < k 0) (hk0' : k' 0 < 0)
    (hkr : k (-r) < -r) (hkr' : r < k' r)
    (hk : ∀ u, 9 < (μ * u) ^ 2 + (μ * k u) ^ 2) (hk' : ∀ u, 9 < (μ * u) ^ 2 + (μ * k' u) ^ 2)
    {δ : Fin 3 → Fin 3 → ℝ} {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e 0 r₁ r₂ ![fun u => -roundedAbsAt μ u, roundedAbsAt μ, k]
      (fun i j _ => δ i j) D)
    (hD' : IsGraphPicture e 0 r₁ r₂ ![fun u => -roundedAbsAt μ u, roundedAbsAt μ, k']
      (fun i j _ => δ i j) D')
    (hoff : AgreeOff e 0 r₁ r₂ D D') :
    D.IsotopicB D' := by
  obtain ⟨u₁, u₂, hu₁, hu₁₂, hu₂, hs₁, hs₂, hd₁, hd₂⟩ :=
    exists_sign_steep_of_pos_zero hμ hkd hk0 hkr hk
  obtain ⟨w₁, w₂, hw₁, hw₁₂, hw₂, hs₁', hs₂', hd₁', hd₂'⟩ :=
    exists_sign_steep_of_neg_zero hμ hkd' hk0' hkr' hk'
  -- the reparametrisation which carries the crossings of `k` to those of `k'`
  have hsm : ∀ a b : ℝ, a < b → StrictMono ![a, b] := by
    intro a b hab i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simpa using hab
  obtain ⟨θ, hθ, hθd, hθa, hθb, hθp⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq
    (a := -r) (b := r) (hsm u₁ u₂ hu₁₂) (hsm w₁ w₂ hw₁₂)
    (fun i => by fin_cases i <;> simp <;> linarith)
    (fun i => by fin_cases i <;> simp <;> linarith)
    (fun i => by fin_cases i <;> simp <;> linarith)
    (fun i => by fin_cases i <;> simp <;> linarith)
  have hθ₁ : θ u₁ = w₁ := by simpa using hθp 0
  have hθ₂ : θ u₂ = w₂ := by simpa using hθp 1
  have hθr : ∀ x, r ≤ |x| → θ x = x := by
    intro x hx
    rcases le_abs'.1 hx with h | h
    · exact hθa x h
    · exact hθb x h
  have hsurj : Function.Surjective θ := by
    intro y
    obtain ⟨x', -, e'⟩ := PlaneIsotopy.exists_abs_sub_le_apply_eq hθ.continuous (x₀ := 0)
      (r := r) (r₁ := max r |y| + 1) (by linarith [le_max_left r |y|])
      (fun x hx => hθr x (by simpa using hx)) (x := y)
      (by rw [sub_zero]; linarith [le_max_right r |y|])
    exact ⟨x', e'⟩
  set ψ : ℝ → ℝ := Function.invFun θ with hψdef
  have hψθ : ∀ t, ψ (θ t) = t := MonotoneInterpolation.invFun_apply hθd
  have hθψ : ∀ s, θ (ψ s) = s := fun s => MonotoneInterpolation.apply_invFun (hsurj s)
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_iff_contDiffAt.2 fun s => MonotoneInterpolation.contDiffAt_invFun hθ hθd (hsurj s)
  have hθmono : StrictMono θ := strictMono_of_deriv_pos hθd
  have hψmono : StrictMono ψ := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    have h := hθmono.monotone hcon
    rw [hθψ, hθψ] at h
    linarith
  have hψr : ∀ x, r ≤ |x| → ψ x = x := by
    intro x hx
    have h := hψθ x
    rwa [hθr x hx] at h
  have hψ₁ : ψ w₁ = u₁ := by rw [← hθ₁, hψθ]
  have hψ₂ : ψ w₂ = u₂ := by rw [← hθ₂, hψθ]
  -- the picture moved along the first coordinate
  set g : Fin 3 → ℝ → ℝ :=
    fun i x => (![fun u => -roundedAbsAt μ u, roundedAbsAt μ, k] : Fin 3 → ℝ → ℝ) i (ψ x)
    with hgdef
  have hz0 : ((0 : EuclideanSpace ℝ (Fin 2)) 0 : ℝ) = 0 := rfl
  obtain ⟨D₁, hiso₁, hD₁, hoff₁⟩ := hD.exists_isotopic_of_reparam hB he hW (g := g)
    (δ' := fun i j _ => δ i j) (fun i => (hD.contDiff i).comp hψ) hθ hθd hr₁
    (fun x hx => hθr x (by rwa [hz0, sub_zero] at hx))
    (fun i x => by rw [hgdef]; simp only; rw [hψθ]) (fun i j _ x _ _ => rfl)
  -- the signs of the differences of the moved graphs
  have hρpos : ∀ u, 0 < roundedAbsAt μ u := roundedAbsAt_pos hμ
  have sg₁ : ∀ x, SignType.sign (k (ψ x) + roundedAbsAt μ (ψ x)) = SignType.sign (x - w₁) := by
    intro x
    rw [hs₁, ← hψ₁]
    exact sign_sub_of_strictMono hψmono x w₁
  have sg₂ : ∀ x, SignType.sign (k (ψ x) - roundedAbsAt μ (ψ x)) = SignType.sign (x - w₂) := by
    intro x
    rw [hs₂, ← hψ₂]
    exact sign_sub_of_strictMono hψmono x w₂
  have hg0 : ∀ x, g 0 x = -roundedAbsAt μ (ψ x) := fun x => rfl
  have hg1 : ∀ x, g 1 x = roundedAbsAt μ (ψ x) := fun x => rfl
  have hg2 : ∀ x, g 2 x = k (ψ x) := fun x => rfl
  have hsign : ∀ i j x, SignType.sign (g i x - g j x) =
      SignType.sign ((![fun u => -roundedAbsAt μ u, roundedAbsAt μ, k'] : Fin 3 → ℝ → ℝ) i x -
        (![fun u => -roundedAbsAt μ u, roundedAbsAt μ, k'] : Fin 3 → ℝ → ℝ) j x) := by
    intro i j x
    have hp := hρpos x
    have hp' := hρpos (ψ x)
    fin_cases i <;> fin_cases j
    · show SignType.sign (g 0 x - g 0 x) =
        SignType.sign (-roundedAbsAt μ x - -roundedAbsAt μ x)
      rw [sub_self, sub_self]
    · show SignType.sign (g 0 x - g 1 x) =
        SignType.sign (-roundedAbsAt μ x - roundedAbsAt μ x)
      rw [hg0, hg1, sign_neg (by linarith), sign_neg (by linarith)]
    · show SignType.sign (g 0 x - g 2 x) = SignType.sign (-roundedAbsAt μ x - k' x)
      have e1 : g 0 x - g 2 x = -(k (ψ x) + roundedAbsAt μ (ψ x)) := by
        rw [hg0, hg2]
        ring
      have e2 : -roundedAbsAt μ x - k' x = -(k' x + roundedAbsAt μ x) := by ring
      rw [e1, e2, Left.sign_neg, Left.sign_neg, sg₁, hs₁']
    · show SignType.sign (g 1 x - g 0 x) =
        SignType.sign (roundedAbsAt μ x - -roundedAbsAt μ x)
      rw [hg0, hg1, sign_pos (by linarith), sign_pos (by linarith)]
    · show SignType.sign (g 1 x - g 1 x) = SignType.sign (roundedAbsAt μ x - roundedAbsAt μ x)
      rw [sub_self, sub_self]
    · show SignType.sign (g 1 x - g 2 x) = SignType.sign (roundedAbsAt μ x - k' x)
      have e1 : g 1 x - g 2 x = -(k (ψ x) - roundedAbsAt μ (ψ x)) := by
        rw [hg1, hg2]
        ring
      have e2 : roundedAbsAt μ x - k' x = -(k' x - roundedAbsAt μ x) := by ring
      rw [e1, e2, Left.sign_neg, Left.sign_neg, sg₂, hs₂']
    · show SignType.sign (g 2 x - g 0 x) = SignType.sign (k' x - -roundedAbsAt μ x)
      have e1 : g 2 x - g 0 x = k (ψ x) + roundedAbsAt μ (ψ x) := by
        rw [hg0, hg2]
        ring
      have e2 : k' x - -roundedAbsAt μ x = k' x + roundedAbsAt μ x := by ring
      rw [e1, e2, sg₁, hs₁']
    · show SignType.sign (g 2 x - g 1 x) = SignType.sign (k' x - roundedAbsAt μ x)
      have e1 : g 2 x - g 1 x = k (ψ x) - roundedAbsAt μ (ψ x) := by rw [hg1, hg2]
      rw [e1, sg₂, hs₂']
    · show SignType.sign (g 2 x - g 2 x) = SignType.sign (k' x - k' x)
      rw [sub_self, sub_self]
  -- the crossings of the moved graphs
  have hc₁ : ∀ x, g 0 x = g 2 x → x = w₁ := by
    intro x hx
    have h := sg₁ x
    rw [hg0, hg2] at hx
    rw [show k (ψ x) + roundedAbsAt μ (ψ x) = 0 by linarith, sign_zero] at h
    exact sub_eq_zero.1 (sign_eq_zero_iff.1 h.symm)
  have hc₂ : ∀ x, g 1 x = g 2 x → x = w₂ := by
    intro x hx
    have h := sg₂ x
    rw [hg1, hg2] at hx
    rw [show k (ψ x) - roundedAbsAt μ (ψ x) = 0 by linarith, sign_zero] at h
    exact sub_eq_zero.1 (sign_eq_zero_iff.1 h.symm)
  have hc₀ : ∀ x, g 0 x ≠ g 1 x := by
    intro x hx
    rw [hg0, hg1] at hx
    linarith [hρpos (ψ x)]
  have hchar : ∀ i j x, i ≠ j → g i x = g j x →
      (x = w₁ ∧ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))) ∨
        (x = w₂ ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))) := by
    intro i j x hij hx
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact absurd hx (hc₀ x)
    · exact Or.inl ⟨hc₁ x hx, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd hx.symm (hc₀ x)
    · exact absurd rfl hij
    · exact Or.inr ⟨hc₂ x hx, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨hc₁ x hx.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hc₂ x hx.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hij
  -- the slopes at the crossings
  have hkdiff : Differentiable ℝ k := fun u =>
    differentiableAt_of_deriv_ne_zero (by linarith [hkd u])
  have hρdiff : Differentiable ℝ (roundedAbsAt μ) :=
    (contDiff_roundedAbsAt μ).differentiable (by simp)
  have hcomp : ∀ (G : ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ G t →
      deriv (fun x => G (ψ x)) (θ t) = deriv G t * (deriv θ t)⁻¹ := by
    intro G t hG
    have h1 := MonotoneInterpolation.hasDerivAt_invFun hθ hθd t
    have h2 : HasDerivAt G (deriv G t) (ψ (θ t)) := by
      rw [hψθ]
      exact hG.hasDerivAt
    exact (h2.comp (θ t) h1).deriv
  have dg0 : ∀ t, deriv (g 0) (θ t) = -deriv (roundedAbsAt μ) t * (deriv θ t)⁻¹ := by
    intro t
    have h := hcomp (fun u => -roundedAbsAt μ u) t (hρdiff t).neg
    have e' : deriv (fun u => -roundedAbsAt μ u) t = -deriv (roundedAbsAt μ) t := deriv.fun_neg
    rw [e'] at h
    exact h
  have dg1 : ∀ t, deriv (g 1) (θ t) = deriv (roundedAbsAt μ) t * (deriv θ t)⁻¹ :=
    fun t => hcomp (roundedAbsAt μ) t (hρdiff t)
  have dg2 : ∀ t, deriv (g 2) (θ t) = deriv k t * (deriv θ t)⁻¹ :=
    fun t => hcomp k t (hkdiff t)
  have df0 : ∀ t, deriv ((![fun u => -roundedAbsAt μ u, roundedAbsAt μ, k'] :
      Fin 3 → ℝ → ℝ) 0) t = -deriv (roundedAbsAt μ) t := fun t => deriv.fun_neg
  have ne₁ : deriv (g 0) w₁ ≠ deriv (g 2) w₁ ∧ -deriv (roundedAbsAt μ) w₁ ≠ deriv k' w₁ := by
    have hc : 0 < (deriv θ u₁)⁻¹ := inv_pos.2 (hθd u₁)
    constructor
    · rw [← hθ₁, dg0, dg2, hd₁]
      intro h
      have h3 := hkd u₁
      nlinarith
    · rw [hd₁']
      linarith [hkd' w₁]
  have ne₂ : deriv (g 1) w₂ ≠ deriv (g 2) w₂ ∧ deriv (roundedAbsAt μ) w₂ ≠ deriv k' w₂ := by
    have hc : 0 < (deriv θ u₂)⁻¹ := inv_pos.2 (hθd u₂)
    constructor
    · rw [← hθ₂, dg1, dg2, hd₂]
      intro h
      have h3 := hkd u₂
      nlinarith
    · rw [hd₂']
      linarith [hkd' w₂]
  obtain ⟨D₂, hiso₂, hD₂, hoff₂⟩ := hD₁.exists_isotopic_of_sign_eq hB he hW
    (h := ![fun u => -roundedAbsAt μ u, roundedAbsAt μ, k']) hD'.contDiff hD'.abs_sub_lt hr₁
    (fun i x hx _ => by
      rw [hz0, sub_zero] at hx
      fin_cases i
      · show g 0 x = -roundedAbsAt μ x
        rw [hg0, hψr x hx]
      · show g 1 x = roundedAbsAt μ x
        rw [hg1, hψr x hx]
      · show g 2 x = k' x
        rw [hg2, hψr x hx, hside x hx])
    (fun i j x _ => hsign i j x)
    (fun i j x _ hij hx => by
      rcases hchar i j x hij hx with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨ne₁.1, by rw [df0]; exact ne₁.2⟩
      · exact ⟨ne₁.1.symm, by rw [df0]; exact ne₁.2.symm⟩
      · exact ne₂
      · exact ⟨ne₂.1.symm, ne₂.2.symm⟩)
    (fun i j i' j' x _ hij hij' h1 h2 => by
      rcases hchar i j x hij h1 with
          ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        rcases hchar i' j' _ hij' h2 with
          ⟨hx', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hx', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        first
          | exact (hw₁₂.ne hx').elim
          | exact (hw₁₂.ne' hx').elim
          | decide)
  have hD₂' : D₂ = D' :=
    hD₂.eq_of_agreeOff he hW hD' (hoff₂.symm.trans (hoff₁.symm.trans hoff))
  rw [← hD₂']
  exact hiso₁.trans hiso₂

end SurfaceDiagram

end Skein
