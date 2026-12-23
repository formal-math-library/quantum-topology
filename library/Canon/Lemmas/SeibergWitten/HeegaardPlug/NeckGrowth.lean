/-
The growth of the functions that belong to constant edges, in the necks.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurve

/-!
# The growth in the necks

The one-forms that vanish on the surface of a disc near the curves of the diagram contain functions
of the lines behind the pages. If the edges of the disc are points, then nothing moves, and these
functions fall along the field that leads the points to the axes of the handles.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier.exists_mul_sq_le`: they fall at least like the
  square of the distance from the curves.
-/

open Complex Filter HeegaardFloer Manifold Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Edge

variable {w σ μ d D y : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ}

/-- The functions of a constant edge along its field. -/
private theorem fderiv_relativeForm_const (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ t, 0 < h t) {r r' p q : ℝ → ℝ} {z : ℂ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hr' : DifferentiableAt ℝ r' t) (hp : DifferentiableAt ℝ p t)
    (hq : DifferentiableAt ℝ q t) (h0 : 0 < r t) (h0' : 0 < r' t) (hz : |z.im| ≤ r t)
    (hz' : |z.im| ≤ r' t) :
    let E := edgeGuide w σ μ d D ν h fun _ => (y : ℂ)
    let k := (√(h t * deriv (stillCurve μ d D y) t ^ 2 + 1))⁻¹
    fderiv ℝ (fun x : ℂ × ℝ => (E.relativeForm r' p q (0, x)).2) (z, t)
      (curlField (E.cutForm r) (0, z, t)) = σ * (k * (k ^ 2 * deriv p t * z.im ^ 2 -
        deriv q t * (1 - Real.cos (2 * π * (z.re - stillCurve μ d D y t) / w)))) := by
  intro E k
  let β := deriv (stillCurve μ d D y)
  let κ (t : ℝ) := (√(h t * β t ^ 2 + 1))⁻¹
  have hκ : ContDiff ℝ ∞ κ := contDiff_speed hh hh0
  have hE (x : ℝ × ℂ × ℝ) : (E.vector (x.1, x.2.2)).2 = κ x.2.2 :=
    (vector_edgeGuide_const hμ hd hD hh0 x).1
  have h1 : curlField (E.cutForm r) (0, z, t) = (⟨κ t * β t, -(deriv κ t * z.im)⟩, κ t) :=
    curlField_cutForm_const hμ hd hD hh hh0 hr h0 hz
  have h2 (x : ℂ × ℝ) : (E.relativeForm r' p q (0, x)).2 =
      let χ := Real.smoothTransition (2 - (x.1.im / r' x.2) ^ 2)
      σ * (p x.2 * (x.1.im - (χ * x.1.im - χ * κ x.2 * x.1.im)) ^ 2 -
        q x.2 * χ * (1 - Real.cos (2 * π * (x.1.re - stillCurve μ d D y x.2) / w))) := by
    have h3 : (E.vector (0, x.2)).2 = κ x.2 := hE (0, x)
    simp [Guide.relativeForm, h3, fderiv_curve_edgeGuide, curve_edgeGuide, E]
    rfl
  have him : HasFDerivAt (fun x : ℂ × ℝ => x.1.im) (imCLM.comp (.fst ℝ ℂ ℝ)) (z, t) :=
    (imCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt
  have hre : HasFDerivAt (fun x : ℂ × ℝ => x.1.re) (reCLM.comp (.fst ℝ ℂ ℝ)) (z, t) :=
    (reCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt
  have h0 {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f t) :
      HasFDerivAt (fun x : ℂ × ℝ => f x.2) (deriv f t • .snd ℝ ℂ ℝ) (z, t) :=
    hf.hasDerivAt.comp_hasFDerivAt (z, t) hasFDerivAt_snd
  have hχ := hasFDerivAt_cut (x := (z, t)) hr' h0' hz'
  have hX : HasFDerivAt (fun x : ℂ × ℝ => stillCurve μ d D y x.2) (β t • .snd ℝ ℂ ℝ) (z, t) :=
    h0 (contDiff_stillCurve.differentiable (by simp) t)
  have hcos := (((hre.sub hX).const_mul (2 * π)).mul_const w⁻¹).cos
  have h3 : HasFDerivAt (fun x : ℂ × ℝ => (E.relativeForm r' p q (0, x)).2) _ (z, t) :=
    ((((h0 hp).mul ((him.sub ((hχ.mul him).sub ((hχ.mul (h0 (hκ.differentiable (by simp) t))).mul
      him))).pow 2)).sub (((h0 hq).mul hχ).mul (hcos.const_sub 1))).const_mul
        σ).congr_of_eventuallyEq (.of_forall fun x => h2 x)
  rw [h1, h3.fderiv, show k = κ t from rfl]
  simp [smoothTransition_eq_one hz', -mul_eq_mul_left_iff]
  ring_nf

end Edge

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

/-- The factor of a barrier grows at a positive rate. -/
private theorem IsBarrier.le_deriv {N : AlignedField F A H P ν ε δ μ B}
    {r δ₁ ℓ κ K C : ℝ} {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ}
    {m : Fin g ⊕ Fin g → ℝ → ℝ} {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hb : N.IsBarrier r δ₁ ℓ φ κ K C e m h β) (hμ : 0 < μ) (hδ : 0 < δ) (hK : 0 < K) (hC : 0 < C)
    (hℓ : 0 < ℓ) {j : Fin g ⊕ Fin g} (hν : ∀ t ∈ Ioo 0 (N.delay j), 0 < (N.turn j (0, t)).im)
    {t : ℝ} (ht : t ∈ Ioo 0 (N.delay j - μ)) : √(8 * C / μ) ≤ deriv (m j) t := by
  have h1 (t : ℝ) (ht : t ∈ Ioo 0 (N.delay j - μ)) : 0 < deriv (m j) t ∧
      C * K ≤ μ * (N.turn j (0, t)).im * deriv (m j) t := by
    have h1 := hb.le_turn_mul j (0, t) ⟨ht, by simpa using by positivity⟩
    have h2 := hν t ⟨ht.1, by linarith [ht.2]⟩
    exact ⟨pos_of_mul_pos_right ((mul_pos hC hK).trans_le h1) (by positivity), h1⟩
  have h2 : 1 ≤ m j t := by
    have h2 : MonotoneOn (m j) (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (hb.contDiff_factor j).continuous.continuousOn
      ((hb.contDiff_factor j).differentiable (by simp)).differentiableOn fun x hx => by
        rw [interior_Icc] at hx
        exact (h1 x ⟨hx.1, hx.2.trans ht.2⟩).1.le
    have h3 := h2 (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1.le
    rwa [hb.factor_eq j 0 le_rfl, sub_zero, div_self (by positivity)] at h3
  obtain ⟨h3, h4⟩ := h1 t ht
  have h5 := hν t ⟨ht.1, by linarith [ht.2]⟩
  have h6 := hb.turn_mul_le j (0, t) ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using by positivity⟩
  refine Real.sqrt_le_iff.2 ⟨h3.le, ?_⟩
  rw [div_le_iff₀ hμ]
  refine le_of_mul_le_mul_right ?_ hK
  calc 8 * C * K ≤ μ * deriv (m j) t * (8 * (N.turn j (0, t)).im * 1 ^ 2) := by linarith
    _ ≤ μ * deriv (m j) t * (8 * (N.turn j (0, t)).im * m j t ^ 2) := by gcongr
    _ ≤ μ * deriv (m j) t * (K * deriv (m j) t) := by gcongr
    _ = deriv (m j) t ^ 2 * μ * K := by ring

/-- **The growth in the necks**: for constant edges the functions of the lines fall along the static
field at least like the square of the distance from the curves, until the necks end. -/
theorem IsBarrier.exists_mul_sq_le {N : AlignedField F A H P ν ε δ μ B}
    {r δ₁ ℓ₁ κ₁ K C : ℝ} {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ}
    {m : Fin g ⊕ Fin g → ℝ → ℝ} {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ₁ K C e m h β) (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) (hδ : 0 < δ)
    (hK : 0 < K) (hC : 0 < C) {B₁ η ℓ : ℝ} (hB₁ : 0 < B₁) (hη : 0 < η) (hℓ : 0 < ℓ)
    (hD : ∀ j, N.collar η ℓ j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hh : ∀ j, ∀ t ∈ Ioo 0 (N.delay j), N.height j t ≤ collarHeight μ (N.height j) t) {K' κ ℓ' : ℝ}
    {x : SymmetricProductSpace S g} {x' : Fin g ⊕ Fin g → ℝ} {G : ExactField o}
    (hG : let f j (_ : ℝ × ℝ) : ℂ := x' j
      N.IsGuided K' κ ℓ' η (fun _ => x) (fun _ => G) (fun j => (N.guide j (f j)).curve) fun j =>
        curlField (N.edgeForm η j (f j)))
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfj : ∀ j, ∀ p ∈ N.collar η ℓ j, p.2 < N.delay j - μ →
      f (N.line j p) = (N.relativeForm B₁ η K (m j) j (fun _ => x' j) (0, p)).2) :
    ∃ k > 0, ∀ j z t, t ∈ Ioo 0 (N.delay j - μ) → |z.im| ≤ η * N.height j t / 2 →
      let ξ := (N.guide j fun _ => (x' j : ℂ)).curve (0, t)
      |(z - ξ).re| ≤ w / 2 → k * neckCut μ d (N.delay j) t * ‖z - ξ‖ ^ 2 ≤
        -(G.gradient f (N.line j (z, t)) ⬝ᵥ G.field (N.line j (z, t))) := by
  suffices ∀ j, ∃ k > 0, ∀ z t, t ∈ Ioo 0 (N.delay j - μ) → |z.im| ≤ η * N.height j t / 2 →
      let ξ := (N.guide j fun _ => (x' j : ℂ)).curve (0, t)
      |(z - ξ).re| ≤ w / 2 → k * neckCut μ d (N.delay j) t * ‖z - ξ‖ ^ 2 ≤
        -(G.gradient f (N.line j (z, t)) ⬝ᵥ G.field (N.line j (z, t))) by
    choose k hk h1 using this
    obtain ⟨⟨k₀, hk₀⟩, h2⟩ := Finite.exists_ge fun j => (⟨k j, hk j⟩ : Ioi (0 : ℝ))
    refine ⟨k₀, hk₀, fun j z t ht hz hξ => le_trans ?_ (h1 j z t ht hz hξ)⟩
    have h3 : 0 ≤ neckCut μ d (N.delay j) t := Real.smoothTransition.nonneg _
    gcongr
    exact h2 j
  intro j
  have hh1 : ContDiff ℝ ∞ (N.height j) := contDiff_neckHeight H.contDiff_stretch
  have hh0 (t : ℝ) : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
  have hμD : μ * d ≤ N.delay j := by linarith [N.lt_delay j, mul_pos hμ two_pos]
  let X := stillCurve μ d (N.delay j) (x' j)
  let κ (t : ℝ) := (√(N.height j t * deriv X t ^ 2 + 1))⁻¹
  have hκ0 (t) : 0 < κ t := by
    have := hh0 t
    positivity
  have hκ : Continuous κ := by
    have h1 : Continuous (deriv X) := contDiff_stillCurve.continuous_deriv (by simp)
    have h2 := hh1.continuous
    exact (by fun_prop : Continuous fun t => √(N.height j t * deriv X t ^ 2 + 1)).inv₀ fun t =>
      (inv_pos.1 (hκ0 t)).ne'
  set P₀ := √(8 * C / μ) / (2 * K)
  have hP₀ : 0 < P₀ := by positivity
  let Φ (t : ℝ) := min (κ t ^ 3 * P₀) (κ t * (8 * B₁ * N.height j t / w ^ 2))
  obtain ⟨t₀, -, hΦ⟩ := isCompact_Icc.exists_isMinOn (f := Φ)
    (nonempty_Icc.2 ((by positivity : 0 ≤ μ * d).trans hμD)) (by have := hh1.continuous; fun_prop)
  refine ⟨Φ t₀, ?_, fun z t ht hz hξ => ?_⟩
  · have := hκ0 t₀
    have := hh0 t₀
    exact lt_min (by positivity) (by positivity)
  have htD : t ∈ Ioo 0 (N.delay j) := ⟨ht.1, by linarith [ht.2]⟩
  have hz' : |z.im| < η * N.height j t := by linarith [mul_pos hη (hh0 t)]
  have hht := hh0 t
  have hH := hh j t htD
  have hH0 : 0 < collarHeight μ (N.height j) t := hht.trans_le hH
  have hcol : (z, t) ∈ N.collar η ℓ j :=
    ⟨⟨by linarith [ht.1], htD.2⟩, hz'.trans_le (by gcongr)⟩
  have hline := hG.mem_lineDomain j (z, t) htD hz'.le
  -- the function along the field
  let V := curlField (N.edgeForm η j fun _ => (x' j : ℂ)) (0, z, t)
  have h1 : -(G.gradient f (N.line j (z, t)) ⬝ᵥ G.field (N.line j (z, t))) =
      zeroSign j * fderiv ℝ (fun p => f (N.line j p)) (z, t) V := by
    have h1 := (hf.mdifferentiableAt (by simp) (x := N.line j (z, t))).hasMFDerivAt.comp (z, t)
      (((N.isLineStrip j).contMDiffAt _ hline).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L V) (mfderiv_eq_fderiv.symm.trans h1.mfderiv)
    rw [ExactField.gradient_dotProduct, hG.vector_field j 0 (z, t) ⟨htD, hz'⟩]
    refine (congrArg Neg.neg (map_smul (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ) f (N.line j (z, t))) _ _)).trans ?_
    rw [neg_smul, neg_neg]
    exact congrArg (zeroSign j * ·) h2.symm
  have h2 : (fun p => f (N.line j p)) =ᶠ[𝓝 (z, t)] fun p =>
      (N.relativeForm B₁ η K (m j) j (fun _ => (x' j : ℂ)) (0, p)).2 := by
    filter_upwards [(N.isOpen_collar η ℓ j).mem_nhds hcol,
      (isOpen_lt continuous_snd continuous_const).mem_nhds ht.2] with p h2 h3
    exact hfj j p h2 h3
  have h3 : DifferentiableAt ℝ (fun t => η * collarHeight μ (N.height j) t / 2) t := by
    have h1 := (hh1.differentiable (by simp)) t
    have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    unfold collarHeight
    fun_prop
  have h4 := fderiv_relativeForm_const (w := w) (σ := zeroSign j) (y := x' j) (ν := ν j) hμ hd hμD
    hh1 hh0 (r := fun t => η * N.height j t / 2)
    (q := collarWeight B₁ μ d (N.delay j) (N.height j))
    (((hh1.differentiable (by simp) t).const_mul η).div_const 2) h3
    (((hb.contDiff_factor j).differentiable (by simp) t).div_const (2 * K))
    (hasDerivAt_collarWeight hh1.continuous).differentiableAt (by positivity)
    (by positivity) hz (hz.trans (by gcongr))
  have h5 := h1.trans (congrArg (zeroSign j * ·)
    ((congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L V) h2.fderiv_eq).trans h4))
  have hσ (a : ℝ) : zeroSign j * (zeroSign j * a) = a := by
    obtain h | h := zeroSign_eq j <;> simp [h]
  rw [h5]
  simp only [hσ, deriv_div_const, (hasDerivAt_collarWeight hh1.continuous).deriv]
  -- the two parts of the distance
  have h6 : (N.guide j fun _ => (x' j : ℂ)).curve (0, t) = X t := curve_edgeGuide (0, t)
  rw [h6] at hξ ⊢
  have h7 : ‖z - X t‖ ^ 2 = (z.re - X t) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [sq]
  have h8 : 8 * (z.re - X t) ^ 2 / w ^ 2 ≤ 1 - Real.cos (2 * π * (z.re - X t) / w) := by
    have h8 := Real.cos_le_one_sub_mul_cos_sq (x := 2 * π * (z.re - X t) / w) (by
      rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hw, div_le_iff₀ hw]
      have h9 : |z.re - X t| ≤ w / 2 := by simpa using hξ
      calc 2 * π * |z.re - X t| ≤ 2 * π * (w / 2) := by gcongr
        _ = π * w := by ring)
    have h9 : 2 / π ^ 2 * (2 * π * (z.re - X t) / w) ^ 2 = 8 * (z.re - X t) ^ 2 / w ^ 2 := by
      have := Real.pi_ne_zero
      field_simp
      ring
    linarith
  have h9 : P₀ ≤ deriv (m j) t / (2 * K) := by
    have h9 := (hℓ.trans_le (N.le_of_collar_subset hμ (by linarith) hη hℓ (hD j))).trans_le
      (min_le_right _ _)
    exact div_le_div_of_nonneg_right (hb.le_deriv hμ hδ hK hC h9 (fun t ht =>
      hG.im_turn_pos j (0, t) ⟨ht, by simpa using mul_pos hη (hh0 t)⟩) ht) (by positivity)
  have h10 : Φ t₀ ≤ Φ t := hΦ ⟨htD.1.le, htD.2.le⟩
  have hc : 0 ≤ neckCut μ d (N.delay j) t := Real.smoothTransition.nonneg _
  have hc' : neckCut μ d (N.delay j) t ≤ 1 := Real.smoothTransition.le_one _
  have hκt := hκ0 t
  rw [h7]
  calc Φ t₀ * neckCut μ d (N.delay j) t * ((z.re - X t) ^ 2 + z.im ^ 2)
      = Φ t₀ * neckCut μ d (N.delay j) t * (z.re - X t) ^ 2 +
          Φ t₀ * neckCut μ d (N.delay j) t * z.im ^ 2 := by ring
    _ ≤ κ t * (8 * B₁ * N.height j t / w ^ 2) * neckCut μ d (N.delay j) t * (z.re - X t) ^ 2 +
          κ t ^ 3 * P₀ * 1 * z.im ^ 2 := by
        gcongr
        · exact h10.trans (min_le_right _ _)
        · exact h10.trans (min_le_left _ _)
    _ = κ t * (κ t ^ 2 * P₀ * z.im ^ 2 + B₁ * (neckCut μ d (N.delay j) t * N.height j t) *
          (8 * (z.re - X t) ^ 2 / w ^ 2)) := by ring
    _ ≤ κ t * (κ t ^ 2 * (deriv (m j) t / (2 * K)) * z.im ^ 2 +
          B₁ * (neckCut μ d (N.delay j) t * collarHeight μ (N.height j) t) *
            (1 - Real.cos (2 * π * (z.re - X t) / w))) := by
        gcongr
    _ = _ := by ring

end AlignedField

end SeibergWitten.HeegaardPlug
