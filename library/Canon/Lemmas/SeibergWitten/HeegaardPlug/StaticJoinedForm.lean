/-
One-forms of static fields that are small where the field is nearly level.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedForm
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension

/-!
# Joined one-forms of static fields

The joined one-forms of a constant edge do not depend on the time behind the pages, and they are
primitives of the static field. Their function falls along the field. If the derivatives stay
positive when the forms are multiplied by slow functions of the time, then the primitive and the
derivatives of the function are small where the function falls slowly.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsJoinedForm.exists_static`
-/

open Complex HeegaardFloer Manifold Set
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- If a two-form stays positive when small multiples of `a` are added to its first part `u`, then
both are small where `u` is nearly orthogonal to the field `w`. -/
private theorem exists_dotProduct_le {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∃ K > 0, ∀ w u a : Fin 3 → ℝ, u ⬝ᵥ u ≤ C ^ 2 * (w ⬝ᵥ w) → (w = 0 → a = 0) →
      (∀ k, |k| ≤ γ → IsPositiveAt w (u + k • a) w) →
      u ⬝ᵥ u + a ⬝ᵥ a + |a ⬝ᵥ w| ≤ K * (u ⬝ᵥ w) ∧ (IsStrictlyPositiveAt w u w → 0 < u ⬝ᵥ w) := by
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 (v w : Fin 3 → ℝ) : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  set K := (4 + C) * (1 + (γ ^ 2)⁻¹) + γ⁻¹ with hK
  refine ⟨K, by positivity, fun w u a hu ha h => ?_⟩
  have h2 : u ⬝ᵥ u + a ⬝ᵥ a + |a ⬝ᵥ w| ≤ K * (u ⬝ᵥ w) := by
    rcases (h0 w).eq_or_lt with hw | hw
    · rw [← hw, mul_zero] at hu
      have h3 : u = 0 := dotProduct_self_eq_zero.1 (hu.antisymm (h0 u))
      simp [ha (dotProduct_self_eq_zero.1 hw.symm), h3]
    have h3 (k : ℝ) (hk : |k| ≤ γ) : (u ⬝ᵥ u + 2 * k * (u ⬝ᵥ a) + k ^ 2 * (a ⬝ᵥ a)) * (w ⬝ᵥ w) -
        (u ⬝ᵥ w + k * (a ⬝ᵥ w)) ^ 2 ≤ 4 * (u ⬝ᵥ w + k * (a ⬝ᵥ w)) * (w ⬝ᵥ w) ∧
          0 ≤ u ⬝ᵥ w + k * (a ⬝ᵥ w) := by
      have h3 := (isPositiveAt_smul_iff one_pos).1 (by rw [one_smul]; exact h k hk)
      have h4 := h1 (u + k • a) w
      have h5 : (u + k • a) ⬝ᵥ (u + k • a) = u ⬝ᵥ u + 2 * k * (u ⬝ᵥ a) + k ^ 2 * (a ⬝ᵥ a) := by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm a u]
        ring
      have h6 : (u + k • a) ⬝ᵥ w = u ⬝ᵥ w + k * (a ⬝ᵥ w) := by
        simp [add_dotProduct, smul_dotProduct]
      rw [h5, h6] at h3 h4
      refine ⟨by linarith, ?_⟩
      by_contra! h7
      nlinarith
    obtain ⟨h4, h5⟩ := h3 γ (abs_of_pos hγ).le
    obtain ⟨h6, h7⟩ := h3 (-γ) (by rw [abs_neg, abs_of_pos hγ])
    have h8 := h1 u w
    have h9 := h1 a w
    set W := w ⬝ᵥ w
    set m := u ⬝ᵥ w
    set n := a ⬝ᵥ w
    have hm : 0 ≤ m := by linarith
    have hm' : m ≤ C * W := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith
    have hn : |n| ≤ γ⁻¹ * m := by
      rw [le_inv_mul_iff₀ hγ, ← abs_of_pos hγ, ← abs_mul]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h10 : (u ⬝ᵥ u) ≤ (4 + C) * m := by
      refine le_of_mul_le_mul_right ?_ hw
      nlinarith
    have h11 : a ⬝ᵥ a ≤ (γ ^ 2)⁻¹ * ((4 + C) * m) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hw
      nlinarith
    rw [hK]
    linarith
  refine ⟨h2, fun h3 => ?_⟩
  by_contra! h4
  have h5 : u = 0 := by
    refine dotProduct_self_eq_zero.1 (le_antisymm ?_ (h0 u))
    have h5 : K * (u ⬝ᵥ w) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h4
    linarith [h0 a, abs_nonneg (a ⬝ᵥ w)]
  rw [h5, IsStrictlyPositiveAt, zero_sub, neg_dotProduct_neg, Real.mul_self_sqrt (h0 w),
    zero_add] at h3
  exact h3.false

/-- Near a constant curve the one-form relative to the curve is the one that turns the lines. -/
private theorem relativeForm_edgeGuide_const {w σ μ d D : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ} (y : ℝ)
    (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D) (r p q : ℝ → ℝ) {x : ℂ × ℝ} (hh : 0 < h x.2)
    (s : ℝ) : let E := edgeGuide w σ μ d D ν h fun _ => y
    (E.relativeForm r p q (s, x)).1 = E.cutForm r (0, x) := by
  intro E
  obtain ⟨β, k, h1, h2, h3⟩ := exists_vector_edgeGuide_const (w := w) (σ := σ) (ν := ν) y hμ hd hD
    hh s
  have h4 : (E.curve (s, x.2)).im = 0 := by
    simp [E, edgeGuide, edgeCurve]
  rw [← cutForm_edgeGuide_const _ _ _ _ _ _ _ _ _ s]
  simp [Guide.relativeForm, Guide.cutForm, Guide.form, h1, h2, h3, h4, E]
  constructor <;> ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {r' δ₁ ℓ₁ κ₁ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {V : Set M} {B₁ η ℓ : ℝ}
  {x' : Fin g ⊕ Fin g → ℝ} {φ' : ℝ → M → ℝ}
  {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {K' κ ℓ' : ℝ}
  {q : ℂ → SymmetricProductSpace S g} {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {W : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

namespace AlignedField.IsJoinedForm

/-- On the lines near the curves, the one-form of a static field is that of the barrier and the
one-form that turns the lines. -/
private theorem form_line_eq (hJ : N.IsJoinedForm V B₁ η (2 * ℓ) K m h β (fun j _ => x' j) φ' α)
    (hb : N.IsBarrier r' δ₁ ℓ₁ φ κ₁ K C e m h β) (hd : 2 < d) (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hD : ∀ j, N.collar η (4 * (2 * ℓ)) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hG : N.IsStill η x' G) (hG' : N.IsGuided K' κ ℓ' η q (fun _ => G) ξ W) {j : Fin g ⊕ Fin g}
    {p : ℂ × ℝ} (hp : p ∈ N.collar η (2 * ℓ) j) (ht : p.2 < N.delay j - μ) (s : ℝ) :
    α s (N.line j p) = β (N.line j p) + (G.form (N.line j p) - N.form (N.line j p)) := by
  have h0 (t) : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
  have h1 := hD j (show p ∈ _ from ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩)
  have h2 : p ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨by linarith [h1.1.1, min_le_left δ ℓ₁], h1.1.2⟩, h1.2⟩
  have h3 : p ∈ lineDomain δ μ (-ℓ₁) (N.delay j - μ) :=
    ⟨⟨by linarith [h1.1.1, min_le_right δ ℓ₁], ht⟩, h1.2⟩
  have h4 : -zeroSign j ≠ (0 : ℝ) := by cases j <;> simp [zeroSign]
  have h5 := N.lt_delay j
  ext v
  obtain ⟨u, hu⟩ := (((N.isLineStrip j).isLocalDiffeomorphAt h4 h2).mfderivToContinuousLinearEquiv
    (by simp)).surjective (v 0)
  have h6 : v = fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p u := funext fun i => by
    rw [Subsingleton.elim i 0, ← hu]
    rfl
  have h7 := (hJ.line j s p hp ht).2 u
  have h8 := hb.form_line j p h3 u
  have h9 : (N.relativeForm B₁ η K (m j) j (fun _ => x' j) (s, p)).1 =
      (N.guide j fun _ => x' j).cutForm
        (fun t => η * collarHeight μ (N.height j) t / 2) (0, p) := by
    unfold AlignedField.relativeForm Guide.edgeRelativeForm guide
    exact relativeForm_edgeGuide_const (x' j) hμ hd (by nlinarith) _ _ _ (h0 p.2) s
  set R := (N.relativeForm B₁ η K (m j) j (fun _ => x' j) (s, p)).1
  have h10 : G.form (N.line j p) v = N.form (N.line j p) v + (R.1 * u.1.re + R.2 * u.2) := by
    rw [h9]
    rcases le_or_gt p.2 (μ / 16) with h10 | h10
    · have h11 : (N.guide j fun _ => x' j).cutForm
          (fun t => η * collarHeight μ (N.height j) t / 2) (0, p) = 0 :=
        cutForm_edgeGuide_eq_zero _ hμ hd (by nlinarith) (.inl (by linarith)) 0 p.1
      rw [h11, hG'.form_eq 0 _ fun i q hq hq' hqp => ?_]
      · simp
      have h12 := hG'.mem_lineDomain i q hq.1 hq.2.le
      obtain rfl | hij := eq_or_ne i j
      · obtain ⟨k, rfl⟩ := ((N.isLineStrip i).eq_iff q p h12 h2).1 hqp
        exact h10.not_gt hq'.1
      · exact disjoint_left.1 (N.disjoint hij) (.inr ⟨q, h12, hqp⟩) (.inr ⟨p, h2, rfl⟩)
    · have h11 := collarHeight_eq (h := N.height j) hμ h10.le
      rw [h6, hG.form_apply j p ⟨⟨by linarith, hp.1.2⟩, h11 ▸ hp.2⟩ u]
      simp only [Guide.cutForm, h11]
      rfl
  rw [← h6] at h7 h8
  change _ = β (N.line j p) v + (G.form (N.line j p) v - N.form (N.line j p) v)
  rw [h7, h8, h10]
  ring

/-- Behind the pages the one-forms of a static field do not move, and they are primitives of the
field. -/
private theorem form_eq_and (hJ : N.IsJoinedForm V B₁ η (2 * ℓ) K m h β (fun j _ => x' j) φ' α)
    (hb : N.IsBarrier r' δ₁ ℓ₁ φ κ₁ K C e m h β) (hd : 2 < d) (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hD : ∀ j, N.collar η (4 * (2 * ℓ)) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hG : N.IsStill η x' G) (hG' : N.IsGuided K' κ ℓ' η q (fun _ => G) ξ W) {y : M} (hy : y ∈ V) :
    (∀ s, α s y = β y + (G.form y - N.form y)) ∧
      (PathForm.ofOneForm N.frame φ' α).2 0 y = G.field y := by
  set U : Set M := ⋃ j, N.line j '' {p ∈ N.collar η (2 * ℓ) j | p.2 < N.delay j - μ}
  have h1 (z : M) (hz : z ∉ U) : G.form z = N.form z := by
    refine hG'.form_eq 0 z fun j p hp hpt hpz =>
      hz (mem_iUnion.2 ⟨j, p, ⟨⟨⟨by linarith [hp.1.1], hp.1.2⟩, ?_⟩, hpt.2⟩, hpz⟩)
    rw [collarHeight_eq hμ hpt.1.le]
    exact hp.2
  have h2 (z : M) (hz : z ∈ U) (s : ℝ) : α s z = β z + (G.form z - N.form z) := by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hz
    exact hJ.form_line_eq hb hd hμ hℓ hD hG hG' hp.1 hp.2 s
  have h3 (hyU : y ∉ U) (s : ℝ) := hJ.still s y hy fun j p hp hpt hpy =>
    hyU (mem_iUnion.2 ⟨j, p, ⟨hp, hpt⟩, hpy⟩)
  have h4 (z : M) (hz : z ∈ U) : (PathForm.ofOneForm N.frame φ' α).2 0 z = G.field z := by
    have h4 := G.isSmoothForm.sub N.isSmoothForm
    have h5 := extDeriv_add N.isSmoothForm h4
    rw [add_sub_cancel] at h5
    have h6 : extDeriv (𝓡 3) (α 0) z = extDeriv (𝓡 3) G.form z := by
      rw [extDeriv_congr_of_eqOn (η' := β + (G.form - N.form)) ?_ (fun z hz => h2 z hz 0) hz,
        extDeriv_add hb.isSmoothForm h4, funext hb.extDeriv_eq, h5]
      refine isOpen_iUnion fun j => N.isOpen_image_line j ?_ ?_
      · have h7 := continuous_collarHeight (μ := μ)
          (contDiff_neckHeight (μ := μ) (D := N.delay j) H.contDiff_stretch).continuous
        have h8 : IsOpen {p : ℂ × ℝ | |p.1.im| < η * collarHeight μ (N.height j) p.2} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        exact ((isOpen_Ioo.preimage continuous_snd).inter h8).inter
          (isOpen_lt continuous_snd continuous_const)
      · refine fun p hp => ?_
        have h7 := hD j (show p ∈ _ from ⟨⟨by linarith [hp.1.1.1], hp.1.1.2⟩, hp.1.2⟩)
        exact ⟨⟨by linarith [h7.1.1, min_le_left δ ℓ₁], h7.1.2⟩, h7.2⟩
    funext k
    rw [G.field_apply, hG.frame_eq]
    exact congrArg (fun τ => τ ![N.frame (k + 1) z, N.frame (k + 2) z]) h6
  have h5 : IsClosed {z | (PathForm.ofOneForm N.frame φ' α).2 0 z = G.field z} :=
    isClosed_eq ((isSmoothFunctionFamily_ofOneForm N.isFrame hJ.smooth_function
      hJ.smooth_form).2.contMDiff 0).continuous G.contMDiff.continuous
  refine ⟨fun s => ?_, ?_⟩
  · by_cases hyU : y ∈ U
    · exact h2 y hyU s
    · rw [h1 y hyU, sub_self, add_zero]
      exact (h3 hyU s).2.1
  · by_cases hyU : y ∈ closure U
    · exact closure_minimal h4 h5 hyU
    · rw [(h3 (fun h => hyU (subset_closure h)) 0).2.2.2]
      refine (ExactField.field_eq_of_eventually ?_ fun k => by rw [hG.frame_eq]).symm
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyU] with z hz
      exact h1 z fun h => hz (subset_closure h)

/-- **Joined one-forms of static fields**: the function falls along the field, and its derivatives
and the primitive are small where it falls slowly. -/
theorem exists_static {r γ : ℝ} {X : Set M}
    (hJ : N.IsJoinedForm (N.back r ℓ φ) B₁ η (2 * ℓ) K m h β (fun j _ => x' j) φ' α)
    (hb : N.IsBarrier r' δ₁ ℓ₁ φ κ₁ K C e m h β) (hd : 2 < d) (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hD : ∀ j, N.collar η (4 * (2 * ℓ)) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hG : N.IsStill η x' G) (hG' : N.IsGuided K' κ ℓ' η q (fun _ => G) ξ W) (hγ : 0 < γ)
    (hpos : ∀ k, |k| ≤ γ → ∀ y ∈ N.back r ℓ φ,
      let θ := PathForm.ofSlowForm N.frame (fun _ => k) φ' α
      IsPositiveAt (G.field y) (θ.1 0 y) (θ.2 0 y) ∧
        (y ∉ X → IsStrictlyPositiveAt (G.field y) (θ.1 0 y) (θ.2 0 y))) :
    let α₁ (y : M) := β y + (G.form y - N.form y)
    ∃ C > 0, ∀ y ∈ N.back r ℓ φ,
      |φ' 0 y| + ‖formField G.frame α₁ y‖ ≤ C * (G.field y ⬝ᵥ G.field y) ∧
      G.gradient (φ' 0) y ⬝ᵥ G.gradient (φ' 0) y +
        formField G.frame α₁ y ⬝ᵥ formField G.frame α₁ y + |formField G.frame α₁ y ⬝ᵥ G.field y| ≤
          -(C * (G.gradient (φ' 0) y ⬝ᵥ G.field y)) ∧
      (y ∉ X → G.gradient (φ' 0) y ⬝ᵥ G.field y < 0) := by
  intro α₁
  obtain ⟨C₁, hC₁⟩ := hJ.exists_abs_le
  obtain ⟨C₂, hC₂⟩ := hJ.exists_isBoundedBy
  obtain ⟨C₃, hC₃, h1⟩ := exists_dotProduct_le hγ (C := 3 * |C₂|) (by positivity)
  refine ⟨C₃ + 2 * |C₁|, by positivity, fun y hy => ?_⟩
  obtain ⟨h2, h3⟩ := hJ.form_eq_and hb hd hμ hℓ hD hG hG' hy
  set a := formField G.frame α₁ y with ha
  have h4 (s : ℝ) : formField N.frame (α s) y = a := by
    rw [ha, hG.frame_eq]
    exact congrArg (fun β k => β fun _ => N.frame k y) (h2 s)
  have h5 : (PathForm.ofOneForm N.frame φ' α).1 0 y = -G.gradient (φ' 0) y := by
    funext k
    change deriv (fun s => formField N.frame (α s) y k) 0 - frameDeriv N.frame k (φ' 0) y = _
    simp only [h4, deriv_const, zero_sub]
    rw [← hG.frame_eq]
    rfl
  have h6 : N.field y ⬝ᵥ N.field y ≤ 2 * (G.field y ⬝ᵥ G.field y) := hG'.dotProduct_self_le 0 y
  have h7 : 0 ≤ N.field y ⬝ᵥ N.field y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h8 := (hC₁ 0 y).trans ((mul_le_mul_of_nonneg_right (le_abs_self C₁) h7).trans
    (mul_le_mul_of_nonneg_left h6 (abs_nonneg C₁)))
  rw [h4] at h8
  set u := -G.gradient (φ' 0) y
  have h9 : u ⬝ᵥ u ≤ (3 * |C₂|) ^ 2 * (G.field y ⬝ᵥ G.field y) := by
    have h9 (k : Fin 3) : u k * u k ≤ C₂ ^ 2 * (N.field y ⬝ᵥ N.field y) := by
      have h9 := hC₂ 0 y
      rw [h5] at h9
      have h10 : |u k| ≤ C₂ * √(N.field y ⬝ᵥ N.field y) := by
        linarith [norm_le_pi_norm u k, Real.norm_eq_abs (u k),
          norm_nonneg ((PathForm.ofOneForm N.frame φ' α).2 0 y)]
      rw [← Real.sq_sqrt h7, ← mul_pow, ← abs_mul_abs_self, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) h10 2
    rw [dotProduct, Fin.sum_univ_three, mul_pow, sq_abs]
    nlinarith [h9 0, h9 1, h9 2, mul_le_mul_of_nonneg_left h6 (sq_nonneg C₂),
      mul_nonneg (sq_nonneg C₂) h7]
  have h10 (k : ℝ) : let θ := PathForm.ofSlowForm N.frame (fun _ => k) φ' α
      θ.1 0 y = u + k • a ∧ θ.2 0 y = G.field y := by
    rw [← h5, ← h4 0, ← h3]
    exact ⟨rfl, add_zero _⟩
  obtain ⟨h11, h12⟩ := h1 (G.field y) u a h9 (fun h0 => norm_le_zero_iff.1 (by
    rw [h0, dotProduct_zero, mul_zero, mul_zero] at h8
    linarith [abs_nonneg (φ' 0 y)])) fun k hk => (h10 k).1 ▸ (h10 k).2 ▸ (hpos k hk y hy).1
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h13 : 0 ≤ u ⬝ᵥ G.field y := by
    refine nonneg_of_mul_nonneg_right ?_ hC₃
    linarith [h0 u, h0 a, abs_nonneg (a ⬝ᵥ G.field y)]
  refine ⟨by linarith [mul_nonneg hC₃.le (h0 (G.field y))], ?_, fun hyX => ?_⟩
  · rw [← mul_neg, ← neg_dotProduct, ← neg_dotProduct_neg (G.gradient (φ' 0) y)]
    linarith [mul_nonneg (abs_nonneg C₁) h13]
  · have h14 := (hpos 0 (by simpa using hγ.le) y hy).2 hyX
    rw [(h10 0).1, (h10 0).2, zero_smul, add_zero] at h14
    rw [← neg_pos, ← neg_dotProduct]
    exact h12 h14

end AlignedField.IsJoinedForm

end SeibergWitten.HeegaardPlug
