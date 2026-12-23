/-
The explicit field of a static perturbation, from data that are given near each point.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.LargeField.SmoothNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.FarRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.FarVacuum
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldGluing
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion

/-!
# The explicit field of a static perturbation, near a point

The explicit field along the zeros of a section of the line bundle `v σ = σ n` needs a unit field
`v` on the whole manifold. A static perturbation may have zeros. Near each point where it has none
there is such a unit field on the whole manifold, which is the direction of the perturbation near
the point. So the estimates for the explicit field hold there, too.

## Main definitions

* `SeibergWitten.VortexSurface.IsLocalStart`: the data of the explicit field near a point.
* `SeibergWitten.VortexSurface.fieldCurvature`: the curvature of the vacuum.
* `SeibergWitten.VortexSurface.staticForm`, `SeibergWitten.VortexSurface.staticSpinor`: the explicit
  field.

## Main results

* `SeibergWitten.VortexSurface.IsLocalStart.exists_error_le`: it nearly solves the equations.
* `SeibergWitten.VortexSurface.IsLocalStart.exists_norm_sub_harmonicForm_le`: it is near the vacuum
  off the zeros of the section.
* `SeibergWitten.VortexSurface.isLocalStart_of_ne_zero`: the data exist off the zeros of the
  section.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

section Definitions

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The static section `s` of the line bundle of the unit field `V` is normal on the set `S`, and
the positive function `N` is one along its zeros, up to second order. -/
structure IsStaticSection (S : Set Y) (V : Y → Fin 3 → ℝ) (N : Y → ℝ) (s P b : Y → ℍ[ℝ]) : Prop
    extends IsNormalSection he u (fun _ => V) (univ ×ˢ S) (fun _ => s) (fun _ => P) fun _ => b where
  contMDiff_field : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ V
  dotProduct_eq (y : Y) : V y ⬝ᵥ V y = 1
  contMDiff_length : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ N
  exists_pos : ∃ m > 0, ∀ y, m ≤ N y
  exists_abs_sub_le : ∃ M, ∀ y ∈ S, |N y - 1| ≤ M * ‖s y‖ ^ 2

/-- Near `y₀` the functions are those of a normal section on the whole manifold. -/
def IsLocalStart (V : Y → Fin 3 → ℝ) (N : Y → ℝ) (s b : Y → ℍ[ℝ]) (y₀ : Y) : Prop :=
  ∃ (S : Set Y) (V₁ : Y → Fin 3 → ℝ) (N₁ : Y → ℝ) (s₁ P₁ b₁ : Y → ℍ[ℝ]),
    IsStaticSection he u S V₁ N₁ s₁ P₁ b₁ ∧ ∀ᶠ y in 𝓝 y₀, y ∈ S ∧ V₁ y = V y ∧ N₁ y = N y ∧
      s₁ y = s y ∧ P₁ y = 0 ∧ b₁ y = b y

/-- The curvature of the vacuum for the perturbation `N V`. -/
def fieldCurvature (V : Y → Fin 3 → ℝ) (N : Y → ℝ) (y : Y) : Fin 3 → ℝ :=
  imPart (pathCurvature he u (fun t z => vacuumForm he u (fun _ => V)
    (fun _ z => alphaPart (V z) (direction he u z)
      (exists_alphaPart_ne_zero (V y) (direction he u y)).choose) t z +
    strengthForm e (fun _ => V) (fun _ => N) t z) 0 y)

/-- The connection of the explicit field for a static section. -/
def staticForm (g : ℂ → ℝ) (ρ : ℝ) (V : Y → Fin 3 → ℝ) (N : Y → ℝ) (s : Y → ℍ[ℝ]) (y : Y) : ℍ[ℝ] :=
  vortexForm he u (fun _ => V) g ρ 0 (fun _ => s) 0 y + strengthForm e (fun _ => V) (fun _ => N) 0 y

/-- The spinor of the explicit field for a static section. -/
def staticSpinor (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (V d : Y → Fin 3 → ℝ) (N : Y → ℝ) (s b : Y → ℍ[ℝ])
    (y : Y) : ℍ[ℝ] :=
  √(N y) • correctedSpinor κ ρ (fun _ => V) (fun _ => d)
    (vortexSpinor κ g ρ (fun _ => s) fun _ => b) 0 y

end Definitions

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {σ P B : ℝ → Y → ℍ[ℝ]} {V d : Y → Fin 3 → ℝ} {N : Y → ℝ} {s b : Y → ℍ[ℝ]} {y : Y} {κ ρ : ℝ}
  {g : ℂ → ℝ}

/-- The data near a point are data near all points nearby. -/
theorem IsLocalStart.eventually {y₀ : Y} (h : IsLocalStart he u V N s b y₀) :
    ∀ᶠ y in 𝓝 y₀, IsLocalStart he u V N s b y := by
  obtain ⟨S, V₁, N₁, s₁, P₁, b₁, h1, hev⟩ := h
  exact hev.eventually_nhds.mono fun y hy => ⟨S, V₁, N₁, s₁, P₁, b₁, h1, hy⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of a path that does not depend on the time. -/
private theorem pathDeriv_eq_of_forall {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} {k : Y → W} (h : ∀ᶠ z in 𝓝 y, ∀ t, f t z = k z) (t : ℝ) :
    pathDeriv e f t y = pathDeriv e (fun _ => k) 0 y := by
  have h1 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), f p.1 p.2 = k p.2 :=
    ((continuous_snd.tendsto (t, y)).eventually h).mono fun p hp => hp p.1
  rw [pathDeriv_congr (g := fun _ => k) h1]
  funext w
  simp [pathDeriv]

/-- The connection of a vortex that does not depend on the time near a point. -/
theorem vortexForm_add_strengthForm_eq (h : ∀ᶠ z in 𝓝 y, ∀ t, v t z = V z ∧ μ t z = N z ∧
    σ t z = s z ∧ P t z = 0) (g : ℂ → ℝ) (ρ t : ℝ) :
    vortexForm he u v g ρ P σ t y + strengthForm e v μ t y = staticForm he u g ρ V N s y := by
  obtain ⟨h1, h2, h3, h4⟩ := h.self_of_nhds t
  have h5 {f : ℝ → Y → ℝ} {k : Y → ℝ} (hf : ∀ᶠ z in 𝓝 y, ∀ t, f t z = k z) :
      pathGradient e f t y = pathGradient e (fun _ => k) 0 y := by
    rw [pathGradient, pathDeriv_eq_of_forall hf, pathGradient]
  have h6 : pathDirac he u P σ t y = pathDirac he u 0 (fun _ => s) 0 y := by
    rw [pathDirac_congr (Q := 0) (χ := fun _ => s) h4
      (((continuous_snd.tendsto (t, y)).eventually h).mono fun p hp => (hp p.1).2.2.1)]
    simp only [pathDirac, deriv_const, Pi.zero_apply]
  simp only [staticForm, vortexForm, strengthForm, h1, h3, h4, h6, Pi.zero_apply]
  rw [h5 (k := fun z => g (ρ * ‖s z‖ : ℝ)) (h.mono fun z hz t => by rw [(hz t).2.2.1]),
    h5 (k := fun z => Real.log (N z)) (h.mono fun z hz t => by rw [(hz t).2.1])]

variable [CompactSpace Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn hn1

/-- **The curvature of the vacuum** is smooth. -/
theorem IsStaticSection.exists_curvature {S : Set Y} {P₁ : Y → ℍ[ℝ]}
    (h : IsStaticSection he u S V N s P₁ b) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fieldCurvature he u V N) ∧ ∀ t y, s y ≠ 0 →
      pathCurvature he u (fun t z => vacuumForm he u (fun _ => V) (fun _ => s) t z +
        strengthForm e (fun _ => V) (fun _ => N) t z) t y = imQ (fieldCurvature he u V N y) := by
  obtain ⟨m, hm, hmN⟩ := h.exists_pos
  obtain ⟨c, hc, hcσ⟩ := exists_hasBoundedDerivs_strengthCurvature hn hn1
    (hasBoundedDerivs_const he h.contMDiff_field) (fun _ => h.dotProduct_eq)
    (hasBoundedDerivs_const he h.contMDiff_length) hm fun _ => hmN
  have h1 (x : ℍ[ℝ]) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      alphaPart (V y) (direction he u y) x := by
    have h1 : ContDiff ℝ ∞ fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => imQ z.1 :=
      imQCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => imQ z.2 :=
      imQCLM.contDiff.comp contDiff_snd
    have h3 {Φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℍ[ℝ]} (hΦ : ContDiff ℝ ∞ Φ) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => Φ (V y, direction he u y) :=
      hΦ.contMDiff.comp (h.contMDiff_field.prodMk_space hn)
    exact h3 (Φ := fun z => alphaPart z.1 z.2 x) (by unfold alphaPart; fun_prop)
  have h2 (t : ℝ) (y : Y) : fieldCurvature he u V N y = c t y := by
    have h3 := (exists_alphaPart_ne_zero (V y) (direction he u y)).choose_spec
    have h4 := hcσ _ ((h1 _).comp contMDiff_snd) (fun _ z => imQ_mul_alphaPart (h.dotProduct_eq z)
      (hn1 z)) t y h3
    have h5 (s : Y → ℍ[ℝ]) : (fun t z => vacuumForm he u (fun _ => V) (fun _ => s) t z +
        strengthForm e (fun _ => V) (fun _ => N) t z) = fun _ z => vacuumForm he u (fun _ => V)
          (fun _ => s) 0 z + strengthForm e (fun _ => V) (fun _ => N) 0 z := by
      funext t z
      simp only [vacuumForm, strengthForm, pathGradient, pathDirac, pathDeriv, deriv_const,
        Pi.zero_apply]
    have h6 (a : Y → ℍ[ℝ]) : pathCurvature he u (fun _ => a) t y =
        pathCurvature he u (fun _ => a) 0 y := by simp only [pathCurvature, deriv_const]
    rw [h5, h6] at h4
    rw [fieldCurvature, h5, h4]
    funext k
    fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK]
  refine ⟨?_, fun t y h0 => ?_⟩
  · rw [show fieldCurvature he u V N = fun y => c 0 y from funext (h2 0)]
    exact hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  · rw [h2 t]
    exact hcσ _ (h.contMDiff) h.imQ_mul t y h0

omit [CompactSpace Y] hn hn1 in
/-- The curvature of the vacuum depends on the field near the point. -/
private theorem fieldCurvature_congr {V₁ : Y → Fin 3 → ℝ} {N₁ : Y → ℝ}
    (h : ∀ᶠ z in 𝓝 y, V₁ z = V z ∧ N₁ z = N z) :
    fieldCurvature he u V₁ N₁ y = fieldCurvature he u V N y := by
  have h1 {t : ℝ} {z : Y} {p : Y → Prop} (h : ∀ᶠ z in 𝓝 z, p z) : ∀ᶠ q : ℝ × Y in 𝓝 (t, z), p q.2 :=
    (continuous_snd.tendsto (t, z)).eventually h
  have h3 {a b : Fin 3 → ℝ} (hab : a = b) : (exists_alphaPart_ne_zero a (direction he u y)).choose =
      (exists_alphaPart_ne_zero b (direction he u y)).choose := by rw [hab]
  rw [fieldCurvature, fieldCurvature, h3 h.self_of_nhds.1]
  generalize (exists_alphaPart_ne_zero (V y) (direction he u y)).choose = x
  refine congrArg imPart (pathCurvature_congr ((h1 h.eventually_nhds).mono fun p hp => ?_))
  have h2 : ∀ᶠ q : ℝ × Y in 𝓝 (p.1, p.2), alphaPart (V₁ q.2) (direction he u q.2) x =
      alphaPart (V q.2) (direction he u q.2) x := (h1 hp).mono fun q hq => by rw [hq.1]
  simp only [vacuumForm, strengthForm, pathGradient]
  rw [pathDirac_congr (Q := 0) (χ := fun _ z => alphaPart (V z) (direction he u z) x) rfl h2,
    hp.self_of_nhds.1,
    pathDeriv_congr (f := fun _ z => ‖alphaPart (V₁ z) (direction he u z) x‖ ^ 2)
      (g := fun _ z => ‖alphaPart (V z) (direction he u z) x‖ ^ 2) (h2.mono fun q hq => by rw [hq]),
    pathDeriv_congr (f := fun _ z => Real.log (N₁ z)) (g := fun _ z => Real.log (N z))
      ((h1 hp).mono fun q hq => by rw [hq.2])]

/-- **The explicit field of static local data** is smooth and nearly solves the equations. -/
theorem IsLocalStart.exists_error_le (hg : IsProfile κ g) (hκ : 0 < κ) {y₀ : Y}
    (h : IsLocalStart he u V N s b y₀) : ∃ C δ ρ₀ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 y₀,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fieldCurvature he u V N) y ∧ ∀ ρ, ρ₀ ≤ ρ →
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (staticForm he u g ρ V N s) y ∧
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
          (staticSpinor κ g ρ V (fun y => (N y)⁻¹ • fieldCurvature he u V N y) N s b) y ∧
        ‖pathError he u (fun _ y => (2 * κ * ρ ^ 2 * N y) • V y)
          (fun _ => staticForm he u g ρ V N s) (fun _ => staticSpinor κ g ρ V
            (fun y => (N y)⁻¹ • fieldCurvature he u V N y) N s b) 0 y‖ ≤
          C * (Real.exp (-(δ * ρ * ‖s y‖)) + ρ⁻¹) ∧
        ‖pathError he u (fun _ y => (2 * κ * ρ ^ 2 * N y) • V y - fieldCurvature he u V N y)
          (fun _ => staticForm he u g ρ V N s) (fun _ => staticSpinor κ g ρ V 0 N s b) 0 y‖ ≤
          C * (Real.exp (-(δ * ρ * ‖s y‖)) + ρ⁻¹) := by
  obtain ⟨S, V₁, N₁, s₁, P₁, b₁, h1, hev⟩ := h
  obtain ⟨m, hm, hmN⟩ := h1.exists_pos
  obtain ⟨M, hM⟩ := h1.exists_abs_sub_le
  obtain ⟨hc, hcσ⟩ := h1.exists_curvature hn hn1
  have hV := hasBoundedDerivs_const he h1.contMDiff_field
  have hN := hasBoundedDerivs_const he h1.contMDiff_length
  have hcd := hasBoundedDerivs_const he hc
  have H {w : Y → Fin 3 → ℝ} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) :=
    h1.exists_norm_pathError_strength_le hn hg hκ hn1 hV (fun _ => h1.dotProduct_eq) hN hm
      (fun _ => hmN) (fun t y hy => hM y hy.2) (hasBoundedDerivs_const he hw) hcd hcσ
  obtain ⟨C₁, δ₁, ρ₁, hδ₁, H₁⟩ := H (w := 0) contMDiff_const
  obtain ⟨C₂, δ₂, ρ₂, hδ₂, H₂⟩ := H hc
  refine ⟨max |C₁| |C₂|, min δ₁ δ₂, max 1 (max ρ₁ ρ₂), lt_min hδ₁ hδ₂, ?_⟩
  filter_upwards [hev.eventually_nhds] with y hy
  have hcy : ∀ᶠ z in 𝓝 y, fieldCurvature he u V₁ N₁ z = fieldCurvature he u V N z :=
    hy.eventually_nhds.mono fun z hz =>
      fieldCurvature_congr (hz.mono fun w hw => ⟨hw.2.1, hw.2.2.1⟩)
  refine ⟨hc.contMDiffAt.congr_of_eventuallyEq (hcy.mono fun z hz => hz.symm), fun ρ hρ => ?_⟩
  simp only [max_le_iff] at hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ.1
  -- the fields near the point
  have hA : ∀ᶠ z in 𝓝 y, ∀ t, vortexForm he u (fun _ => V₁) g ρ (fun _ => P₁) (fun _ => s₁) t z +
      strengthForm e (fun _ => V₁) (fun _ => N₁) t z = staticForm he u g ρ V N s z :=
    hy.eventually_nhds.mono fun z hz t => vortexForm_add_strengthForm_eq
      (hz.mono fun w hw _ => ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩) g ρ t
  have hφ (d₁ d : Y → Fin 3 → ℝ) (hd : ∀ᶠ z in 𝓝 y, d₁ z = d z) : ∀ᶠ z in 𝓝 y, ∀ t, √(N₁ z) •
      correctedSpinor κ ρ (fun _ => V₁) (fun _ => d₁) (vortexSpinor κ g ρ (fun _ => s₁) fun _ => b₁)
        t z = staticSpinor κ g ρ V d N s b z := by
    filter_upwards [hy, hd] with z hz hz' t
    simp only [staticSpinor, correctedSpinor, vortexSpinor, hz', hz.2.1, hz.2.2.1, hz.2.2.2.1,
      hz.2.2.2.2.2]
  have h2 {t : ℝ} {z : Y} {p : Y → Prop} (h : ∀ᶠ z in 𝓝 z, p z) : ∀ᶠ q : ℝ × Y in 𝓝 (t, z), p q.2 :=
    (continuous_snd.tendsto (t, z)).eventually h
  obtain ⟨h3, h4⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) (v := fun _ => V₁)
    (σ := fun _ => s₁) (P := fun _ => P₁) (B := fun _ => b₁) hg hρ0 hn hn1 hV.contMDiff
    (fun _ => h1.dotProduct_eq) h1.contMDiff h1.contMDiff_form h1.contMDiff_spinor h1.imQ_mul
  have h0 {k : ℝ → Y → ℍ[ℝ]} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => k p.1 p.2) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (k 0) :=
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  have h5 {w w' : ℝ → Y → Fin 3 → ℝ} {A A' φ φ' : ℝ → Y → ℍ[ℝ]} (hw : w 0 y = w' 0 y)
      (hA : ∀ᶠ z in 𝓝 y, ∀ t, A t z = A' t z) (hφ : ∀ᶠ z in 𝓝 y, ∀ t, φ t z = φ' t z) :
      pathError he u w A φ 0 y = pathError he u w' A' φ' 0 y := by
    rw [pathError_congr ((h2 hA).mono fun q hq => hq q.1) ((h2 hφ).mono fun q hq => hq q.1)]
    simp only [pathError, hw]
  have hyy := hy.self_of_nhds
  have h6 {C δ : ℝ} (hC : |C| ≤ max |C₁| |C₂|) (hδ : min δ₁ δ₂ ≤ δ) {x : ℝ}
      (hx : x ≤ C * (Real.exp (-(δ * ρ * ‖s₁ y‖)) + ρ⁻¹)) :
      x ≤ max |C₁| |C₂| * (Real.exp (-(min δ₁ δ₂ * ρ * ‖s y‖)) + ρ⁻¹) := by
    rw [hyy.2.2.2.1] at hx
    refine hx.trans (mul_le_mul ((le_abs_self C).trans hC) (add_le_add_left (Real.exp_le_exp.2
      (neg_le_neg ?_)) _) (by positivity) (by positivity))
    gcongr
  have h7 : ∀ᶠ z in 𝓝 y, (N₁ z)⁻¹ • fieldCurvature he u V₁ N₁ z =
      (N z)⁻¹ • fieldCurvature he u V N z := by
    filter_upwards [hy, hcy] with z hz hz'
    rw [hz.2.2.1, hz']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h8 := (hasBoundedDerivs_strengthForm (he := he) hV hN hm fun _ => hmN).contMDiff
    exact ((h0 h3).add (h0 h8)).contMDiffAt.congr_of_eventuallyEq
      (hA.mono fun z hz => (hz 0).symm)
  · have h8 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => √(N₁ y) := fun y =>
      (Real.contDiffAt_sqrt (hm.trans_le (hmN y)).ne').contMDiffAt.comp y (h1.contMDiff_length y)
    have h9 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (N₁ y)⁻¹ := fun y =>
      (contDiffAt_inv ℝ (hm.trans_le (hmN y)).ne').contMDiffAt.comp y (h1.contMDiff_length y)
    have h10 {Φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] → ℍ[ℝ]} (hΦ : ContDiff ℝ ∞ Φ) :
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => √(N₁ y) •
          Φ ((N₁ y)⁻¹ • fieldCurvature he u V₁ N₁ y, V₁ y,
            vortexSpinor κ g ρ (fun _ => s₁) (fun _ => b₁) 0 y) :=
      h8.smul (hΦ.contMDiff.comp ((h9.smul hc).prodMk_space
        (h1.contMDiff_field.prodMk_space (h0 h4))))
    have h11 : ContDiff ℝ ∞ fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] => imQ z.1 :=
      imQCLM.contDiff.comp contDiff_fst
    have h12 : ContDiff ℝ ∞ fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] => imQ z.2.1 :=
      imQCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    exact (h10 (Φ := fun z => z.2.2 - (4 * κ * ρ ^ 2)⁻¹ • (imQ z.1 * imQ z.2.1 * z.2.2))
      (by fun_prop)).contMDiffAt.congr_of_eventuallyEq ((hφ _ _ h7).mono fun z hz => (hz 0).symm)
  · have h8 := H₁ ρ hρ.2.1 0 y ⟨trivial, hyy.1⟩
    simp only [Pi.zero_apply, sub_zero] at h8
    rw [h5 (w' := fun _ z => (2 * κ * ρ ^ 2 * N z) • V z) (by rw [hyy.2.1, hyy.2.2.1]) hA
      (hφ _ _ h7)] at h8
    exact h6 (le_max_left _ _) (min_le_left _ _) h8
  · have h8 := H₂ ρ hρ.2.2 0 y ⟨trivial, hyy.1⟩
    simp only [sub_self, smul_zero] at h8
    rw [h5 (w' := fun _ z => (2 * κ * ρ ^ 2 * N z) • V z - fieldCurvature he u V N z)
      (by rw [hyy.2.1, hyy.2.2.1, hcy.self_of_nhds]) hA
      (hφ (fun _ => 0) 0 (.of_forall fun _ => rfl))] at h8
    exact h6 (le_max_right _ _) (min_le_right _ _) h8

/-- The correction of the spinor is small. -/
theorem IsLocalStart.exists_norm_staticSpinor_sub_le (hg : IsProfile κ g) (hκ : 0 < κ) {y₀ : Y}
    (h : IsLocalStart he u V N s b y₀) : ∃ C : ℝ, ∀ᶠ y in 𝓝 y₀,
      ‖(N y)⁻¹ • fieldCurvature he u V N y‖ ≤ C ∧ ∀ ρ, 1 ≤ ρ →
        ‖staticSpinor κ g ρ V (fun y => (N y)⁻¹ • fieldCurvature he u V N y) N s b y -
          √(N y) • vortexSpinor κ g ρ (fun _ => s) (fun _ => b) 0 y‖ ≤ C / ρ := by
  obtain ⟨S, V₁, N₁, s₁, P₁, b₁, h1, hev⟩ := h
  obtain ⟨m, hm, hmN⟩ := h1.exists_pos
  have hc := (h1.exists_curvature hn hn1).1
  have hV := hasBoundedDerivs_const he h1.contMDiff_field
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := h1.exists_fieldBounds hn hn1 hV.contMDiff hV.exists_norm_le
  obtain ⟨L, hL⟩ := (hasBoundedDerivs_const he h1.contMDiff_length).exists_norm_le []
  obtain ⟨Q, hQ⟩ := (hasBoundedDerivs_const he hc).exists_norm_le []
  obtain ⟨R, hR⟩ : ∃ R, R = (√(2 * κ) + √(κ / 2)) * (C ^ 2 * K) := ⟨_, rfl⟩
  refine ⟨max (m⁻¹ * Q) (√L * ((4 * κ)⁻¹ * (‖imQCLM‖ * (m⁻¹ * Q) * R))), ?_⟩
  filter_upwards [hev.eventually_nhds] with y hy
  have h2 := fieldCurvature_congr (he := he) (u := u) (hy.mono fun z hz => ⟨hz.2.1, hz.2.2.1⟩)
  obtain ⟨-, h3, h4, h5, -, h6⟩ := hy.self_of_nhds
  have h8 : ‖(N y)⁻¹ • fieldCurvature he u V N y‖ ≤ m⁻¹ * Q := by
    rw [norm_smul, ← h4, ← h2, norm_inv, Real.norm_of_nonneg (hm.le.trans (hmN y))]
    exact mul_le_mul (inv_anti₀ hm (hmN y)) (hQ 0 y) (norm_nonneg _) (by positivity)
  refine ⟨h8.trans (le_max_left _ _), fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) hρ0.le)
  have h7 : ‖vortexSpinor κ g ρ (fun _ => s) (fun _ => b) 0 y‖ ≤ R * ρ := by
    have h8 := norm_vortexSpinor_le (κ := κ) hC hK hρ 0 y
    simpa only [vortexSpinor, h5, h6, hR] using h8
  have h9 : √(N y) ≤ √L := by
    rw [← h4]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hL 0 y))
  have h11 : ‖imQ (V y)‖ = 1 := h3 ▸ norm_imQ (h1.dotProduct_eq y)
  rw [staticSpinor, ← smul_sub, correctedSpinor, sub_sub_cancel_left, norm_smul, norm_neg,
    norm_smul, norm_mul, norm_mul, h11, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  have h12 := imQCLM.le_opNorm_of_le h8
  have h10 := mul_le_mul h12 h7 (norm_nonneg _) ((norm_nonneg _).trans h12)
  refine (mul_le_mul h9 (mul_le_mul_of_nonneg_left h10 (by positivity)) (by positivity)
    (Real.sqrt_nonneg _)).trans_eq ?_
  field_simp

/-- **The explicit field of static local data** is near the vacuum off the zeros of the section. -/
theorem IsLocalStart.exists_norm_sub_harmonicForm_le (hg : IsProfile κ g) (hκ : 0 < κ) {y₀ : Y}
    (h : IsLocalStart he u V N s b y₀) (h0 : s y₀ ≠ 0) : ∃ C ρ₀ : ℝ, ∀ᶠ y in 𝓝 y₀, ∀ ρ, ρ₀ ≤ ρ →
      ‖staticForm he u g ρ V N s y -
        harmonicForm he u (fun _ z => (√(N z) / ‖s z‖) • s z) 0 y‖ ≤ C / ρ ∧
      ‖√(N y) • vortexSpinor κ g ρ (fun _ => s) (fun _ => b) 0 y -
        (ρ * √(2 * κ)) • (√(N y) / ‖s y‖) • s y‖ ≤ C / ρ := by
  obtain ⟨S, V₁, N₁, s₁, P₁, b₁, h1, hev⟩ := h
  obtain ⟨m, hm, hmN⟩ := h1.exists_pos
  have h2 : s₁ y₀ ≠ 0 := by rwa [hev.self_of_nhds.2.2.2.1]
  obtain ⟨C, ρ₀, H⟩ := h1.exists_norm_sub_harmonicForm_le hn hn1 hκ
    (.const he h1.contMDiff_field) (fun _ => h1.dotProduct_eq) (.const he h1.contMDiff_length) hm
    (fun _ => hmN) hg (half_pos (norm_pos_iff.2 h2))
  have h3 : Continuous s₁ :=
    h1.contMDiff.continuous.comp (continuous_const (y := (0 : ℝ)).prodMk continuous_id)
  refine ⟨C, ρ₀, ?_⟩
  filter_upwards [hev.eventually_nhds, h3.norm.continuousAt.eventually
    (lt_mem_nhds (half_lt_self (norm_pos_iff.2 h2)))] with y hy hy' ρ hρ
  obtain ⟨h4, h5⟩ := H ρ hρ 0 y hy'.le
  have h6 : ∀ᶠ p : ℝ × Y in 𝓝 (0, y), (√(N₁ p.2) / ‖s₁ p.2‖) • s₁ p.2 =
      (√(N p.2) / ‖s p.2‖) • s p.2 :=
    ((continuous_snd.tendsto ((0 : ℝ), y)).eventually hy).mono fun p hp => by
      rw [hp.2.2.1, hp.2.2.2.1]
  have h7 := pathDirac_congr (he := he) (u := u) (P := 0) (Q := 0)
    (φ := fun _ z => (√(N₁ z) / ‖s₁ z‖) • s₁ z) (χ := fun _ z => (√(N z) / ‖s z‖) • s z) rfl h6
  rw [vortexForm_add_strengthForm_eq (hy.mono fun z hz _ => ⟨hz.2.1, hz.2.2.1, hz.2.2.2.1,
    hz.2.2.2.2.1⟩), harmonicForm, h7, h6.self_of_nhds] at h4
  refine ⟨h4, ?_⟩
  obtain ⟨-, -, h8, h9, -, h10⟩ := hy.self_of_nhds
  simpa only [vortexSpinor, h8, h9, h10] using h5

omit [CompactSpace Y] hn hn1 in
/-- A normal section that does not depend on the time near a point. -/
theorem IsNormalSection.isLocalStart [CompactSpace Y] {Ω : Set (ℝ × Y)}
    (h : IsNormalSection he u v Ω σ P B)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => μ p.1 p.2) {m M : ℝ}
    (hm : 0 < m) (hμm : ∀ t y, m ≤ μ t y)
    (hμσ : ∀ t y, (t, y) ∈ Ω → |μ t y - 1| ≤ M * ‖σ t y‖ ^ 2) {y₀ : Y}
    (h0 : ∀ᶠ y in 𝓝 y₀, ∀ t, (t, y) ∈ Ω ∧ v t y = V y ∧ μ t y = N y ∧ σ t y = s y ∧ P t y = 0 ∧
      B t y = b y) : IsLocalStart he u V N s b y₀ := by
  have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℝ → Y → W}
      (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => k p.1 p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (k 0) := hk.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨C₁, hC₁⟩ := h.exists_pathDirac_le
  obtain ⟨C₂, hC₂⟩ := h.exists_normalVector_le
  refine ⟨{y | ∀ᶠ y in 𝓝 y, ∀ t, (t, y) ∈ Ω ∧ v t y = V y ∧ μ t y = N y ∧ σ t y = s y ∧
    P t y = 0 ∧ B t y = b y}, v 0, μ 0, σ 0, P 0, B 0, ⟨⟨(h1 h.contMDiff).comp contMDiff_snd,
      (h1 h.contMDiff_form).comp contMDiff_snd, (h1 h.contMDiff_spinor).comp contMDiff_snd,
      fun l => ?_, fun _ => h.imQ_mul 0, fun _ => h.imQ_mul_spinor 0, ⟨C₁, fun t y hy => ?_⟩,
      ⟨C₂, fun t y hy w hw => ?_⟩⟩, h1 hv, hv1 0, h1 hμ, ⟨m, hm, hμm 0⟩, M,
      fun y hy => hμσ 0 y (hy.self_of_nhds 0).1⟩, ?_⟩
  · obtain ⟨K₁, hK₁⟩ := (hasBoundedDerivs_const he (h1 h.contMDiff)).exists_norm_le l
    obtain ⟨K₂, hK₂⟩ := (hasBoundedDerivs_const he (h1 h.contMDiff_form)).exists_norm_le l
    obtain ⟨K₃, hK₃⟩ := (hasBoundedDerivs_const he (h1 h.contMDiff_spinor)).exists_norm_le l
    exact ⟨max K₁ (max K₂ K₃), fun t y => ⟨(hK₁ t y).trans (le_max_left _ _),
      (hK₂ t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hK₃ t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · have h2 : (fun t => σ t y) = fun _ => s y :=
      funext fun t => (hy.2.self_of_nhds t).2.2.2.1
    have h3 : pathDirac he u (fun _ => P 0) (fun _ => σ 0) t y = pathDirac he u P σ 0 y := by
      simp only [pathDirac, deriv_const, h2]
    have h4 {f : ℝ → Y → ℝ} (hf : ∀ᶠ z in 𝓝 y, ∀ t, f t z = ‖s z‖ ^ 2) (t : ℝ) :
        pathGradient e f t y = pathGradient e (fun _ z => ‖s z‖ ^ 2) 0 y := by
      simp only [pathGradient, pathDeriv_eq_of_forall hf t]
    have h5 := hC₁ 0 y (hy.2.self_of_nhds 0).1
    rw [h4 (hy.2.mono fun z hz t => by rw [(hz t).2.2.2.1])] at h5
    rwa [h3, h4 (hy.2.mono fun z hz t => by rw [(hz 0).2.2.2.1])]
  · have h2 {f : ℝ → Y → ℍ[ℝ]} (hf : ∀ᶠ z in 𝓝 y, ∀ t, f t z = s z) (t : ℝ) :
        normalVector e f t y w = normalVector e (fun _ => s) 0 y w := by
      simp only [normalVector, pathDeriv_eq_of_forall hf t]
    have h3 := hC₂ 0 y (hy.2.self_of_nhds 0).1 w hw
    rw [h2 (hy.2.mono fun z hz t => (hz t).2.2.2.1)] at h3
    rwa [h2 (hy.2.mono fun z hz t => (hz 0).2.2.2.1)]
  · filter_upwards [h0.eventually_nhds] with y hy
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hy.self_of_nhds 0
    exact ⟨hy, h3, h4, h5, h6, h7⟩

/-- **Static local data** off the zeros of the section. -/
theorem isLocalStart_of_ne_zero [T2Space Y] {F : Y → Fin 3 → ℝ} {y₀ : Y}
    (hF : ∀ᶠ y in 𝓝 y₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F y)
    (hFV : ∀ᶠ y in 𝓝 y₀, 0 < N y ∧ F y = N y • V y ∧ V y ⬝ᵥ V y = 1) {x : ℍ[ℝ]} (a c : ℝ)
    (h0 : a • alphaPart (V y₀) (direction he u y₀) x ≠ 0) :
    IsLocalStart he u V N (fun y => a • alphaPart (V y) (direction he u y) x)
      (fun y => c • betaPart (V y) (direction he u y) x) y₀ := by
  obtain ⟨F', hF', hFF⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) hF
  have hI1 {y : Y} (h : 0 < N y ∧ F y = N y • V y ∧ V y ⬝ᵥ V y = 1) : ‖imQ (F y)‖ = N y := by
    have h1 : imQ (N y • V y) = N y • imQ (V y) := map_smul imQCLM _ _
    rw [h.2.1, h1, norm_smul, norm_imQ h.2.2, mul_one, Real.norm_of_nonneg h.1.le]
  have hI0 : 0 < ‖imQ (F y₀)‖ := by
    rw [hI1 hFV.self_of_nhds]
    exact hFV.self_of_nhds.1
  have hQF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (F' y) := imQCLM.contMDiff.comp hF'
  -- a field without zeros
  let q (y : Y) : ℝ := ⟪imQ (F' y), imQ (F y₀)⟫ / ‖imQ (F y₀)‖ ^ 2
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := by
    have h1 : ContDiff ℝ ∞ fun z : ℍ[ℝ] => ⟪z, imQ (F y₀)⟫ / ‖imQ (F y₀)‖ ^ 2 :=
      (contDiff_id.inner ℝ contDiff_const).div_const _
    exact h1.contMDiff.comp hQF
  let χ (y : Y) : ℝ := Real.smoothTransition (4 * q y - 2)
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ :=
    (Real.smoothTransition.contDiff.comp (g := Real.smoothTransition) (f := fun x : ℝ => 4 * x - 2)
      (by fun_prop)).contMDiff.comp hq
  let G (y : Y) : Fin 3 → ℝ := F y₀ + χ y • (F' y - F y₀)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ G :=
    contMDiff_const.add (hχ.smul (hF'.sub contMDiff_const))
  have hG0 (y : Y) : ‖imQ (F y₀)‖ / 2 ≤ ‖imQ (G y)‖ := by
    have h1 : imQ (G y) = imQ (F y₀) + χ y • (imQ (F' y) - imQ (F y₀)) := by
      have h2 (x z : Fin 3 → ℝ) (r : ℝ) : imQ (x + r • (z - x)) = imQ x + r • (imQ z - imQ x) := by
        ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      exact h2 _ _ _
    have h2 : ⟪imQ (G y), imQ (F y₀)⟫ = (1 - χ y + χ y * q y) * ‖imQ (F y₀)‖ ^ 2 := by
      have h3 : ⟪imQ (F' y), imQ (F y₀)⟫ = q y * ‖imQ (F y₀)‖ ^ 2 := by
        simp only [q]
        field_simp
      rw [h1, inner_add_left, real_inner_smul_left, inner_sub_left, h3,
        real_inner_self_eq_norm_sq]
      ring
    have h3 : 1 / 2 ≤ 1 - χ y + χ y * q y := by
      rcases le_total (q y) (1 / 2) with h | h
      · have h4 : χ y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [h4]
        norm_num
      · have h4 := Real.smoothTransition.nonneg (4 * q y - 2)
        have h5 := Real.smoothTransition.le_one (4 * q y - 2)
        simp only [χ]
        nlinarith
    have h4 := real_inner_le_norm (imQ (G y)) (imQ (F y₀))
    rw [h2] at h4
    nlinarith [pow_pos hI0 2]
  have hG1 (y : Y) : 0 < ‖imQ (G y)‖ := (half_pos hI0).trans_le (hG0 y)
  have hGF : ∀ᶠ y in 𝓝 y₀, G y = F y := by
    have h1 : q y₀ = 1 := by
      simp only [q, hFF.self_of_nhds, real_inner_self_eq_norm_sq]
      exact div_self (pow_pos hI0 2).ne'
    filter_upwards [hFF, hq.continuous.continuousAt.eventually (lt_mem_nhds
      (show 3 / 4 < q y₀ by rw [h1]; norm_num))] with y hy hy'
    have h2 : χ y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [G, h2, one_smul, add_sub_cancel, hy]
  -- its length and its direction
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ‖imQ (G y)‖ := fun y =>
    (contDiffAt_norm ℝ (norm_pos_iff.1 (hG1 y))).contMDiffAt.comp y ((imQCLM.contMDiff.comp hG) y)
  let v (y : Y) : Fin 3 → ℝ := ‖imQ (G y)‖⁻¹ • G y
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ‖imQ (G y)‖⁻¹ := fun y =>
      (contDiffAt_inv ℝ (hG1 y).ne').contMDiffAt.comp y (hN y)
    exact h1.smul hG
  have hv1 (y : Y) : v y ⬝ᵥ v y = 1 := by
    have h1 := hG1 y
    simp only [v, smul_dotProduct, dotProduct_smul, ← norm_imQ_sq, smul_eq_mul]
    field_simp
  have hNv : ∀ᶠ y in 𝓝 y₀, ‖imQ (G y)‖ = N y ∧ v y = V y := by
    filter_upwards [hGF, hFV] with y hy hy'
    have h1 := hI1 hy'
    refine ⟨by rw [hy, h1], ?_⟩
    simp only [v, hy, h1]
    rw [hy'.2.1, inv_smul_smul₀ hy'.1.ne']
  have hα {Φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℍ[ℝ]} (hΦ : ContDiff ℝ ∞ Φ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => Φ (v y, direction he u y) :=
    hΦ.contMDiff.comp (hv.prodMk_space hn)
  have h1 : ContDiff ℝ ∞ fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => imQ z.1 :=
    imQCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => imQ z.2 :=
    imQCLM.contDiff.comp contDiff_snd
  let σ (y : Y) : ℍ[ℝ] := a • alphaPart (v y) (direction he u y) x
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ :=
    hα (Φ := fun z => a • alphaPart z.1 z.2 x) (by unfold alphaPart; fun_prop)
  let B (y : Y) : ℍ[ℝ] := c • betaPart (v y) (direction he u y) x
  have hB : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ B :=
    hα (Φ := fun z => c • betaPart z.1 z.2 x) (by unfold betaPart; fun_prop)
  have h3 : IsNormalSection he u (fun _ => v) ∅ (fun _ => σ) (fun _ _ => 0) fun _ => B := by
    refine ⟨hσ.comp contMDiff_snd, contMDiff_const, hB.comp contMDiff_snd, fun l => ?_,
      fun _ y => ?_, fun _ y => ?_, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
    · obtain ⟨C₁, hC₁⟩ := (hasBoundedDerivs_const he hσ).exists_norm_le l
      obtain ⟨C₂, hC₂⟩ :=
        (hasBoundedDerivs_const he (contMDiff_const (c := (0 : ℍ[ℝ])))).exists_norm_le l
      obtain ⟨C₃, hC₃⟩ := (hasBoundedDerivs_const he hB).exists_norm_le l
      exact ⟨max C₁ (max C₂ C₃), fun t y => ⟨(hC₁ t y).trans (le_max_left _ _),
        (hC₂ t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hC₃ t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
    · simp only [σ, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 y) (hn1 y)]
    · simp only [B, mul_smul_comm, smul_mul_assoc, imQ_mul_betaPart (hv1 y) (hn1 y), smul_neg]
  have hv' := hasBoundedDerivs_const he hv
  have hσ0 : σ y₀ ≠ 0 := by
    simp only [σ, hNv.self_of_nhds.2]
    exact h0
  have hc := half_pos (norm_pos_iff.2 hσ0)
  obtain ⟨K, hK⟩ := (hasBoundedDerivs_const he hN).exists_norm_le []
  refine (h3.of_le_norm hn hn1 hv'.contMDiff hv'.exists_norm_le hc).isLocalStart
    (m := ‖imQ (F y₀)‖ / 2) (M := (K + 1) / (‖σ y₀‖ / 2) ^ 2) hv'.contMDiff (fun _ => hv1)
    (hN.comp contMDiff_snd) (half_pos hI0) (fun _ => hG0) (fun t y hy => ?_) ?_
  · have h4 : ‖imQ (G y)‖ ≤ K := (le_abs_self _).trans (hK t y)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h5 := pow_le_pow_left₀ hc.le hy 2
    have h6 : |‖imQ (G y)‖ - 1| ≤ K + 1 := by
      rw [abs_le]
      constructor <;> linarith [hG1 y]
    exact mul_le_mul h6 h5 (by positivity) ((abs_nonneg _).trans h6)
  · filter_upwards [hNv, hσ.continuous.norm.continuousAt.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hσ0)))] with y hy hy' t
    refine ⟨hy'.le, hy.2, hy.1, ?_⟩
    simp only [σ, B, hy.2, and_self]

end SeibergWitten.VortexSurface
