/-
Isotopies of diffeomorphisms which move each line of a chart within itself.
-/
import Canon.Lemmas.Bordism.Unoriented.MappingCylinderSlide
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Fibrewise slides

Let `c : ℝ × N → X` be an injective local diffeomorphism and `q` a diffeomorphism of `X` which
moves every line of `c` within itself, `q (c (r, y)) = c (L (r, y), y)`, each line in its own way,
with `L (r, y) = r` outside a bounded interval of `r`.  The straight path from `r` to `L (r, y)`
is an isotopy from the identity to `q`.

## Main results

* `Manifold.exists_contMDiff_inverse_fibreInterpolation`: the inverses of the straight paths
  depend smoothly on the time, the value and the line.
* `Manifold.exists_diffeomorph_segment_prod_of_fibreSlide`: the isotopy, as a diffeomorphism of
  `[0, 1] × X`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- If a smooth map moves every line of an injective local diffeomorphism within itself, the
function by which it does so is smooth in the level and the line. -/
theorem contMDiff_of_comp_fibre_eq {c : ℝ × N → X}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ c) (hinj : Injective c) {q : X → X}
    (hq : ContMDiff I I ∞ q) {L : ℝ × N → ℝ} (h : ∀ p, q (c p) = c (L p, p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ L := by
  intro p₀
  have hp := hc (L p₀, p₀.2)
  have h1 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ hp.localInverse (q (c p₀)) := by
    rw [h p₀]
    exact hp.localInverse_contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ (q ∘ c) p₀ :=
    hq.contMDiffAt.comp p₀ hc.contMDiff.contMDiffAt
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (fun p => (hp.localInverse (q (c p))).1) p₀ :=
    contMDiffAt_fst.comp p₀ (h1.comp p₀ h2)
  refine h3.congr_of_eventuallyEq ?_
  have hmem : hp.localInverse.source ∈ 𝓝 (q (c p₀)) := by
    rw [h p₀]
    exact hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source
  filter_upwards [h2.continuousAt hmem] with p hp'
  have h5 : c (hp.localInverse (q (c p))) = c (L p, p.2) :=
    (hp.localInverse_right_inv hp').trans (h p)
  exact (congrArg Prod.fst (hinj h5)).symm

/-- The derivatives of a fibrewise slide along the lines are positive. -/
theorem deriv_pos_of_fibreSlide {c : ℝ × N → X}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ c) (hinj : Injective c) {L : ℝ × N → ℝ} {a : ℝ}
    (ha : ∀ r y, r ≤ a → L (r, y) = r) (q : X ≃ₘ^∞⟮I, I⟯ X) (hq : ∀ p, q (c p) = c (L p, p.2))
    (hq' : ∀ w, w ∉ range c → q w = w) (y : N) :
    ContDiff ℝ ∞ (fun r => L (r, y)) ∧ ∀ r, 0 < deriv (fun r => L (r, y)) r := by
  have hL : ContDiff ℝ ∞ (fun r => L (r, y)) :=
    contDiff_of_comp_line_eq hc hinj q.contMDiff fun r => hq (r, y)
  have hsymm : ∀ r, ∃ r', L (r', y) = r ∧ q.symm (c (r, y)) = c (r', y) := by
    intro r
    have hmem : q.symm (c (r, y)) ∈ range c := by
      by_contra hcon
      have h1 := hq' _ hcon
      rw [q.apply_symm_apply] at h1
      exact hcon ⟨(r, y), h1⟩
    obtain ⟨⟨r', y'⟩, hp⟩ := hmem
    have h2 : c (L (r', y'), y') = c (r, y) := by
      rw [← hq (r', y'), hp, q.apply_symm_apply]
    obtain ⟨h3, rfl⟩ := Prod.mk.inj (hinj h2)
    exact ⟨r', h3, hp.symm⟩
  have hLinj : Injective fun r => L (r, y) := fun r r' hrr => by
    have h1 : q (c (r, y)) = q (c (r', y)) := by rw [hq, hq]; exact congrArg (fun s => c (s, y)) hrr
    exact (Prod.mk.inj (hinj (q.injective h1))).1
  choose K hK hK' using hsymm
  have hKs : ContDiff ℝ ∞ K := contDiff_of_comp_line_eq hc hinj q.symm.contMDiff hK'
  have hKL : K ∘ (fun r => L (r, y)) = id := funext fun r => hLinj (hK (L (r, y)))
  have hne : ∀ r, deriv (fun r => L (r, y)) r ≠ 0 := by
    intro r h0
    have h1 : HasDerivAt (K ∘ fun r => L (r, y))
        (deriv K (L (r, y)) * deriv (fun r => L (r, y)) r) r :=
      ((hKs.differentiable (by simp)) (L (r, y))).hasDerivAt.comp r
        ((hL.differentiable (by simp)) r).hasDerivAt
    rw [hKL, h0, mul_zero] at h1
    exact one_ne_zero ((hasDerivAt_id r).unique h1)
  have h1 : deriv (fun r => L (r, y)) (a - 1) = 1 := by
    have h : (fun r => L (r, y)) =ᶠ[𝓝 (a - 1)] id := by
      filter_upwards [Iio_mem_nhds (show a - 1 < a by linarith)] with r hr
      exact ha r y hr.le
    rw [h.deriv_eq, deriv_id]
  refine ⟨hL, fun r => ?_⟩
  by_contra hr
  obtain ⟨r₀, hr₀⟩ := mem_range_of_exists_le_of_exists_ge (hL.continuous_deriv (by simp))
    ⟨r, not_lt.1 hr⟩ ⟨a - 1, h1.symm ▸ zero_le_one⟩
  exact hne r₀ hr₀

/-- **Inverting the straight paths.**  Let `L` be smooth on `ℝ × N`, with positive derivative along
every line and the identity outside a bounded interval, and let `ρ` be smooth with values in
`[0, 1]`.  The maps `r ↦ r + ρ v * (L (r, y) - r)` have inverses which depend smoothly on all the
variables. -/
theorem exists_contMDiff_inverse_fibreInterpolation [FiniteDimensional ℝ F] [J.Boundaryless]
    [IsManifold J ∞ N] {L : ℝ × N → ℝ} (hL : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ L)
    (hLy : ∀ y, ContDiff ℝ ∞ (fun r => L (r, y)) ∧ ∀ r, 0 < deriv (fun r => L (r, y)) r)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ v, 0 ≤ ρ v) (hρ1 : ∀ v, ρ v ≤ 1) {a b : ℝ}
    (ha : ∀ r y, r ≤ a → L (r, y) = r) (hb : ∀ r y, b ≤ r → L (r, y) = r) :
    ∃ Γ : ℝ × (ℝ × N) → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, ℝ) ∞ Γ ∧
      (∀ r v y, Γ (r + ρ v * (L (r, y) - r), (v, y)) = r) ∧
      ∀ r v y, Γ (r, (v, y)) + ρ v * (L (Γ (r, (v, y)), y) - Γ (r, (v, y))) = r := by
  set Φ : ℝ × (ℝ × N) → ℝ := fun p => p.1 + ρ p.2.1 * (L (p.1, p.2.2) - p.1) with hΦdef
  set Ξ : ℝ × (ℝ × N) → ℝ × (ℝ × N) := fun p => (Φ p, p.2) with hΞdef
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, ℝ) ∞ Φ := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × (ℝ × N) => ρ p.2.1) :=
      hρ.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × (ℝ × N) => L (p.1, p.2.2)) :=
      hL.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
    exact contMDiff_fst.add (h1.mul (h2.sub contMDiff_fst))
  have hΞ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) ∞ Ξ :=
    hΦ.prodMk contMDiff_snd
  have hbij : Bijective Ξ := by
    constructor
    · rintro ⟨r, v, y⟩ ⟨r', v', y'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact Prod.ext
        ((Real.strictMono_interpolation (hLy y).1 (hLy y).2 (hρ0 v) (hρ1 v)).injective h1) rfl
    · rintro ⟨r, v, y⟩
      obtain ⟨u, hu⟩ := Real.surjective_interpolation (hLy y).1 (fun u => ha u y) (fun u => hb u y)
        (ρ v) r
      exact ⟨(u, v, y), Prod.ext hu rfl⟩
  have hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) ∞ Ξ := by
    intro p
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun q => hΞ q) ?_
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) Ξ p := (hΞ p).mdifferentiableAt (by simp)
    have hdΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, ℝ) Φ p :=
      (hΦ p).mdifferentiableAt (by simp)
    set D : ℝ × (ℝ × F) →L[ℝ] ℝ × (ℝ × F) := mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) Ξ p with hD
    set DΦ : ℝ × (ℝ × F) →L[ℝ] ℝ :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, ℝ) Φ p with hDΦ
    have hDeq : ∀ w, D w = (DΦ w, w.2) := by
      intro w
      have h := (hdΦ.hasMFDerivAt.prodMk (hasMFDerivAt_snd p)).mfderiv
      exact DFunLike.congr_fun h w
    have hline : DΦ (1, 0) =
        1 + ρ p.2.1 * (deriv (fun r => L (r, p.2.2)) p.1 - 1) := by
      have hj : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J))
          (fun s : ℝ => (s, p.2)) p.1
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × F)) :=
        (hasMFDerivAt_id p.1).prodMk (hasMFDerivAt_const p.2 p.1)
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => Φ (s, p.2)) p.1
          (DΦ.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × F))) :=
        hdΦ.hasMFDerivAt.comp p.1 hj
      have h1' : HasFDerivAt (fun s : ℝ => Φ (s, p.2))
          (DΦ.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × F))) p.1 :=
        hasMFDerivAt_iff_hasFDerivAt.1 h1
      have h2 := h1'.hasDerivAt
      exact h2.unique (Real.hasDerivAt_interpolation (hLy p.2.2).1 (ρ p.2.1) p.1)
    have hinjD : Injective D := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      rw [hDeq] at hw
      obtain ⟨h1, h2⟩ := Prod.mk.inj hw
      have hw' : w = w.1 • ((1, 0) : ℝ × (ℝ × F)) :=
        Prod.ext (by simp) (by simp [h2])
      rw [hw', map_smul, hline, smul_eq_mul] at h1
      have hpos := Real.interpolation_deriv_pos (hLy p.2.2).2 (hρ0 p.2.1) (hρ1 p.2.1) p.1
      rw [hw', (mul_eq_zero.1 h1).resolve_right hpos.ne', zero_smul]
    exact ⟨hinjD, LinearMap.surjective_of_injective (f := (D : ℝ × (ℝ × F) →ₗ[ℝ] ℝ × (ℝ × F))) hinjD⟩
  let e := hloc.diffeomorphOfBijective hbij
  have he : ∀ p, e p = Ξ p := fun p => rfl
  refine ⟨fun p => (e.symm p).1, contMDiff_fst.comp e.symm.contMDiff, fun r v y => ?_,
    fun r v y => ?_⟩
  · have h : e.symm (e (r, v, y)) = (r, v, y) := e.symm_apply_apply _
    rw [he] at h
    exact congrArg Prod.fst h
  · have h : e (e.symm (r, v, y)) = (r, v, y) := e.apply_symm_apply _
    rw [he] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : (e.symm (r, v, y)).2 = (v, y) := h2
    have h4 : Φ (e.symm (r, v, y)) = r := h1
    simp only [hΦdef, h3] at h4
    exact h4

/-- **The isotopy of a fibrewise slide.**  Let `c : ℝ × N → X` be an injective local
diffeomorphism, `N` compact, and `q` a diffeomorphism of `X` with `q (c (r, y)) = c (L (r, y), y)`,
where `L (r, y) = r` for `r ≤ a` and for `b ≤ r`, which fixes the points outside the image of `c`.
Then there is a diffeomorphism of `[0, 1] × X` over `[0, 1]` which is the identity on
`[0, 1/3] × X`, the map `(v, w) ↦ (v, q⁻¹ w)` on `[2/3, 1] × X`, and which fixes `(v, w)` whenever
`q` fixes `w`. -/
theorem exists_diffeomorph_segment_prod_of_fibreSlide [T2Space X] [CompactSpace N]
    [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ N] {c : ℝ × N → X}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ c) (hinj : Injective c) {L : ℝ × N → ℝ}
    {a b : ℝ} (ha : ∀ r y, r ≤ a → L (r, y) = r) (hb : ∀ r y, b ≤ r → L (r, y) = r)
    (q : X ≃ₘ^∞⟮I, I⟯ X) (hq : ∀ p, q (c p) = c (L p, p.2))
    (hq' : ∀ w, w ∉ range c → q w = w) :
    ∃ ψ : (Icc (0 : ℝ) 1 × X) ≃ₘ^∞⟮(𝓡∂ 1).prod I, (𝓡∂ 1).prod I⟯ (Icc (0 : ℝ) 1 × X),
      (∀ p : Icc (0 : ℝ) 1 × X, (p.1 : ℝ) ≤ 1 / 3 → ψ p = p) ∧
      (∀ p : Icc (0 : ℝ) 1 × X, 2 / 3 ≤ (p.1 : ℝ) → ψ p = (p.1, q.symm p.2)) ∧
      ∀ p : Icc (0 : ℝ) 1 × X, q p.2 = p.2 → ψ p = p := by
  have hL := contMDiff_of_comp_fibre_eq hc hinj q.contMDiff hq
  have hLy := deriv_pos_of_fibreSlide hc hinj ha q hq hq'
  set ρ : ℝ → ℝ := fun v => Real.smoothTransition (3 * v - 1) with hρdef
  have hρ : ContDiff ℝ ∞ ρ := by
    have h : ContDiff ℝ ∞ (fun v : ℝ => 3 * v - 1) := by fun_prop
    exact Real.smoothTransition.contDiff.comp h
  have hρzero : ∀ v, v ≤ 1 / 3 → ρ v = 0 := fun v hv =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hρone : ∀ v, 2 / 3 ≤ v → ρ v = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨Γ, hΓ, hΓΦ, hΦΓ⟩ := exists_contMDiff_inverse_fibreInterpolation hL hLy hρ
    (fun _ => Real.smoothTransition.nonneg _) (fun _ => Real.smoothTransition.le_one _) ha hb
  have hΓfix : ∀ v r y, L (r, y) = r → Γ (r, (v, y)) = r := by
    intro v r y h
    have h1 := hΓΦ r v y
    rwa [h, sub_self, mul_zero, add_zero] at h1
  have hLfix : ∀ r y, r ∉ Icc a b → L (r, y) = r := by
    intro r y hr
    by_contra hcon
    exact hr ⟨not_lt.1 fun h' => hcon (ha r y h'.le), not_lt.1 fun h' => hcon (hb r y h'.le)⟩
  set Θ : ℝ × (Icc (0 : ℝ) 1 × N) → ℝ × (Icc (0 : ℝ) 1 × N) :=
    fun p => (p.1 + ρ p.2.1 * (L (p.1, p.2.2) - p.1), p.2) with hΘdef
  set Θ' : ℝ × (Icc (0 : ℝ) 1 × N) → ℝ × (Icc (0 : ℝ) 1 × N) :=
    fun p => (Γ (p.1, ((p.2.1 : ℝ), p.2.2)), p.2) with hΘ'def
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Icc (0 : ℝ) 1 × N) => ((p.2.1 : Icc (0 : ℝ) 1) : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_snd)
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) ∞ Θ :=
    (contMDiff_fst.add ((hρ.contMDiff.comp hv).mul
      ((hL.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))).sub
        contMDiff_fst))).prodMk contMDiff_snd
  have hΘ' : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) ∞ Θ' :=
    (hΓ.comp (contMDiff_fst.prodMk (hv.prodMk (contMDiff_snd.comp contMDiff_snd)))).prodMk
      contMDiff_snd
  have h₁ : ∀ p, Θ (Θ' p) = p := fun p => Prod.ext (hΦΓ _ _ _) rfl
  have h₂ : ∀ p, Θ' (Θ p) = p := fun p => Prod.ext (hΓΦ _ _ _) rfl
  have hfix : ∀ p, p ∉ Icc a b ×ˢ (univ : Set (Icc (0 : ℝ) 1 × N)) → Θ p = p := fun p hp =>
    Prod.ext (by simp [hΘdef, hLfix p.1 p.2.2 fun h => hp ⟨h, mem_univ _⟩]) rfl
  have hfix' : ∀ p, p ∉ Icc a b ×ˢ (univ : Set (Icc (0 : ℝ) 1 × N)) → Θ' p = p := fun p hp =>
    Prod.ext (hΓfix _ _ _ (hLfix _ _ fun h => hp ⟨h, mem_univ _⟩)) rfl
  set c' : ℝ × (Icc (0 : ℝ) 1 × N) → Icc (0 : ℝ) 1 × X := fun p => (p.2.1, c (p.1, p.2.2))
    with hc'def
  have hc' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod J)) ((𝓡∂ 1).prod I) ∞ c' := by
    have h : c' = Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) c ∘
        _root_.BordismB.prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) (Icc (0 : ℝ) 1) J N := rfl
    rw [h, Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff]
    exact IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph hc
  have hinj' : Injective c' := by
    rintro ⟨r, v, y⟩ ⟨r', v', y'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj h2)
    rfl
  have hcl : IsClosed (c' '' (Icc a b ×ˢ (univ : Set (Icc (0 : ℝ) 1 × N)))) :=
    ((isCompact_Icc.prod isCompact_univ).image hc'.contMDiff.continuous).isClosed
  let ψ : (Icc (0 : ℝ) 1 × X) ≃ₘ^∞⟮(𝓡∂ 1).prod I, (𝓡∂ 1).prod I⟯ (Icc (0 : ℝ) 1 × X) :=
    { toFun := collarConj c' Θ'
      invFun := collarConj c' Θ
      left_inv := fun w => by
        rw [collarConj_collarConj hinj']
        exact collarConj_of_forall_eq hinj' h₁ w
      right_inv := fun w => by
        rw [collarConj_collarConj hinj']
        exact collarConj_of_forall_eq hinj' h₂ w
      contMDiff_toFun := contMDiff_collarConj_of_isClosed_image hc' hinj' hΘ' hcl hfix'
      contMDiff_invFun := contMDiff_collarConj_of_isClosed_image hc' hinj' hΘ hcl hfix }
  have hval : ∀ (v : Icc (0 : ℝ) 1) (r : ℝ) (y : N),
      ψ (v, c (r, y)) = (v, c (Γ (r, ((v : ℝ), y)), y)) := fun v r y =>
    collarConj_apply hinj' Θ' (r, (v, y))
  have hoff : ∀ p : Icc (0 : ℝ) 1 × X, p.2 ∉ range c → ψ p = p := fun p hp =>
    collarConj_of_notMem_range (fun ⟨p', h⟩ => hp ⟨(p'.1, p'.2.2), congrArg Prod.snd h⟩) Θ'
  refine ⟨ψ, ?_, ?_, ?_⟩
  · rintro ⟨v, w⟩ hv
    by_cases h : w ∈ range c
    · obtain ⟨⟨r, y⟩, rfl⟩ := h
      have h1 := hΓΦ r v y
      rw [hρzero v hv, zero_mul, add_zero] at h1
      rw [hval, h1]
    · exact hoff _ h
  · rintro ⟨v, w⟩ hv
    by_cases h : w ∈ range c
    · obtain ⟨⟨r, y⟩, rfl⟩ := h
      have h1 := hΦΓ r v y
      rw [hρone v hv, one_mul, add_sub_cancel] at h1
      have h2 : q (c (Γ (r, ((v : ℝ), y)), y)) = c (r, y) := by rw [hq, h1]
      rw [hval]
      exact Prod.ext rfl (by rw [← h2, q.symm_apply_apply])
    · have h1 : q.symm w = w := by
        conv_lhs => rw [← hq' w h]
        exact q.symm_apply_apply _
      rw [hoff _ h]
      exact Prod.ext rfl h1.symm
  · rintro ⟨v, w⟩ hw
    by_cases h : w ∈ range c
    · obtain ⟨⟨r, y⟩, rfl⟩ := h
      have h2 : c (L (r, y), y) = c (r, y) := (hq (r, y)).symm.trans hw
      rw [hval, hΓfix v r y (Prod.mk.inj (hinj h2)).1]
    · exact hoff _ h

end Manifold
