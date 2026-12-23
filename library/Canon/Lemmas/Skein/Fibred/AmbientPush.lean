/-
Diffeomorphisms of a fibred manifold from compactly supported displacements in a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Diffeomorphisms supported in a fibre chart

A map of `ℝ³` which is the identity outside a compact set is implanted into `M` through a fibre
chart `ψ : ℝ³ → M`: it acts on the image of `ψ` and is the identity elsewhere.  A smooth family of
displacements of `ℝ³` with common compact support and Lipschitz constants less than one gives in
this way a smooth family of diffeomorphisms of `M`.

## Main definitions and results

* `Skein.Fibred.implant`: a map of `ℝ³` implanted into `M` through `ψ`.
* `Skein.Fibred.IsFibreChart.contMDiff_implant`: a smooth family of maps of `ℝ³` which are the
  identity outside a compact set is implanted to a smooth family of maps of `M`.
* `Skein.Fibred.IsFibreChart.exists_diffeomorph_family`: a smooth family of displacements with
  common compact support and small Lipschitz constants gives a smooth family of diffeomorphisms.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **Uniform smallness near the zero parameter.**  Let `H (a, x)` be a smooth map of a parameter
`a` of a normed space and a point `x`, which vanishes for `x` outside a compact set and vanishes
identically for `a = 0`.  For every `c > 0` the maps `x ↦ H (a, x)` have Lipschitz constant `c`
for all small `a`. -/
theorem exists_pos_forall_lipschitzWith {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {H : P × V → V} (hH : ContDiff ℝ ∞ H) {K : Set V}
    (hK : IsCompact K) (hsupp : ∀ a x, x ∉ K → H (a, x) = 0) (h0 : ∀ x, H (0, x) = 0) {c : ℝ≥0}
    (hc : 0 < c) : ∃ ε > 0, ∀ a : P, ‖a‖ < ε → LipschitzWith c fun x => H (a, x) := by
  have hfd : ∀ a x, HasFDerivAt (fun y => H (a, y))
      ((fderiv ℝ H (a, x)).comp (ContinuousLinearMap.inr ℝ P V)) x := fun a x =>
    (hH.differentiable (by simp) (a, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right a x)
  have hcont : Continuous fun z : P × V =>
      ‖(fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ P V)‖ :=
    ((hH.continuous_fderiv (by simp)).clm_comp continuous_const).norm
  let N : Set (P × V) := {z | ‖(fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ P V)‖ < c}
  have hN : IsOpen N := isOpen_lt hcont continuous_const
  have hsub : ({0} : Set P) ×ˢ K ⊆ N := by
    rintro ⟨a, x⟩ ⟨ha, -⟩
    obtain rfl : a = 0 := ha
    have h1 : fderiv ℝ (fun y => H ((0 : P), y)) x = 0 := by
      have h2 : (fun y => H ((0 : P), y)) = fun _ => (0 : V) := funext h0
      rw [h2]
      simp
    change ‖(fderiv ℝ H (0, x)).comp (ContinuousLinearMap.inr ℝ P V)‖ < c
    rw [← (hfd 0 x).fderiv, h1, norm_zero]
    exact_mod_cast hc
  obtain ⟨U, V', hU, -, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN hsub
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 (h0U rfl)
  refine ⟨ε, hε, fun a ha =>
    lipschitzWith_of_nnnorm_fderiv_le (fun x => (hfd a x).differentiableAt) fun x => ?_⟩
  by_cases hx : x ∈ K
  · have h1 : (a, x) ∈ N := hUV ⟨hεU (by simpa using ha), hKV hx⟩
    rw [(hfd a x).fderiv]
    exact_mod_cast le_of_lt h1
  · have h1 : (fun y => H (a, y)) =ᶠ[𝓝 x] fun _ => (0 : V) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hsupp a y hy
    rw [h1.fderiv_eq]
    simp

/-- **Uniform smallness of the values near the zero parameter.**  Let `H (a, x)` be a continuous
map of a parameter `a` of a normed group and a point `x`, which vanishes identically for `a = 0`.
On a compact set of points `x` the values `H (a, x)` are uniformly small for all small `a`. -/
theorem exists_pos_forall_norm_lt {P V W : Type*} [NormedAddCommGroup P] [TopologicalSpace V]
    [NormedAddCommGroup W] {H : P × V → W} (hH : Continuous H) {K : Set V} (hK : IsCompact K)
    (h0 : ∀ x, H (0, x) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ a : P, ‖a‖ < ε → ∀ x ∈ K, ‖H (a, x)‖ < δ := by
  let N : Set (P × V) := {z | ‖H z‖ < δ}
  have hN : IsOpen N := isOpen_lt hH.norm continuous_const
  have hsub : ({0} : Set P) ×ˢ K ⊆ N := by
    rintro ⟨a, x⟩ ⟨ha, -⟩
    obtain rfl : a = 0 := ha
    change ‖H (0, x)‖ < δ
    rw [h0, norm_zero]
    exact hδ
  obtain ⟨U, V', hU, -, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN hsub
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0 (h0U rfl)
  exact ⟨ε, hε, fun a ha x hx => hUV ⟨hεU (by simpa using ha), hKV hx⟩⟩

open Classical in
/-- The map `Φ` of `ℝ³` implanted into `M` through the map `ψ : ℝ³ → M`: on the image of `ψ` it
is `ψ ∘ Φ ∘ ψ⁻¹`, elsewhere the identity. -/
def implant (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : M) : M :=
  if x ∈ range ψ then ψ (Φ (fibreInv ψ x)) else x

namespace IsFibreChart

/-- The implanted map acts on the image of the fibre chart as the map of `ℝ³`. -/
theorem implant_apply (h : IsFibreChart o p e ψ)
    (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    implant ψ Φ (ψ q) = ψ (Φ q) := by
  simp [implant, h.fibreInv_apply]

/-- The implanted map fixes the points which are not images of points moved by the map of
`ℝ³`. -/
theorem implant_of_notMem (h : IsFibreChart o p e ψ)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hΦ : ∀ q, q ∉ K → Φ q = q) {x : M}
    (hx : x ∉ ψ '' K) : implant ψ Φ x = x := by
  by_cases hr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    rw [h.implant_apply, hΦ q fun hq => hx ⟨q, hq, rfl⟩]
  · simp [implant, hr]

/-- Implanting is compatible with composition. -/
theorem implant_implant (h : IsFibreChart o p e ψ)
    (Φ Φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : M) :
    implant ψ Φ' (implant ψ Φ x) = implant ψ (Φ' ∘ Φ) x := by
  by_cases hr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    rw [h.implant_apply, h.implant_apply, h.implant_apply]
    rfl
  · have h1 : ∀ Ψ, implant ψ Ψ x = x := fun Ψ => by simp [implant, hr]
    rw [h1, h1, h1]

/-- **Smooth families of implanted maps.**  A smooth family of maps of `ℝ³` which are the
identity outside a compact set is implanted to a smooth family of maps of `M`. -/
theorem contMDiff_implant [T2Space M] (h : IsFibreChart o p e ψ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiff ℝ ∞ fun z : P × EuclideanSpace ℝ (Fin 3) => Φ z.1 z.2)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hsupp : ∀ a q, q ∉ K → Φ a q = q) :
    ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun z : P × M => implant ψ (Φ z.1) z.2 := by
  have hcl : IsClosed (ψ '' K) := (hK.image h.contMDiff.continuous).isClosed
  intro z
  by_cases hz : z.2 ∈ ψ '' K
  · have hr : z.2 ∈ range ψ := image_subset_range ψ K hz
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × EuclideanSpace ℝ (Fin 3)) ∞
        (fun w : P × M => (w.1, fibreInv ψ w.2)) z :=
      contMDiffAt_fst.prodMk_space ((h.contMDiffAt_fibreInv hr).comp z contMDiffAt_snd)
    have h2 : ContMDiffAt (𝓘(ℝ, P).prod I) I ∞
        (fun w : P × M => ψ (Φ w.1 (fibreInv ψ w.2))) z :=
      h.contMDiff.contMDiffAt.comp z (hΦ.contMDiff.contMDiffAt.comp z h1)
    refine h2.congr_of_eventuallyEq ?_
    have hopen : IsOpen {w : P × M | w.2 ∈ range ψ} := h.isOpen_range.preimage continuous_snd
    filter_upwards [hopen.mem_nhds hr] with w hw
    simp only [implant, if_pos (show w.2 ∈ range ψ from hw)]
  · have h2 : ContMDiffAt (𝓘(ℝ, P).prod I) I ∞ (fun w : P × M => w.2) z := contMDiffAt_snd
    refine h2.congr_of_eventuallyEq ?_
    have hopen : IsOpen {w : P × M | w.2 ∉ ψ '' K} := hcl.isOpen_compl.preimage continuous_snd
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact h.implant_of_notMem (hsupp w.1) hw

/-- **Diffeomorphisms from displacements in a fibre chart.**  Let `W (v, ·)` be a smooth family
of displacements of `ℝ³` which vanish outside a compact set `K` and have a common Lipschitz
constant less than one.  Then the maps `q ↦ q + W (v, q)`, implanted through the fibre chart,
form a smooth family of diffeomorphisms of `M` which fix the points outside the image of `K`. -/
theorem exists_diffeomorph_family [T2Space M] (h : IsFibreChart o p e ψ)
    {W : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hW : ContDiff ℝ ∞ W)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hsupp : ∀ v q, q ∉ K → W (v, q) = 0) {c : ℝ≥0} (hc : c < 1)
    (hlip : ∀ v, LipschitzWith c fun q => W (v, q)) :
    ∃ φ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ z.1 z.2) ∧
      (∀ v q, φ v (ψ q) = ψ (q + W (v, q))) ∧ ∀ v x, x ∉ ψ '' K → φ v x = x := by
  have hWv : ∀ v, ContDiff ℝ ∞ fun q => W (v, q) := fun v =>
    hW.comp (contDiff_const.prodMk contDiff_id)
  -- the diffeomorphisms of `ℝ³`
  set Φ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) := fun v =>
    SmoothPerturbation.diffeomorph (fun q => W (v, q)) (hlip v) hc (hWv v) with hΦdef
  have hΦ : ∀ v q, Φ v q = q + W (v, q) := fun v q => rfl
  have hΦK : ∀ v q, q ∉ K → Φ v q = q := fun v q hq => by rw [hΦ, hsupp v q hq, add_zero]
  have hΦsK : ∀ v q, q ∉ K → (Φ v).symm q = q := fun v q hq => by
    have h1 := (Φ v).symm_apply_apply q
    rwa [hΦK v q hq] at h1
  have hfwd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × M => implant ψ (Φ z.1) z.2 := by
    refine h.contMDiff_implant (Φ := fun v q => Φ v q) ?_ hK hΦK
    have h1 : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.2 + W z := by
      exact contDiff_snd.add hW
    exact h1
  have hinv : ∀ v, ContMDiff I I ∞ (implant ψ (Φ v).symm) := by
    intro v
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        fun z : ℝ × M => implant ψ ((fun (_ : ℝ) q => (Φ v).symm q) z.1) z.2 := by
      refine h.contMDiff_implant (Φ := fun (_ : ℝ) q => (Φ v).symm q) ?_ hK
        fun _ q hq => hΦsK v q hq
      have h2 : ContDiff ℝ ∞ (Φ v).symm := (Φ v).symm.contMDiff.contDiff
      exact h2.comp contDiff_snd
    have h3 : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun x : M => ((0 : ℝ), x) :=
      contMDiff_const.prodMk contMDiff_id
    exact h1.comp h3
  refine ⟨fun v =>
    { toFun := implant ψ (Φ v)
      invFun := implant ψ (Φ v).symm
      left_inv := fun x => ?_
      right_inv := fun x => ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := hinv v }, hfwd, fun v q => ?_, fun v x hx => ?_⟩
  · rw [h.implant_implant]
    by_cases hr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hr
      rw [h.implant_apply]
      simp
    · simp [implant, hr]
  · rw [h.implant_implant]
    by_cases hr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hr
      rw [h.implant_apply]
      simp
    · simp [implant, hr]
  · have h3 : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ fun x : M => (v, x) :=
      contMDiff_const.prodMk contMDiff_id
    exact hfwd.comp h3
  · exact (h.implant_apply _ q).trans (by rw [hΦ])
  · exact h.implant_of_notMem (hΦK v) hx

/-- **Diffeomorphisms from small displacements in a fibre chart.**  Let `W (a, ·)` be a smooth
family of displacements of `ℝ³`, with parameter `a` in a normed space, which vanish outside a
compact set `K` and vanish identically for `a = 0`.  Then for every small `a` there is a smooth
family of diffeomorphisms `φ v` of `M`, fixing the points outside the image of `K`, which is the
implanted map `q ↦ q + W (ρ v • a, q)` for the smooth step `ρ = Real.smoothTransition`: it starts
at the identity and ends at the implanted map `q ↦ q + W (a, q)`. -/
theorem exists_pos_forall_diffeomorph_family [T2Space M] (h : IsFibreChart o p e ψ) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W : P × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hW : ContDiff ℝ ∞ W)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hsupp : ∀ a q, q ∉ K → W (a, q) = 0) (h0 : ∀ q, W (0, q) = 0) :
    ∃ ε > 0, ∀ a : P, ‖a‖ < ε → ∃ φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => φ z.1 z.2) ∧
      (∀ v q, φ v (ψ q) = ψ (q + W (Real.smoothTransition v • a, q))) ∧
      ∀ v x, x ∉ ψ '' K → φ v x = x := by
  obtain ⟨ε, hε, hlip⟩ := exists_pos_forall_lipschitzWith hW hK hsupp h0
    (c := 1 / 2) (by norm_num)
  refine ⟨ε, hε, fun a ha => ?_⟩
  have hρ : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Real.smoothTransition z.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have hin : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ((Real.smoothTransition z.1 • a, z.2) : P × EuclideanSpace ℝ (Fin 3)) :=
    (hρ.smul contDiff_const).prodMk contDiff_snd
  have hW' : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      W (Real.smoothTransition z.1 • a, z.2) := hW.comp hin
  have hsmall : ∀ v : ℝ, ‖Real.smoothTransition v • a‖ < ε := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg v)]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg a) (Real.smoothTransition.le_one v)) ha
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hl : ∀ v : ℝ, LipschitzWith (1 / 2 : ℝ≥0) fun q : EuclideanSpace ℝ (Fin 3) =>
      W (Real.smoothTransition v • a, q) := fun v => hlip _ (hsmall v)
  have hs : ∀ (v : ℝ) (q : EuclideanSpace ℝ (Fin 3)), q ∉ K →
      W (Real.smoothTransition v • a, q) = 0 := fun v q hq => hsupp _ q hq
  obtain ⟨φ, h1, h2, h3⟩ := h.exists_diffeomorph_family
    (W := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => W (Real.smoothTransition z.1 • a, z.2)) hW'
    hK hs hc hl
  exact ⟨φ, h1, h2, h3⟩

end IsFibreChart

end Skein.Fibred
