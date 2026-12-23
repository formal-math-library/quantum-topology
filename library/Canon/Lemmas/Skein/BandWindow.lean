/-
Window surgery of a band in a chart.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.FieldHomotopy
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.WideStrip
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Window surgery of a band in a chart

A band of a framed link may be replaced, along a window of its core shorter than a period, by
any band germ with the same core which is given in a chart: the framed link changes by an
isotopy, the cores do not move, and away from the window only the width of the bands changes.

## Main results

* `Skein.exists_window_family`: the window surgery for one smooth periodic map of the strip, as
  a jointly smooth family of maps which joins the given map to a map equal to the prescribed
  germ along the inner window; only the window is asked to be a germ of a band.
* `Skein.exists_isBandGerm_window_family`: a jointly smooth family of band germs which joins the
  given bands to bands equal to the prescribed germ along the inner window.
* `Skein.exists_isBandFamily_window`: the window surgery, as an isotopy of framed links.

## Proof

Read in the chart, the map `b` (the band `b i₀`) near the window is a map `β` of a strip into `ℝ³`
with the same core as the prescribed germ `S`. Along the window the transverse fields of `β` and of
`S` are independent of the velocity of the core, so `Skein.exists_field_homotopy` joins them by a
family `W` of such fields, equal to the field of `β` near the ends of the window. The family of
germs is `β + (θ χ ρ) • (G - β)`: here `χ` cuts off along the window, `ρ` across the band, `θ` in
the time, and `G` is the linear band of the field `W`, blended in the last third of the time with
`S`. In the first third the band `β` becomes the linear band of its own field, in the second third
the field turns along `W`, in the last third the linear band becomes `S`. The transverse field of
every member along the core is a value of `W` or the field of `β`, so every member is a family of
band germs; away from the window, and away from the core, nothing moves.
Thin bands of a family of germs are families of bands
(`Skein.exists_pos_forall_isBandFamily_thinBand`), and a family of germs between two families of
bands gives an isotopy (`Skein.FramedLink.isotopic_of_isBandGerm_family`).
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein

/-! ### Auxiliary facts -/

section Aux

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth function on the line equal to `1` on `[q₁, q₂]` and to `0` outside the open interval
from `p₁` to `p₂`. -/
theorem exists_contDiff_bump_Icc {p₁ q₁ q₂ p₂ : ℝ} (h1 : p₁ < q₁) (h2 : q₂ < p₂) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ Icc q₁ q₂, χ x = 1) ∧ ∀ x, x ∉ Ioo p₁ p₂ → χ x = 0 := by
  refine ⟨fun x => Real.smoothTransition ((x - p₁) / (q₁ - p₁)) *
    Real.smoothTransition ((p₂ - x) / (p₂ - q₂)), ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · have e1 : 1 ≤ (x - p₁) / (q₁ - p₁) := (one_le_div (by linarith)).2 (by linarith [hx.1])
    have e2 : 1 ≤ (p₂ - x) / (p₂ - q₂) := (one_le_div (by linarith)).2 (by linarith [hx.2])
    simp only [Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2,
      mul_one]
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx | hx
    · have e1 : (x - p₁) / (q₁ - p₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)
      simp only [Real.smoothTransition.zero_of_nonpos e1, zero_mul]
    · have e2 : (p₂ - x) / (p₂ - q₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)
      simp only [Real.smoothTransition.zero_of_nonpos e2, mul_zero]

/-- A continuous linear map of the plane which sends the two basis vectors to linearly
independent vectors is injective. -/
theorem injective_of_linearIndependent_basis (L : ℝ × ℝ →L[ℝ] V)
    (h : LinearIndependent ℝ ![L (1, 0), L (0, 1)]) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have h1 : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h1, map_add, map_smul, map_smul] at hxy
  obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 h x y hxy
  rw [hx, hy]
  rfl

/-- An injective continuous linear map of the plane sends the two basis vectors to linearly
independent vectors. -/
theorem linearIndependent_basis_of_injective (L : ℝ × ℝ →L[ℝ] V) (h : Function.Injective L) :
    LinearIndependent ℝ ![L (1, 0), L (0, 1)] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h1 : L (x, y) = 0 := by
    have h2 : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [h2, map_add, map_smul, map_smul, hxy]
  have h3 : ((x, y) : ℝ × ℝ) = 0 := h (by rw [h1, map_zero])
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- The derivative at `0` of a blend `f + (c ρ) • (g - f)` of two curves with the same value at
`0`, when `ρ 0 = 1`: the blend of the derivatives. -/
theorem hasDerivAt_blend {f g : ℝ → V} {f' g' : V} {ρ : ℝ → ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) (hρ : DifferentiableAt ℝ ρ 0) (hρ0 : ρ 0 = 1) (h0 : g 0 = f 0)
    (c : ℝ) : HasDerivAt (fun t => f t + (c * ρ t) • (g t - f t)) (f' + c • (g' - f')) 0 := by
  have h1 := hf.add ((hρ.hasDerivAt.const_mul c).smul (hg.sub hf))
  have h2 : (fun t => f t + (c * ρ t) • (g t - f t)) = f + (fun y => c * ρ y) • (g - f) := rfl
  have h3 : f' + c • (g' - f') =
      f' + ((c * ρ 0) • (g' - f') + (c * deriv ρ 0) • (g - f) 0) := by
    simp [hρ0, h0]
  rw [h2, h3]
  exact h1

/-- The two partial derivatives at a point `(τ₀, 0)` of a blend
`β + (cf τ * ρ t) • (Tg - β)` of two maps of the plane which agree with a third map `S` along
the axis `t = 0` near `τ₀`, when `ρ 0 = 1`: along the axis the derivative of `S`, and across
the axis the blend of the derivatives of `β` and of `Tg`. -/
theorem fderiv_blend_apply {β Tg S : ℝ × ℝ → V} {cf ρ : ℝ → ℝ} {τ₀ : ℝ} {w : V}
    (hβ : DifferentiableAt ℝ β (τ₀, 0)) (hS : DifferentiableAt ℝ S (τ₀, 0))
    (hG : DifferentiableAt ℝ (fun p : ℝ × ℝ => β p + (cf p.1 * ρ p.2) • (Tg p - β p)) (τ₀, 0))
    (hρ : DifferentiableAt ℝ ρ 0) (hρ0 : ρ 0 = 1)
    (hβS : ∀ᶠ τ in 𝓝 τ₀, β (τ, 0) = S (τ, 0)) (hTS : ∀ᶠ τ in 𝓝 τ₀, Tg (τ, 0) = S (τ, 0))
    (hTg : HasDerivAt (fun t => Tg (τ₀, t)) w 0) :
    fderiv ℝ (fun p : ℝ × ℝ => β p + (cf p.1 * ρ p.2) • (Tg p - β p)) (τ₀, 0) (1, 0) =
        fderiv ℝ S (τ₀, 0) (1, 0) ∧
      fderiv ℝ (fun p : ℝ × ℝ => β p + (cf p.1 * ρ p.2) • (Tg p - β p)) (τ₀, 0) (0, 1) =
        fderiv ℝ β (τ₀, 0) (0, 1) + cf τ₀ • (w - fderiv ℝ β (τ₀, 0) (0, 1)) := by
  have hx : HasDerivAt (fun τ : ℝ => ((τ, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) τ₀ :=
    (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ (0 : ℝ))
  have hy : HasDerivAt (fun t : ℝ => ((τ₀, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) τ₀).prodMk (hasDerivAt_id (0 : ℝ))
  constructor
  · have h1 := hG.hasFDerivAt.comp_hasDerivAt τ₀ hx
    have h2 := hS.hasFDerivAt.comp_hasDerivAt τ₀ hx
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hβS, hTS] with τ e1 e2
    simp only [Function.comp_apply, e1, e2, sub_self, smul_zero, add_zero]
  · have h1 := hG.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
    have h2 : HasDerivAt (fun t => β (τ₀, t)) (fderiv ℝ β (τ₀, 0) (0, 1)) 0 :=
      hβ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
    have h0 : Tg (τ₀, 0) = β (τ₀, 0) := by rw [hTS.self_of_nhds, hβS.self_of_nhds]
    exact h1.unique (hasDerivAt_blend h2 hTg hρ hρ0 h0 (cf τ₀))

/-- Near a real number whose distance to the nearest translate of `m` by an integer is less than
`1/2`, that integer does not change. -/
theorem eventually_round_sub_eq {m τ : ℝ} (h : |τ - round (τ - m) - m| < 1 / 2) :
    ∀ᶠ τ' in 𝓝 τ, round (τ' - m) = round (τ - m) := by
  have hc : ContinuousAt (fun τ' : ℝ => |τ' - m - (round (τ - m) : ℝ)|) τ := by fun_prop
  have h0 : |τ - m - (round (τ - m) : ℝ)| < 1 / 2 := by
    have e : τ - m - (round (τ - m) : ℝ) = τ - round (τ - m) - m := by ring
    rw [e]
    exact h
  filter_upwards [hc.eventually_lt continuousAt_const h0] with τ' hτ'
  exact round_eq_of_abs_sub_lt hτ'

/-- If the translate of `τ` by an integer nearest to `m` is not within `h < 1/2` of `m`, then
the translates nearest to `m` of the numbers near `τ` are not within `h - η` of `m`. -/
theorem eventually_not_abs_sub_round_lt {m h η τ : ℝ} (hh : h < 1 / 2) (hη : 0 < η)
    (hτ : ¬ |τ - round (τ - m) - m| < h) :
    ∀ᶠ τ' in 𝓝 τ, ¬ |τ' - round (τ' - m) - m| < h - η := by
  have hc : ContinuousAt (fun τ' : ℝ => |τ' - τ|) τ := by fun_prop
  have h0 : |τ - τ| < η := by simpa using hη
  filter_upwards [hc.eventually_lt continuousAt_const h0] with τ' hτ' hcon
  apply hτ
  have h1 : |τ - m - (round (τ' - m) : ℝ)| < h := by
    have e : τ - m - (round (τ' - m) : ℝ) = (τ' - round (τ' - m) - m) - (τ' - τ) := by ring
    rw [e]
    calc |(τ' - round (τ' - m) - m) - (τ' - τ)|
        ≤ |τ' - round (τ' - m) - m| + |τ' - τ| := abs_sub _ _
      _ < h := by linarith
  have h2 : round (τ - m) = round (τ' - m) := round_eq_of_abs_sub_lt (h1.trans hh)
  rw [h2]
  have e : τ - (round (τ' - m) : ℝ) - m = τ - m - (round (τ' - m) : ℝ) := by ring
  rw [e]
  exact h1

end Aux

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Gluing two smooth maps.**  Let `f` be smooth at the points of an open set `U`, let `g` be
smooth, let `f = g` at the points of `U` where the condition `P` fails, and let `P` fail near
every point outside `U`.  Then the map equal to `f` where `P` holds and to `g` elsewhere is
smooth. -/
theorem contMDiff_ite_of_eventually {P : N → Prop} [DecidablePred P] {f g : N → M} {U : Set N}
    (hU : IsOpen U) (hf : ∀ x ∈ U, ContMDiffAt J I ∞ f x) (hg : ContMDiff J I ∞ g)
    (hfg : ∀ x ∈ U, ¬ P x → f x = g x) (hP : ∀ x, x ∉ U → ∀ᶠ y in 𝓝 x, ¬ P y) :
    ContMDiff J I ∞ fun x => if P x then f x else g x := by
  intro x
  by_cases hx : x ∈ U
  · refine (hf x hx).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    by_cases hPy : P y
    · simp [hPy]
    · simp [hPy, hfg y hy hPy]
  · refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [hP x hx] with y hy
    simp [hy]

/-- Thinner bands of a family of band germs form a family of band germs. -/
theorem IsBandGerm.thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {w : ℝ}
    (hw : w ≠ 0) : IsBandGerm I (thinBand w b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
  · exact (h1 i).comp (contDiff_widthAffine 0 w).contMDiff
  · rw [thinBand_apply, thinBand_apply]
    exact h2 i s _
  · refine injective_mfderiv_comp_widthAffine (h1 i) 0 hw (s, 0) ?_
    rw [widthAffine_apply, zero_add, mul_zero]
    exact h3 i s
  · rw [thinBand_apply, thinBand_apply, mul_zero] at h
    exact h4 i j s s' h
  · rw [thinBand_apply, mul_zero]
    exact h5 i s

end Glue

section Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- **A family of maps for a window surgery.**  Let `b : ℝ × ℝ → M` be a smooth map of period `1`
in the first variable, `ψ : ℝ³ → M` an injective local diffeomorphism and `S : ℝ × ℝ → ℝ³` a
smooth map such that, along the window `a ≤ τ ≤ b₁`, shorter than a period, `b` has injective
differentials at the points `(τ, 0)` and `ψ (S (τ, 0)) = b (τ, 0)`, with `S` of injective
differentials at these points.  Then there is a jointly smooth family `Φ u` of maps of period
`1` which starts at `Φ 0 = b`, keeps the curve `τ ↦ b (τ, 0)`, never changes `b` outside the
window, has injective differentials at the points `(s, 0)` where `b` has, takes new values
only in the range of `ψ`, and ends at a map `Φ 1` equal to `ψ ∘ S` on the inner window
`a' ≤ τ ≤ b₁'`, for the widths `|t| ≤ δ`. -/
theorem exists_window_family {b : ℝ × ℝ → M} (hbsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hbper : ∀ s t, b (s + 1, t) = b (s, t)) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hinj : Function.Injective ψ)
    {a a' b₁' b₁ : ℝ} (ha : a < a') (hab : a' ≤ b₁') (hb₁ : b₁' < b₁) (hlt : b₁ - a < 1)
    (hbinj : ∀ τ ∈ Icc a b₁, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (τ, 0)))
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (hcore : ∀ τ ∈ Icc a b₁, ψ (S (τ, 0)) = b (τ, 0))
    (hSinj : ∀ τ ∈ Icc a b₁, Function.Injective (fderiv ℝ S (τ, 0))) :
    ∃ (Φ : ℝ → ℝ × ℝ → M) (δ : ℝ), 0 < δ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => Φ q.1 q.2) ∧
      (∀ u s t, Φ u (s + 1, t) = Φ u (s, t)) ∧ Φ 0 = b ∧ (∀ u τ, Φ u (τ, 0) = b (τ, 0)) ∧
      (∀ u s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0)) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u) (s, 0))) ∧
      (∀ u p, Φ u p = b p ∨ Φ u p ∈ range ψ) ∧
      (∀ τ ∈ Icc a' b₁', ∀ t, |t| ≤ δ → Φ 1 (τ, t) = ψ (S (τ, t))) ∧
      ∀ u τ, (∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a b₁) → ∀ t, Φ u (τ, t) = b (τ, t) := by
  classical
  -- the centre and the half-length of the window
  set m : ℝ := (a + b₁) / 2 with hm
  set h : ℝ := (b₁ - a) / 2 with hh
  have hh2 : h < 1 / 2 := by linarith
  have hwin : ∀ τ : ℝ, |τ - m| < h ↔ τ ∈ Ioo a b₁ := by
    intro τ
    rw [abs_lt, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  -- the nested windows
  obtain ⟨ac, a₀, a₁, b₂, b₀, bc, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩ :
      ∃ ac a₀ a₁ b₂ b₀ bc : ℝ, a < ac ∧ ac < a₀ ∧ a₀ < a₁ ∧ a₁ < a' ∧ b₁' < b₂ ∧ b₂ < b₀ ∧
        b₀ < bc ∧ bc < b₁ :=
    ⟨a + (a' - a) / 5, a + 2 * (a' - a) / 5, a + 3 * (a' - a) / 5, b₁' + (b₁ - b₁') / 5,
      b₁' + 2 * (b₁ - b₁') / 5, b₁' + 3 * (b₁ - b₁') / 5, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- the inverse of the chart
  set inv : M → EuclideanSpace ℝ (Fin 3) := Function.invFunOn ψ univ with hinv
  have hinvl : ∀ q, inv (ψ q) = q := fun q => hinj.injOn.leftInvOn_invFunOn (mem_univ q)
  have hinvr : ∀ x ∈ range ψ, ψ (inv x) = x := by
    rintro _ ⟨q, rfl⟩
    rw [hinvl]
  have hinvsm : ∀ x ∈ range ψ, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ inv x := by
    rintro _ ⟨q, rfl⟩
    exact contMDiffAt_invFunOn isOpen_univ hinj.injOn (mem_univ q) (hψ q)
  have hrange : IsOpen (range ψ) := hψ.isOpenMap.isOpen_range
  -- the band read in the chart, near the window
  set β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => inv (b p) with hβ
  set O : Set (ℝ × ℝ) := b ⁻¹' range ψ with hO
  have hOopen : IsOpen O := hrange.preimage hbsm.continuous
  have hβsm : ∀ p ∈ O, ContDiffAt ℝ ∞ β p := fun p hp =>
    ((hinvsm _ hp).comp p hbsm.contMDiffAt).contDiffAt
  have hψβ : ∀ p ∈ O, ψ (β p) = b p := fun p hp => hinvr _ hp
  have hcoreO : ∀ τ ∈ Icc a b₁, ((τ, 0) : ℝ × ℝ) ∈ O := fun τ hτ => ⟨S (τ, 0), hcore τ hτ⟩
  have hβS : ∀ τ ∈ Icc a b₁, β (τ, 0) = S (τ, 0) := fun τ hτ => by
    show inv (b (τ, 0)) = S (τ, 0)
    rw [← hcore τ hτ, hinvl]
  -- a tube around the window in which the band stays in the chart
  obtain ⟨δ₀, hδ₀, htube₀⟩ := (isCompact_Icc.prod isCompact_singleton :
    IsCompact (Icc a b₁ ×ˢ ({0} : Set ℝ))).exists_thickening_subset_open hOopen (by
      rintro ⟨τ, t⟩ ⟨hτ, ht⟩
      obtain rfl : t = 0 := ht
      exact hcoreO τ hτ)
  have htube : ∀ τ ∈ Icc a b₁, ∀ t : ℝ, |t| < δ₀ → ((τ, t) : ℝ × ℝ) ∈ O := by
    intro τ hτ t ht
    apply htube₀
    rw [Metric.mem_thickening_iff]
    refine ⟨(τ, 0), ⟨hτ, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
      max_eq_right (abs_nonneg _)]
    exact ht
  -- cut-off functions
  obtain ⟨χ, hχsm, hχ1, hχ0⟩ := exists_contDiff_bump_Icc hw3 hw6
  obtain ⟨κ, hκsm, hκ1, hκ0⟩ := exists_contDiff_bump_Icc hw2 hw7
  obtain ⟨ρ, hρsm, hρ1, hρ0⟩ := exists_contDiff_bump_Icc (p₁ := -(δ₀ / 2)) (q₁ := -(δ₀ / 4))
    (q₂ := δ₀ / 4) (p₂ := δ₀ / 2) (by linarith) (by linarith)
  -- the velocity of the core and the transverse fields of the two bands
  set T : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => fderiv ℝ S (τ, 0) (1, 0) with hTdef
  set νS : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => fderiv ℝ S (τ, 0) (0, 1) with hνSdef
  set νβ : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => fderiv ℝ β (τ, 0) (0, 1) with hνβdef
  set ν₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => κ τ • νβ τ with hν₀def
  have hν₀τ : ∀ τ, ν₀ τ = κ τ • νβ τ := fun τ => rfl
  have hlineS : ContDiff ℝ ∞ fun τ : ℝ => fderiv ℝ S (τ, 0) :=
    (hS.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hT : ContDiff ℝ ∞ T := hlineS.clm_apply contDiff_const
  have hνS : ContDiff ℝ ∞ νS := hlineS.clm_apply contDiff_const
  have hνβ : ∀ τ ∈ Icc a b₁, ContDiffAt ℝ ∞ νβ τ := fun τ hτ =>
    (((hβsm _ (hcoreO τ hτ)).fderiv_right (m := ∞) (by simp)).comp τ
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  have hν₀ : ContDiff ℝ ∞ ν₀ := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    by_cases hτ : τ ∈ Icc ac bc
    · exact hκsm.contDiffAt.smul (hνβ τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    · have h1 : ∀ᶠ τ' in 𝓝 τ, τ' ∉ Icc ac bc := isClosed_Icc.isOpen_compl.mem_nhds hτ
      refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
      filter_upwards [h1] with τ' hτ'
      rw [hν₀τ, hκ0 τ' (fun h => hτ' ⟨h.1.le, h.2.le⟩), zero_smul]
  have hx : ∀ τ₀ : ℝ, HasDerivAt (fun τ : ℝ => ((τ, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) τ₀ :=
    fun τ₀ => (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ (0 : ℝ))
  have hTeq : ∀ τ ∈ Ioo a b₁, fderiv ℝ β (τ, 0) (1, 0) = T τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc a b₁ := Ioo_subset_Icc_self hτ
    have h1 := ((hβsm _ (hcoreO τ hτ')).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      τ (hx τ)
    have h2 := (hS.differentiable (by simp) (τ, 0)).hasFDerivAt.comp_hasDerivAt τ (hx τ)
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with τ' hτ'
    exact hβS τ' (Ioo_subset_Icc_self hτ')
  have hβinj : ∀ τ ∈ Icc a b₁, Function.Injective (fderiv ℝ β (τ, 0)) := by
    intro τ hτ
    have hp : ((τ, 0) : ℝ × ℝ) ∈ O := hcoreO τ hτ
    have hev : b =ᶠ[𝓝 ((τ, 0) : ℝ × ℝ)] ψ ∘ β := by
      filter_upwards [hOopen.mem_nhds hp] with p hp'
      exact (hψβ p hp').symm
    have hβd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) β (τ, 0) :=
      ((hβsm _ hp).differentiableAt (by simp)).mdifferentiableAt
    have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (β (τ, 0)) :=
      hψ.contMDiff.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (τ, 0) hψd hβd
    have hbi := hbinj τ hτ
    rw [hev.mfderiv_eq, hcomp, mfderiv_eq_fderiv] at hbi
    exact Function.Injective.of_comp hbi
  have hind₀ : ∀ τ ∈ Icc a₀ b₀, LinearIndependent ℝ ![T τ, ν₀ τ] := by
    intro τ hτ
    have hτI : τ ∈ Ioo a b₁ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [hν₀τ, hκ1 τ hτ, one_smul, ← hTeq τ hτI]
    exact linearIndependent_basis_of_injective _ (hβinj τ (Ioo_subset_Icc_self hτI))
  have hind₁ : ∀ τ ∈ Icc a₀ b₀, LinearIndependent ℝ ![T τ, νS τ] := fun τ hτ =>
    linearIndependent_basis_of_injective _ (hSinj τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  obtain ⟨W, hWsm, hW0, hWoff, hW1, hWind⟩ :=
    exists_field_homotopy hT hν₀ hνS hw3 hw4 hab hw5 hw6 hind₀ hind₁
  -- the family in the chart
  set θ : ℝ → ℝ := Real.smoothTransition with hθ
  have hθsm : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  set Tg : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    S (q.2.1, 0) + q.2.2 • W (θ (3 * q.1 - 1), q.2.1) +
      θ (3 * q.1 - 2) • (S q.2 - S (q.2.1, 0) - q.2.2 • νS q.2.1) with hTg
  set GJ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    β q.2 + (θ (3 * q.1) * χ q.2.1 * ρ q.2.2) • (Tg q - β q.2) with hGJ
  have hTgsm : ContDiff ℝ ∞ Tg := by
    have e1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => S (q.2.1, 0) :=
      hS.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
    have e2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => W (θ (3 * q.1 - 1), q.2.1) :=
      hWsm.comp ((hθsm.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
        (contDiff_fst.comp contDiff_snd))
    have e3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => θ (3 * q.1 - 2) :=
      hθsm.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    have e4 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => S q.2 := hS.comp contDiff_snd
    have e5 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => νS q.2.1 :=
      hνS.comp (contDiff_fst.comp contDiff_snd)
    have e6 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
    exact (e1.add (e6.smul e2)).add (e3.smul ((e4.sub e1).sub (e6.smul e5)))
  have hGJsm : ∀ q : ℝ × ℝ × ℝ, q.2 ∈ O → ContDiffAt ℝ ∞ GJ q := by
    intro q hq
    have e1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => β q.2) q := (hβsm _ hq).comp q contDiffAt_snd
    have e2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => θ (3 * q.1) * χ q.2.1 * ρ q.2.2 :=
      ((hθsm.comp (contDiff_const.mul contDiff_fst)).mul
        (hχsm.comp (contDiff_fst.comp contDiff_snd))).mul
        (hρsm.comp (contDiff_snd.comp contDiff_snd))
    exact e1.add (e2.contDiffAt.smul (hTgsm.contDiffAt.sub e1))
  have hTg0 : ∀ u τ, Tg (u, τ, 0) = S (τ, 0) := by
    intro u τ
    simp [hTg]
  have hGJ0 : ∀ u, ∀ τ ∈ Icc a b₁, GJ (u, τ, 0) = S (τ, 0) := by
    intro u τ hτ
    have e : GJ (u, τ, 0) = β (τ, 0) + (θ (3 * u) * χ τ * ρ 0) • (Tg (u, τ, 0) - β (τ, 0)) := rfl
    rw [e, hTg0, hβS τ hτ, sub_self, smul_zero, add_zero]
  have hGJβ : ∀ u τ t, χ τ * ρ t = 0 → GJ (u, τ, t) = β (τ, t) := by
    intro u τ t h0
    have e : GJ (u, τ, t) = β (τ, t) + (θ (3 * u) * χ τ * ρ t) • (Tg (u, τ, t) - β (τ, t)) := rfl
    rw [e, mul_assoc, h0, mul_zero, zero_smul, add_zero]
  -- the translate of a parameter nearest to the centre of the window
  set r : ℝ → ℝ := fun τ => τ - round (τ - m) with hr
  have hrper : ∀ τ, r (τ + 1) = r τ := by
    intro τ
    have e : τ + 1 - m = τ - m + 1 := by ring
    simp only [hr, e, round_add_one]
    push_cast
    ring
  have hrself : ∀ τ ∈ Ioo a b₁, r τ = τ := by
    intro τ hτ
    have h1 : round (τ - m) = 0 := by
      apply round_eq_of_abs_sub_lt
      have e : τ - m - ((0 : ℤ) : ℝ) = τ - m := by simp
      rw [e]
      exact ((hwin τ).2 hτ).trans hh2
    simp [hr, h1]
  have hrint : ∀ τ, ∃ k : ℤ, r τ = τ + k := fun τ =>
    ⟨-round (τ - m), by simp [hr, sub_eq_add_neg]⟩
  have hbr : ∀ τ t, b (r τ, t) = b (τ, t) := by
    intro τ t
    obtain ⟨k, hk⟩ := hrint τ
    rw [hk]
    exact apply_add_int_of_periodic (hbper) k τ t
  have hact : ∀ τ t, χ (r τ) * ρ t ≠ 0 → r τ ∈ Ioo a₀ b₀ ∧ |t| < δ₀ / 2 := by
    intro τ t hne
    constructor
    · by_contra hcon
      exact hne (by rw [hχ0 _ hcon, zero_mul])
    · by_contra hcon
      have h1 : t ∉ Ioo (-(δ₀ / 2)) (δ₀ / 2) := fun ht => hcon (abs_lt.2 ht)
      exact hne (by rw [hρ0 _ h1, mul_zero])
  have hwinO : ∀ τ t, |r τ - m| < h → |t| < δ₀ → ((r τ, t) : ℝ × ℝ) ∈ O := fun τ t h1 h2 =>
    htube _ (Ioo_subset_Icc_self ((hwin _).1 h1)) t h2
  -- the family of germs
  set Φ : ℝ → ℝ × ℝ → M := fun u p =>
    if χ (r p.1) * ρ p.2 ≠ 0 then ψ (GJ (u, r p.1, p.2)) else b p with hΦ
  have hΦdef : ∀ u τ t, Φ u (τ, t) =
      if χ (r τ) * ρ t ≠ 0 then ψ (GJ (u, r τ, t)) else b (τ, t) :=
    fun _ _ _ => rfl
  have hΦU : ∀ u τ t, |r τ - m| < h → |t| < δ₀ → Φ u (τ, t) = ψ (GJ (u, r τ, t)) := by
    intro u τ t h1 h2
    rw [hΦdef]
    by_cases hc : χ (r τ) * ρ t ≠ 0
    · rw [if_pos hc]
    · rw [if_neg hc]
      rw [not_not] at hc
      rw [hGJβ u _ _ hc, hψβ _ (hwinO _ _ h1 h2), hbr]
  have hΦoff : ∀ u τ t, χ (r τ) * ρ t = 0 → Φ u (τ, t) = b (τ, t) := by
    intro u τ t h0
    rw [hΦdef, if_neg (fun h => h h0)]
  set η : ℝ := min (a₀ - a) (b₁ - b₀) with hη
  have hηpos : 0 < η := lt_min (by linarith) (by linarith)
  have hχr : ∀ τ, ¬ |r τ - m| < h - η → χ (r τ) = 0 := by
    intro τ hτ
    apply hχ0
    intro hmem
    apply hτ
    have e1 : η ≤ a₀ - a := min_le_left _ _
    have e2 : η ≤ b₁ - b₀ := min_le_right _ _
    rw [abs_lt]
    constructor <;> linarith [hmem.1, hmem.2]
  -- joint smoothness
  have hjoint : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 q.2 := by
    set U : Set (ℝ × ℝ × ℝ) := {q | |r q.2.1 - m| < h ∧ |q.2.2| < δ₀} with hU
    have hUev : ∀ q ∈ U, ∀ᶠ q' : ℝ × ℝ × ℝ in 𝓝 q, r q'.2.1 = q'.2.1 - round (q.2.1 - m) := by
      intro q hq
      have h1 : ∀ᶠ τ' in 𝓝 q.2.1, round (τ' - m) = round (q.2.1 - m) :=
        eventually_round_sub_eq (hq.1.trans hh2)
      have h2 : ContinuousAt (fun q' : ℝ × ℝ × ℝ => q'.2.1) q := by fun_prop
      filter_upwards [h2.eventually h1] with q' hq'
      show q'.2.1 - round (q'.2.1 - m) = _
      rw [hq']
    have hUopen : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro q hq
      have h2 : ContinuousAt (fun q' : ℝ × ℝ × ℝ => |q'.2.1 - round (q.2.1 - m) - m|) q := by
        fun_prop
      have h3 : ContinuousAt (fun q' : ℝ × ℝ × ℝ => |q'.2.2|) q := by fun_prop
      filter_upwards [hUev q hq, h2.eventually_lt continuousAt_const hq.1,
        h3.eventually_lt continuousAt_const hq.2] with q' e1 e2 e3
      refine ⟨?_, e3⟩
      rw [e1]
      exact e2
    refine contMDiff_ite_of_eventually
      (P := fun q : ℝ × ℝ × ℝ => χ (r q.2.1) * ρ q.2.2 ≠ 0)
      (f := fun q : ℝ × ℝ × ℝ => ψ (GJ (q.1, r q.2.1, q.2.2)))
      (g := fun q : ℝ × ℝ × ℝ => b q.2) hUopen (fun q hq => ?_)
      (hbsm.comp contDiff_snd.contMDiff) (fun q hq hP => ?_) (fun q hq => ?_)
    · have hmem : ((q.2.1 - round (q.2.1 - m), q.2.2) : ℝ × ℝ) ∈ O :=
        hwinO q.2.1 q.2.2 hq.1 hq.2
      have hsh : ContDiff ℝ ∞ fun q' : ℝ × ℝ × ℝ =>
          (q'.1, q'.2.1 - (round (q.2.1 - m) : ℝ), q'.2.2) := by fun_prop
      have h1 : ContDiffAt ℝ ∞ (GJ ∘ fun q' : ℝ × ℝ × ℝ =>
          (q'.1, q'.2.1 - (round (q.2.1 - m) : ℝ), q'.2.2)) q :=
        ContDiffAt.comp q (hGJsm (q.1, q.2.1 - (round (q.2.1 - m) : ℝ), q.2.2) hmem)
          hsh.contDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (ψ ∘ GJ ∘ fun q' : ℝ × ℝ × ℝ =>
          (q'.1, q'.2.1 - (round (q.2.1 - m) : ℝ), q'.2.2)) q :=
        ContMDiffAt.comp q hψ.contMDiff.contMDiffAt h1.contMDiffAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hUev q hq] with q' hq'
      show ψ (GJ (q'.1, r q'.2.1, q'.2.2)) = _
      rw [hq']
      rfl
    · have h0 : χ (r q.2.1) * ρ q.2.2 = 0 := by
        by_contra hne
        exact hP hne
      show ψ (GJ (q.1, r q.2.1, q.2.2)) = b q.2
      rw [hGJβ _ _ _ h0, hψβ _ (hwinO _ _ hq.1 hq.2), hbr]
    · by_cases h1 : |r q.2.1 - m| < h
      · have h2 : ¬ |q.2.2| < δ₀ := fun h2 => hq ⟨h1, h2⟩
        have h3 : ContinuousAt (fun q' : ℝ × ℝ × ℝ => |q'.2.2|) q := by fun_prop
        have h4 : δ₀ / 2 < |q.2.2| := by linarith [not_lt.1 h2]
        filter_upwards [continuousAt_const.eventually_lt h3 h4] with q' hq' hP
        have h5 := (hact _ _ hP).2
        linarith
      · have h2 : ContinuousAt (fun q' : ℝ × ℝ × ℝ => q'.2.1) q := by fun_prop
        filter_upwards [h2.eventually (eventually_not_abs_sub_round_lt hh2 hηpos h1)]
          with q' hq' hP
        exact hP (by rw [hχr _ hq', zero_mul])
  -- the cores do not move
  have hcoreΦ : ∀ u τ, Φ u (τ, 0) = b (τ, 0) := by
    intro u τ
    rw [hΦdef]
    split_ifs with hc
    · have h1 := (hact τ 0 hc).1
      have h2 : r τ ∈ Icc a b₁ := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [hGJ0 u _ h2, hcore _ h2, hbr]
    · rfl
  -- the differential of the chart is injective
  have hψinj : ∀ q, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q) :=
    fun q => ((hψ q).mfderivToContinuousLinearEquiv (by simp)).injective
  have hθ01 : ∀ x, θ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  -- the transverse vector of the family read in the chart is independent of the velocity
  have hindG : ∀ u, ∀ τ₀ ∈ Ioo a b₁, LinearIndependent ℝ
      ![T τ₀, νβ τ₀ + (θ (3 * u) * χ τ₀) • (W (θ (3 * u - 1), τ₀) - νβ τ₀)] := by
    intro u τ₀ hτ₀
    have hbase : LinearIndependent ℝ ![T τ₀, νβ τ₀] := by
      rw [← hTeq τ₀ hτ₀]
      exact linearIndependent_basis_of_injective _ (hβinj τ₀ (Ioo_subset_Icc_self hτ₀))
    by_cases hc : τ₀ ∈ Ioo a₀ b₀
    · have hκ : ν₀ τ₀ = νβ τ₀ := by rw [hν₀τ, hκ1 τ₀ (Ioo_subset_Icc_self hc), one_smul]
      by_cases hc2 : τ₀ ∈ Ioo a₁ b₂
      · by_cases hc3 : 3 * u - 1 ≤ 0
        · have e : θ (3 * u - 1) = 0 := Real.smoothTransition.zero_of_nonpos hc3
          rw [e, hW0, hκ, sub_self, smul_zero, add_zero]
          exact hbase
        · have e : θ (3 * u) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
          rw [e, hχ1 τ₀ (Ioo_subset_Icc_self hc2), one_mul, one_smul, add_sub_cancel]
          exact hWind _ (hθ01 _) τ₀ (Ioo_subset_Icc_self hc)
      · rw [hWoff _ _ hc2, hκ, sub_self, smul_zero, add_zero]
        exact hbase
    · rw [hχ0 τ₀ hc, mul_zero, zero_smul, add_zero]
      exact hbase
  -- every member of the family is smooth and periodic
  have hsm : ∀ u, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Φ u) := fun u => contMDiff_slice hjoint u
  have hper : ∀ u s t, Φ u (s + 1, t) = Φ u (s, t) := by
    intro u s t
    rw [hΦdef, hΦdef, hrper, hbper]
  -- the differentials along the curve stay injective
  have hΦinj : ∀ u s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0)) →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u) (s, 0)) := by
    intro u s hbs
    by_cases hs : |r s - m| < h
    · obtain ⟨k, hk⟩ := hrint s
      have hτ₀ : r s ∈ Ioo a b₁ := (hwin _).1 hs
      suffices hsuff : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u) (r s, 0)) by
        have h1 := injective_mfderiv_add_int_of_periodic (hsm u) (hper u) (-k) hsuff
        have e : r s + ((-k : ℤ) : ℝ) = s := by
          rw [hk]
          push_cast
          ring
        rw [e] at h1
        exact h1
      set τ₀ : ℝ := r s with hτ₀def
      set g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
        β p + (θ (3 * u) * χ p.1 * ρ p.2) • (Tg (u, p) - β p) with hg
      have hev : Φ u =ᶠ[𝓝 ((τ₀, 0) : ℝ × ℝ)] ψ ∘ g := by
        have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 ((τ₀, 0) : ℝ × ℝ), p.1 ∈ Ioo a b₁ ∧ |p.2| < δ₀ := by
          have h2 : ContinuousAt (fun p : ℝ × ℝ => p.1) (τ₀, 0) := continuousAt_fst
          have h3 : ContinuousAt (fun p : ℝ × ℝ => |p.2|) (τ₀, 0) := by fun_prop
          have h4 : |((τ₀, 0) : ℝ × ℝ).2| < δ₀ := by simpa using hδ₀
          filter_upwards [h2.eventually (Ioo_mem_nhds hτ₀.1 hτ₀.2),
            h3.eventually_lt continuousAt_const h4] with p e1 e2
          exact ⟨e1, e2⟩
        filter_upwards [h1] with p hp
        obtain ⟨p1, p2⟩ := p
        have e1 : r p1 = p1 := hrself p1 hp.1
        have e2 := hΦU u p1 p2 (by rw [e1]; exact (hwin _).2 hp.1) hp.2
        rw [e2, e1]
        rfl
      have hpO : ((τ₀, 0) : ℝ × ℝ) ∈ O := hcoreO τ₀ (Ioo_subset_Icc_self hτ₀)
      have hβd : DifferentiableAt ℝ β (τ₀, 0) := (hβsm _ hpO).differentiableAt (by simp)
      have hSd : DifferentiableAt ℝ S (τ₀, 0) := hS.differentiable (by simp) _
      have hgd : DifferentiableAt ℝ g (τ₀, 0) :=
        (ContDiffAt.comp (τ₀, 0) (hGJsm (u, τ₀, 0) hpO)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hTgd : HasDerivAt (fun t : ℝ => Tg (u, τ₀, t)) (W (θ (3 * u - 1), τ₀)) 0 := by
        have hy : HasDerivAt (fun t : ℝ => ((τ₀, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
          (hasDerivAt_const (0 : ℝ) τ₀).prodMk (hasDerivAt_id (0 : ℝ))
        have d1 : HasDerivAt (fun t : ℝ => S (τ₀, t)) (νS τ₀) 0 :=
          hSd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hy
        have d2 : HasDerivAt (fun t : ℝ => t • W (θ (3 * u - 1), τ₀))
            ((1 : ℝ) • W (θ (3 * u - 1), τ₀)) 0 := (hasDerivAt_id (0 : ℝ)).smul_const _
        have d3 : HasDerivAt (fun t : ℝ => t • νS τ₀) ((1 : ℝ) • νS τ₀) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const _
        have d4 := ((hasDerivAt_const (0 : ℝ) (S (τ₀, 0))).add d2).add
          (((d1.sub (hasDerivAt_const (0 : ℝ) (S (τ₀, 0)))).sub d3).const_smul
            (θ (3 * u - 2)))
        have d5 : HasDerivAt (fun t : ℝ => Tg (u, τ₀, t))
            (0 + (1 : ℝ) • W (θ (3 * u - 1), τ₀) +
              θ (3 * u - 2) • (νS τ₀ - 0 - (1 : ℝ) • νS τ₀)) 0 := d4
        have e : 0 + (1 : ℝ) • W (θ (3 * u - 1), τ₀) +
            θ (3 * u - 2) • (νS τ₀ - 0 - (1 : ℝ) • νS τ₀) = W (θ (3 * u - 1), τ₀) := by
          simp
        rw [e] at d5
        exact d5
      have hβSev : ∀ᶠ τ in 𝓝 τ₀, β (τ, 0) = S (τ, 0) := by
        filter_upwards [Ioo_mem_nhds hτ₀.1 hτ₀.2] with τ hτ
        exact hβS τ (Ioo_subset_Icc_self hτ)
      obtain ⟨eA, eB⟩ := fderiv_blend_apply (β := β) (Tg := fun p => Tg (u, p)) (S := S)
        (cf := fun τ => θ (3 * u) * χ τ) (ρ := ρ) (τ₀ := τ₀) hβd hSd hgd
        (hρsm.differentiable (by simp) 0) (hρ1 0 ⟨by linarith, by linarith⟩) hβSev
        (Filter.Eventually.of_forall fun τ => hTg0 u τ) hTgd
      have hginj : Function.Injective (fderiv ℝ g (τ₀, 0)) := by
        apply injective_of_linearIndependent_basis
        rw [show fderiv ℝ g (τ₀, 0) (1, 0) = T τ₀ from eA,
          show fderiv ℝ g (τ₀, 0) (0, 1) = _ from eB]
        exact hindG u τ₀ hτ₀
      have hgm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (τ₀, 0) :=
        hgd.mdifferentiableAt
      have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (g (τ₀, 0)) :=
        hψ.contMDiff.mdifferentiableAt (by simp)
      rw [hev.mfderiv_eq, mfderiv_comp (τ₀, 0) hψd hgm, mfderiv_eq_fderiv]
      exact (hψinj _).comp hginj
    · have hev : Φ u =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] b := by
        have h2 : ContinuousAt (fun p : ℝ × ℝ => p.1) (s, 0) := continuousAt_fst
        filter_upwards [h2.eventually (eventually_not_abs_sub_round_lt hh2 hηpos hs)]
          with p hp
        obtain ⟨p1, p2⟩ := p
        exact hΦoff u p1 p2 (by rw [hχr _ hp, zero_mul])
      rw [hev.mfderiv_eq]
      exact hbs
  refine ⟨Φ, δ₀ / 4, by linarith, hjoint, hper, ?_, hcoreΦ, hΦinj, ?_, ?_, ?_⟩
  · funext p
    obtain ⟨τ, t⟩ := p
    rw [hΦdef]
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := hact τ t hc
      have h3 : |r τ - m| < h := (hwin _).2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have e : GJ (0, r τ, t) = β (r τ, t) := by
        have e' : GJ (0, r τ, t) =
            β (r τ, t) + (θ (3 * 0) * χ (r τ) * ρ t) • (Tg (0, r τ, t) - β (r τ, t)) := rfl
        rw [e', mul_zero, show θ 0 = 0 from Real.smoothTransition.zero, zero_mul, zero_mul,
          zero_smul, add_zero]
      rw [e, hψβ _ (hwinO _ _ h3 (by linarith)), hbr]
    · rfl
  · intro u p
    obtain ⟨τ, t⟩ := p
    rw [hΦdef]
    split_ifs with hc
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · intro τ hτ t ht
    have hτI : τ ∈ Ioo a b₁ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have e1 : r τ = τ := hrself τ hτI
    have e2 : |r τ - m| < h := by
      rw [e1]
      exact (hwin _).2 hτI
    rw [hΦU 1 τ t e2 (by linarith), e1]
    congr 1
    have e3 : GJ (1, τ, t) =
        β (τ, t) + (θ (3 * 1) * χ τ * ρ t) • (Tg (1, τ, t) - β (τ, t)) := rfl
    have e4 : Tg (1, τ, t) = S (τ, 0) + t • W (θ (3 * 1 - 1), τ) +
        θ (3 * 1 - 2) • (S (τ, t) - S (τ, 0) - t • νS τ) := rfl
    have e5 : θ (3 * 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e6 : θ (3 * 1 - 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e7 : θ (3 * 1 - 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e8 : χ τ = 1 := hχ1 τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have e9 : ρ t = 1 :=
      hρ1 t ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    rw [e3, e4, e5, e6, e7, e8, e9, hW1 τ hτ, one_mul, one_mul, one_smul, one_smul]
    abel
  · intro u τ hcond t
    rw [hΦdef]
    split_ifs with hc
    · exfalso
      obtain ⟨k, hk⟩ := hrint τ
      have h1 := (hact τ t hc).1
      refine hcond k ?_
      rw [← hk]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rfl

omit [IsManifold I ∞ M] in
/-- **A family of band germs for a window surgery.**  Let `b` be a family of bands, `ψ : ℝ³ → M`
an injective local diffeomorphism and `S : ℝ × ℝ → ℝ³` a smooth map such that `ψ ∘ S` is a band
germ on the core of `b i₀` along the window `a ≤ τ ≤ b₁`, shorter than a period.  Then there is
a jointly smooth family `Φ u` of families of band germs with the cores of `b`, which starts at
`Φ 0 = b`, never changes `b` outside the window, and ends at a family `Φ 1` equal to `ψ ∘ S`
on the inner window `a' ≤ τ ≤ b₁'`, for the widths `|t| ≤ δ`. -/
theorem exists_isBandGerm_window_family {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i₀ : Fin n) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hinj : Function.Injective ψ)
    {a a' b₁' b₁ : ℝ} (ha : a < a') (hab : a' ≤ b₁') (hb₁ : b₁' < b₁) (hlt : b₁ - a < 1)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (hcore : ∀ τ ∈ Icc a b₁, ψ (S (τ, 0)) = b i₀ (τ, 0))
    (hSinj : ∀ τ ∈ Icc a b₁, Function.Injective (fderiv ℝ S (τ, 0))) :
    ∃ (Φ : ℝ → Fin n → ℝ × ℝ → M) (δ : ℝ), 0 < δ ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2) ∧
      (∀ u, IsBandGerm I (Φ u)) ∧ Φ 0 = b ∧ (∀ u i τ, Φ u i (τ, 0) = b i (τ, 0)) ∧
      (∀ τ ∈ Icc a' b₁', ∀ t, |t| ≤ δ → Φ 1 i₀ (τ, t) = ψ (S (τ, t))) ∧
      ∀ u i τ, (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a b₁) → ∀ t, Φ u i (τ, t) = b i (τ, t) := by
  classical
  obtain ⟨hbsm, hbper, hbinj, hbeq, hbint⟩ := hb
  have h0le : |(0 : ℝ)| ≤ 1 := by simp
  obtain ⟨Φ, δ, hδ, hΦsm, hΦper, hΦ0, hΦcore, hΦinj, -, hΦ1, hΦoff⟩ :=
    exists_window_family (hbsm i₀) (hbper i₀) hψ hinj ha hab hb₁ hlt
      (fun τ _ => hbinj i₀ τ 0 h0le) hS hcore hSinj
  set Ψ : ℝ → Fin n → ℝ × ℝ → M := fun u i => if i = i₀ then Φ u else b i with hΨ
  have hΨ₀ : ∀ u, Ψ u i₀ = Φ u := fun u => if_pos rfl
  have hΨne : ∀ u i, i ≠ i₀ → Ψ u i = b i := fun u i hi => if_neg hi
  have hcoreΨ : ∀ u i τ, Ψ u i (τ, 0) = b i (τ, 0) := by
    intro u i τ
    by_cases hi : i = i₀
    · rw [hi, hΨ₀, hΦcore]
    · rw [hΨne u i hi]
  refine ⟨Ψ, δ, hδ, fun i => ?_, fun u => ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_,
    fun i j s s' heq => ?_, fun i s => ?_⟩, ?_, hcoreΨ, fun τ hτ t ht => ?_,
    fun u i τ hcond t => ?_⟩
  · by_cases hi : i = i₀
    · have e : (fun q : ℝ × ℝ × ℝ => Ψ q.1 i q.2) = fun q : ℝ × ℝ × ℝ => Φ q.1 q.2 := by
        funext q
        rw [hi, hΨ₀]
      rw [e]
      exact hΦsm
    · have e : (fun q : ℝ × ℝ × ℝ => Ψ q.1 i q.2) = fun q : ℝ × ℝ × ℝ => b i q.2 := by
        funext q
        rw [hΨne _ i hi]
      rw [e]
      exact (hbsm i).comp contDiff_snd.contMDiff
  · by_cases hi : i = i₀
    · rw [hi, hΨ₀]
      exact contMDiff_slice hΦsm u
    · rw [hΨne u i hi]
      exact hbsm i
  · by_cases hi : i = i₀
    · rw [hi, hΨ₀]
      exact hΦper u s t
    · rw [hΨne u i hi]
      exact hbper i s t
  · by_cases hi : i = i₀
    · rw [hi, hΨ₀]
      exact hΦinj u s (hbinj i₀ s 0 h0le)
    · rw [hΨne u i hi]
      exact hbinj i s 0 h0le
  · rw [hcoreΨ, hcoreΨ] at heq
    obtain ⟨hij, -, hk⟩ := hbeq i j s 0 s' 0 h0le h0le heq
    exact ⟨hij, hk⟩
  · rw [hcoreΨ]
    exact hbint i s 0 h0le
  · funext i
    by_cases hi : i = i₀
    · rw [hi, hΨ₀, hΦ0]
    · rw [hΨne 0 i hi]
  · rw [hΨ₀]
    exact hΦ1 τ hτ t ht
  · by_cases hi : i = i₀
    · rw [hi, hΨ₀]
      exact hΦoff u τ (hcond.resolve_left (fun h => h hi)) t
    · rw [hΨne u i hi]

/-- **Window surgery of a band in a chart.**  Let `b` be a family of bands sweeping out the
framed link `L`, `ψ : ℝ³ → M` an injective local diffeomorphism, and `S : ℝ × ℝ → ℝ³` a smooth
map such that `ψ ∘ S` is a band germ on the core of `b i₀` along a window `a ≤ τ ≤ b₁` shorter
than a period.  Then `L` is isotopic to a framed link swept out by bands `b'` with the same
cores such that, for some width `0 < ε ≤ 1`, the band `b' i₀` is the thinned germ
`(τ, t) ↦ ψ (S (τ, ε * t))` along the inner window `a' ≤ τ ≤ b₁'`, and the bands `b'` are the
thinned bands `(τ, t) ↦ b i (τ, ε * t)` away from the window. -/
theorem exists_isBandFamily_window [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i₀ : Fin n) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hinj : Function.Injective ψ)
    {a a' b₁' b₁ : ℝ} (ha : a < a') (hab : a' ≤ b₁') (hb₁ : b₁' < b₁) (hlt : b₁ - a < 1)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (hcore : ∀ τ ∈ Icc a b₁, ψ (S (τ, 0)) = b i₀ (τ, 0))
    (hSinj : ∀ τ ∈ Icc a b₁, Function.Injective (fderiv ℝ S (τ, 0))) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (ε : ℝ) (L' : FramedLink I M), 0 < ε ∧ ε ≤ 1 ∧
      IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧
      (∀ i τ, b' i (τ, 0) = b i (τ, 0)) ∧
      (∀ τ ∈ Icc a' b₁', ∀ t ∈ Icc (-1 : ℝ) 1, b' i₀ (τ, t) = ψ (S (τ, ε * t))) ∧
      ∀ i τ, (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo a b₁) → ∀ t, b' i (τ, t) = b i (τ, ε * t) := by
  obtain ⟨Φ, δ, hδ, hΦsm, hgerm, hΦ0, hΦcore, hΦwin, hΦoff⟩ :=
    exists_isBandGerm_window_family hb i₀ hψ hinj ha hab hb₁ hlt hS hcore hSinj
  obtain ⟨ε₀, hε₀, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦsm (fun u _ => hgerm u)
  set ε : ℝ := min (min ε₀ 1) δ with hε
  have hεpos : 0 < ε := lt_min (lt_min hε₀ one_pos) hδ
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := min_le_right _ _
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hb' : IsBandFamily I (thinBand ε (Φ 1)) := hfam 1 hu1 ε hεpos hεε₀
  set L' : FramedLink I M := ⟨bandSet (thinBand ε (Φ 1)), n, _, hb', rfl⟩ with hL'
  have hiso : L.IsotopicB L' := by
    set Ψ : ℝ → Fin n → ℝ × ℝ → M := fun u => thinBand (1 - u + u * ε) (Φ u) with hΨ
    have hΨsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Ψ p.1 i p.2 := by
      intro i
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
          (p.1, (p.2.1, (1 - p.1 + p.1 * ε) * p.2.2)) := by fun_prop
      have h2 : (fun p : ℝ × ℝ × ℝ => Ψ p.1 i p.2) = (fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ∘
          fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1, (1 - p.1 + p.1 * ε) * p.2.2)) := by
        funext p
        simp [hΨ, thinBand, widthAffine]
      rw [h2]
      exact (hΦsm i).comp h1.contMDiff
    have hΨgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Ψ u) := by
      intro u hu
      have hpos : 0 < 1 - u + u * ε := by
        rcases hu.1.eq_or_lt with h0 | h0
        · rw [← h0]
          norm_num
        · have := mul_pos h0 hεpos
          linarith [hu.2]
      exact (hgerm u).thinBand hpos.ne'
    have hΨ0 : Ψ 0 = b := by
      show thinBand (1 - 0 + 0 * ε) (Φ 0) = b
      have e : (1 : ℝ) - 0 + 0 * ε = 1 := by ring
      rw [hΦ0, e, thinBand_one]
    have hΨ1 : Ψ 1 = thinBand ε (Φ 1) := by
      show thinBand (1 - 1 + 1 * ε) (Φ 1) = _
      have e : (1 : ℝ) - 1 + 1 * ε = ε := by ring
      rw [e]
    refine FramedLink.isotopic_of_isBandGerm_family hΨsm hΨgerm ?_ ?_ ?_ ?_
    · rw [hΨ0]
      exact hb
    · rw [hΨ1]
      exact hb'
    · rw [hΨ0]
      exact hL
    · rw [hΨ1]
      rfl
  refine ⟨thinBand ε (Φ 1), ε, L', hεpos, hε1, hb', rfl, hiso, fun i τ => ?_,
    fun τ hτ t ht => ?_, fun i τ hcond t => ?_⟩
  · rw [thinBand_apply, mul_zero, hΦcore]
  · rw [thinBand_apply]
    refine hΦwin τ hτ (ε * t) ?_
    rw [abs_mul, abs_of_pos hεpos]
    have h1 : |t| ≤ 1 := abs_le.2 ht
    calc ε * |t| ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hεpos.le
      _ = ε := mul_one ε
      _ ≤ δ := hεδ
  · rw [thinBand_apply]
    exact hΦoff 1 i τ hcond (ε * t)

end Window

end Skein
