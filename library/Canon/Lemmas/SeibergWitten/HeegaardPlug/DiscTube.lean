/-
The surface of a disc in a tube about the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortSurface
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatCurvature
import Canon.Lemmas.SeibergWitten.VortexPosition.ShortTube
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPolynomial

/-!
# The surface of a disc near the short orbit

A holomorphic disc meets the basepoint finitely often. Near the short orbit its surface has one
sheet for each of these points at late times, and none at early times.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isStableTube`: these sheets are stable.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {x y : SymmetricProductSpace S g}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {K κ ℓ η : ℝ} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- Sheets at later times. -/
private theorem isSheets_mono {τ φ S S' : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} (h : IsSheets τ φ S a)
    (hS : S ≤ S') : IsSheets τ φ S' a := by
  obtain ⟨σ, hσ⟩ := h.exists_apply_add
  obtain ⟨c, hc, h1⟩ := h.exists_le
  exact ⟨fun i => (h.differentiableOn i).mono fun b hb => hS.trans_lt hb,
    ⟨σ, fun i b hb => hσ i b (hS.trans_lt hb)⟩, h.tendsto,
    ⟨c, hc, fun i j hij b hb => h1 i j hij b (hS.trans_lt hb)⟩⟩

section

variable (hD : IsPlugDiagram a b c T)
  (hG : N.IsGuided K κ ℓ η (fun ζ => stripForm f (ζ.re, ζ.im)) G ξ V') (hℓ : 0 < ℓ) (hμ : 0 < μ)
  (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius 0 < B)
  (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
  (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f)
  (hc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm f (ζ.re, ζ.im)) ζ)
  (hF : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
  {u : (x : M) → TangentSpace (𝓡 3) x}
  (hu : ∀ y ∈ F.short.image F.short.radius, direction N.isFrame u y = ![-1, 0, 0])

include hD hG hℓ hμ hd hε hB hf hJ hc hF hu

/-- **The surface of a disc near the short orbit** is given by polynomials at late times. It stays
away at early times. -/
theorem AlignedField.IsGuided.exists_isPolynomialEnd (k : ℕ) {r : ℝ} (hr : 0 < r)
    (hrF : r ≤ F.short.radius) :
    let q (ζ : ℂ) := stripForm f (ζ.re, ζ.im)
    let n := {ζ : ℂ | ζ.re ∈ Icc ε (1 - ε) ∧ c.symm 0 ∈ points (narrowDisc ε μ q ζ)}.ncard
    let T' := (F.short.congr hF).shrink hr hrF
    (∀ᶠ t in atBot, ∀ y ∈ F.short.image F.short.radius, (t, y) ∉ N.surface q ξ) ∧
    ∃ (c' : Unit → Fin (k + n) → ℝ × ℝ → ℂ) (a' : Fin (k + n) → ℂ → ℂ) (S₁ : ℝ),
      IsPolynomialEnd N.isFrame u (fun _ => ![1, 0, 0]) (fun _ => T') (fun _ => k)
        (N.surface q ξ ∩ {p | p.2 ∈ F.short.image r}) 1 c' ∧
      HasSheets T' (F.short.rotation 0) 1 S₁ (c' ()) a' ∧ HasRate (2 * π / T) S₁ a' n := by
  intro q n T'
  have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  have hq : ContinuousOn (narrowDisc ε μ q) (re ⁻¹' Icc ε (1 - ε)) := by
    have h1 : Continuous fun ζ : ℂ => (ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ) := by fun_prop
    exact (StripDisc.continuousOn_stripForm f).comp
      (continuous_re.prodMk continuous_im |>.comp h1).continuousOn fun ζ hζ =>
        ⟨Ioo_subset_Icc_self (narrow_mem hε.2 hμ hζ), trivial⟩
  have hcl (ζ : ℂ) (hζ : ζ.re ∈ Icc ε (1 - ε)) (hp : c.symm 0 ∈ points (narrowDisc ε μ q ζ)) :
      ζ.re ∈ Ioo ε (1 - ε) ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω (narrowDisc ε μ q) ζ ∧
        IsCleanAt (c.symm 0) (narrowDisc ε μ q) ζ :=
    ⟨hG.re_mem_Ioo hμ hℓ hd hζ hp, (contMDiffAt_stripForm hJ (narrow_mem hε.2 hμ hζ)).comp ζ
      ((contDiff_id.sub contDiff_const).div_const _).contMDiff.contMDiffAt,
      (hc _ (narrow_mem hε.2 hμ hζ)).comp_affine (by exact_mod_cast hl.ne')⟩
  obtain ⟨R, hR⟩ := hD.exists_abs_im_le hε.2 hμ hf
  exact PlugField.exists_isPolynomialEnd hD hF hu hε.1 (by linarith [hε.1]) hq hcl hR
    (fun x hx => hG.mem_surface_iff_of_mem_short hD.lt hD.irrational hμ hd hB hx) k hr hrF

/-- **The surface of a disc near the short orbit** has stable sheets at late times, and none at
early times. -/
theorem AlignedField.IsGuided.exists_isStableTube {r : ℝ} (hr : 0 < r) (hrF : r ≤ F.short.radius)
    {k : ℕ} :
    let q (ζ : ℂ) := stripForm f (ζ.re, ζ.im)
    let n := {ζ : ℂ | ζ.re ∈ Icc ε (1 - ε) ∧ c.symm 0 ∈ points (narrowDisc ε μ q ζ)}.ncard
    let T' := (F.short.congr hF).shrink hr hrF
    (k + n : ℕ) ≤ T → ∃ (S R : ℝ) (a : Fin n → ℂ → ℂ),
      (∀ a', IsStableTube T'.period (F.short.rotation 0 * T'.period) S k a (a' : Fin 0 → ℂ → ℂ)) ∧
      R ∈ Ioo 0 r ∧ (∀ c : ℂ, S < c.re → ∀ j, ‖a j c‖ ≤ R / 4) ∧
      ∀ c x : ℂ, S < c.re → ‖x‖ < R →
        (T'.flatBox (F.short.rotation 0) (c, x) ∈ N.surface q ξ ↔ ∃ j, x = a j c) ∧
        T'.flatBox (F.short.rotation 0) (-c, x) ∉ N.surface q ξ := by
  intro q n T' hk
  have hT := hD.lt
  set X := N.surface q ξ
  have h1 := hG.exists_isPolynomialEnd hD hℓ hμ hd hε hB hf hJ hc hF hu 0 hr hrF
  simp only at h1
  rw [Nat.zero_add] at h1
  obtain ⟨hX0, c', a', S₁, hc', ha', Z, C, hZ, -, hra⟩ := h1
  obtain rfl : Z = Finset.univ := Finset.eq_univ_of_card Z (by simpa using hZ)
  obtain ⟨m, hm⟩ := F.short_rotation
  have hp : T'.period = 1 := F.short_period
  have h2 : ∀ᶠ s in atTop, ∀ c : ℂ, c.re = s → ∀ j, ‖a' j c‖ ≤ r / 6 / 4 := eventually_comap.1
    (eventually_all.2 fun j => (ha'.isSheets.tendsto j).norm.eventually_le_const (by simpa))
  obtain ⟨S, hS⟩ := eventually_atTop.1 (((tendsto_neg_atTop_atBot.eventually hX0).and
    (hc'.eventually_isSectionAt ())).and (h2.and (eventually_ge_atTop S₁)))
  have hS₁ : S₁ ≤ S := (hS S le_rfl).2.2
  refine ⟨S, r / 6, a', fun a'' => ?_, ⟨by positivity, by linarith⟩,
    fun c hc => (hS c.re hc.le).2.1 c rfl, fun c x hc hx => ⟨?_, ?_⟩⟩
  · rw [hp, mul_one]
    refine isStableTube_of_le (c := (max C 1)⁻¹) (by linarith) hD.irrational (hm 0)
      (by exact_mod_cast hk) ?_ (by positivity) (fun i b hb => ?_) a''
    · have h3 := ha'.isSheets
      rw [hp, one_mul, mul_one] at h3
      exact isSheets_mono h3 hS₁
    · rw [inv_mul_le_iff₀ (by positivity)]
      exact (hra i (Finset.mem_univ i) b (hS₁.trans_lt hb)).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · set z := exp (F.short.rotation 0 * c.im * I) * x with hz
    have hzr : ‖z‖ < r / 6 := by rwa [hz, LinearTube.norm_exp_mul_snd _ (c, x)]
    have hzr' : ‖z‖ < r := by linarith
    have h3 := ((hS c.re hc.le).1.2 (c.im, z) hzr').eventually_eq_zero_iff.self_of_nhds
    have h4 : (c.re, T' (c.im, z)) ∈ X ↔ z ^ n + ∑ j, c' () j (c.re, c.im) * z ^ (j : ℕ) = 0 := by
      rw [hc'.extend_apply hzr', endPolynomial_eq hzr.le, one_mul, one_mul,
        ← norm_eq_zero, norm_orbitSpinor, norm_eq_zero] at h3
      rw [h3]
      exact ⟨fun h => .inl ⟨h, _, hzr', rfl⟩,
        fun h => h.elim And.left fun ⟨_, _, h, _⟩ => (h rfl).elim⟩
    have h5 := ha'.eval_eq c.re c.im z (hS₁.trans_lt hc)
    rw [one_mul, show exp (-(F.short.rotation 0 * c.im * I)) * z = x by
      rw [hz, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]] at h5
    change (c.re, T' (c.im, z)) ∈ X ↔ _
    rw [h4, ← mul_eq_zero_iff_left (exp_ne_zero (-(n * F.short.rotation 0 * c.im * I))), ← h5,
      sheetPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    exact exists_congr fun j => by simp [sub_eq_zero]
  · refine fun h => (hS c.re hc.le).1.1 _ ⟨_, ?_, rfl⟩ h
    change ‖exp (F.short.rotation 0 * (-c).im * I) * x‖ < F.short.radius
    rw [LinearTube.norm_exp_mul_snd _ (-c, x)]
    change ‖x‖ < _
    linarith

end

end SeibergWitten.HeegaardPlug
