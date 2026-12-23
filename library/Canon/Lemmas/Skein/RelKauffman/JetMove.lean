/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.CoreMove

/-!
# Moving a gated family onto prescribed bands

A gated family of bands can be moved onto thin bands along any prescribed germs, without
changing the isotopy class of the cut, as soon as the cores and the fields of the two families
along their cores are joined by a path of embedded cores and of fields transverse to them.

The path of germs is `Skein.RelKauffmanCylinder.jetGerm`: the segment between the two germs,
corrected to first order across the band so that its core and its field along the core are the
prescribed ones.

## Main definitions

* `Skein.RelKauffmanCylinder.jetGerm`: the germ between two germs of band with a prescribed
  core and a prescribed field along it.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_jets`: a gated family can be moved
  onto thin bands along prescribed germs, along a path of cores and fields.
* `Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_fields`: the case of fixed cores, in
  which the bands are turned about their cores.
-/

open scoped Manifold ContDiff Topology

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### The germ between two germs with a prescribed core and field -/

/-- The germ at the time `u` between the germs of band `F` and `G`, with the core `c` and the
field `V`: the point at the fraction `u` of the segment from `F` to `G`, corrected to first
order across the band so that the core is `c` and the derivative across the band at the core
is `V`. -/
def jetGerm (F G : ℝ × ℝ → E3) (u : ℝ) (c V : ℝ → E3) (p : ℝ × ℝ) : E3 :=
  F p + u • (G p - F p) + (c p.1 - (F (p.1, 0) + u • (G (p.1, 0) - F (p.1, 0)))) +
    p.2 • (V p.1 - (coreField F p.1 + u • (coreField G p.1 - coreField F p.1)))

/-- The core of the germ is the prescribed core. -/
theorem jetGerm_core (F G : ℝ × ℝ → E3) (u : ℝ) (c V : ℝ → E3) (s : ℝ) :
    jetGerm F G u c V (s, 0) = c s := by
  simp [jetGerm]

/-- At the time `0`, with the core and the field of the first germ, the germ is the first
germ. -/
theorem jetGerm_zero (F G : ℝ × ℝ → E3) {c V : ℝ → E3} {s : ℝ} (hc : c s = F (s, 0))
    (hV : V s = coreField F s) (τ : ℝ) : jetGerm F G 0 c V (s, τ) = F (s, τ) := by
  simp [jetGerm, hc, hV]

/-- At the time `1`, with the core and the field of the second germ, the germ is the second
germ. -/
theorem jetGerm_one (F G : ℝ × ℝ → E3) {c V : ℝ → E3} {s : ℝ} (hc : c s = G (s, 0))
    (hV : V s = coreField G s) (τ : ℝ) : jetGerm F G 1 c V (s, τ) = G (s, τ) := by
  simp [jetGerm, hc, hV]

/-- Where the two germs agree across the band, with the same field, and the core and the field
are theirs, the germ is not moved. -/
theorem jetGerm_of_eq (F : ℝ × ℝ → E3) {G : ℝ × ℝ → E3} (u : ℝ) {c V : ℝ → E3} {s τ : ℝ}
    (hG : G (s, τ) = F (s, τ)) (hG0 : G (s, 0) = F (s, 0))
    (hGV : coreField G s = coreField F s) (hc : c s = F (s, 0)) (hV : V s = coreField F s) :
    jetGerm F G u c V (s, τ) = F (s, τ) := by
  simp [jetGerm, hG, hG0, hGV, hc, hV]

/-- The germ between periodic germs, with a periodic core and a periodic field, is periodic. -/
theorem jetGerm_add_one {F G : ℝ × ℝ → E3} (hF : ∀ s τ, F (s + 1, τ) = F (s, τ))
    (hG : ∀ s τ, G (s + 1, τ) = G (s, τ)) (u : ℝ) {c V : ℝ → E3} (hc : ∀ s, c (s + 1) = c s)
    (hV : ∀ s, V (s + 1) = V s) (s τ : ℝ) :
    jetGerm F G u c V (s + 1, τ) = jetGerm F G u c V (s, τ) := by
  have e1 := coreField_add_intCast hF s 1
  have e2 := coreField_add_intCast hG s 1
  rw [Int.cast_one] at e1 e2
  simp only [jetGerm, hF, hG, hc, hV, e1, e2]

/-- The germs between two smooth germs along smooth families of cores and fields are smooth,
jointly in the time and the point. -/
theorem contDiff_jetGerm {F G : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {c V : ℝ → ℝ → E3} (hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 q.2)
    (hV : ContDiff ℝ ∞ fun q : ℝ × ℝ => V q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => jetGerm F G q.1 (c q.1) (V q.1) q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := contDiff_fst.prodMk h1
  have hF0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F (q.2.1, 0) :=
    hF.comp (h1.prodMk contDiff_const)
  have hG0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G (q.2.1, 0) :=
    hG.comp (h1.prodMk contDiff_const)
  have hFp : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F q.2 := hF.comp contDiff_snd
  have hGp : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G q.2 := hG.comp contDiff_snd
  have hFV := (contDiff_coreField hF).comp h1
  have hGV := (contDiff_coreField hG).comp h1
  exact ((hFp.add (h0.smul (hGp.sub hFp))).add
    ((hc.comp h3).sub (hF0.add (h0.smul (hG0.sub hF0))))).add
    (h2.smul ((hV.comp h3).sub (hFV.add (h0.smul (hGV.sub hFV)))))

/-- The derivative of the germ across the band, at the core, is the prescribed field. -/
theorem hasDerivAt_jetGerm_snd {F G : ℝ × ℝ → E3} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (u : ℝ) (c V : ℝ → E3) (s : ℝ) :
    HasDerivAt (fun τ => jetGerm F G u c V (s, τ)) (V s) 0 := by
  have hf := hasDerivAt_coreField hF s
  have hg := hasDerivAt_coreField hG s
  have h1 : HasDerivAt
      (fun τ : ℝ => τ • (V s - (coreField F s + u • (coreField G s - coreField F s))))
      (V s - (coreField F s + u • (coreField G s - coreField F s))) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const
      (V s - (coreField F s + u • (coreField G s - coreField F s)))
  have h2 := ((hf.add ((hg.sub hf).const_smul u)).add_const
    (c s - (F (s, 0) + u • (G (s, 0) - F (s, 0))))).add h1
  exact h2.congr_deriv (by module)

/-- **The germ is immersed at its core** when the prescribed field is transverse to the
prescribed core. -/
theorem injective_fderiv_jetGerm {F G : ℝ × ℝ → E3} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) {u : ℝ} {c V : ℝ → E3} {s : ℝ} (hc : DifferentiableAt ℝ c s)
    (hP : DifferentiableAt ℝ (jetGerm F G u c V) (s, 0))
    (hind : ∀ x y : ℝ, x • deriv c s + y • V s = 0 → x = 0 ∧ y = 0) :
    Function.Injective (fderiv ℝ (jetGerm F G u c V) (s, 0)) := by
  have hX : HasDerivAt (fun σ => jetGerm F G u c V (σ, 0)) (deriv c s) s := by
    have e : (fun σ => jetGerm F G u c V (σ, 0)) = c :=
      funext fun σ => jetGerm_core F G u c V σ
    rw [e]
    exact hc.hasDerivAt
  exact injective_fderiv_of_partials_indep hP hX (hasDerivAt_jetGerm_snd hF hG u c V s) hind

/-- Two differentiable germs which agree across the band at a parameter of the core have the
same field there. -/
theorem coreField_eq_of_forall_abs_le {F G : ℝ × ℝ → E3} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) {s : ℝ} (h : ∀ a, |a| ≤ 1 → G (s, a) = F (s, a)) :
    coreField G s = coreField F s := by
  have hev : (fun τ => G (s, τ)) =ᶠ[𝓝 0] fun τ => F (s, τ) := by
    have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
    exact Filter.eventually_of_mem hmem fun a ha => h a (abs_le.2 ⟨ha.1.le, ha.2.le⟩)
  exact (hasDerivAt_coreField hG s).unique
    ((hasDerivAt_coreField hF s).congr_of_eventuallyEq hev)

/-! ### Moving a gated family along a path of cores and fields -/

/-- **A gated family can be moved onto thin bands along prescribed germs.**  Let `Ψ` be a
gated family and let `G i` be smooth germs of bands of period `1` which agree with `Ψ` over the
windows and the collar pieces.  Let `c u i` be curves and `V u i` fields of vectors along them,
of period `1`, smooth jointly in the time `u` and the parameter, which begin at the cores of
`Ψ` with the fields of `Ψ` across its bands, and end at the cores of `G` with the fields of
`G`, such that for every time in `[0, 1]`:

* over the windows and the collar pieces the curves and the fields are those of `Ψ`;
* the curves are embedded and pairwise disjoint, and the field is nowhere tangent to them;
* the curves have the transit pieces of a gated family, lie in the arena outside the windows
  and over the disc of radius `5/8` outside the extended windows.

Then for all small `w' > 0` there is a profile `π`, equal to `1` on the windows, to
`w' + (1 - w') * gateBump x` on the collar and transit pieces, and to `w'` elsewhere, such
that the bands `(s, t) ↦ G i (s, π i s * t)` are gated, with the same window data, and their
cut has the isotopy class of the cut of `Ψ`.

The germs `Skein.RelKauffmanCylinder.jetGerm` between `Ψ` and `G` have the cores `c u` and the
fields `V u`, so they are immersed at their cores; the thin bands are given by
`Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_germ_family`. -/
theorem IsGated.exists_cutClass_eq_of_jets (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {G : Fin k → ℝ × ℝ → E3} (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hGper : ∀ i s a, G i (s + 1, a) = G i (s, a))
    (hGwin : ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      G (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a))
    {c : ℝ → Fin k → ℝ → E3} (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hcper : ∀ u i s, c u i (s + 1) = c u i s) (hc0 : ∀ i s, c 0 i s = Ψ i (s, 0))
    (hc1 : ∀ i s, c 1 i s = G i (s, 0))
    (hcwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 →
      c u (iW l) (tW l + cW l * x) = Ψ (iW l) (tW l + cW l * x, 0))
    (hcinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', c u i s = c u j s' →
      i = j ∧ ∃ m : ℤ, s' = s + m)
    (hctr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (c u (iW l) (tW l + cW l * x)) = vertProj (σ l (x, 0)))
    (hcarena : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s → c u i s ∈ arena)
    (hcdisc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      c u i s 0 ^ 2 + c u i s 1 ^ 2 < (5 / 8) ^ 2)
    {V : ℝ → Fin k → ℝ → E3} (hV : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => V q.1 i q.2)
    (hVper : ∀ u i s, V u i (s + 1) = V u i s) (hV0 : ∀ i s, V 0 i s = coreField (Ψ i) s)
    (hV1 : ∀ i s, V 1 i s = coreField (G i) s)
    (hVwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 →
      V u (iW l) (tW l + cW l * x) = coreField (Ψ (iW l)) (tW l + cW l * x))
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s (x y : ℝ),
      x • deriv (c u i) s + y • V u i s = 0 → x = 0 ∧ y = 0) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w' : ℝ, 0 < w' → w' ≤ w₀ → ∃ π : Fin k → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (π i)) ∧ (∀ i s, π i (s + 1) = π i s) ∧
      (∀ i s, w' ≤ π i s ∧ π i s ≤ 1) ∧
      (∀ l x, -(1 / 8) ≤ x → x ≤ 9 / 8 →
        π (iW l) (tW l + cW l * x) = w' + (1 - w') * gateBump x) ∧
      (∀ i s, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → π i s = w') ∧
      ∃ hg₁ : IsGated σ (fun i (p : ℝ × ℝ) => G i (p.1, π i p.1 * p.2)) iW tW cW eW,
        hg.cutClass hσ = hg₁.cutClass hσ := by
  have hband := hg.band
  have hΨsm : ∀ i, ContDiff ℝ ∞ (Ψ i) := fun i => contMDiff_iff_contDiff.1 (hband.1 i)
  have hΨd : ∀ i, Differentiable ℝ (Ψ i) := fun i => (hΨsm i).differentiable (by simp)
  have hGd : ∀ i, Differentiable ℝ (G i) := fun i => (hG i).differentiable (by simp)
  have hΨper : ∀ i s τ, Ψ i (s + 1, τ) = Ψ i (s, τ) := hband.2.1
  have hcu : ∀ u i, ContDiff ℝ ∞ (c u i) := by
    intro u i
    have h1 : ContDiff ℝ ∞ fun s : ℝ => (u, s) := contDiff_const.prodMk contDiff_id
    exact (hc i).comp h1
  have hcud : ∀ u i, Differentiable ℝ (c u i) := fun u i => (hcu u i).differentiable (by simp)
  -- the family of germs
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → Fin k → ℝ × ℝ → E3,
      ∀ u i p, Φ u i p = jetGerm (Ψ i) (G i) u (c u i) (V u i) p :=
    ⟨fun u i p => jetGerm (Ψ i) (G i) u (c u i) (V u i) p, fun _ _ _ => rfl⟩
  have hΦfun : ∀ u i, Φ u i = jetGerm (Ψ i) (G i) u (c u i) (V u i) :=
    fun u i => funext (hΦdef u i)
  have hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2 := by
    intro i
    have e : (fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2) =
        fun q : ℝ × ℝ × ℝ => jetGerm (Ψ i) (G i) q.1 (c q.1 i) (V q.1 i) q.2 :=
      funext fun q => hΦdef _ _ _
    rw [e]
    exact contDiff_jetGerm (hΨsm i) (hG i) (c := fun u s => c u i s)
      (V := fun u s => V u i s) (hc i) (hV i)
  have hΦd : ∀ u i, Differentiable ℝ (Φ u i) := by
    intro u i
    have h2 : Differentiable ℝ fun p : ℝ × ℝ => (u, p) :=
      (differentiable_const u).prodMk differentiable_id
    exact ((hΦ i).differentiable (by simp)).comp h2
  have hperΦ : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a) := fun u i s a => by
    rw [hΦdef, hΦdef, jetGerm_add_one (hΨper i) (hGper i) u (hcper u i) (hVper u i)]
  have hcoreΦ : ∀ u i s, Φ u i (s, 0) = c u i s := fun u i s => by
    rw [hΦdef, jetGerm_core]
  have hwinΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      Φ u (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a) := by
    intro u hu l x a hx hx' ha
    rw [hΦdef]
    exact jetGerm_of_eq _ u (hGwin l x a hx hx' ha) (hGwin l x 0 hx hx' (by simp))
      (coreField_eq_of_forall_abs_le (hΨd _) (hGd _) fun b hb => hGwin l x b hx hx' hb)
      (hcwin u hu l x hx hx') (hVwin u hu l x hx hx')
  have himmΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Function.Injective (fderiv ℝ (Φ u i) (s, 0)) := by
    intro u hu i s
    have hP := hΦd u i (s, 0)
    rw [hΦfun] at hP ⊢
    exact injective_fderiv_jetGerm (hΨd i) (hGd i) (hcud u i s) hP (hind u hu i s)
  have hinjΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', Φ u i (s, 0) = Φ u j (s', 0) →
      i = j ∧ ∃ m : ℤ, s' = s + m := by
    intro u hu i j s s' heq
    rw [hcoreΦ, hcoreΦ] at heq
    exact hcinj u hu i j s s' heq
  have htrΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (Φ u (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)) := by
    intro u hu l x hx
    rw [hcoreΦ]
    exact hctr u hu l x hx
  have harenaΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s →
      Φ u i (s, 0) ∈ arena := by
    intro u hu i s hw
    rw [hcoreΦ]
    exact hcarena u hu i s hw
  have hdiskΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (5 / 8) ^ 2 := by
    intro u hu i s hw
    rw [hcoreΦ]
    exact hcdisc u hu i s hw
  have h0Φ : ∀ i s a, |a| ≤ 1 → Φ 0 i (s, a) = Ψ i (s, a) := by
    intro i s a _
    rw [hΦdef, jetGerm_zero _ _ (hc0 i s) (hV0 i s)]
  have h1Φ : Φ 1 = G := by
    funext i p
    rw [hΦdef, jetGerm_one _ _ (hc1 i p.1) (hV1 i p.1)]
  have hmaster := hg.exists_cutClass_eq_of_germ_family hθ hσ hΦ hperΦ hwinΦ himmΦ hinjΦ htrΦ
    harenaΦ hdiskΦ h0Φ
  rw [h1Φ] at hmaster
  exact hmaster

/-- **The bands of a gated family can be turned about their cores.**  Let `Ψ` be a
gated family and let `G i` be smooth germs of bands of period `1` with the cores of `Ψ`, which
agree with `Ψ` over the windows and the collar pieces.  Let `V u i` be fields of vectors along
the cores, of period `1`, smooth jointly in the time `u` and the parameter, nowhere tangent to
the cores for the times in `[0, 1]`, which begin at the fields of `Ψ` across its bands, end at
the fields of `G`, and are the fields of `Ψ` over the windows and the collar pieces.  Then for
all small `w' > 0` the thin bands `(s, t) ↦ G i (s, π i s * t)`, with the profile `π` of
`Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_jets`, are gated, with the same window
data, and their cut has the isotopy class of the cut of `Ψ`. -/
theorem IsGated.exists_cutClass_eq_of_fields (hθ : IsStdAngles θ w)
    (hσ : IsOuterStrips θ w σ) {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k}
    {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) {G : Fin k → ℝ × ℝ → E3}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hGper : ∀ i s a, G i (s + 1, a) = G i (s, a))
    (hGcore : ∀ i s, G i (s, 0) = Ψ i (s, 0))
    (hGwin : ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      G (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a))
    {V : ℝ → Fin k → ℝ → E3} (hV : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => V q.1 i q.2)
    (hVper : ∀ u i s, V u i (s + 1) = V u i s) (hV0 : ∀ i s, V 0 i s = coreField (Ψ i) s)
    (hV1 : ∀ i s, V 1 i s = coreField (G i) s)
    (hVwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 →
      V u (iW l) (tW l + cW l * x) = coreField (Ψ (iW l)) (tW l + cW l * x))
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s (x y : ℝ),
      x • coreVel (Ψ i) s + y • V u i s = 0 → x = 0 ∧ y = 0) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w' : ℝ, 0 < w' → w' ≤ w₀ → ∃ π : Fin k → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (π i)) ∧ (∀ i s, π i (s + 1) = π i s) ∧
      (∀ i s, w' ≤ π i s ∧ π i s ≤ 1) ∧
      (∀ l x, -(1 / 8) ≤ x → x ≤ 9 / 8 →
        π (iW l) (tW l + cW l * x) = w' + (1 - w') * gateBump x) ∧
      (∀ i s, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → π i s = w') ∧
      ∃ hg₁ : IsGated σ (fun i (p : ℝ × ℝ) => G i (p.1, π i p.1 * p.2)) iW tW cW eW,
        hg.cutClass hσ = hg₁.cutClass hσ := by
  have hband := hg.band
  have hΨsm : ∀ i, ContDiff ℝ ∞ (Ψ i) := fun i => contMDiff_iff_contDiff.1 (hband.1 i)
  have hΨd : ∀ i, Differentiable ℝ (Ψ i) := fun i => (hΨsm i).differentiable (by simp)
  refine hg.exists_cutClass_eq_of_jets hθ hσ hG hGper hGwin (c := fun _ i s => Ψ i (s, 0))
    (fun i => (hΨsm i).comp (contDiff_snd.prodMk contDiff_const))
    (fun _ i s => hband.2.1 i s 0) (fun _ _ => rfl) (fun i s => (hGcore i s).symm)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ i j s s' heq => ?_) (fun _ _ l x hx => hg.transit l x hx)
    (fun _ _ i s hs => hg.inner i s 0 (by simp) hs) (fun _ _ i s hs => hg.core i s hs)
    hV hVper hV0 hV1 hVwin (fun u hu i s x y hxy => hind u hu i s x y ?_)
  · obtain ⟨hij, -, hm⟩ := hband.2.2.2.1 i j s 0 s' 0 (by simp) (by simp) heq
    exact ⟨hij, hm⟩
  · rwa [(hasDerivAt_coreVel (hΨd i) s).deriv] at hxy

end RelKauffmanCylinder

end Skein
