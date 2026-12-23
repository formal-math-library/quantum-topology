/-
Contractibility of the loops of families of diffeomorphisms of gate surfaces.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Cut
import Canon.Lemmas.StableMappingClass.EarleEells.FixPoint
import Canon.Lemmas.StableMappingClass.DiscDiffeo.Contraction

/-!
# Loops of families on gate surfaces contract

Every loop of families of compactly supported diffeomorphisms of a finite separated gate surface
with one sheet is null-homotopic. This is the theorem of Earle and Eells for the surfaces with
boundary, proved after Gramain: by induction on the number of pairs of gates, with Smale's theorem
for the plane. A loop is made to fix the line of a pair by sliding the end of the line across it in
a lengthened surface, keeping this end fixed, and is then a loop of the cut surface.

## Main results

* `StableMappingClass.EarleEells.loopsContract_complex`: the plane.
* `StableMappingClass.EarleEells.GateData.loopsContract`: gate surfaces.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

/-- Loops of families of compactly supported diffeomorphisms of the plane contract. -/
theorem loopsContract_complex : Move.LoopsContract 𝓘(ℝ, ℂ) ℂ := by
  intro P _ _ _ _ f ⟨R₀, hR₀⟩
  obtain ⟨C, hC, hfC⟩ := f.exists_support
  obtain ⟨R, hR, hCR⟩ : ∃ R > 0, ∀ z ∈ C, ‖z‖ < R := by
    obtain ⟨M, hM⟩ := hC.isBounded.exists_norm_le
    exact ⟨|M| + 1, by positivity, fun z hz => by linarith [hM z hz, le_abs_self M]⟩
  have hφ : ∀ k : Move 𝓘(ℝ, ℂ) P ℂ, ContDiff ℝ ∞ k.toFun := fun k => by
    have h := k.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hs : ∀ (p : P), ∀ z : ℂ, R ≤ ‖z‖ → f.toFun (p, z) = z := fun p z hz =>
    hfC p z fun h => (hCR z h).not_ge hz
  have hinj : ∀ p z, Injective (fderiv ℝ (fun z => f.toFun (p, z)) z) := by
    intro p z
    have hd : ∀ (k : Move 𝓘(ℝ, ℂ) P ℂ) y, DifferentiableAt ℝ (fun z => k.toFun (p, z)) y :=
      fun k y => (((hφ k).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) y
    have hc := (hd f.symm (f.toFun (p, z))).hasFDerivAt.comp z (hd f z).hasFDerivAt
    have hid : HasFDerivAt ((fun y => f.symm.toFun (p, y)) ∘ fun y => f.toFun (p, y))
        (ContinuousLinearMap.id ℝ ℂ) z := by
      rw [show (fun y => f.symm.toFun (p, y)) ∘ (fun y => f.toFun (p, y)) = id from
        funext (f.left_inv p)]
      exact hasFDerivAt_id z
    intro v v' hv
    have h := ContinuousLinearMap.ext_iff.1 (hc.unique hid)
    rw [← show _ = v from h v, ← show _ = v' from h v']
    exact congrArg (fun t => fderiv ℝ (fun y => f.symm.toFun (p, y)) (f.toFun (p, z)) t) hv
  obtain ⟨Φ, hΦ, hbij, hΦinj, hΦs, hΦ0, hΦ1, hΦid⟩ :=
    DiscDiffeo.exists_contraction_disc hR (hφ f)
      (fun p => ⟨f.injective p, fun z => ⟨_, f.right_inv p z⟩⟩) hinj hs
  let Ψ : (ℝ × P) × ℂ → ℂ := fun a => Φ (a.1.1, a.1.2, a.2)
  have hΨ : ContDiff ℝ ∞ Ψ :=
    hΦ.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  set J := 𝓘(ℝ, ℝ × P).prod 𝓘(ℝ, ℂ)
  let G : (ℝ × P) × ℂ → (ℝ × P) × ℂ := fun a => (a.1, Ψ a)
  have hGd : ∀ a, IsLocalDiffeomorphAt J J ∞ G a := by
    rintro ⟨⟨t, p⟩, z⟩
    refine isLocalDiffeomorphAt_graph isOpen_univ hΨ.contDiffOn (mem_univ _) fun v v' hv => ?_
    have h : fderiv ℝ (fun z => Φ (t, p, z)) z =
        (fderiv ℝ Ψ ((t, p), z)).comp (ContinuousLinearMap.inr ℝ (ℝ × P) ℂ) :=
      (((hΨ.differentiable (by simp)) ((t, p), z)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right (t, p) z)).fderiv
    refine hΦinj t p z ?_
    rw [h]
    exact hv
  have hGinj : Injective G := fun a b h => by
    obtain ⟨h1, h2⟩ : a.1 = b.1 ∧ Ψ a = Ψ b := Prod.ext_iff.1 h
    refine Prod.ext h1 ((hbij a.1.1 a.1.2).1 ?_)
    change Φ (a.1.1, a.1.2, a.2) = Φ (a.1.1, a.1.2, b.2)
    rw [h1]
    rw [show Ψ b = Φ (b.1.1, b.1.2, b.2) from rfl, show Ψ a = Φ (a.1.1, a.1.2, a.2) from rfl,
      h1] at h2
    exact h2
  have hGsurj : Surjective G := fun a => by
    obtain ⟨z, hz⟩ := (hbij a.1.1 a.1.2).2 a.2
    exact ⟨(a.1, z), Prod.ext rfl hz⟩
  let inv : (ℝ × P) × ℂ → ℂ := fun a => (invFunOn G univ a).2
  have hinv : ∀ a, G (a.1, inv a) = a := fun a => by
    obtain ⟨b, rfl⟩ := hGsurj a
    simp only [inv, hGinj.injOn.leftInvOn_invFunOn (mem_univ b)]
    rfl
  have hinvs : ContMDiff J 𝓘(ℝ, ℂ) ∞ inv := fun a => by
    obtain ⟨b, rfl⟩ := hGsurj a
    exact contMDiffAt_snd.comp _ (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ
      hGinj.injOn (mem_univ b) (hGd b)).contMDiffAt
  have hΨs : ContMDiff J 𝓘(ℝ, ℂ) ∞ Ψ := fun a =>
    contMDiffAt_snd.comp a (hGd a).contMDiffAt
  refine ⟨⟨Ψ, inv, hΨs, hinvs,
    fun w z => congrArg Prod.snd (hGinj (a₁ := (w, inv (w, Ψ (w, z)))) (a₂ := (w, z))
      (hinv (w, Ψ (w, z)))),
    fun w z => congrArg Prod.snd (hinv (w, z)), Metric.closedBall 0 R, isCompact_closedBall _ _,
    fun w z hz => hΦs w.1 w.2 z ?_⟩, fun p z => hΦ0 0 le_rfl p z,
    fun p z => hΦ1 1 le_rfl p z, R₀, fun t p z hp => hΦid p (fun z => hR₀ p z hp) t z⟩
  rw [mem_closedBall_zero_iff, not_le] at hz
  exact hz.le

/-- A slide of the plane along the axis, supported in a strip, which carries `(a, d]` into
`(a, c]` at time one. -/
theorem exists_slide {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b) :
    ∃ (f : Move 𝓘(ℝ, ℂ) ℝ ℂ) (B : Set ℂ), IsCompact B ∧ B ⊆ {z | z.re ∈ Ioo a b} ∧
      (∀ s, ∀ z ∉ B, f.toFun (s, z) = z) ∧ (∀ z, f.toFun (0, z) = z) ∧
      f.toFun (1, (d : ℂ)) = c ∧
      ∀ x ∈ Ioc a d, ∃ y ∈ Ioc a c, f.toFun (1, (x : ℂ)) = y := by
  set l := (a + c) / 2
  set r := (d + b) / 2
  set ρ : ℝ → ℝ := fun x => Real.smoothTransition ((x - l) / (c - l)) *
    Real.smoothTransition ((r - x) / (r - d))
  set v : ℝ → ℝ := fun x => ρ x * (c - d)
  have hv : ContDiff ℝ ∞ v :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
      contDiff_const
  have hv0 : ∀ x ∉ Icc l r, v x = 0 := by
    intro x hx
    have h1 : 0 ≤ c - l := by simp only [l]; linarith
    have h2 : 0 ≤ r - d := by simp only [r]; linarith
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · simp [v, ρ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : x - l ≤ 0) h1)]
    · simp [v, ρ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : r - x ≤ 0) h2)]
  have hsupp : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := l) (b := r)) fun x hx => by_contra fun h => hx (hv0 x h)
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hv hsupp
  obtain ⟨K, C, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hv.of_le (by simp)) hsupp
  have hd1 : Θ 1 d = c := by
    have heq := ODE_solution_unique (v := fun _ => v) (fun _ => hK)
      (f := fun s => Θ s d) (g := fun s => d + s * (c - d)) (a := 0) (b := 1)
      (continuous_iff_continuousAt.2 fun s => (hd s d).continuousAt).continuousOn
      (fun s _ => (hd s d).hasDerivWithinAt) (by fun_prop)
      (fun s hs => by
        have hv1 : v (d + s * (c - d)) = c - d := by
          have h1 : 0 < c - l := by simp only [l]; linarith
          have h2 : 0 < r - d := by simp only [r]; linarith
          simp only [v, ρ]
          rw [Real.smoothTransition.one_of_one_le ((one_le_div h1).2 (by nlinarith [hs.1, hs.2])),
            Real.smoothTransition.one_of_one_le ((one_le_div h2).2 (by nlinarith [hs.1, hs.2])),
            one_mul, one_mul]
        rw [hv1]
        exact (((hasDerivAt_id s).mul_const (c - d)).const_add d).hasDerivWithinAt.congr_deriv
          (by ring))
      (by simp [h0])
    have := heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    simpa using this
  have hmono : StrictMono (Θ 1) := by
    have hc : Continuous (Θ 1) :=
      hΘ.continuous.comp (by fun_prop : Continuous fun x => ((1 : ℝ), x))
    have hinj : Injective (Θ 1) := LeftInverse.injective (g := Θ (-1)) fun x => by
      rw [← hadd, neg_add_cancel, h0]
    rcases hc.strictMono_of_inj hinj with h | h
    · exact h
    · have h1 := hfix 1 (r + 1) (hv0 _ fun h => by linarith [h.2])
      have h2 := hfix 1 (r + 2) (hv0 _ fun h => by linarith [h.2])
      have := h (show r + 1 < r + 2 by linarith)
      linarith
  have ha1 : Θ 1 a = a := hfix 1 a (hv0 _ fun h => by simp only [l] at h; linarith [h.1])
  set β : ℝ → ℝ := fun y => Real.smoothTransition (2 - 2 * y) * Real.smoothTransition (2 * y + 2)
  have hβ : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hβ0 : β 0 = 1 := by simp [β, Real.smoothTransition.one_of_one_le]
  have hsm : ∀ σ : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℂ => (⟨Θ (σ * q.1 * β q.2.im) q.2.re, q.2.im⟩ : ℂ)) := fun σ => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine (Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk ?_ ?_)).contMDiff
    · exact hΘ.comp (((contDiff_const.mul contDiff_fst).mul
        (hβ.comp (Complex.imCLM.contDiff.comp contDiff_snd))).prodMk
          (Complex.reCLM.contDiff.comp contDiff_snd))
    · exact Complex.imCLM.contDiff.comp contDiff_snd
  set B : Set ℂ := (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Icc l r ×ˢ Icc (-1) 1)
  have hB : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hfB : ∀ s, ∀ z ∉ B, (⟨Θ (1 * s * β z.im) z.re, z.im⟩ : ℂ) = z := by
    intro s z hz
    refine Complex.ext ?_ rfl
    change Θ (1 * s * β z.im) z.re = z.re
    by_cases h : z.re ∈ Icc l r
    · have hβz : β z.im = 0 := by
        have h2 : z.im < -1 ∨ 1 < z.im := by
          by_contra h3
          push Not at h3
          exact hz ⟨(z.re, z.im), ⟨h, h3⟩, rfl⟩
        rcases h2 with h3 | h3
        · simp [β, Real.smoothTransition.zero_of_nonpos (x := 2 * z.im + 2) (by linarith)]
        · simp [β, Real.smoothTransition.zero_of_nonpos (x := 2 - 2 * z.im) (by linarith)]
      rw [hβz, mul_zero, h0]
    · exact hfix _ _ (hv0 _ h)
  refine ⟨⟨fun q => ⟨Θ (1 * q.1 * β q.2.im) q.2.re, q.2.im⟩,
      fun q => ⟨Θ (-1 * q.1 * β q.2.im) q.2.re, q.2.im⟩, hsm 1, hsm (-1),
      fun s z => Complex.ext (by simp [← hadd, h0]) rfl,
      fun s z => Complex.ext (by simp [← hadd, h0]) rfl, B, hB, hfB⟩,
    B, hB, ?_, hfB, fun z => Complex.ext (by simp [h0]) rfl,
    Complex.ext (by simp [hβ0, hd1]) (by simp), fun x hx => ⟨Θ 1 x, ⟨?_, ?_⟩,
      Complex.ext (by simp [hβ0]) (by simp)⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨lt_of_lt_of_le (by simp only [l]; linarith) hp.1.1,
      lt_of_le_of_lt hp.1.2 (by simp only [r]; linarith)⟩
  · exact lt_of_eq_of_lt ha1.symm (hmono hx.1)
  · exact hd1 ▸ hmono.monotone hx.2

namespace GateData

/-- A point of a gate in the parametrisation of its strip. -/
theorem linePoint_eq_param (D : GateData) (g : D.Gate) (x : ℝ) :
    D.linePoint g x = D.param (Sum.inr g) x :=
  (D.gateMap_of_zero (z := (x : ℂ)) (by simp)).symm

/-- A gate surface without gates is diffeomorphic to the plane, so its loops contract. -/
theorem loopsContract_of_isEmpty (D : GateData) [Subsingleton D.Sheet] [Nonempty D.Sheet]
    [IsEmpty D.Gate] : Move.LoopsContract 𝓘(ℝ, ℂ) D.Point := by
  obtain ⟨j⟩ := ‹Nonempty D.Sheet›
  have hsrc : ∀ p : D.Point, p ∈ (D.chart (Sum.inl j)).source := fun p => by
    rcases D.exists_rep p with ⟨j', z, hz, rfl⟩ | ⟨g, -⟩
    · rw [Subsingleton.elim j' j]
      exact ⟨z, hz, rfl⟩
    · exact isEmptyElim g
  let c : D.Point → ℂ := D.chart (Sum.inl j)
  have hc : ∀ p, 0 < (c p).im := fun p => (D.chart (Sum.inl j)).map_source (hsrc p)
  have hcs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c := fun p =>
    (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (D.chart_mem_atlas _))).contMDiffAt
      ((D.chart (Sum.inl j)).open_source.mem_nhds (hsrc p))
  let e : D.Point ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun p => ⟨(c p).re, Real.log (c p).im⟩
      invFun := fun u => D.param (Sum.inl j) ⟨u.re, Real.exp u.im⟩
      left_inv := fun p => by
        simp only [Real.exp_log (hc p)]
        exact D.param_chart (hsrc p)
      right_inv := fun u => by
        simp only [c, D.chart_param (show (⟨u.re, Real.exp u.im⟩ : ℂ) ∈ D.dom (Sum.inl j) from
          Real.exp_pos u.im), Real.log_exp]
      contMDiff_toFun := fun p => by
        have h : ContDiffAt ℝ ∞ (fun u : ℂ => (⟨u.re, Real.log u.im⟩ : ℂ)) (c p) :=
          Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _
            (Complex.reCLM.contDiff.contDiffAt.prodMk
              ((Real.contDiffAt_log.2 (hc p).ne').comp _ Complex.imCLM.contDiff.contDiffAt))
        exact h.contMDiffAt.comp p (hcs p)
      contMDiff_invFun := (D.contMDiffOn_param (Sum.inl j)).comp_contMDiff
        (Complex.equivRealProdCLM.symm.contDiff.comp (Complex.reCLM.contDiff.prodMk
          (Real.contDiff_exp.comp Complex.imCLM.contDiff))).contMDiff
        fun u => Real.exp_pos u.im }
  exact loopsContract_complex.of_diffeomorph e

/-- One step of the induction: a loop becomes a loop of the cut surface. -/
theorem exists_homotopic_avoiding_line (D : GateData) [Subsingleton D.Sheet] [Nonempty D.Sheet]
    [Finite D.Gate] (hD : D.IsSeparated) (e : D.Gate) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P] (f : Move 𝓘(ℝ, ℂ) P D.Point)
    (hf : f.IsLoop) :
    ∃ f₂ : Move 𝓘(ℝ, ℂ) P D.Point, f.Homotopic f₂ ∧
      ∃ W, IsOpen W ∧ D.line e ⊆ W ∧ ∀ q, ∀ y ∈ W, f₂.toFun (q, y) = y := by
  obtain ⟨C, hC, hfC⟩ := f.exists_support
  obtain ⟨R, hR⟩ := hf
  -- the gap
  have hx : ∀ p ∈ C ∩ D.line e, p ∈ (D.chart (Sum.inr e)).source ∧
      D.lo e < (D.chart (Sum.inr e) p).re := by
    rintro _ ⟨-, x, hx, rfl⟩
    have hmem : (x : ℂ) ∈ D.dom (Sum.inr e) := by simpa [dom] using hx
    rw [D.linePoint_eq_param]
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    rw [D.chart_param hmem]
    exact hx.1
  have hδev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioc (D.lo e) (D.lo e + δ), D.linePoint e x ∉ C ∨
      x ∉ D.interval e := by
    rcases (C ∩ D.line e).eq_empty_or_nonempty with hem | hne
    · refine Eventually.of_forall fun δ x _ => ?_
      by_contra h
      push Not at h
      have hmem : D.linePoint e x ∈ C ∩ D.line e := ⟨h.1, x, h.2, rfl⟩
      rw [hem] at hmem
      exact hmem
    obtain ⟨p₀, hp₀, hmin⟩ := (hC.inter_right (D.isClosed_line e)).exists_isMinOn hne
      (Complex.continuous_re.comp_continuousOn
        ((D.chart (Sum.inr e)).continuousOn.mono fun p hp => (hx p hp).1))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (hx p₀ hp₀).2))] with δ hδ x hx'
    by_contra h
    push Not at h
    have hmem : (x : ℂ) ∈ D.dom (Sum.inr e) := by simpa [dom] using h.2
    have h1 : (D.chart (Sum.inr e) p₀).re ≤ x := by
      have := hmin (show D.linePoint e x ∈ C ∩ D.line e from ⟨h.1, x, h.2, rfl⟩)
      rwa [mem_ofPred_eq, comp_apply, comp_apply, D.linePoint_eq_param, D.chart_param hmem,
        Complex.ofReal_re] at this
    linarith [hx'.2, show δ < (D.chart (Sum.inr e) p₀).re - D.lo e from hδ]
  obtain ⟨δ, hδ, hδC⟩ := ((D.eventually_hasGap hD).and hδev).exists
  have hδ0 := hδ.pos
  have hlen := hδ.lt_length e
  -- the surfaces
  set L := D.lengthen e hδ
  have : Subsingleton L.Sheet := ‹Subsingleton D.Sheet›
  have : Nonempty L.Sheet := ‹Nonempty D.Sheet›
  have : Finite L.Gate := ‹Finite D.Gate›
  have : Subsingleton (D.split e hδ).Sheet := ‹Subsingleton D.Sheet›
  have : Finite (D.split e hδ).Gate := inferInstanceAs (Finite (D.Gate ⊕ Bool))
  set G := lengthenHom e hδ
  have hGinj : Injective G.toFun := G.injective_toFun fun a b h => h
  set FS := joinHom e hδ
  have hFSinj : Injective FS.toFun := FS.injective_toFun fun a b h => h
  have hLI : L.interval e = Ioo (D.lo e) (D.hi e + δ) := by
    simp [L, lengthen, interval, (D.mate_ne e).symm]
  -- the loop in the lengthened surface and the slide
  obtain ⟨fL, hfL, hfLout, hfLC⟩ := Move.exists_implant hGinj G.isLocalDiffeomorph_toFun f
  obtain ⟨σ₀, B, hB, hBI, hσ₀B, hσ₀0, hσ₀d, hσ₀line⟩ := exists_slide (a := D.lo e)
    (c := D.lo e + δ) (d := D.hi e) (b := D.hi e + δ) (by linarith) (by linarith) (by linarith)
  have hdom : L.dom (Sum.inr e) = {z | z.re ∈ Ioo (D.lo e) (D.hi e + δ)} := by
    rw [← hLI]
    rfl
  obtain ⟨σ, hσ, hσout⟩ := Move.exists_implantOn (L.isOpen_dom (Sum.inr e))
    (L.injOn_param (Sum.inr e)) (fun z hz => L.isLocalDiffeomorphAt_param hz) σ₀ hB
    (hdom ▸ hBI) hσ₀B
  have hσ0 : ∀ x, σ.toFun (0, x) = x := fun x => by
    by_cases hx : x ∈ L.param (Sum.inr e) '' L.dom (Sum.inr e)
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hσ 0 z hz, hσ₀0]
    · exact hσout 0 x fun h => hx (image_mono (hdom ▸ hBI) h)
  have hσline : ∀ x ∈ Ioc (D.lo e) (D.hi e), ∃ y ∈ Ioc (D.lo e) (D.lo e + δ),
      σ.toFun (1, L.linePoint e x) = G.toFun (D.linePoint e y) ∧ D.linePoint e y ∉ C := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hσ₀line x hx
    have hxI : (x : ℂ) ∈ L.dom (Sum.inr e) := by
      rw [hdom]
      simpa using ⟨hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
    have hyI : y ∈ D.interval e := ⟨hy.1, lt_of_le_of_lt hy.2 (by linarith)⟩
    refine ⟨y, hy, ?_, (hδC y hy).resolve_right fun h => h hyI⟩
    rw [L.linePoint_eq_param,
      hσ 1 _ hxI, hxy, G.toFun_linePoint hyI]
    change L.gateMap e y = _
    rw [L.gateMap_of_zero (by simp), Complex.ofReal_re]
    rfl
  have hCc : IsClosed (G.toFun '' C) :=
    (hC.image G.contMDiff_toFun.continuous).isClosed
  have hm : L.linePoint e (D.hi e) ∉ G.toFun '' C := by
    rintro ⟨y, -, hy⟩
    have hmI : D.hi e ∈ L.interval e := by
      rw [hLI]
      exact ⟨D.lo_lt_hi e, by linarith⟩
    rcases D.exists_rep y with ⟨j, z, hz, rfl⟩ | ⟨g, x, hx, rfl⟩
    · rw [G.toFun_sheetPoint hz] at hy
      exact L.linePoint_ne_sheetPoint hmI _ _ hy.symm
    · rw [G.toFun_linePoint hx, L.linePoint_eq_iff (G.interval_subset g hx) hmI] at hy
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change e = g at h1
        subst h1
        exact absurd h2 (ne_of_gt hx.2)
      · change e = D.mate g at h1
        have h3 : D.shift g - x ∈ D.interval (D.mate g) := D.shift_sub_mem hx
        rw [G.shift_onGate] at h2
        rw [← h1, ← h2] at h3
        exact absurd h3.2 (lt_irrefl _)
  let H := (σ.comap Prod.fst contDiff_fst).symm.mul
    ((fL.comap Prod.snd contDiff_snd).mul (σ.comap Prod.fst contDiff_fst))
  have hH : ∀ s q x, H.toFun ((s, q), x) = σ.invFun (s, fL.toFun (q, σ.toFun (s, x))) :=
    fun _ _ _ => rfl
  have hσi0 : ∀ x, σ.invFun ((0 : ℝ), x) = x := fun x => by
    conv_lhs => rw [← hσ0 x, σ.left_inv]
  have hH0 : ∀ q x, H.toFun ((0, q), x) = fL.toFun (q, x) := fun q x => by
    rw [hH, hσ0, hσi0]
  have hHR : ∀ t q x, R ≤ ‖q‖ → H.toFun ((t, q), x) = x := fun t q x hq => by
    have hq' : ∀ x, fL.toFun (q, x) = x := fun x => by
      by_cases h : x ∈ range G.toFun
      · obtain ⟨y, rfl⟩ := h
        rw [hfL, hR q y hq]
      · exact hfLout q x h
    rw [hH, hq', σ.left_inv]
  have hH1 : ∀ q, ∀ x ∈ (fun x => σ.toFun ((1 : ℝ), x)) ⁻¹' (G.toFun '' C)ᶜ,
      H.toFun ((1, q), x) = x := fun q x hx => by rw [hH, hfLC C hfC q _ hx, σ.left_inv]
  have hσ1c : Continuous fun x => σ.toFun ((1 : ℝ), x) :=
    σ.contMDiff_toFun.continuous.comp (continuous_const.prodMk continuous_id)
  have hσm : σ.toFun (1, L.linePoint e (D.hi e)) ∉ G.toFun '' C := by
    obtain ⟨y, -, hy, hyC⟩ := hσline (D.hi e) ⟨D.lo_lt_hi e, le_rfl⟩
    rw [hy]
    exact fun ⟨z, hz, e'⟩ => hyC (hGinj e' ▸ hz)
  -- fixing the old end of the line
  obtain ⟨K₁, hK0, hK1, hKR, W, hW, hmW, hKW⟩ := L.exists_fixing_point e (x₀ := D.hi e)
    (hLI ▸ ⟨D.lo_lt_hi e, by linarith⟩) H hHR
    ⟨(G.toFun '' C)ᶜ ∩ (fun x => σ.toFun ((1 : ℝ), x)) ⁻¹' (G.toFun '' C)ᶜ,
      (hCc.isOpen_compl.inter (hCc.isOpen_compl.preimage hσ1c)).mem_nhds ⟨hm, hσm⟩,
      fun q x hx => ⟨by rw [hH0, hfLC C hfC q x hx.1], hH1 q x hx.2⟩⟩
  -- restriction to the split surface
  obtain ⟨C₁, hC₁, hK₁C⟩ := K₁.exists_support
  obtain ⟨K₂, hK₂, -⟩ := Move.exists_restrict hFSinj FS.isLocalDiffeomorph_toFun K₁
    (hC₁.diff hW) (fun x hx => compl_point_subset_range e hδ fun h => hx.2 (by
      rw [mem_singleton_iff.1 h]
      exact hmW))
    (fun w x hx => by
      by_cases h : x ∈ W
      · exact hKW w x h
      · exact hK₁C w x fun h' => hx ⟨h', h⟩)
  let K := K₂.comap (fun w : ℝ × P => (1 - w.1, w.2))
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have hK : ∀ t q x, FS.toFun (K.toFun ((t, q), x)) = K₁.toFun ((1 - t, q), FS.toFun x) :=
    fun t q x => hK₂ _ x
  refine exists_homotopic_fixing_line (D := D.split e hδ) (splitHom e hδ) (fun g => rfl) e f
    ⟨R, hR⟩ K (R₀ := R) (fun t q x hq => hFSinj ?_) (fun q y => hFSinj ?_) ?_
  · rw [hK, hKR _ q _ hq]
  · rw [hK, sub_self, hK0, hH0, joinHom_splitHom, joinHom_splitHom, hfL]
  · refine ⟨FS.toFun ⁻¹' ((fun x => σ.toFun ((1 : ℝ), x)) ⁻¹' (G.toFun '' C)ᶜ),
      (hCc.isOpen_compl.preimage hσ1c).preimage FS.contMDiff_toFun.continuous, ?_,
      fun q x hx => hFSinj ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      change σ.toFun (1, FS.toFun ((D.split e hδ).linePoint (Sum.inl e) x)) ∉ G.toFun '' C
      rw [FS.toFun_linePoint (g := Sum.inl e) hx]
      obtain ⟨y, -, hy, hyC⟩ := hσline x ⟨hx.1, hx.2.le⟩
      rw [show FS.onGate (Sum.inl e) = e from rfl, hy]
      exact fun ⟨z, hz, e'⟩ => hyC (hGinj e' ▸ hz)
    · rw [hK, sub_zero, hK1, hH1 q _ hx]

/-- Loops of families on a finite separated gate surface with one sheet contract. -/
theorem loopsContract (D : GateData) [Finite D.Gate] [Subsingleton D.Sheet] [Nonempty D.Sheet]
    (hD : D.IsSeparated) : Move.LoopsContract 𝓘(ℝ, ℂ) D.Point := by
  induction hn : Nat.card D.Gate using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    subst hn
    rcases isEmpty_or_nonempty D.Gate with hG | ⟨⟨e⟩⟩
    · exact D.loopsContract_of_isEmpty
    intro P _ _ _ _ f hf
    obtain ⟨f₂, hff₂, W, hW, hWe, hf₂W⟩ := D.exists_homotopic_avoiding_line hD e f hf
    set E := D.erase e
    have : Subsingleton E.Sheet := ‹Subsingleton D.Sheet›
    have : Nonempty E.Sheet := ‹Nonempty D.Sheet›
    have : Finite E.Gate := inferInstanceAs (Finite {g : D.Gate // g ≠ e ∧ g ≠ D.mate e})
    set ι := D.eraseHom e
    have hιinj : Injective ι.toFun := ι.injective_toFun fun a b h => h
    obtain ⟨C, hC, hf₂C⟩ := f₂.exists_support
    obtain ⟨g, hg, -⟩ := Move.exists_restrict hιinj ι.isLocalDiffeomorph_toFun f₂ (hC.diff hW)
      (fun x hx => D.compl_line_subset_range e fun h => hx.2 (hWe h)) (fun q x hx => by
        by_cases h : x ∈ W
        · exact hf₂W q x h
        · exact hf₂C q x fun h' => hx ⟨h', h⟩)
    obtain ⟨R, hR⟩ := hff₂.isLoop_right
    have hlt : Nat.card E.Gate < Nat.card D.Gate :=
      Finite.card_subtype_lt (p := fun g => g ≠ e ∧ g ≠ D.mate e) (x := e) fun h => h.1 rfl
    obtain ⟨F, h0, h1, R', hF⟩ := ih _ hlt E (hD.erase e) rfl P g
      ⟨R, fun q y hq => hιinj (by rw [hg, hR q _ hq])⟩
    obtain ⟨F', hF', hF'out, -⟩ := Move.exists_implant hιinj ι.isLocalDiffeomorph_toFun F
    refine hff₂.trans ⟨F', fun q x => ?_, fun q x => ?_, R', fun t q x hq => ?_⟩ <;>
      by_cases hx : x ∈ range ι.toFun
    · obtain ⟨y, rfl⟩ := hx
      rw [hF', h0, hg]
    · rw [hF'out _ x hx]
      exact (hf₂W q x (hWe (by_contra fun h => hx (D.compl_line_subset_range e h)))).symm
    · obtain ⟨y, rfl⟩ := hx
      rw [hF', h1]
      rfl
    · exact hF'out _ x hx
    · obtain ⟨y, rfl⟩ := hx
      rw [hF', hF t q y hq]
    · exact hF'out _ x hx

end GateData

end StableMappingClass.EarleEells
