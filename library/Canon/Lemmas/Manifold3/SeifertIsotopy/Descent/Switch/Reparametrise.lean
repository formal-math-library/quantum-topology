/-
Seifert blocks from a change of the coordinates of the pants.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold3.Brieskorn.SeifertBlocks
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Blocks

/-!
# New coordinates on Seifert blocks

A change of the coordinates of the pants times the circle that near each end is linear in the
coordinates of one of the solid tori gives Seifert blocks of the same manifold, whose solid tori
are near the cores those of the given blocks, permuted.

## Main results

* `Manifold3.SeifertBlocks.exists_reparametrised`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The point of the pants times the circle that is glued to the point `(t, u + θ I)` of the
logarithmic coordinates of the `i`th solid torus by the rows `(α, a)` and `(β, b)`. -/
def gluePoint (α a β b : ℤ) (i : Fin 3) (x : ℝ × ℂ) : ℝ × ℂ :=
  (α * x.2.im + a * x.1, ring i x.2.re (β * x.2.im + b * x.1))

theorem gluePoint_mem (α a β b : ℤ) (i : Fin 3) (x : ℝ × ℂ) :
    (gluePoint α a β b i x).2 ∈ domain :=
  ring_mem_domain _ _ _

/-- The circles around the ends are smooth in both variables. -/
theorem contDiff_ring (i : Fin 3) : ContDiff ℝ ∞ fun q : ℝ × ℝ => ring i q.1 q.2 := by
  have h0 : ∀ u : ℝ, (1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2) ≠ 0 := fun u => by positivity
  have h1 : ∀ u : ℝ, (1 + 7 * Real.exp u ^ 2) ≠ 0 := fun u => by positivity
  have hout : ContDiff ℝ ∞ outerRadius :=
    contDiff_const.mul (((contDiff_const.add (Real.contDiff_exp.pow 2)).div
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.pow 2))) h1).sqrt h0)
  have hin : ContDiff ℝ ∞ innerRadius :=
    Real.contDiff_exp.div (contDiff_const.mul ((contDiff_const.mul
      (contDiff_const.add (Real.contDiff_exp.pow 2))).sqrt fun u => by positivity))
      fun u => by positivity
  have hoc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (outerRadius q.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hout.comp contDiff_fst)
  have hic : ContDiff ℝ ∞ fun q : ℝ × ℝ => (innerRadius q.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hin.comp contDiff_fst)
  have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  revert i
  simp only [ring, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val, and_true]
  exact ⟨hoc.mul (hχ.mul contDiff_const).cexp, hic.mul (hχ.neg.mul contDiff_const).cexp,
    contDiff_const.add (hic.mul (hχ.neg.mul contDiff_const).cexp)⟩

/-- The circles around the ends have an injective differential. -/
theorem exists_hasFDerivAt_ring (i : Fin 3) (u χ : ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ, Injective L ∧ HasFDerivAt (fun q : ℝ × ℝ => ring i q.1 q.2) L (u, χ) := by
  obtain ⟨dR, hdR, hR⟩ := exists_hasDerivAt_outerRadius u
  have hρ := hasDerivAt_innerRadius u
  have hρ0 := (innerRadius_mem u).1
  have hρ' : innerRadius u / (1 + Real.exp u ^ 2) ≠ 0 := by positivity
  revert i
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    and_true]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_polar (c := 0) (χ := χ) hR hdR.ne
      (show outerRadius u ≠ 0 by linarith [(outerRadius_mem u).1]) one_ne_zero
    exact ⟨L, hL, by simpa [ring] using hL'⟩
  · obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_polar (c := 0) (χ := χ) hρ hρ' hρ0.ne'
      (neg_ne_zero.2 one_ne_zero)
    exact ⟨L, hL, by simpa [ring] using hL'⟩
  · obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_polar (c := ((3 / 4 : ℝ) : ℂ)) (χ := χ) hρ hρ'
      hρ0.ne' (neg_ne_zero.2 one_ne_zero)
    exact ⟨L, hL, by simpa [ring] using hL'⟩

theorem contDiff_gluePoint (α a β b : ℤ) (i : Fin 3) :
    ContDiff ℝ ∞ (gluePoint α a β b i) := by
  have hre : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hlin : ∀ p q : ℤ, ContDiff ℝ ∞ fun x : ℝ × ℂ => (p : ℝ) * x.2.im + q * x.1 := fun p q =>
    (contDiff_const.mul him).add (contDiff_const.mul contDiff_fst)
  have h := (contDiff_ring i).comp
    (f := fun x : ℝ × ℂ => (x.2.re, (β : ℝ) * x.2.im + b * x.1)) (hre.prodMk (hlin β b))
  simp only [comp_def] at h
  unfold gluePoint
  exact (hlin α a).prodMk h

/-- The gluing has an invertible differential where the rows are independent. -/
theorem bijective_fderiv_gluePoint {α a β b : ℤ} (h : α * b - β * a = 1) (i : Fin 3)
    (x : ℝ × ℂ) : Bijective (fderiv ℝ (gluePoint α a β b i) x) := by
  let re' : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let row : ℤ → ℤ → (ℝ × ℂ →L[ℝ] ℝ) := fun p q =>
    (p : ℝ) • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
      (q : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_ring i x.2.re ((β : ℝ) * x.2.im + b * x.1)
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => (α : ℝ) * y.2.im + a * y.1) (row α a) x :=
    (row α a).hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => (y.2.re, (β : ℝ) * y.2.im + b * y.1))
      (re'.prod (row β b)) x := (re'.prod (row β b)).hasFDerivAt
  have h3 := HasFDerivAt.comp x (g := fun q : ℝ × ℝ => ring i q.1 q.2)
    (f := fun y : ℝ × ℂ => (y.2.re, (β : ℝ) * y.2.im + b * y.1)) hL' h2
  simp only [comp_def] at h3
  have hd : HasFDerivAt (gluePoint α a β b i) ((row α a).prod (L.comp (re'.prod (row β b)))) x := by
    unfold gluePoint
    exact h1.prodMk h3
  rw [hd.fderiv]
  refine (fun hinj => ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (_ : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap)).1 hinj⟩) ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨t, w⟩ := v
  simp only [re', row, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul, Prod.mk_eq_zero] at hv
  obtain ⟨hφ, hz⟩ := hv
  obtain ⟨hu, hχ⟩ := Prod.mk_eq_zero.1 ((injective_iff_map_eq_zero L).1 hL _ hz)
  have hd' : (α : ℝ) * b - β * a = 1 := by exact_mod_cast h
  have him0 : w.im = 0 := by linear_combination (b : ℝ) * hφ - (a : ℝ) * hχ - w.im * hd'
  have ht0 : t = 0 := by linear_combination -(β : ℝ) * hφ + (α : ℝ) * hχ - t * hd'
  exact Prod.ext ht0 (Complex.ext hu him0)

/-- The circles around the ends are periodic. -/
theorem ring_add_int (i : Fin 3) (u χ : ℝ) (k : ℤ) :
    ring i u (χ + k * (2 * π)) = ring i u χ := by
  have h : ∀ n : ℤ, Complex.exp (((χ + n * (2 * π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((χ : ℂ) * Complex.I) := fun n =>
    Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩
  have h' : Complex.exp (-((χ + k * (2 * π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(χ : ℂ) * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by push_cast; ring⟩
  fin_cases i <;> simp only [ring, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    h, h']

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The turned and shifted coordinates of a solid torus. -/
def turnShift (d c : ℝ) (x : ℝ × ℂ) : ℝ × ℂ :=
  (x.1 + d, x.2 * Complex.exp ((c : ℂ) * Complex.I))

theorem contDiff_turnShift (d c : ℝ) : ContDiff ℝ ∞ (turnShift d c) :=
  (contDiff_fst.add contDiff_const).prodMk (contDiff_snd.mul contDiff_const)

theorem preservesAt_turnShift (d c : ℝ) (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (turnShift d c) x := by
  set e := Complex.exp ((c : ℂ) * Complex.I) with he
  let T : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip e
  have hd : HasFDerivAt (turnShift d c) ((ContinuousLinearMap.id ℝ ℝ).prodMap T) x :=
    (hasFDerivAt_fst.add_const d).prodMk (T.hasFDerivAt.comp x hasFDerivAt_snd)
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  show 0 < LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (T : ℂ →ₗ[ℝ] ℂ))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  have hT : LinearMap.det (T : ℂ →ₗ[ℝ] ℂ) = Complex.normSq e := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [T, LinearMap.toMatrix_apply, Complex.normSq_apply]
  rw [hT]
  exact Complex.normSq_pos.2 (Complex.exp_ne_zero _)

/-- **New coordinates on Seifert blocks.** A bijective change `Γ` of the coordinates of the pants
times the circle, smooth with invertible differential up to the periods, positive somewhere, that
near the `i`th end is linear in the coordinates of the solid torus `e i`, gives blocks with the
pants `pants ∘ Γ`. -/
theorem exists_reparametrised {e : Fin 3 → Fin 3} (he : Bijective e) {α' a' : Fin 3 → ℤ}
    (hdet : ∀ i, α' i * b (e i) - β (e i) * a' i = 1) {Γ : ℝ × ℂ → ℝ × ℂ}
    (hbij : BijOn Γ (univ ×ˢ domain) (univ ×ˢ domain))
    (hper : ∀ φ, ∀ z ∈ domain, Γ (φ + 2 * π, z) = ((Γ (φ, z)).1 + 2 * π, (Γ (φ, z)).2))
    (hlift : ∀ p ∈ (univ : Set ℝ) ×ˢ domain, ∃ F : ℝ × ℂ → ℝ × ℂ, ContDiffAt ℝ ∞ F p ∧
      Bijective (fderiv ℝ F p) ∧
        ∀ᶠ q in 𝓝 p, (Γ q).2 = (F q).2 ∧ ∃ k : ℤ, (Γ q).1 = (F q).1 + k * (2 * π))
    {p₀ : ℝ × ℂ} (hp₀ : p₀ ∈ (univ : Set ℝ) ×ˢ domain) (hsmooth : ContDiffAt ℝ ∞ Γ p₀)
    (hpos : 0 < LinearMap.det (fderiv ℝ Γ p₀ : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)) {u₀ : ℝ} {c d : Fin 3 → ℝ}
    (hend : ∀ i (t u θ : ℝ), u ≤ u₀ → ∃ k : ℤ, Γ (gluePoint (α' i) (a' i) (β (e i)) (b (e i)) i
        (t, (u : ℂ) + (θ : ℂ) * Complex.I)) =
      ((gluePoint (α (e i)) (a (e i)) (β (e i)) (b (e i)) (e i)
          (t + d i, (u : ℂ) + ((θ + c i : ℝ) : ℂ) * Complex.I)).1 + k * (2 * π),
        (gluePoint (α (e i)) (a (e i)) (β (e i)) (b (e i)) (e i)
          (t + d i, (u : ℂ) + ((θ + c i : ℝ) : ℂ) * Complex.I)).2)) :
    ∃ B' : SeifertBlocks o α' (β ∘ e) a' (b ∘ e),
      (∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (Γ (φ, z))) ∧
      ∀ i t w, ‖w‖ ≤ Real.exp u₀ →
        B'.torus i (t, w) = B.torus (e i) (turnShift (d i) (c i) (t, w)) := by
  classical
  set pants' : ℝ × ℂ → M := fun p => B.pants (Γ p) with hp'
  set G : Fin 3 → ℝ × ℂ → ℝ × ℂ := fun i => gluePoint (α' i) (a' i) (β (e i)) (b (e i)) i with hG
  set torus' : Fin 3 → ℝ × ℂ → M := fun i x =>
    if x.2 = 0 then B.torus (e i) (x.1 + d i, 0) else pants' (G i (x.1, Complex.log x.2)) with ht'
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ domain) := isOpen_univ.prod isOpen_domain
  have hm : ∀ {p}, p.2 ∈ domain → p ∈ (univ : Set ℝ) ×ˢ domain := fun h => ⟨mem_univ _, h⟩
  -- periods
  have hperk : ∀ φ, ∀ z ∈ domain, ∀ k : ℤ, Γ (φ + k * (2 * π), z) =
      ((Γ (φ, z)).1 + k * (2 * π), (Γ (φ, z)).2) := fun φ z hz k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [show φ + ((k : ℝ) + 1) * (2 * π) = φ + k * (2 * π) + 2 * π by ring, hper _ z hz, ih]
      simp only [Prod.mk.injEq, and_true]
      ring
    | pred k ih =>
      push_cast at ih ⊢
      have h := hper (φ + (-(k : ℝ) - 1) * (2 * π)) z hz
      rw [show φ + (-(k : ℝ) - 1) * (2 * π) + 2 * π = φ + -(k : ℝ) * (2 * π) by ring, ih,
        Prod.ext_iff] at h
      refine Prod.ext ?_ h.2.symm
      linear_combination -h.1
  have hpants_iff : ∀ φ φ' z z', z ∈ domain → z' ∈ domain →
      (pants' (φ, z) = pants' (φ', z') ↔ z = z' ∧ ∃ k : ℤ, φ - φ' = k * (2 * π)) := by
    intro φ φ' z z' hz hz'
    rw [hp', B.pants_eq_iff _ _ _ _ (hbij.mapsTo (hm hz)).2 (hbij.mapsTo (hm hz')).2]
    constructor
    · rintro ⟨h2, k, hk⟩
      have : Γ (φ, z) = Γ (φ' + k * (2 * π), z') := by
        rw [hperk φ' z' hz' k]
        exact Prod.ext (by dsimp only; linarith) h2
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (hbij.injOn (hm hz) (hm hz') this)
      exact ⟨rfl, k, by dsimp only at h1; linarith⟩
    · rintro ⟨rfl, k, hk⟩
      obtain rfl : φ = φ' + k * (2 * π) := by linarith
      rw [hperk φ' z hz k]
      exact ⟨rfl, k, by dsimp only; ring⟩
  -- the gluing in every logarithmic coordinate
  have hGper : ∀ i t (ζ : ℂ) (k : ℤ), pants' (G i (t, ζ + k * (2 * π * Complex.I))) =
      pants' (G i (t, ζ)) := fun i t ζ k => by
    refine (hpants_iff _ _ _ _ (gluePoint_mem (α' i) (a' i) _ _ i _)
      (gluePoint_mem (α' i) (a' i) _ _ i _)).2 ⟨?_, α' i * k, ?_⟩
    · simp only [gluePoint]
      rw [show (ζ + k * (2 * π * Complex.I)).re = ζ.re by simp,
        show (β (e i) : ℝ) * (ζ + k * (2 * π * Complex.I)).im + b (e i) * t =
          (β (e i) * ζ.im + b (e i) * t) + ((β (e i) * k : ℤ) : ℝ) * (2 * π) by simp; ring,
        ring_add_int]
    · simp
      ring
  have hexp : ∀ i t (ζ : ℂ), torus' i (t, Complex.exp ζ) = pants' (G i (t, ζ)) := fun i t ζ => by
    rw [ht']
    simp only [Complex.exp_ne_zero, if_false]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero ζ))
    rw [hk, hGper]
  have hnear : ∀ i t w, ‖w‖ ≤ Real.exp u₀ →
      torus' i (t, w) = B.torus (e i) (turnShift (d i) (c i) (t, w)) := fun i t w hw => by
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [torus', turnShift]
    obtain ⟨ζ, rfl⟩ : ∃ ζ, Complex.exp ζ = w := ⟨_, Complex.exp_log hw0⟩
    rw [Complex.norm_exp, Real.exp_le_exp] at hw
    obtain ⟨k, hk⟩ := hend i t ζ.re ζ.im hw
    rw [Complex.re_add_im] at hk
    rw [hexp, turnShift, ← Complex.exp_add,
      show ζ + (c i : ℂ) * Complex.I = (ζ.re : ℂ) + ((ζ.im + c i : ℝ) : ℂ) * Complex.I by
        conv_lhs => rw [← Complex.re_add_im ζ]
        push_cast; ring,
      B.torus_exp, hp']
    dsimp only [G]
    rw [hk, B.pants_add_int _ (gluePoint_mem ..)]
    simp [gluePoint]
  -- smoothness and orientation
  have hBat : ∀ {p : ℝ × ℂ}, p.2 ∈ domain →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.pants p := fun hp =>
    (B.contMDiffOn_pants.contMDiffAt (hopen.mem_nhds (hm hp))).mdifferentiableAt (by simp)
  have hpre : IsPreconnected ((univ : Set ℝ) ×ˢ domain) :=
    isPreconnected_univ.prod (isPreconnected_domain (β := fun _ => 1) fun _ => one_pos)
  have hlocal : ∀ p ∈ (univ : Set ℝ) ×ˢ domain,
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ pants' p ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) pants' p) := by
    intro p hp
    obtain ⟨F, hF, hF', hev⟩ := hlift p hp
    have hFp : (F p).2 ∈ domain := hev.self_of_nhds.1 ▸ (hbij.mapsTo hp).2
    have hev' : pants' =ᶠ[𝓝 p] B.pants ∘ F := by
      filter_upwards [hev, hopen.mem_nhds hp] with q hq hqd
      obtain ⟨h2, k, hk⟩ := hq
      exact (B.pants_eq_iff _ _ _ _ (hbij.mapsTo hqd).2 (h2 ▸ (hbij.mapsTo hqd).2)).2
        ⟨h2, k, by linarith⟩
    have hB := B.contMDiffOn_pants.contMDiffAt (hopen.mem_nhds (hm hFp))
    refine ⟨(hB.comp p hF.contMDiffAt).congr_of_eventuallyEq hev', ?_⟩
    rw [hev'.mfderiv_eq, mfderiv_comp p (hB.mdifferentiableAt (by simp))
      (hF.contMDiffAt.mdifferentiableAt (by simp))]
    refine (SurgeryData.bijective_mfderiv_of_preservesAt
      (B.preservesAt_pants _ (hm hFp))).comp ?_
    rw [mfderiv_eq_fderiv]
    exact hF'
  have hpsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ pants' (univ ×ˢ domain) := fun p hp =>
    (hlocal p hp).1.contMDiffWithinAt
  have hpor : ∀ p ∈ (univ : Set ℝ) ×ˢ domain,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o pants' p :=
    fun p hp => Manifold.Orientation.PreservesAt.of_isPreconnected hpre
      (fun y hy => (hlocal y hy).1.of_le (by simp)) (fun y hy => (hlocal y hy).2) hp₀
      ((B.preservesAt_pants _ (hbij.mapsTo hp₀)).comp
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hpos) (hBat (hbij.mapsTo hp₀).2)
        (hsmooth.differentiableAt (by simp)).mdifferentiableAt) hp
  -- away from the core
  let branch : ℂ → ℝ × ℂ → ℝ × ℂ := fun w₀ x => (x.1, Complex.log (x.2 / w₀) + Complex.log w₀)
  have haway : ∀ i (x : ℝ × ℂ), x.2 ≠ 0 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (torus' i) x ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (torus' i) x) := by
    intro i x hx
    set f := fun y => G i (branch x.2 y) with hf
    have hbr : ContDiffAt ℝ ∞ (branch x.2) x := contDiffAt_fst.prodMk
      (((Complex.contDiffAt_log (x := x.2 / x.2) (by simp [hx])).restrict_scalars ℝ).comp x
        (contDiffAt_snd.div_const _) |>.add contDiffAt_const)
    have hfd : ContDiffAt ℝ ∞ f x :=
      (contDiff_gluePoint _ _ _ _ i).contDiffAt.comp x hbr
    have hev : torus' i =ᶠ[𝓝 x] pants' ∘ f := by
      filter_upwards [continuous_snd.continuousAt.eventually_ne hx] with y hy
      have h : Complex.exp (Complex.log (y.2 / x.2) + Complex.log x.2) = y.2 := by
        rw [Complex.exp_add, Complex.exp_log (div_ne_zero hy hx), Complex.exp_log hx,
          div_mul_cancel₀ _ hx]
      calc torus' i y = torus' i (y.1, Complex.exp (Complex.log (y.2 / x.2) + Complex.log x.2)) := by
            rw [h]
        _ = _ := hexp i _ _
    have hp : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ pants' (f x) :=
      hpsmooth.contMDiffAt (hopen.mem_nhds (hm (gluePoint_mem ..)))
    refine ⟨(hp.comp x hfd.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq, mfderiv_comp x (hp.mdifferentiableAt (by simp))
      (hfd.contMDiffAt.mdifferentiableAt (by simp))]
    refine (SurgeryData.bijective_mfderiv_of_preservesAt
      (hpor _ (hm (gluePoint_mem ..)))).comp ?_
    rw [mfderiv_eq_fderiv]
    have hb := hbr.differentiableAt (by simp)
    have hG' := (contDiff_gluePoint (α' i) (a' i) (β (e i)) (b (e i)) i).differentiable (by simp)
      (branch x.2 x)
    rw [fderiv_fun_comp x hG' hb]
    refine (bijective_fderiv_gluePoint (hdet i) i _).comp ?_
    -- the branch has a left inverse
    have hleft : (fun y : ℝ × ℂ => (y.1, Complex.exp y.2)) ∘ branch x.2 =ᶠ[𝓝 x] id := by
      filter_upwards [continuous_snd.continuousAt.eventually_ne hx] with y hy
      refine Prod.ext rfl ?_
      show Complex.exp (Complex.log (y.2 / x.2) + Complex.log x.2) = y.2
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hy hx), Complex.exp_log hx,
        div_mul_cancel₀ _ hx]
    have hE : DifferentiableAt ℝ (fun y : ℝ × ℂ => (y.1, Complex.exp y.2)) (branch x.2 x) :=
      differentiableAt_fst.prodMk
        (((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).differentiable (by simp)).differentiableAt.comp _
          differentiableAt_snd)
    have hid := (fderiv_comp x hE hb).symm.trans hleft.fderiv_eq
    rw [fderiv_id] at hid
    have hinj : Injective (fderiv ℝ (branch x.2) x) :=
      LeftInverse.injective (g := fderiv ℝ (fun y : ℝ × ℂ => (y.1, Complex.exp y.2)) (branch x.2 x))
        fun v => congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ × ℂ => T v) hid
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (branch x.2) x).toLinearMap)).1 hinj⟩
  have hclose : ∀ i (x : ℝ × ℂ), x.2 = 0 →
      torus' i =ᶠ[𝓝 x] B.torus (e i) ∘ turnShift (d i) (c i) := fun i x hx => by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (show ‖x.2‖ < Real.exp u₀ by simp [hx, Real.exp_pos])] with y hy
    exact hnear i y.1 y.2 (le_of_lt hy)
  have hts : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (torus' i) := fun i x => by
    by_cases hx : x.2 = 0
    · exact (((B.contMDiff_torus (e i)).comp
        (contDiff_turnShift _ _).contMDiff) x).congr_of_eventuallyEq (hclose i x hx)
    · exact (haway i x hx).1
  have hcoreor : ∀ i (x : ℝ × ℂ), x.2 = 0 →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
        (torus' i) x := fun i x hx =>
    ((B.preserves_torus (e i) _).comp (preservesAt_turnShift _ _ _)
      ((B.contMDiff_torus (e i)).mdifferentiableAt (by simp))
      ((contDiff_turnShift _ _).differentiable (by simp) x).mdifferentiableAt).congr_of_eventuallyEq
      (hclose i x hx).symm
  refine ⟨{
    pants := pants'
    torus := torus'
    det := fun i => hdet i
    contMDiffOn_pants := hpsmooth
    preservesAt_pants := hpor
    pants_eq_iff := hpants_iff
    contMDiff_torus := hts
    preserves_torus := fun i x => ?_
    torus_eq_iff := ?_
    torus_exp := fun i t u θ => ?_
    torus_zero_ne := fun i t φ z hz => ?_
    cover := fun x => ?_ }, fun φ z _ => rfl, hnear⟩
  · refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hts i y).of_le (by simp)) (fun y _ => ?_) (mem_univ ((0 : ℝ), (0 : ℂ)))
      (hcoreor i _ rfl) (mem_univ x)
    by_cases hy : y.2 = 0
    · exact SurgeryData.bijective_mfderiv_of_preservesAt (hcoreor i y hy)
    · exact (haway i y hy).2
  · intro i j t t' w w'
    have hne : ∀ i t j (y : ℝ × ℂ), y.2 ≠ 0 → torus' i (t, 0) ≠ torus' j y := fun i t j y hy => by
      rw [ht']
      simp only [if_true, hy, if_false]
      exact B.torus_zero_ne _ _ _ _ (hbij.mapsTo (hm (gluePoint_mem ..))).2
    rcases eq_or_ne w 0 with rfl | hw <;> rcases eq_or_ne w' 0 with rfl | hw'
    · have h0 : ∀ i t, torus' i (t, 0) = B.torus (e i) (t + d i, 0) := fun i t => by simp [torus']
      rw [h0, h0, B.torus_eq_iff]
      constructor
      · rintro ⟨h, -, k, hk⟩
        obtain rfl := he.1 h
        exact ⟨rfl, rfl, k, by linarith⟩
      · rintro ⟨rfl, -, k, hk⟩
        exact ⟨rfl, rfl, k, by linarith⟩
    · exact iff_of_false (hne i t j _ hw') fun h => hw' h.2.1.symm
    · exact iff_of_false (hne j t' i _ hw).symm fun h => hw h.2.1
    · obtain ⟨ζ, rfl⟩ : ∃ ζ, Complex.exp ζ = w := ⟨_, Complex.exp_log hw⟩
      obtain ⟨ζ', rfl⟩ : ∃ ζ, Complex.exp ζ = w' := ⟨_, Complex.exp_log hw'⟩
      rw [hexp, hexp, hpants_iff _ _ _ _ (gluePoint_mem ..) (gluePoint_mem ..)]
      constructor
      · rintro ⟨hz, k, hk⟩
        obtain ⟨rfl, hre, l, hl⟩ := ring_eq_ring hz
        simp only [gluePoint] at hk
        have hd := congrArg (Int.cast : ℤ → ℝ) (hdet i)
        push_cast at hd
        refine ⟨rfl, Complex.exp_eq_exp_iff_exists_int.2 ⟨b (e i) * k - a' i * l,
          Complex.ext (by simpa using hre) ?_⟩, α' i * l - β (e i) * k, ?_⟩
        · simp
          linear_combination (b (e i) : ℝ) * hk - (a' i : ℝ) * hl - (ζ.im - ζ'.im) * hd
        · push_cast
          linear_combination (α' i : ℝ) * hl - (β (e i) : ℝ) * hk - (t - t') * hd
      · rintro ⟨rfl, hw2, k, hk⟩
        obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw2
        refine ⟨?_, α' i * n + a' i * k, ?_⟩
        · simp only [gluePoint]
          rw [show (ζ' + n * (2 * π * Complex.I)).re = ζ'.re by simp,
            show (β (e i) : ℝ) * (ζ' + n * (2 * π * Complex.I)).im + b (e i) * t =
              (β (e i) * ζ'.im + b (e i) * t') +
                ((β (e i) * n + b (e i) * k : ℤ) : ℝ) * (2 * π) by
              simp
              linear_combination (b (e i) : ℝ) * hk,
            ring_add_int]
        · simp only [gluePoint]
          simp
          linear_combination (a' i : ℝ) * hk
  · rw [hexp]
    simp [G, gluePoint]
  · simp only [torus', if_true]
    exact B.torus_zero_ne _ _ _ _ (hbij.mapsTo (hm hz)).2
  · rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨j, t, rfl⟩
    · obtain ⟨⟨φ', z'⟩, hq, hq'⟩ := hbij.surjOn (hm hz : (φ, z) ∈ _)
      exact Or.inl ⟨φ', z', hq.2, by rw [hp']; simp only [hq']⟩
    · obtain ⟨i, rfl⟩ := he.2 j
      exact Or.inr ⟨i, t - d i, by simp [torus']⟩

end Manifold3.SeifertBlocks

end
