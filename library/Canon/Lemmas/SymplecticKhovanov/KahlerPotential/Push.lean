/-
Pushes of a Lagrangian submanifold by a Morse function, for the form of a Kähler potential.
-/
import Canon.Lemmas.KnotContact.ChordGrading.DegreeExists
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.MorseFunction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ShortTimes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SmallAngles
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Degrees
import Canon.Lemmas.SymplecticKhovanov.Potential.FloerDataExists

/-!
# Pushes by a Morse function, for a Kähler potential

The Hamiltonian flow of a function, for the form of a Kähler potential, moves a compact exact
Lagrangian submanifold.  If the function is a Morse function there, the image meets the submanifold
after a short time in the critical points, transversely, and the Maslov degree of such a point is
its index.

## Main results

* `KahlerPotential.IsKahlerPotential.eventually_eq_finrank`: degrees of planes that begin to turn.
* `KahlerPotential.IsCompactExactLagrangian.eventually_push`: the push by a Morse function.
-/

open EmbeddedKahler Module Set Filter Topology FurtherTheory.SymplecticKhovanov
open HigherBord SeidelSmith SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace KahlerPotential

/-- Hermitian spaces of equal dimension are isometric. -/
theorem exists_linearEquiv_of_core {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (h : finrank ℂ V = finrank ℂ E) :
    ∃ L : V ≃ₗ[ℂ] E, ∀ v w, ⟪L v, L w⟫_ℂ = c.inner v w := by
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := .ofCore c.toCore
  let L : V ≃ₗᵢ[ℂ] E := (stdOrthonormalBasis ℂ V).equiv (stdOrthonormalBasis ℂ E) (finCongr h)
  exact ⟨L.toLinearEquiv, L.inner_map_map⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {Φ : E → ℝ} {p : E}

/-- The Kähler metric at a point is the flat one in other coordinates. -/
theorem IsKahlerPotential.exists_continuousLinearEquiv (hΦ : IsKahlerPotential Φ) (p : E) :
    ∃ L : E ≃L[ℂ] E, ∀ v w, symplecticForm (L v) (L w) = kahlerForm Φ p v w := by
  obtain ⟨c, hc⟩ := hΦ.exists_core p
  obtain ⟨L, hL⟩ := exists_linearEquiv_of_core (E := E) c rfl
  exact ⟨L.toContinuousLinearEquiv, fun v w => by
    simpa [hc, symplecticForm] using congrArg Complex.im (hL v w)⟩

/-- In the coordinates in which the Kähler metric is flat the degree is the flat one. -/
theorem HasMaslovDegree.exists_flat {L : E ≃L[ℂ] E}
    (hL : ∀ v w, symplecticForm (L v) (L w) = kahlerForm Φ p v w) {Y : Set E} {y : E}
    {Λ₀ Λ₁ : Submodule ℝ E} {a b : ℝ} {k : ℤ} (h : HasMaslovDegree Y y Λ₀ a Λ₁ b k)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, kahlerForm Φ p v w = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, kahlerForm Φ p v w = 0) (ht : Λ₀ ⊓ Λ₁ = ⊥) {R : E →ₗ[ℝ] E}
    (hR : ∀ v, R v = L v) : ∃ (Y' : Set E) (y' : E),
      EmbeddedKahler.HasMaslovDegree Y' y' (Λ₀.map R) a (Λ₁.map R) b k := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨d, e, α, he, hs, hα, h₀, h₁, hk⟩ := h
  have he' : LinearIndependent ℂ fun j => L (e j) :=
    he.map' L.toLinearEquiv.toLinearMap L.toLinearEquiv.ker
  have hRi : Function.Injective R := fun v w h => L.injective (by rw [← hR, ← hR, h])
  have hm₀ : Λ₀.map R = Submodule.span ℝ (range fun j => L (e j)) := by
    rw [h₀, Submodule.map_span, ← range_comp]
    exact congrArg _ (congrArg range (funext fun j => hR _))
  have hm₁ : Λ₁.map R =
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • L (e j)) := by
    rw [h₁, Submodule.map_span, ← range_comp]
    exact congrArg _ (congrArg range (funext fun j => (hR _).trans (map_smul L _ _)))
  have hω : ∀ Λ : Submodule ℝ E, (∀ v ∈ Λ, ∀ w ∈ Λ, kahlerForm Φ p v w = 0) →
      ∀ v ∈ Λ.map R, ∀ w ∈ Λ.map R, (⟪v, w⟫_ℂ).im = 0 := by
    rintro Λ hΛ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hR, hR, ← hΛ v hv w hw, ← hL, symplecticForm]
  have he₂ := FurtherTheory.SymplecticKhovanov.linearIndependent_smul he' fun j =>
    Circle.coe_ne_zero (Circle.exp (Real.pi * α j))
  have ht' : Λ₀.map R ⊓ Λ₁.map R = ⊥ := by
    rw [← Submodule.map_inf R hRi, ht, Submodule.map_bot]
  set C := Submodule.span ℂ (range fun j => L (e j)) with hC
  have hmem : ∀ j, L (e j) ∈ C := fun j => Submodule.subset_span (mem_range_self j)
  obtain ⟨e', α', he₁, hs₁, hα₁, h₀', h₁'⟩ := exists_angles (d := d) (T := C)
    (by rw [finrank_span_eq_card he', Fintype.card_fin])
    (hm₀.trans_le (Submodule.span_le.2 (range_subset_iff.2 hmem)))
    (hm₁.trans_le (Submodule.span_le.2 (range_subset_iff.2 fun j => C.smul_mem _ (hmem j))))
    (by rw [hm₀, finrank_span_eq_card (he'.restrict_scalars' ℝ), Fintype.card_fin])
    (by rw [hm₁, finrank_span_eq_card (he₂.restrict_scalars' ℝ), Fintype.card_fin])
    (hω _ hω₀) (hω _ hω₁) ht'
  have hsum := sum_angles_eq he' he₁.linearIndependent hα hα₁ (hm₀.symm.trans h₀'.symm)
    (hm₁.symm.trans h₁'.symm)
  exact ⟨C, 0, d, e', α', he₁, hs₁ ▸ KnotContact.tangent_submodule C, hα₁,
    h₀'.symm, h₁'.symm, hsum ▸ hk⟩

/-- **The degree is the index.** -/
theorem IsKahlerPotential.eventually_eq_finrank (hΦ : IsKahlerPotential Φ)
    {A : ℝ → E →L[ℝ] E} {S : E →L[ℝ] E}
    (hA : ∀ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, ‖A t v - v - t • S v‖ ≤ ε * |t| * ‖v‖)
    {T P N : Submodule ℝ E} (hP : P ≤ T) (hN : N ≤ T)
    (hd : finrank ℝ P + finrank ℝ N = finrank ℝ T)
    (hT : ∀ v ∈ T, ∀ w ∈ T, kahlerForm Φ p v w = 0)
    (hPS : ∀ v ∈ P, v ≠ 0 → 0 < kahlerForm Φ p (S v) v)
    (hNS : ∀ v ∈ N, v ≠ 0 → kahlerForm Φ p (S v) v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (Y : Set E) (y : E) (Λ : Submodule ℝ E) (a b : ℝ) (k : ℤ),
      (∀ v ∈ T, A t v ∈ Λ) → (∀ v ∈ Λ, ∀ w ∈ Λ, kahlerForm Φ p v w = 0) → T ⊓ Λ = ⊥ →
        |b - a| < 1 / 2 → HasMaslovDegree Y y T a Λ b k → k = finrank ℝ N := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨L, hL⟩ := hΦ.exists_continuousLinearEquiv p
  let R : E ≃L[ℝ] E := L.restrictScalars ℝ
  have hR : ∀ v, R v = L v := fun _ => rfl
  have hfin : ∀ F : Submodule ℝ E, finrank ℝ (F.map (R : E →ₗ[ℝ] E)) = finrank ℝ F := fun F =>
    LinearEquiv.finrank_map_eq R.toLinearEquiv F
  have key := SymplecticKhovanov.eventually_eq_finrank
    (A := fun t => (R : E →L[ℝ] E) ∘L A t ∘L (R.symm : E →L[ℝ] E))
    (S := (R : E →L[ℝ] E) ∘L S ∘L (R.symm : E →L[ℝ] E)) (fun ε hε => ?_)
    (Submodule.map_mono (f := (R : E →ₗ[ℝ] E)) hP) (Submodule.map_mono hN) (by
      rw [hfin, hfin, hfin, hd]) ?_ ?_
  · filter_upwards [key] with t h Y y Λ a b k hΛ hω htr hab hk
    obtain ⟨Y', y', h'⟩ := hk.exists_flat hL hT hω htr (R := (R : E →ₗ[ℝ] E)) fun _ => rfl
    rw [← hfin N]
    refine h Y' y' _ a b k ?_ hab h'
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨A t v, hΛ v hv, by simp⟩
  · set C := ‖(R : E →L[ℝ] E)‖ * ‖(R.symm : E →L[ℝ] E)‖ with hC
    have hC0 : 0 ≤ C := by positivity
    filter_upwards [hA (ε / (C + 1)) (by positivity)] with t h v
    have h1 : ((R : E →L[ℝ] E) ∘L A t ∘L (R.symm : E →L[ℝ] E)) v - v -
        t • ((R : E →L[ℝ] E) ∘L S ∘L (R.symm : E →L[ℝ] E)) v =
        R (A t (R.symm v) - R.symm v - t • S (R.symm v)) := by simp
    rw [h1]
    calc ‖R (A t (R.symm v) - R.symm v - t • S (R.symm v))‖
        ≤ ‖(R : E →L[ℝ] E)‖ * (ε / (C + 1) * |t| * (‖(R.symm : E →L[ℝ] E)‖ * ‖v‖)) :=
          ((R : E →L[ℝ] E).le_opNorm _).trans (by
            gcongr
            exact (h _).trans (by gcongr; exact (R.symm : E →L[ℝ] E).le_opNorm v))
      _ = C / (C + 1) * (ε * |t| * ‖v‖) := by rw [hC]; ring
      _ ≤ 1 * (ε * |t| * ‖v‖) := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε * |t| * ‖v‖ := one_mul _
  · rintro _ ⟨v, hv, rfl⟩ h0
    have h1 := hPS v hv fun h => h0 (by rw [h, map_zero])
    rw [← hL] at h1
    simpa [hR, show R.symm (L v) = v from R.symm_apply_apply v] using h1
  · rintro _ ⟨v, hv, rfl⟩ h0
    have h1 := hNS v hv fun h => h0 (by rw [h, map_zero])
    rw [← hL] at h1
    simpa [hR, show R.symm (L v) = v from R.symm_apply_apply v] using h1

/-- One-forms that vanish at a point of a submanifold and on its tangent spaces have a derivative
there that vanishes on the tangent space. -/
theorem fderiv_apply_eq_zero_of_tangent {d : ℕ} {V : Set E}
    (hV : HigherBord.IsSubmanifold d V) (hp : p ∈ V) {B : E → E →L[ℝ] ℝ}
    (hB : DifferentiableAt ℝ B p) (h0 : B p = 0) (h : ∀ y ∈ V, ∀ w ∈ tangent V y, B y w = 0)
    {v w : E} (hv : v ∈ tangent V p) (hw : w ∈ tangent V p) : fderiv ℝ B p v w = 0 := by
  classical
  obtain ⟨e, he, hev⟩ := exists_frame_tangent hV ⟨p, hp⟩
  have key : ∀ v ∈ tangentConeAt ℝ V p, ∀ j, fderiv ℝ B p v (e ⟨p, hp⟩ j) = 0 := by
    intro v hv j
    obtain ⟨α, l, hl, c, q, hq0, hqV, hcq⟩ := exists_fun_of_mem_tangentConeAt hv
    let w : E → E := fun y => if hy : y ∈ V then e ⟨y, hy⟩ j else 0
    have hw : ContinuousWithinAt w V p := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ hp]
      refine ((continuous_apply j).continuousAt.comp he).congr (Eventually.of_forall fun y => ?_)
      simp [w]
    have hq : Tendsto (fun n => p + q n) l (𝓝[V] p) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hq0.const_add p, hqV⟩
    have h1 := (hB.hasFDerivAt.hasFDerivWithinAt (s := V)).lim hq0 hqV hcq
    have h2 := (isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ B p v, w p)).comp
      (h1.prodMk_nhds (hw.tendsto.comp hq))
    have h3 : w p = e ⟨p, hp⟩ j := by simp [w, hp]
    rw [← h3]
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    have h4 : ∀ᶠ y in 𝓝[V] p, B y (w y) = 0 := by
      rw [nhdsWithin_eq_map_subtype_coe hp, eventually_map]
      filter_upwards [hev] with y hy
      refine h y y.2 _ (hy.2 ▸ Submodule.subset_span ⟨j, ?_⟩)
      simp [w]
    filter_upwards [hq.eventually h4] with n hn
    simp [h0, hn]
  have h1 : ∀ w ∈ tangent V p, ∀ v ∈ tangentConeAt ℝ V p, fderiv ℝ B p v w = 0 := by
    intro w hw v hv
    rw [← hev.self_of_nhds.2] at hw
    exact (Submodule.span_le (p := LinearMap.ker (fderiv ℝ B p v : E →ₗ[ℝ] ℝ))).2
      (range_subset_iff.2 (key v hv)) hw
  exact (Submodule.span_le (p := LinearMap.ker ((fderiv ℝ B p).flip w : E →ₗ[ℝ] ℝ))).2
    (fun v hv => h1 w hw v hv) hv

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- A quadratic form with an index is not degenerate. -/
theorem eq_zero_of_hasIndex [NormedSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v)
    {T : Submodule ℝ E} {k : ℕ} (h : SymplecticKhovanov.HasIndex (fun v => B v v) T k) {v : E}
    (hv : v ∈ T) (h0 : ∀ w ∈ T, B v w = 0) : v = 0 := by
  obtain ⟨A, N, rfl, -, hA, hN⟩ := h
  obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 hv
  have h1 := h0 (a - n) (sub_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hn))
  simp only [map_add, map_sub, add_apply, hB n a] at h1
  have hA' : 0 ≤ B a a := by
    rcases eq_or_ne a 0 with rfl | h
    exacts [by simp, (hA a ha h).le]
  have hN' : B n n ≤ 0 := by
    rcases eq_or_ne n 0 with rfl | h
    exacts [by simp, (hN n hn h).le]
  have ha0 : a = 0 := by_contra fun h => by linarith [hA a ha h]
  have hn0 : n = 0 := by_contra fun h => by linarith [hN n hn h]
  rw [ha0, hn0, add_zero]

/-- **The push by a Morse function**, for a family of maps of the whole space. -/
theorem IsKahlerPotential.eventually_push_of_flow {d : ℕ} {Y V P : Set E} {f : E → ℝ} {i : E → ℕ}
    (hΦ : IsKahlerPotential Φ) (hf : IsMorseOn V f P i) (hVY : V ⊆ Y) (hV : IsSubmanifold d V)
    (hVc : IsCompact V) (hω : ∀ y ∈ V, ∀ v ∈ tangent V y, ∀ w ∈ tangent V y, kahlerForm Φ y v w = 0)
    {F : ℝ × E → E} (hF : ContDiff ℝ ∞ F) (hF0 : ∀ y, F (0, y) = y)
    (hFP : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, F (t, p) = p)
    (hX0 : ∀ p ∈ P, fderiv ℝ F (0, p) (1, 0) = 0)
    (hX : ∀ y ∈ V, ∀ w ∈ tangent Y y, kahlerForm Φ y (fderiv ℝ F (0, y) (1, 0)) w = fderiv ℝ f y w)
    (hFT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, tangent ((fun y => F (t, y)) '' V) p =
      (tangent V p).map (fderiv ℝ (fun y => F (t, y)) p : E →ₗ[ℝ] E))
    (hFω : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, ∀ v ∈ tangent ((fun y => F (t, y)) '' V) p,
      ∀ w ∈ tangent ((fun y => F (t, y)) '' V) p, kahlerForm Φ p v w = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), V ∩ (fun y => F (t, y)) '' V = P ∧
      (∀ p ∈ P, tangent V p ⊓ tangent ((fun y => F (t, y)) '' V) p = ⊥) ∧
      ∀ p ∈ P, ∀ (a b : ℝ) (k : ℤ), |b - a| < 1 / 2 →
        HasMaslovDegree Y p (tangent V p) a (tangent ((fun y => F (t, y)) '' V) p) b k →
          k = i p := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  set X : E → E := fun y => fderiv ℝ F (0, y) (1, 0) with hXdef
  have hXs : ContDiff ℝ ∞ X := ((hF.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  -- the derivative of the velocity and the second derivative of the function
  have hd := hf.contDiff.fderiv_right (m := ∞) (by simp)
  have hS : ∀ p ∈ P, ∀ v ∈ tangent V p, ∀ w ∈ tangent V p,
      kahlerForm Φ p (fderiv ℝ X p v) w = fderiv ℝ (fderiv ℝ f) p v w := by
    intro p hp v hv w hw
    let Ω : E → E →L[ℝ] E →L[ℝ] ℝ := fun y => fderiv ℝ (potentialOneForm Φ) y -
      (fderiv ℝ (potentialOneForm Φ) y).flip
    have hΩ : ∀ y v w, Ω y v w = kahlerForm Φ y v w := fun y v w =>
      (curl_potentialOneForm hΦ.contDiff).trans
        (kahlerForm_eq (contDiff_infty.1 hΦ.contDiff 2)).symm
    have hΩs : ContDiff ℝ ∞ Ω := by
      have h1 : ∀ v w, ContDiff ℝ ∞ fun y => fderiv ℝ (potentialOneForm Φ) y v w :=
        fun v w => (((contDiff_potentialOneForm hΦ.contDiff).fderiv_right (m := ∞)
          (by simp)).clm_apply contDiff_const).clm_apply contDiff_const
      exact contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w =>
        (h1 v w).sub (h1 w v)
    have h1 : HasFDerivAt (fun y => Ω y (X y) - fderiv ℝ f y) _ p :=
      ((hΩs.differentiable (by simp) p).hasFDerivAt.clm_apply
        (hXs.differentiable (by simp) p).hasFDerivAt).sub
        (hd.differentiable (by simp) p).hasFDerivAt
    have hXp : X p = 0 := hX0 p hp
    have h2 := fderiv_apply_eq_zero_of_tangent hV (hf.subset hp) h1.differentiableAt
      (by simp [hXp, hf.fderiv_eq_zero p hp]) (fun y hy w hw => ?_) hv hw
    · rw [h1.fderiv] at h2
      simpa [hXp, hΩ, sub_eq_zero] using h2
    · rw [sub_apply, hΩ, sub_eq_zero]
      exact hX y hy w (Submodule.span_mono (tangentConeAt_mono hVY) hw)
  have hXP : ∀ y ∈ V, X y ∈ tangent V y → y ∈ P := fun y hy h =>
    hf.mem_of_forall y hy fun v hv' => by
      have hv : v ∈ tangent V y := Submodule.subset_span hv'
      rw [← hX y hy v (Submodule.span_mono (tangentConeAt_mono hVY) hv)]
      exact hω y hy _ h v hv
  have hSP : ∀ p ∈ P, ∀ v ∈ tangent V p, fderiv ℝ X p v ∈ tangent V p → v = 0 :=
    fun p hp v hv h => eq_zero_of_hasIndex ((hf.contDiff.contDiffAt (x := p)).isSymmSndFDerivAt
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) (hf.hasIndex p hp) hv
      fun w hw => (hS p hp v hv w hw).symm.trans (hω p (hf.subset hp) _ h w hw)
  -- the family, moved so that it fixes a critical point for all times
  let T : E → ℝ × E → E := fun p q => F q - (F (q.1, p) - p)
  have hT : ∀ p, ContDiff ℝ ∞ (T p) := fun p =>
    hF.sub ((hF.comp (contDiff_fst.prodMk contDiff_const)).sub contDiff_const)
  have hT0 : ∀ p y, T p (0, y) = y := fun p y => by simp [T, hF0]
  have hTp : ∀ p t, T p (t, p) = p := fun p t => by simp [T]
  have hTd : ∀ p t, fderiv ℝ (fun y => T p (t, y)) p = fderiv ℝ (fun y => F (t, y)) p := fun p t =>
    fderiv_sub_const (F (t, p) - p)
  have hTX : ∀ p ∈ P, (fun y => fderiv ℝ (T p) (0, y) (1, 0)) = X := fun p hp => funext fun y => by
    have h1 : HasFDerivAt (T p) _ (0, y) := (hF.differentiable (by simp) (0, y)).hasFDerivAt.sub
      (((hF.differentiable (by simp) (0, p)).hasFDerivAt.comp ((0 : ℝ), y)
        (hasFDerivAt_fst.prodMk (hasFDerivAt_const p _))).sub_const p)
    rw [h1.fderiv]
    simp [hX0 p hp, hXdef]
  have hTF : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, T p (t, y) = F (t, y) := fun p hp t ht y => by
    simp [T, hFP p hp t ht]
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ V, t ∈ Ioc (0 : ℝ) 1 → y ∈ V → F (t, y) ∈ V → y ∈ P := by
    refine hVc.eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases hyP : y ∈ P
    · filter_upwards [eventually_eq_of_mem (hT y) (hT0 y) (hTp y) hV hy
        (by rw [hTX y hyP]; exact hSP y hyP)] with q h h1 h2 h3
      rwa [h h1.1.ne' h2 ((hTF y hyP q.1 (Ioc_subset_Icc_self h1) q.2).symm ▸ h3)]
    · filter_upwards [eventually_notMem hF hF0 hV hy fun h => hyP (hXP y hy h)] with q h h1 h2 h3
      exact absurd h3 (h h1.1.ne' h2)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ P, t ≠ 0 → ∀ v ∈ tangent V p,
      fderiv ℝ (fun y => F (t, y)) p v ∈ tangent V p → v = 0 :=
    hf.finite.eventually_all.2 fun p hp => by
      simpa only [hTd, hTX p hp] using eventually_eq_zero_of_mem (hT p) (hT0 p) (hTp p) hV
        (hf.subset hp) (by rw [hTX p hp]; exact hSP p hp)
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ (Y : Set E) (y : E) (Λ : Submodule ℝ E) (a b : ℝ)
      (k : ℤ), (∀ v ∈ tangent V p, fderiv ℝ (fun y => F (t, y)) p v ∈ Λ) →
        (∀ v ∈ Λ, ∀ w ∈ Λ, kahlerForm Φ p v w = 0) → tangent V p ⊓ Λ = ⊥ → |b - a| < 1 / 2 →
          HasMaslovDegree Y y (tangent V p) a Λ b k → k = i p := by
    refine hf.finite.eventually_all.2 fun p hp => ?_
    obtain ⟨A, N, hAN, hi, hA, hN⟩ := hf.hasIndex p hp
    rw [← tangent] at hAN
    rw [← hi]
    have hAT : A ≤ tangent V p := hAN ▸ le_sup_left
    have hNT : N ≤ tangent V p := hAN ▸ le_sup_right
    have hd : Disjoint A N := Submodule.disjoint_def.2 fun v hv hv' => by
      by_contra h
      exact (hA v hv h).not_gt (hN v hv' h)
    refine hΦ.eventually_eq_finrank (S := fderiv ℝ X p) (fun ε hε => ?_) hAT hNT ?_
      (hω p (hf.subset hp)) (fun v hv h => ?_) fun v hv h => ?_
    · simpa only [hTd, hTX p hp] using eventually_norm_fderiv_sub_le (hT p) (hT0 p) (hTp p) hε
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq A N
      rw [hd.eq_bot, finrank_bot, add_zero, hAN] at h1
      exact h1.symm
    · rw [hS p hp v (hAT hv) v (hAT hv)]
      exact hA v hv h
    · rw [hS p hp v (hNT hv) v (hNT hv)]
      exact hN v hv h
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, e3, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t e1 e2 e3 ht ht1
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1.le⟩
  have ht₀ := Ioc_subset_Icc_self ht'
  have htr : ∀ p ∈ P, tangent V p ⊓ tangent ((fun y => F (t, y)) '' V) p = ⊥ := fun p hp =>
    (Submodule.eq_bot_iff _).2 fun v ⟨hv, hv'⟩ => by
      rw [SetLike.mem_coe, hFT t ht₀ p hp] at hv'
      obtain ⟨u, hu, rfl⟩ := hv'
      rw [e2 p hp ht'.1.ne' u hu hv, map_zero]
  refine ⟨Subset.antisymm ?_ fun p hp => ⟨hf.subset hp, p, hf.subset hp, hFP p hp t ht₀⟩, htr,
    fun p hp a b k => e3 p hp Y p _ a b k (fun v hv => ?_) (hFω t ht₀ p hp) (htr p hp)⟩
  · rintro _ ⟨hy, y, hyV, rfl⟩
    have h1 := e1 y hyV ht' hyV hy
    exact (congrArg (· ∈ P) (hFP y h1 t ht₀)).mpr h1
  · rw [hFT t ht₀ p hp]
    exact Submodule.mem_map_of_mem hv

/-- **The push by a Morse function.**  The Hamiltonian flow of a Morse function moves a compact
exact Lagrangian submanifold.  After a short time the image meets it in the critical points,
transversely, with the indices as degrees. -/
theorem IsCompactExactLagrangian.eventually_push {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Φ f : E → ℝ} {Y L P : Set E} {i : E → ℕ} {Ψ : ℝ → E → E}
    (hL : KahlerPotential.IsCompactExactLagrangian Φ Y L) (hΦ : IsKahlerPotential Φ)
    (hf : IsMorseOn L f P i) (hΨ : IsExactHamiltonianIsotopy Φ Y (fun _ => f) Ψ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), L ∩ Ψ t '' L = P ∧
      (∀ p ∈ P, tangent L p ⊓ tangent (Ψ t '' L) p = ⊥) ∧
      ∀ p ∈ P, ∀ (a b : ℝ) (k : ℤ), |b - a| < 1 / 2 →
        HasMaslovDegree Y p (tangent L p) a (tangent (Ψ t '' L) p) b k → k = i p := by
  have hY := hL.isSymplecticSubmanifold
  have := hY.finiteDimensional
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨d, hd, -⟩ := hL.exists_isSubmanifold
  obtain ⟨W, X, hW, hYW, hX, hXH, hXΨ⟩ := hΨ.exists_field
  obtain ⟨Θ, hΘ, hΘ0, hΘt, hΨΘ⟩ := hΨ.exists_eqOn_flow hL.isCompact hL.subset
  obtain ⟨g, hg, hgΨ⟩ := hΨ.exists_isPotentialPath hL.isCompact hL.subset hd hL.isExactFor
  have hfY : ∀ y, ∀ w ∈ tangent Y y, fderivWithin ℝ f Y y w = fderiv ℝ f y w := fun y w hw =>
    fderivWithin_eq_of_mem_tangent
      (hf.contDiff.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt hw
  -- the fixed points
  have hX0 : ∀ p ∈ P, ∀ s, X (s, p) = 0 := fun p hp s => by
    have hpY := hL.subset (hf.subset hp)
    refine hY.nondegenerate p hpY _ (hXH s p hpY).1 fun w hw => ?_
    rw [(hXH s p hpY).2 w hw, hfY p w hw, hf.fderiv_eq_zero p hp, zero_apply]
  have hP : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, Ψ t p = p := fun p hp => by
    have hpY := hL.subset (hf.subset hp)
    refine eqOn_of_isSolution_of_eq hW hX (f := fun t => Ψ t p) (g := fun _ => p)
      (fun s hs => ⟨hYW ((hΨ.bijOn s hs).mapsTo hpY), hXΨ p hpY s hs⟩) (fun s _ => ⟨hYW hpY, ?_⟩)
      (left_mem_Icc.2 zero_le_one) (hΨ.map_zero p hpY)
    rw [hX0 p hp]
    exact hasDerivWithinAt_const s _ p
  -- the flow of the whole space
  have hF : ContDiff ℝ ∞ (fun q : ℝ × E => Θ 0 q.1 q.2) := hΘ.comp (contDiff_prodMk_right 0)
  have him : ∀ t ∈ Icc (0 : ℝ) 1, (fun y => Θ 0 t y) '' L = Ψ t '' L := fun t ht =>
    image_congr fun y hy => (hΨΘ y hy t ht).symm
  have hv : ∀ y ∈ L, fderiv ℝ (fun q : ℝ × E => Θ 0 q.1 q.2) (0, y) (1, 0) = X (0, y) := by
    intro y hy
    have h1 := (hF.differentiable (by simp) (0, y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
    have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
    have h2 := hXΨ y (hL.subset hy) 0 h0
    rw [hΨ.map_zero y (hL.subset hy)] at h2
    exact (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _
      (h1.hasDerivWithinAt.congr (fun r hr => hΨΘ y hy r hr) (hΨΘ y hy 0 h0)) h2
  have key := hΦ.eventually_push_of_flow hf hL.subset hd hL.isCompact hL.kahlerForm_eq_zero hF
    (hΘ0 0)
    (fun p hp t ht => (hΨΘ p (hf.subset hp) t ht).symm.trans (hP p hp t ht))
    (fun p hp => (hv p (hf.subset hp)).trans (hX0 p hp 0))
    (fun y hy w hw => by rw [hv y hy, (hXH 0 y (hL.subset hy)).2 w hw, hfY y w hw])
    (fun t ht p hp => ?_) fun t ht p hp v hv w hw => ?_
  · filter_upwards [key, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with t h ht ht1
    rwa [him t ⟨le_of_lt ht, le_of_lt ht1⟩] at h
  · have hs : ∀ s r, ContDiff ℝ ∞ (Θ s r) := fun s r =>
      hΘ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have h1 := (span_tangentConeAt_image (hs 0 t) (hs t 0) (fun y _ => by rw [hΘt, hΘ0])
      (hf.subset hp)).1
    rwa [← hΨΘ p (hf.subset hp) t ht, hP p hp t ht] at h1
  · have h1 : g t '' L = (fun y => Θ 0 t y) '' L :=
      image_congr fun y hy => (hgΨ y hy t ht).trans (hΨΘ y hy t ht)
    rw [← h1] at hv hw
    rw [kahlerForm_eq (contDiff_infty.1 hΦ.contDiff 2)]
    exact (hg.isExactFor ht).kahlerFormOf_eq_zero (hg.member ht).isSubmanifold hΦ.contDiff
      ⟨p, hf.subset hp, (hgΨ p (hf.subset hp) t ht).trans (hP p hp t ht)⟩ hv hw

end KahlerPotential
