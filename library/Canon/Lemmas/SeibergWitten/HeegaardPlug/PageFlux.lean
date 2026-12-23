/-
The flux of an aligned field through a current near the edges of the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm

/-!
# The flux near the edges of the pages

Near the edges of the pages a positive current consists of surfaces, one for each curve of the
diagram. The lines of an aligned field cross the pages at right angles and with the speed one. So
the flux of the field there is at most the depth times the number of the curves.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsPageCurrent.apply_smul_field_le`: the flux.
-/

open MeasureTheory Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField (isSmoothFunctionFamily_const)
open SeibergWitten.MovingPath
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- The derivative of the time in the pages along the map `n`. -/
private theorem mfderiv_time {n : ℂ × ℝ → M} {q : ℂ × ℝ} {j : Fin g ⊕ Fin g}
    (hn : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q)
    (h : ∀ᶠ p in 𝓝 q, (P j p.1, 3 / 2 - zeroSign j * (1 / 2 - ε + p.2)) ∈ F.page.source ∧
      n p = F.page (P j p.1, 3 / 2 - zeroSign j * (1 / 2 - ε + p.2))) (u : ℂ × ℝ) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (F.page.symm x).2) (n q)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q u)) = -zeroSign j * u.2 := by
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  have h3 : n q ∈ F.page.target := h2 ▸ F.page.map_source h1
  have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (F.page.symm x).2) (n q) :=
    ((F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
      (F.page.open_target.mem_nhds h3)).snd).mdifferentiableAt (by simp)
  have h5 := (h4.hasMFDerivAt.comp q hn.hasMFDerivAt).mfderiv
  have h6 : (fun x => (F.page.symm x).2) ∘ n =ᶠ[𝓝 q]
      fun p => 3 / 2 - zeroSign j * (1 / 2 - ε + p.2) := by
    filter_upwards [h] with p hp
    rw [Function.comp_apply, hp.2, F.page.left_inv hp.1]
  have h7 : HasFDerivAt (fun p : ℂ × ℝ => 3 / 2 - zeroSign j * (1 / 2 - ε + p.2))
      (-(zeroSign j • ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
    ((hasFDerivAt_snd.const_add _).const_mul _).const_sub _
  rw [h6.mfderiv_eq, mfderiv_eq_fderiv, h7.fderiv] at h5
  refine (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L u) h5).symm.trans ?_
  simp

/-- The lines cross the pages at right angles and with the speed one. -/
private theorem dotProduct_pageVector {j j' : Fin g ⊕ Fin g} {z : ℂ × ℝ}
    (hF : ∀ᶠ q in 𝓝 z, (P j q.1, 3 / 2 - zeroSign j * (1 / 2 - ε + q.2)) ∈ F.page.source)
    (hs : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.pageLine j) z) {p : ℂ × ℝ} (hμ : 0 < μ)
    (hd : 0 < d) (hp : |p.1.im| < δ) (ht : p.2 ∈ Ioo (-δ) 0) (h : N.line j' p = N.pageLine j z)
    (v : ℂ) : N.field (N.pageLine j z) ⬝ᵥ N.coord (N.pageLine j z) (N.pageVector j z (v, 1)) =
      -zeroSign j := by
  have hD : 0 < N.delay j' - μ * (d + 1) := by linarith [N.lt_delay j']
  have hD' : 0 < N.delay j' := hD.trans_le (by nlinarith)
  have h0 : |p.1.im| < δ * Real.exp (-2 * max p.2 0 / μ) := by
    simpa [max_eq_right ht.2.le] using hp
  have hpD : p ∈ lineDomain δ μ (-δ) (N.delay j') := ⟨⟨ht.1, ht.2.trans hD'⟩, h0⟩
  have hL := N.isLineMap j' p.1 p.2 ⟨ht.1, ht.2.trans hD⟩ h0
  obtain ⟨K, hK, hK'⟩ := hL.exists_coord_eq hL.im_pos
  have h1 : ∀ᶠ q in 𝓝 p, (P j' q.1, 3 / 2 - zeroSign j' * (1 / 2 - ε + q.2)) ∈ F.page.source ∧
      N.line j' q = F.page (P j' q.1, 3 / 2 - zeroSign j' * (1 / 2 - ε + q.2)) := by
    filter_upwards [(isOpen_lt (f := fun q : ℂ × ℝ => |q.1.im|) (by fun_prop)
      continuous_const).mem_nhds hp, (isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show p.2 ∈ Ioo (-δ) (μ / 16) from ⟨ht.1, ht.2.trans (by positivity)⟩)] with q hq hq'
    exact ⟨N.page_mem j' q.1 q.2 hq hq', N.line_eq_page j' q.1 q.2 hq hq'⟩
  have h2 : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j') p) :=
    (((N.isLineStrip j').isLocalDiffeomorphAt (by cases j' <;> simp [zeroSign])
      hpD).mfderivToContinuousLinearEquiv (by simp)).surjective
  have key : ∀ x, N.line j' p = x → ∀ ξ : EuclideanSpace ℝ (Fin 3), N.field x ⬝ᵥ N.coord x ξ =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (F.page.symm x).2) x ξ) := by
    rintro _ rfl ξ
    obtain ⟨u, rfl⟩ := h2 ξ
    refine Eq.trans ?_ (mfderiv_time (hL.contMDiffAt.mdifferentiableAt (by simp)) h1 u).symm
    refine (congrArg (N.field (N.line j' p) ⬝ᵥ ·) (hK u)).trans ?_
    rw [dotProduct_add, (hK' u.1 0).1, dotProduct_smul, hL.dotProduct_self, zero_add, smul_eq_mul,
      mul_one]
  rw [key _ h]
  refine (mfderiv_time (hs.mdifferentiableAt (by simp)) (hF.mono fun q hq => ⟨hq, rfl⟩)
    (v, 1)).trans ?_
  simp

variable {δ₀ ℓ : ℝ} {O : Set M} {Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {Λ : PathForm M →ₗ[ℝ] ℝ}

/-- **The flux of the field** near the edges of the pages, with a factor `β` that depends on the
time. -/
theorem IsPageCurrent.apply_smul_field_le [CompactSpace M] [T2Space M]
    (hY : N.IsPageCurrent δ₀ ℓ O Y Λ) (hℓ : 0 < ℓ)
    (hF : ∀ j (z : ℂ) (t : ℝ), |z.im| < δ₀ → t ∈ Ioo (-ℓ) 0 →
      (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε + t)) ∈ F.page.source)
    (hμ : 0 < μ) (hd : 0 < d) (hδ : δ ∈ Ioc 0 δ₀) {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (h01 : ∀ x, h x ∈ Icc 0 1) {r : ℝ} (hr : r ∈ Ioc 0 (min ℓ δ))
    (hs : ∀ x, h x ≠ 0 → ∃ j, ∃ p : ℂ × ℝ, |p.1.im| ≤ δ / 2 ∧ p.2 ∈ Icc (-3 / 4 * r) (-r / 8) ∧
      N.line j p = x) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ0 : HasCompactSupport β)
    (hβ1 : ∀ s, 0 ≤ β s) :
    Λ (fun s x => (β s * h x) • N.field x, 0) ≤ ∑ _j : Fin g ⊕ Fin g, ℓ * ∫ s, β s := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hr1, hr2⟩ := le_min_iff.1 hr1
  have hβ' : IsSmoothFunctionFamily fun (s : ℝ) (_ : M) => β s := hβ.contMDiff.comp contMDiff_fst
  obtain ⟨R, -, hR⟩ := hβ0.exists_pos_le_norm
  obtain ⟨θ, hθ⟩ : ∃ θ : PathForm M, θ = (fun s x => (β s * h x) • N.field x, 0) := ⟨_, rfl⟩
  rw [← hθ]
  have hθt : θ.IsTest := by
    rw [hθ]
    refine ⟨(hβ'.smul (isSmoothFunctionFamily_const hh)).smul
      (isSmoothFunctionFamily_const N.contMDiff), isSmoothFunctionFamily_const contMDiff_const, R,
        fun t ht => ⟨?_, rfl⟩⟩
    funext x
    simp [hR t ht]
  -- the support
  have hE : IsClosed (⋃ j, N.line j '' {p : ℂ × ℝ | p.2 ∈ Icc (-3 / 4 * r) (-r / 8) ∧
      |p.1.im| ≤ δ / 2}) := by
    refine (isCompact_iUnion fun j => (N.isLineStrip j).isCompact_image H.period_ne_zero
      continuous_const fun p hp => ?_).isClosed
    refine ⟨⟨by linarith [hp.1.1], ?_⟩, ?_⟩
    · linarith [hp.1.2, N.lt_delay j, show 0 < μ * (d + 2) by positivity]
    · rw [max_eq_right (by linarith [hp.1.2]), mul_zero, zero_div, Real.exp_zero, mul_one]
      linarith [hp.2, hδ.1]
  have hsupp : θ.closedSupport ⊆ univ ×ˢ O := by
    refine (closure_minimal (fun p hp => ?_) (isClosed_univ.prod hE)).trans
      (prod_mono_right (iUnion_subset fun j => ?_))
    · refine ⟨mem_univ _, by_contra fun h0 => hp (Prod.ext ?_ ?_)⟩
      · have h1 : h p.2 = 0 := by
          by_contra h1
          obtain ⟨j, q, hq, hq', hqp⟩ := hs _ h1
          exact h0 (mem_iUnion.2 ⟨j, q, ⟨hq', hq⟩, hqp⟩)
        simp [hθ, h1]
      · simp [hθ]
    · rintro _ ⟨p, hp, rfl⟩
      rw [N.line_eq_page j p.1 p.2 (by linarith [hp.2, hδ.1])
        ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩]
      exact hY.pageLine_mem j p.1 p.2 (by linarith [hp.2, hδ.1, hδ.2])
        ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  rw [hY.apply_eq θ hθt hsupp]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 (x : ℝ × ℝ) (hx : x ∈ univ ×ˢ Ioo (-ℓ) 0) : zeroSign j * θ.apply N.isFrame
      (x.1, N.pageLine j (Y j x, x.2)) (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
        (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0)) =
      β x.1 * h (N.pageLine j (Y j x, x.2)) := by
    obtain ⟨y, hy⟩ : ∃ y, y = N.pageLine j (Y j x, x.2) := ⟨_, rfl⟩
    have h2 : θ.apply N.isFrame (x.1, y)
        (0, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1))
        (1, N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (1, 0), 0)) = -(β x.1 * h y *
          (N.field y ⬝ᵥ N.coord y (N.pageVector j (Y j x, x.2) (fderiv ℝ (Y j) x (0, 1), 1)))) := by
      rw [hθ]
      simp only [PathForm.apply, zero_mul, one_mul, zero_sub, smul_dotProduct, smul_eq_mul,
        Pi.zero_apply, zero_dotProduct, add_zero]
      rfl
    rw [← hy, h2]
    rcases eq_or_ne (h y) 0 with h3 | h3
    · simp [h3]
    obtain ⟨j', p, hp, hp', hpy⟩ := hs y h3
    have h4 := dotProduct_pageVector (N := N) (j := j) (j' := j') (z := (Y j x, x.2)) (p := p)
      ?_ (hY.contMDiffAt j _ _ (hY.abs_im_lt j x.1 x.2 hx.2) hx.2) hμ hd (by linarith [hδ.1])
      ⟨by linarith [hp'.1], by linarith [hp'.2]⟩ (hpy.trans hy) (fderiv ℝ (Y j) x (0, 1))
    · rw [← hy] at h4
      rw [h4]
      have h5 : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
      linear_combination β x.1 * h y * h5
    · filter_upwards [(isOpen_lt (f := fun q : ℂ × ℝ => |q.1.im|) (by fun_prop)
        continuous_const).mem_nhds (hY.abs_im_lt j x.1 x.2 hx.2),
        (isOpen_Ioo.preimage continuous_snd).mem_nhds hx.2] with q hq hq'
      exact hF j q.1 q.2 hq hq'
  rw [setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo) h1]
  have h2 : ∫ x in univ ×ˢ Ioo (-ℓ) 0, β x.1 * (1 : ℝ) = ℓ * ∫ s, β s := by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul β (fun _ => (1 : ℝ)) univ (Ioo (-ℓ) 0)]
    simp [hℓ.le, mul_comm]
  rw [← h2]
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hβ1 _) (h01 _).1) ?_
    (.of_forall fun x => mul_le_mul_of_nonneg_left (h01 _).2 (hβ1 _))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (hβ.continuous.integrable_of_hasCompactSupport hβ0).restrict.mul_prod (integrable_const 1)

end SeibergWitten.HeegaardPlug.AlignedField
