/-
Functions that fall along the lines behind the pages.
-/
import Canon.Lemmas.Manifold.FunctionGluing
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise

/-!
# A function on the lines and the handles of an aligned field

Behind the pages the lines of an aligned field run to the handles. We need a smooth function that is
given by the time on the lines near the pages, and in the handles by a function of the distance from
the axis `p 0 = p 1 = 0`. It is monotone along the lines.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_line_eq_axis`: near the necks the rays of the
  handles belong to the lines behind the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_contMDiff_lines`: the function.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

open RibbonGraphB in
/-- A function that falls like `-(e + t)` until the time `a`, and like `q` from the time `b` on. -/
private theorem exists_clock {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {a b D : ℝ} (hab : a < b)
    (hq' : ∀ t < D, deriv q t < 0) (e : ℝ) : ∃ (g : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ g ∧
      (∀ t < D, deriv g t < 0) ∧ (∀ t ≤ a, g t = -(e + t)) ∧ ∀ t ≥ b, g t = q t - C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (f := fun t => q t + (e + t)) (hq.continuous.add (by fun_prop)).continuousOn
  have hg (t : ℝ) : HasDerivAt (fun t => -(e + t) + smoothStep a b t * (q t + (e + t) - C))
      (-1 + (deriv (smoothStep a b) t * (q t + (e + t) - C) +
        smoothStep a b t * (deriv q t + 1))) t :=
    ((hasDerivAt_id t).const_add e).neg.add
      (((contDiff_smoothStep a b).differentiable (by simp) t).hasDerivAt.mul
        (((hq.differentiable (by simp) t).hasDerivAt.add
          ((hasDerivAt_id t).const_add e)).sub_const C))
  refine ⟨_, C, ?_, fun t ht => (hg t).deriv.trans_lt ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (contDiff_const.add contDiff_id).neg.add ((contDiff_smoothStep a b).mul
      ((hq.add (contDiff_const.add contDiff_id)).sub contDiff_const))
  · have h1 : deriv (smoothStep a b) t * (q t + (e + t) - C) ≤ 0 := by
      rcases lt_or_ge t a with h | h
      · rw [deriv_smoothStep_of_lt hab h, zero_mul]
      rcases lt_or_ge b t with h' | h'
      · rw [deriv_smoothStep_of_gt hab h', zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (deriv_smoothStep_nonneg hab t)
          (sub_nonpos.2 ((le_abs_self _).trans (hC t ⟨h, h'⟩)))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (smoothStep_nonneg a b t) (hq' t ht).le
    rcases (smoothStep_le_one a b t).eq_or_lt with h3 | h3
    · rw [h3]
      linarith [hq' t ht]
    · linarith
  · simp [smoothStep_of_le hab ht]
  · rw [smoothStep_of_ge hab ht]
    ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function is smooth near a point if it is smooth in coordinates. -/
private theorem eventually_contMDiffAt {E H' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace X] [ChartedSpace H' X]
    {φ : X → M} {p : X} (h : IsLocalDiffeomorphAt I (𝓡 3) ∞ φ p) {f : M → ℝ} {k : X → ℝ}
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) (hf : ∀ᶠ y in 𝓝 p, f (φ y) = k y) :
    ∀ᶠ x in 𝓝 (φ p), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f x := by
  have h2 : f =ᶠ[𝓝 (φ p)] k ∘ h.localInverse := by
    rw [EventuallyEq, ← h.map_nhds_eq', eventually_map]
    filter_upwards [hf, h.localInverse_eventuallyEq_left] with y h1 h2
    exact h1.trans (congrArg k (show h.localInverse (φ y) = y from h2).symm)
  filter_upwards [h2.eventuallyEq_nhds,
    h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with x h3 h4
  exact ((hk _).comp x (h.localInverse_contMDiffOn.contMDiffAt
    (h.localInverse_open_source.mem_nhds h4))).congr_of_eventuallyEq h3

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B)

/-- Near the necks the rays of the handles belong to the lines behind the pages. -/
theorem exists_line_eq_axis (hδ : 0 < δ) (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius 1 < B)
    (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Ioc (H.radius 0) (H.radius (1 / 2))) :
    ∃ t ∈ Ico (N.delay j - μ / 2) (N.delay j), (0, t) ∈ lineDomain δ μ (-δ) (N.delay j) ∧
      N.line j (0, t) = N.handle j (spacePoint (r, 0)) := by
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    H.contDiff_radius.continuous.continuousOn hr
  have h1 : μ * t ≤ μ / 2 := by nlinarith [ht.2]
  have h2 := mul_pos hμ ht.1
  have h3 := N.lt_delay j
  refine ⟨N.delay j - μ * t, ⟨by linarith, by linarith⟩,
    ⟨⟨by nlinarith, by linarith⟩, by simpa using mul_pos hδ (Real.exp_pos _)⟩, ?_⟩
  rw [N.line_eq_axis j hμ hB ⟨by linarith, by linarith⟩, sub_sub_cancel,
    mul_div_cancel_left₀ _ hμ.ne']

/-- The axes of the handles are compact. -/
theorem isCompact_axes {r : ℝ} (hr : r < B) :
    IsCompact (⋃ j, (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 r) :=
  isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn fun s hs =>
    (N.continuousAt_axis j (by
      rw [abs_of_nonneg hs.1]
      exact hs.2.trans_lt hr)).continuousWithinAt

/-- At the ends of the necks the lines behind the pages are lines of the handles. -/
private theorem eventually_line_eq (hμ : 0 < μ) (hB : H.radius 1 < B) (j : Fin g ⊕ Fin g) {t : ℝ}
    (ht : t ∈ Ioo (N.delay j - μ) (N.delay j)) : ∀ᶠ y : ℂ × ℝ in 𝓝 (0, t), ∃ p ∈ ball 0 B,
      N.line j y = N.handle j p ∧ p 0 ^ 2 + p 1 ^ 2 = H.radius ((N.delay j - y.2) / μ) ^ 2 := by
  let e (y : ℂ × ℝ) : ℂ × ℝ :=
    (y.1.re + (zeroSign j * y.1.im / μ ^ 2 : ℝ) * I, (N.delay j - y.2) / μ)
  have he : Continuous e := by fun_prop
  have h0 : 0 < (N.delay j - t) / μ := div_pos (by linarith [ht.2]) hμ
  have he0 : e (0, t) = (0, (N.delay j - t) / μ) := by simp [e]
  have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 (e (0, t)), 0 < q.2 ∧ |q.1.im| < H.stretch q.2 ^ 2 ∧
      neckPoint w H.radius q ∈ ball 0 B := by
    rw [he0]
    refine (continuousAt_snd.eventually (lt_mem_nhds h0)).and (.and ?_ ?_)
    · exact (isOpen_lt (f := fun q : ℂ × ℝ => |q.1.im|) (by fun_prop)
        ((H.contDiff_stretch.continuous.comp continuous_snd).pow 2)).mem_nhds
          (by simpa using pow_pos (H.stretch_pos _) 2)
    · refine (contDiffAt_neckPoint w H.contDiff_radius
        (H.radius_pos h0.le).ne').continuousAt.eventually (isOpen_ball.mem_nhds ?_)
      have h2 : neckPoint w H.radius (0, (N.delay j - t) / μ) =
          spacePoint (H.radius ((N.delay j - t) / μ), 0) := by simp [neckPoint]
      rw [h2, ← (N.isScaled j).source_eq]
      refine N.axis_mem_source j ?_
      rw [abs_of_pos (H.radius_pos h0.le)]
      refine (H.strictMono_radius.monotone ?_).trans_lt hB
      rw [div_le_one hμ]
      linarith [ht.1]
  filter_upwards [he.continuousAt.eventually h1] with y ⟨h2, h3, h4⟩
  refine ⟨_, h4, ?_, neckPoint_sq_add_sq _ _ _⟩
  rw [← N.line_eq_handle j _ _ h2 h3 h4]
  have h5 : (e y).1.re = y.1.re ∧ (e y).1.im = zeroSign j * y.1.im / μ ^ 2 := by
    constructor <;> simp [e, -ofReal_div, -ofReal_mul, -ofReal_pow]
  have h6 : zeroSign j * μ ^ 2 * (zeroSign j * y.1.im / μ ^ 2) = y.1.im := by
    obtain h6 | h6 := zeroSign_eq j <;> rw [h6] <;> field_simp
  congr 1
  refine Prod.ext ?_ (by simp only [e]; field_simp; ring)
  rw [h5.1, h5.2]
  norm_cast
  rw [h6, re_add_im]

/-- A function that falls along the lines behind the pages, and is a function `ψ` of a square in the
handles. -/
theorem exists_contMDiff_lines [CompactSpace M] [T2Space M] (hμ : 0 < μ) (hd : 0 ≤ d)
    (hB : H.radius 1 < B) {D : Fin g ⊕ Fin g → Set (ℂ × ℝ)}
    (hD : ∀ j, D j ⊆ lineDomain δ μ (-δ) (N.delay j)) (hDc : IsClosed (⋃ j, N.line j '' D j))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψH : ∀ x, H.radius 0 ^ 2 ≤ x → ψ x = x) (e : ℝ) :
    ∃ (f : M → ℝ) (k : Fin g ⊕ Fin g → ℝ → ℝ) (C : Fin g ⊕ Fin g → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ (∀ j, ContDiff ℝ ∞ (k j) ∧ (∀ t < N.delay j, deriv (k j) t < 0) ∧
        ∀ t ≤ μ / 16, k j t = -(e + t)) ∧
      (∀ j, ∀ p ∈ D j, ∀ᶠ y in 𝓝 p, f (N.line j y) = zeroSign j * k j y.2) ∧
      ∀ j, ∀ r ∈ Icc 0 (H.radius (1 / 2)), ∀ᶠ p in 𝓝 (spacePoint (r, 0)),
        f (N.handle j p) = zeroSign j * (ψ (p 0 ^ 2 + p 1 ^ 2) - C j) := by
  have hR : H.radius (1 / 2) < B := (H.strictMono_radius (by norm_num)).trans hB
  have h1 (j : Fin g ⊕ Fin g) := exists_clock (q := fun t => H.radius ((N.delay j - t) / μ) ^ 2)
    ((H.contDiff_radius.comp ((contDiff_const.sub contDiff_id).div_const μ)).pow 2)
    (a := μ / 16) (b := N.delay j - μ) (D := N.delay j) (by nlinarith [N.lt_delay j])
    (fun t ht => by
      have h2 := ((H.contDiff_radius.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_sub (N.delay j)).div_const μ)).pow 2
      refine h2.deriv.trans_lt ?_
      have h3 := H.radius_pos (div_nonneg (sub_nonneg.2 ht.le) hμ.le)
      have h4 := H.deriv_radius_pos ((N.delay j - t) / μ)
      simp [neg_div]
      positivity) e
  choose k C hk hk' hk0 hkC using h1
  have h2 (x : M) : ∃ y : ℝ, ∀ j, ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p = x →
      y = zeroSign j * k j p.2 := by
    by_cases hx : ∃ j, ∃ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p = x
    · obtain ⟨j, p, hp, rfl⟩ := hx
      refine ⟨zeroSign j * k j p.2, fun i p' hp' h => ?_⟩
      obtain ⟨rfl, h'⟩ := N.eq_of_line_eq hp' hp h
      rw [h']
    · exact ⟨0, fun j p hp h => absurd ⟨j, p, hp, h⟩ hx⟩
  have h3 (x : M) : ∃ y : ℝ, ∀ j, ∀ p ∈ ball 0 B, N.handle j p = x →
      y = zeroSign j * (ψ (p 0 ^ 2 + p 1 ^ 2) - C j) := by
    by_cases hx : ∃ j, ∃ p ∈ ball 0 B, N.handle j p = x
    · obtain ⟨j, p, hp, rfl⟩ := hx
      refine ⟨zeroSign j * (ψ (p 0 ^ 2 + p 1 ^ 2) - C j), fun i p' hp' h => ?_⟩
      have h3 (i : Fin g ⊕ Fin g) := (N.isScaled i).source_eq
      obtain rfl | hij := eq_or_ne i j
      · rw [(N.handle i).injOn (h3 i ▸ hp') (h3 i ▸ hp) h]
      · exact absurd (.inl (h ▸ (N.handle i).map_source (h3 i ▸ hp')))
          (disjoint_left.1 (N.disjoint hij.symm) (.inl ((N.handle j).map_source (h3 j ▸ hp))))
    · exact ⟨0, fun j p hp h => absurd ⟨j, p, hp, h⟩ hx⟩
  choose f₁ hf₁ using h2
  choose f₂ hf₂ using h3
  have h4 (j : Fin g ⊕ Fin g) {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
      ∀ᶠ y in 𝓝 p, f₁ (N.line j y) = zeroSign j * k j y.2 := by
    filter_upwards [(N.isLineStrip j).isOpen.mem_nhds hp] with y hy using hf₁ _ j y hy rfl
  have h5 (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Icc 0 (H.radius (1 / 2))) :
      spacePoint (r, 0) ∈ ball 0 B ∧ ∀ᶠ p in 𝓝 (spacePoint (r, 0)),
        f₂ (N.handle j p) = zeroSign j * (ψ (p 0 ^ 2 + p 1 ^ 2) - C j) := by
    have h5 : spacePoint (r, 0) ∈ ball 0 B := (N.isScaled j).source_eq ▸ N.axis_mem_source j (by
      rw [abs_of_nonneg hr.1]
      exact hr.2.trans_lt hR)
    exact ⟨h5, by filter_upwards [isOpen_ball.mem_nhds h5] with p hp using hf₂ _ j p hp rfl⟩
  have h6 (j : Fin g ⊕ Fin g) : -zeroSign j ≠ 0 := by
    obtain h6 | h6 := zeroSign_eq j <;> simp [h6]
  have h7 (j : Fin g ⊕ Fin g) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      zeroSign j * (ψ (p 0 ^ 2 + p 1 ^ 2) - C j) := by fun_prop
  obtain ⟨f, hf, hf1, hf2⟩ := exists_contMDiff_eventuallyEq_of_inter (I := 𝓡 3) hDc
    (N.isCompact_axes hR).isClosed (f := f₁) (g := f₂) (fun x hx => by
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact eventually_contMDiffAt ((N.isLineStrip j).isLocalDiffeomorphAt (h6 j) (hD j hp))
        (contDiff_const.mul ((hk j).comp contDiff_snd)).contMDiff (h4 j (hD j hp)))
    (fun x hx => by
      obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hx
      exact eventually_contMDiffAt ((N.isScaled j).isSmoothChart.isLocalDiffeomorphAt
        ((N.isScaled j).source_eq ▸ (h5 j hr).1)) (h7 j).contMDiff (h5 j hr).2)
    (fun x hx hx' => by
      obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 hx
      obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hx'
      have h8 : H.radius 0 < r := by
        by_contra h8
        exact N.line_ne_axis ((H.strictMono_radius one_pos).trans hB) (hD i hp)
          ⟨hr.1, not_lt.1 h8⟩ hpx
      obtain ⟨t, ht, h10, h9⟩ := N.exists_line_eq_axis ((mul_pos_iff_of_pos_right
        (Real.exp_pos _)).1 ((abs_nonneg _).trans_lt (hD i hp).2)) hμ hd hB j ⟨h8, hr.2⟩
      have h11 : t ∈ Ioo (N.delay j - μ) (N.delay j) := ⟨by linarith [ht.1], ht.2⟩
      have h12 : ∀ᶠ y : ℂ × ℝ in 𝓝 (0, t), f₁ (N.line j y) = f₂ (N.line j y) := by
        filter_upwards [N.eventually_line_eq hμ hB j h11, h4 j h10, continuousAt_snd.eventually
          (isOpen_Ioo.mem_nhds h11)] with y ⟨p, hp, h12, h13⟩ h14 ⟨h15, h16⟩
        have h17 := H.strictMono_radius.monotone (div_nonneg (sub_nonneg.2 h16.le) hμ.le)
        rw [h14, h12, hf₂ _ j p hp rfl, h13, hkC j _ h15.le,
          hψH _ (pow_le_pow_left₀ (H.radius_pos le_rfl).le h17 2)]
      beta_reduce
      rwa [← h9, EventuallyEq,
        ← ((N.isLineStrip j).isLocalDiffeomorphAt (h6 j) h10).map_nhds_eq', eventually_map])
  refine ⟨f, k, C, hf, fun j => ⟨hk j, hk' j, hk0 j⟩, fun j p hp => ?_, fun j r hr => ?_⟩
  · filter_upwards [((N.isLineStrip j).contMDiffAt p (hD j hp)).continuousAt.eventually
      (hf1 _ (mem_iUnion.2 ⟨j, p, hp, rfl⟩)), h4 j (hD j hp)] with y h5 h6 using h5.trans h6
  · filter_upwards [((N.handle j).continuousAt ((N.isScaled j).source_eq ▸ (h5 j hr).1)).eventually
      (hf2 _ (mem_iUnion.2 ⟨j, r, hr, rfl⟩)), (h5 j hr).2] with y h5 h6 using h5.trans h6

end AlignedField

end SeibergWitten.HeegaardPlug
