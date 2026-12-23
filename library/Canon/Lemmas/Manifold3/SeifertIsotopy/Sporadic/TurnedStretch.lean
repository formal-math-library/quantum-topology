/-
Both turns of a stretch moved into the slab.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnPair
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.MonotoneStretch

/-!
# A stretch with both turns in a slab

A knot falls through a slab, dips below it, rises through it, turns above it and falls through it
again. When the two turns can be made bridges, one isotopy moves both into the slab. Afterwards
the height falls, rises and falls on the whole stretch, and the feet run forwards through the two
foot curves of the bridges, parametrised by one monotone function with values in `[-1, 3]`.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.levelProj_eq_of_mem`: one crossing along a pass
* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.mem_pass_of_levelProj_eq`
* `Manifold3.SeifertIsotopy.Thin.exists_turned_stretch`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {t₀ t₁ T c d : ℝ}

/-- Along a pass of the knot through the slab the foot is one crossing. -/
theorem IsKnotFlow.levelProj_eq_of_mem [T2Space M] (hΘ : IsKnotFlow h γ Θ c d) (hh : Continuous h)
    (hγ : Continuous γ) (hfin : (range γ ∩ h ⁻¹' {T}).Finite) (hT : T ∈ Icc c d) {A B : ℝ}
    (hAB : ∀ u ∈ Icc A B, h (γ u) ∈ Icc c d) {u v : ℝ} (hu : u ∈ Icc A B) (hv : v ∈ Icc A B) :
    levelProj h Θ T (γ u) = levelProj h Θ T (γ v) := by
  set S := (fun r => levelProj h Θ T (γ r)) '' Icc A B
  have hsub : S ⊆ range γ ∩ h ⁻¹' {T} := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨(hΘ.levelProj_mem_range_iff hT (hAB r hr)).2 (mem_range_self r),
      hΘ.height_levelProj hT (hAB r hr)⟩
  have hS : S.Subsingleton := by
    by_contra hne
    exact IsPreconnected.infinite_of_nontrivial (isPreconnected_Icc.image _
      ((hΘ.continuous_levelProj hh).comp hγ).continuousOn)
      (not_subsingleton_iff.1 hne) (hfin.subset hsub)
  exact hS (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)

/-- A point of the slab is determined by its height and foot. -/
theorem IsKnotFlow.eq_of_levelProj_eq (hΘ : IsKnotFlow h γ Θ c d) {x y : M} (hh : h x = h y)
    (hf : levelProj h Θ T x = levelProj h Θ T y) : x = y := by
  have h1 := congrArg (Θ (h x - T)) hf
  rwa [levelProj, levelProj, ← hh, ← hΘ.map_add, ← hΘ.map_add, sub_add_sub_cancel, sub_self,
    hΘ.map_zero, hΘ.map_zero] at h1

/-- Within one period, a height and the crossing below it single out the pass. -/
theorem IsKnotFlow.mem_pass_of_levelProj_eq (hΘ : IsKnotFlow h γ Θ c d)
    (hγ : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hcont : Continuous (h ∘ γ)) {u₀ P Q r : ℝ}
    (hP : u₀ ≤ P) (hPQ : P ≤ Q) (hQ : Q ≤ u₀ + 1) (hr : r ∈ Ico u₀ (u₀ + 1))
    (hv : h (γ r) ∈ uIcc (h (γ P)) (h (γ Q))) (hlast : Q < u₀ + 1 ∨ h (γ r) ≠ h (γ Q))
    (hfoot : ∀ u ∈ Icc P Q, levelProj h Θ T (γ r) = levelProj h Θ T (γ u)) : r ∈ Icc P Q := by
  obtain ⟨u, hu, huv⟩ := intermediate_value_uIcc hcont.continuousOn hv
  rw [uIcc_of_le hPQ] at hu
  have hu' : u < u₀ + 1 := by
    rcases hlast with h' | h'
    · linarith [hu.2]
    · rcases (hu.2.trans hQ).eq_or_lt with h'' | h''
      · have he : u = Q := le_antisymm hu.2 (h'' ▸ hQ)
        exact absurd (he ▸ huv.symm) h'
      · exact h''
  obtain ⟨k, hk⟩ := hγ r u (hΘ.eq_of_levelProj_eq huv.symm (hfoot u hu))
  exact (eq_of_eq_add_int hk (by linarith [hr.1, hu.1]) (by linarith [hr.2, hu.1])) ▸ hu

/-- A function which falls, then rises past a value taken before, stays below the later values. -/
theorem lt_of_antitoneOn_strictMonoOn {f : ℝ → ℝ} {p m a b r : ℝ}
    (hanti : AntitoneOn f (Icc p m)) (hmono : StrictMonoOn f (Icc m b)) (ha : a ∈ Ico m b)
    (hpa : f p ≤ f a) (hr : r ∈ Ico p b) : f r < f b := by
  have hab : f a < f b := hmono ⟨ha.1, ha.2.le⟩ (right_mem_Icc.2 (ha.1.trans ha.2.le)) ha.2
  rcases le_or_gt r m with h1 | h1
  · exact ((hanti (left_mem_Icc.2 (hr.1.trans h1)) ⟨hr.1, h1⟩ hr.1).trans hpa).trans_lt hab
  · exact hmono ⟨h1.le, hr.2.le⟩ (right_mem_Icc.2 (ha.1.trans ha.2.le)) hr.2

/-- A function which rises, then falls not below a value taken before, stays above the earlier
values. -/
theorem lt_of_strictMonoOn_antitoneOn {f : ℝ → ℝ} {b a m q r : ℝ}
    (hmono : StrictMonoOn f (Icc b m)) (hanti : AntitoneOn f (Icc m q)) (ha : a ∈ Ioc b m)
    (haq : f a ≤ f q) (hr : r ∈ Ioc b q) : f b < f r := by
  have hab : f b < f a := hmono (left_mem_Icc.2 (ha.1.le.trans ha.2)) ⟨ha.1.le, ha.2⟩ ha.1
  rcases le_or_gt m r with h1 | h1
  · exact hab.trans_le (haq.trans (hanti ⟨h1, hr.2⟩ (right_mem_Icc.2 (h1.trans hr.2)) hr.2))
  · exact hmono (left_mem_Icc.2 (ha.1.le.trans ha.2)) ⟨hr.1.le, h1.le⟩ hr.1

/-- A function rising on an interval and constant beside it is monotone between its end values. -/
theorem monotone_of_strictMonoOn_of_eq_off {y : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hym : StrictMonoOn y (Icc p q)) (hl : ∀ u ≤ p, y u = -1) (hr : ∀ u, q ≤ u → y u = 1) :
    Monotone y ∧ ∀ u, y u ∈ Icc (-1 : ℝ) 1 := by
  have hclamp : ∀ u, y u = y (max p (min q u)) := fun u => by
    rcases le_or_gt u p with h1 | h1
    · rw [min_eq_right (h1.trans hpq.le), max_eq_left h1, hl u h1, hl p le_rfl]
    rcases le_or_gt q u with h2 | h2
    · rw [min_eq_left h2, max_eq_right hpq.le, hr u h2, hr q le_rfl]
    · rw [min_eq_right h2.le, max_eq_right h1.le]
  have hcl : ∀ u, max p (min q u) ∈ Icc p q := fun u =>
    ⟨le_max_left _ _, max_le hpq.le (min_le_left _ _)⟩
  refine ⟨fun u v huv => ?_, fun u => ?_⟩
  · rw [hclamp u, hclamp v]
    exact hym.monotoneOn (hcl u) (hcl v) (max_le_max le_rfl (min_le_min le_rfl huv))
  · rw [hclamp u]
    exact ⟨hl p le_rfl ▸ hym.monotoneOn (left_mem_Icc.2 hpq.le) (hcl u) (hcl u).1,
      hr q le_rfl ▸ hym.monotoneOn (hcl u) (right_mem_Icc.2 hpq.le) (hcl u).2⟩

/-- Two runs from `-1` to `1`, one after the other, make one monotone run from `-1` to `3`. -/
theorem exists_joined_runs {y y' : ℝ → ℝ} {q p' : ℝ} (hy : ContDiff ℝ ∞ y)
    (hy' : ContDiff ℝ ∞ y') (hqp : q < p') (hm : Monotone y) (hI : ∀ u, y u ∈ Icc (-1 : ℝ) 1)
    (hm' : Monotone y') (hI' : ∀ u, y' u ∈ Icc (-1 : ℝ) 1) (hr : ∀ u, q ≤ u → y u = 1)
    (hl : ∀ u ≤ p', y' u = -1) :
    ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧ Monotone ν ∧ (∀ u, ν u ∈ Icc (-1 : ℝ) 3) ∧
      (∀ u < p', ν u = y u) ∧ ∀ u, q < u → ν u = 2 + y' u := by
  set cut := (q + p') / 2
  set ν : ℝ → ℝ := fun u => if u < cut then y u else 2 + y' u
  have hνy : ∀ u < p', ν u = y u := fun u hu => by
    simp only [ν]
    split_ifs with h1
    · rfl
    · rw [hr u (by simp only [cut] at h1; linarith), hl u hu.le]
      norm_num
  have hνy' : ∀ u, q < u → ν u = 2 + y' u := fun u hu => by
    simp only [ν]
    split_ifs with h1
    · rw [hr u hu.le, hl u (by simp only [cut] at h1; linarith)]
      norm_num
    · rfl
  refine ⟨ν, contDiff_iff_contDiffAt.2 fun u => ?_, fun u v huv => ?_, fun u => ?_, hνy, hνy'⟩
  · rcases lt_or_ge u p' with h1 | h1
    · exact hy.contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds h1) fun r hr => hνy r hr)
    · exact (contDiff_const.add hy').contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds (hqp.trans_le h1)) fun r hr => hνy' r hr)
  · simp only [ν]
    split_ifs with h1 h2 h2
    · exact hm huv
    · linarith [(hI u).2, (hI' v).1]
    · linarith
    · linarith [hm' huv]
  · simp only [ν]
    split_ifs
    · exact ⟨(hI u).1, by linarith [(hI u).2]⟩
    · exact ⟨by linarith [(hI' u).1], by linarith [(hI' u).2]⟩

/-- **Both turns of a stretch are moved into the slab.** The knot falls through the slab on
`[A₀, A₁]` and `[B₂, B₃]`, rises on `[B₁, A₂]`, and makes a turn pair along `W` and `W'`. After
an isotopy, fixed off two turns, the whole stretch is in the slab, its height falls to `m`, rises
to `m'` and falls, and its foot runs along `W` and then `W'`. At `a₁` the height is that at the
start of the first turn and at `b₁` that at the end of the second, while the foot is near the ends
of the path. -/
theorem exists_turned_stretch [T2Space M] (hh : Continuous h) (hγc : Continuous γ)
    (hper : Periodic γ 1) (hΘ : IsKnotFlow h γ Θ c d) (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    {A₀ A₁ B₁ A₂ B₂ B₃ ζ : ℝ} {W W' : ℝ → M}
    (hP : IsTurnPair h γ Θ t₀ t₁ T A₁ B₁ A₂ B₂ W W')
    (hc : c ≤ t₀) (ht : t₀ < t₁) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hA : A₀ < A₁) (hBA : B₁ < A₂) (hB : B₂ < B₃) (hwin : B₃ ≤ A₀ + 1)
    (hfall : ∀ u ∈ Icc A₀ A₁, deriv (h ∘ γ) u < 0) (hA₀ : h (γ A₀) ≤ t₁)
    (hrise : ∀ u ∈ Icc B₁ A₂, 0 < deriv (h ∘ γ) u)
    (hfall' : ∀ u ∈ Icc B₂ B₃, deriv (h ∘ γ) u < 0) (hB₃ : t₀ ≤ h (γ B₃)) (hζ : 0 < ζ) :
    ∃ (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (ν : ℝ → ℝ) (p m a₁ q p' b₁ m' q' : ℝ),
      Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (A₀ < p ∧ p < A₁ ∧ p < m ∧ m < a₁ ∧ a₁ < q ∧ B₁ < q ∧ q < p' ∧ p' < A₂ ∧ p' < b₁ ∧
        b₁ < m' ∧ m' < q' ∧ B₂ < q' ∧ q' < B₃) ∧
      (∀ u ∈ Ico A₀ (A₀ + 1), u ∉ Ioo p q → u ∉ Ioo p' q' → f (γ u) = γ u) ∧
      (∀ u ∈ Ioo A₀ B₃, h (f (γ u)) ∈ Ioo t₀ t₁) ∧
      ((∀ u ∈ Ioo A₀ m, deriv (fun r => h (f (γ r))) u < 0) ∧
        (∀ u ∈ Ioo m m', 0 < deriv (fun r => h (f (γ r))) u) ∧
        (∀ u ∈ Ioo m' B₃, deriv (fun r => h (f (γ r))) u < 0) ∧
        h (f (γ p)) = h (f (γ a₁)) ∧ h (f (γ q')) = h (f (γ b₁))) ∧
      (ContDiff ℝ ∞ ν ∧ Monotone ν ∧ (∀ u, ν u ∈ Icc (-1 : ℝ) 3) ∧ (∀ u ≤ p, ν u = -1) ∧
        (∀ u, q' ≤ u → ν u = 3) ∧ 0 < deriv ν m ∧ 0 < deriv ν m' ∧
        ν a₁ ∈ Ioo (-1) (-1 + ζ) ∧ ν b₁ ∈ Ioo (3 - ζ) 3) ∧
      ∀ u ∈ Ioo A₀ B₃,
        (ν u ≤ 1 → levelProj h Θ T (f (γ u)) = W (ν u)) ∧
        (1 ≤ ν u → levelProj h Θ T (f (γ u)) = W' (ν u - 2)) := by
  classical
  obtain ⟨hBP, hAB₁, hAB₂, ⟨hA₁t, hB₁t⟩, ⟨hA₂t, hB₂t⟩, -, -, -, -, -, -, hWl, hWr, hWl', hWr',
    -, -⟩ := hP
  have hTI : T ∈ Icc c d := ⟨by linarith, by linarith⟩
  set gh : ℝ → ℝ := h ∘ γ
  have hgh : Continuous gh := hh.comp hγc
  -- the three passes
  have hanti : StrictAntiOn gh (Icc A₀ A₁) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hgh.continuousOn fun u hu => hfall u (interior_subset hu)
  have hmono : StrictMonoOn gh (Icc B₁ A₂) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hgh.continuousOn fun u hu => hrise u (interior_subset hu)
  have hanti' : StrictAntiOn gh (Icc B₂ B₃) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hgh.continuousOn fun u hu => hfall' u (interior_subset hu)
  have hI₀ : ∀ u ∈ Icc A₀ A₁, gh u ∈ Icc t₀ t₁ := fun u hu =>
    ⟨hA₁t ▸ hanti.antitoneOn hu (right_mem_Icc.2 hA.le) hu.2,
      (hanti.antitoneOn (left_mem_Icc.2 hA.le) hu hu.1).trans hA₀⟩
  have hI₁ : ∀ u ∈ Icc B₁ A₂, gh u ∈ Icc t₀ t₁ := fun u hu =>
    ⟨hB₁t ▸ hmono.monotoneOn (left_mem_Icc.2 hBA.le) hu hu.1,
      hA₂t ▸ hmono.monotoneOn hu (right_mem_Icc.2 hBA.le) hu.2⟩
  have hI₂ : ∀ u ∈ Icc B₂ B₃, gh u ∈ Icc t₀ t₁ := fun u hu =>
    ⟨hB₃.trans (hanti'.antitoneOn hu (right_mem_Icc.2 hB.le) hu.2),
      hB₂t ▸ hanti'.antitoneOn (left_mem_Icc.2 hB.le) hu hu.1⟩
  have hcd : Icc t₀ t₁ ⊆ Icc c d := Icc_subset_Icc hc hd
  have hfoot₀ : ∀ u ∈ Icc A₀ A₁, levelProj h Θ T (γ u) = levelProj h Θ T (γ A₁) := fun u hu =>
    hΘ.levelProj_eq_of_mem hh hγc hfin hTI (fun r hr => hcd (hI₀ r hr)) hu
      (right_mem_Icc.2 hA.le)
  have hfoot₁ : ∀ u ∈ Icc B₁ A₂, levelProj h Θ T (γ u) = levelProj h Θ T (γ B₁) := fun u hu =>
    hΘ.levelProj_eq_of_mem hh hγc hfin hTI (fun r hr => hcd (hI₁ r hr)) hu
      (left_mem_Icc.2 hBA.le)
  have hfoot₂ : ∀ u ∈ Icc B₂ B₃, levelProj h Θ T (γ u) = levelProj h Θ T (γ B₂) := fun u hu =>
    hΘ.levelProj_eq_of_mem hh hγc hfin hTI (fun r hr => hcd (hI₂ r hr)) hu
      (left_mem_Icc.2 hB.le)
  -- both turns into the slab
  set ρ := min (min (A₁ - A₀) (A₂ - B₁)) (min (B₃ - B₂) (t₁ - t₀)) / 8
  have hρ : 0 < ρ :=
    div_pos (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
      (by norm_num)
  have h8 : 8 * ρ = min (min (A₁ - A₀) (A₂ - B₁)) (min (B₃ - B₂) (t₁ - t₀)) := by
    simp only [ρ]
    ring
  have hρ₀ : 8 * ρ ≤ A₁ - A₀ := h8.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ₁ : 8 * ρ ≤ A₂ - B₁ := h8.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ₂ : 8 * ρ ≤ B₃ - B₂ := h8.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₃ : 8 * ρ ≤ t₁ - t₀ := h8.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨f, y, τ, y', τ', p, q, η, m, a₁, p', q', η', m', b₁, hf,
    ⟨⟨hy, -, ⟨hp, hpA⟩, ⟨hBq, hq⟩, hη, hηρ, hm, hym, hyl, hyr, hyd, hbot, -, hdn, hup⟩, ha₁, hτa,
      hyζ⟩,
    ⟨⟨hy', -, ⟨hp', hpA'⟩, ⟨hBq', hq'⟩, hη', hηρ', hm', hym', hyl', hyr', hyd', htop, -, hdn',
      hup'⟩, hb₁, hτb, hyζ'⟩, hstay⟩ :=
    hBP ρ (ζ / 2) hρ (half_pos hζ) (by linarith) (by linarith) (by linarith)
  have hord : A₀ < p ∧ p < A₁ ∧ p < m ∧ m < a₁ ∧ a₁ < q ∧ B₁ < q ∧ q < p' ∧ p' < A₂ ∧ p' < b₁ ∧
      b₁ < m' ∧ m' < q' ∧ B₂ < q' ∧ q' < B₃ :=
    ⟨by linarith, hpA, hm.1, ha₁.1, ha₁.2, hBq, by linarith, hpA', hb₁.1, hb₁.2, hm'.2, hBq',
      by linarith⟩
  obtain ⟨hA₀p, -, hpm, hma, haq, -, hqp, -, hpb, hbm, hmq, -, hqB⟩ := id hord
  have hfix : ∀ u ∈ Ico A₀ (A₀ + 1), u ∉ Ioo p q → u ∉ Ioo p' q' → f (γ u) = γ u := by
    intro u hu h1 h2
    rcases lt_or_ge u (A₁ - 2 * ρ) with h3 | h3
    · rw [← hper u]
      exact hstay (u + 1) ⟨by linarith [hu.1], by linarith⟩
        (fun h => by linarith [hu.1, h.2]) fun h => by linarith [hu.1, h.2]
    · exact hstay u ⟨h3, by linarith [hu.2]⟩ h1 h2
  -- the regimes of the stretch
  have hcases : ∀ u ∈ Ioo A₀ B₃, (u ∈ Ioo (p - η) (q + η)) ∨ (u ∈ Ioo (p' - η') (q' + η')) ∨
      u ∈ Ioo A₀ p ∨ u ∈ Ioo q p' ∨ u ∈ Ioo q' B₃ := by
    intro u hu
    rcases lt_or_ge u p with h1 | h1
    · exact Or.inr (Or.inr (Or.inl ⟨hu.1, h1⟩))
    rcases le_or_gt u q with h2 | h2
    · exact Or.inl ⟨by linarith, by linarith⟩
    rcases lt_or_ge u p' with h3 | h3
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
    rcases le_or_gt u q' with h4 | h4
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, hu.2⟩)))
  have hout : ∀ u, u ∈ Ioo A₀ p ∨ u ∈ Ioo q p' ∨ u ∈ Ioo q' B₃ → f (γ u) = γ u := by
    rintro u (h1 | h1 | h1) <;>
      exact hfix u ⟨by linarith [h1.1], by linarith [h1.2]⟩
        (fun hI => by linarith [h1.1, h1.2, hI.1, hI.2]) fun hI => by
          linarith [h1.1, h1.2, hI.1, hI.2]
  set H₀ : ℝ → ℝ := fun r => h (f (γ r))
  have hkeep : ∀ u, u ∈ Ioo A₀ p ∨ u ∈ Ioo q p' ∨ u ∈ Ioo q' B₃ → deriv H₀ u = deriv gh u := by
    intro u hu
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_Ioo.union (isOpen_Ioo.union isOpen_Ioo)).mem_nhds hu] with r hr
    exact congrArg h (hout r hr)
  have hdbot : ∀ u ∈ Icc p q, deriv H₀ u = deriv τ u := fun u hu => by
    have hev : H₀ =ᶠ[𝓝 u] fun r => t₀ + τ r := eventually_of_mem
      (isOpen_Ioo.mem_nhds (show u ∈ Ioo (p - η) (q + η) from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)) fun r hr => (hbot r hr).2.1
    rw [hev.deriv_eq, deriv_const_add]
  have hdtop : ∀ u ∈ Icc p' q', deriv H₀ u = -deriv τ' u := fun u hu => by
    have hev : H₀ =ᶠ[𝓝 u] fun r => t₁ - τ' r := eventually_of_mem
      (isOpen_Ioo.mem_nhds (show u ∈ Ioo (p' - η') (q' + η') from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)) fun r hr => (htop r hr).2.1
    rw [hev.deriv_eq, deriv_const_sub]
  have hneg : ∀ u ∈ Ioo A₀ m, deriv H₀ u < 0 := fun u hu => by
    rcases lt_or_ge u p with h1 | h1
    · rw [hkeep u (Or.inl ⟨hu.1, h1⟩)]
      exact hfall u ⟨hu.1.le, by linarith⟩
    · rw [hdbot u ⟨h1, by linarith [hu.2]⟩]
      exact hdn u ⟨h1, hu.2⟩
  have hpos : ∀ u ∈ Ioo m m', 0 < deriv H₀ u := fun u hu => by
    rcases le_or_gt u q with h1 | h1
    · rw [hdbot u ⟨by linarith [hu.1], h1⟩]
      exact hup u ⟨hu.1, h1⟩
    rcases lt_or_ge u p' with h2 | h2
    · rw [hkeep u (Or.inr (Or.inl ⟨h1, h2⟩))]
      exact hrise u ⟨by linarith, by linarith⟩
    · rw [hdtop u ⟨h2, by linarith [hu.2]⟩]
      exact neg_pos.2 (hdn' u ⟨h2, hu.2⟩)
  have hneg' : ∀ u ∈ Ioo m' B₃, deriv H₀ u < 0 := fun u hu => by
    rcases le_or_gt u q' with h1 | h1
    · rw [hdtop u ⟨by linarith [hu.1], h1⟩]
      exact neg_neg_of_pos (hup' u ⟨hu.1, h1⟩)
    · rw [hkeep u (Or.inr (Or.inr ⟨h1, hu.2⟩))]
      exact hfall' u ⟨by linarith, hu.2.le⟩
  have hpa : H₀ p = H₀ a₁ := by
    simp only [H₀]
    rw [(hbot p ⟨by linarith, by linarith⟩).2.1, (hbot a₁ ⟨by linarith, by linarith⟩).2.1, hτa]
  have hqb : H₀ q' = H₀ b₁ := by
    simp only [H₀]
    rw [(htop q' ⟨by linarith, by linarith⟩).2.1, (htop b₁ ⟨by linarith, by linarith⟩).2.1, hτb]
  have hheight : ∀ u ∈ Ioo A₀ B₃, H₀ u ∈ Ioo t₀ t₁ := by
    intro u hu
    simp only [H₀]
    rcases hcases u hu with h1 | h1 | h1 | h1 | h1
    · exact (hbot u h1).2.1 ▸ (hbot u h1).1
    · exact (htop u h1).2.1 ▸ (htop u h1).1
    · rw [hout u (Or.inl h1)]
      have hu' : u ∈ Icc A₀ A₁ := ⟨h1.1.le, by linarith [h1.2]⟩
      exact ⟨hA₁t ▸ hanti hu' (right_mem_Icc.2 hA.le) (by linarith [h1.2]),
        (hanti (left_mem_Icc.2 hA.le) hu' h1.1).trans_le hA₀⟩
    · rw [hout u (Or.inr (Or.inl h1))]
      have hu' : u ∈ Icc B₁ A₂ := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      exact ⟨hB₁t ▸ hmono (left_mem_Icc.2 hBA.le) hu' (by linarith [h1.1]),
        hA₂t ▸ hmono hu' (right_mem_Icc.2 hBA.le) (by linarith [h1.2])⟩
    · rw [hout u (Or.inr (Or.inr h1))]
      have hu' : u ∈ Icc B₂ B₃ := ⟨by linarith [h1.1], h1.2.le⟩
      exact ⟨hB₃.trans_lt (hanti' hu' (right_mem_Icc.2 hB.le) h1.2),
        hB₂t ▸ hanti' (left_mem_Icc.2 hB.le) hu' (by linarith [h1.1])⟩
  -- the parameter of the foot
  obtain ⟨hymn, hyI⟩ := monotone_of_strictMonoOn_of_eq_off (hpm.trans (hma.trans haq)) hym hyl hyr
  obtain ⟨hymn', hyI'⟩ :=
    monotone_of_strictMonoOn_of_eq_off (hpb.trans (hbm.trans hmq)) hym' hyl' hyr'
  obtain ⟨ν, hνs, hνmono, hνmem, hνy, hνy'⟩ :=
    exists_joined_runs hy hy' hqp hymn hyI hymn' hyI' hyr hyl'
  have hWl'' : W' (-1) = levelProj h Θ T (γ B₁) :=
    hWl'.trans (hfoot₁ A₂ (right_mem_Icc.2 hBA.le))
  have hcarry : ∀ {u v : ℝ} {x : M}, h (f (γ u)) = v → f (γ u) = Θ (v - T) x →
      levelProj h Θ T (f (γ u)) = x := by
    intro u v x hv hx
    simp only [levelProj, hv]
    rw [hx, ← hΘ.map_add, sub_add_sub_cancel, sub_self, hΘ.map_zero]
  have hlo : ∀ u ∈ Ioo A₀ B₃, u < p' →
      levelProj h Θ T (f (γ u)) = W (y u) := by
    intro u hu hup'
    rcases hcases u hu with h1 | h1 | h1 | h1 | h1
    · exact hcarry (hbot u h1).2.1 (hbot u h1).2.2
    · rw [hcarry (htop u h1).2.1 (htop u h1).2.2, hyl' u hup'.le,
        hyr u (by linarith [h1.1]), hWr, hWl'']
    · rw [hyl u h1.2.le, hWl, ← hfoot₀ u ⟨hu.1.le, by linarith [h1.2]⟩, hout u (Or.inl h1)]
    · rw [hyr u h1.1.le, hWr, ← hfoot₁ u ⟨by linarith [h1.1], by linarith [h1.2]⟩,
        hout u (Or.inr (Or.inl h1))]
    · linarith [h1.1]
  have hhi : ∀ u ∈ Ioo A₀ B₃, q < u →
      levelProj h Θ T (f (γ u)) = W' (y' u) := by
    intro u hu hqu
    rcases hcases u hu with h1 | h1 | h1 | h1 | h1
    · rw [hcarry (hbot u h1).2.1 (hbot u h1).2.2, hyr u hqu.le,
        hyl' u (by linarith [h1.2]), hWr, hWl'']
    · exact hcarry (htop u h1).2.1 (htop u h1).2.2
    · linarith [h1.2]
    · rw [hyl' u h1.2.le, hWl'', ← hfoot₁ u ⟨by linarith [h1.1], by linarith [h1.2]⟩,
        hout u (Or.inr (Or.inl h1))]
    · rw [hyr' u h1.1.le, hWr', ← hfoot₂ u ⟨by linarith [h1.1], hu.2.le⟩,
        hout u (Or.inr (Or.inr h1))]
  refine ⟨f, ν, p, m, a₁, q, p', b₁, m', q', hf, hord, hfix, hheight,
    ⟨hneg, hpos, hneg', hpa, hqb⟩, ⟨hνs, hνmono, hνmem, fun u hu => ?_, fun u hu => ?_, ?_, ?_,
      ?_, ?_⟩, fun u hu => ?_⟩
  · rw [hνy u (by linarith), hyl u hu]
  · rw [hνy' u (by linarith), hyr' u hu]
    norm_num
  · have hev : ν =ᶠ[𝓝 m] y :=
      eventually_of_mem (Iio_mem_nhds (show m < p' by linarith)) fun r hr => hνy r hr
    rw [hev.deriv_eq]
    exact hyd m hm
  · have hev : ν =ᶠ[𝓝 m'] fun r => 2 + y' r :=
      eventually_of_mem (Ioi_mem_nhds (show q < m' by linarith)) fun r hr => hνy' r hr
    rw [hev.deriv_eq, deriv_const_add]
    exact hyd' m' hm'
  · rw [hνy a₁ (by linarith)]
    refine ⟨?_, by linarith [hyζ a₁ ⟨by linarith, le_rfl⟩]⟩
    rw [← hyl p le_rfl]
    exact hym ⟨le_rfl, by linarith⟩ ⟨by linarith, haq.le⟩ (hpm.trans hma)
  · rw [hνy' b₁ (by linarith)]
    refine ⟨by linarith [hyζ' b₁ ⟨le_rfl, by linarith⟩], ?_⟩
    rw [show (3 : ℝ) = 2 + y' q' by rw [hyr' q' le_rfl]; norm_num, add_lt_add_iff_left]
    exact hym' ⟨hpb.le, by linarith⟩ ⟨by linarith, le_rfl⟩ (hbm.trans hmq)
  · rcases lt_or_ge u p' with h1 | h1
    · rw [hνy u h1]
      refine ⟨fun _ => hlo u hu h1, fun h2 => ?_⟩
      rw [hlo u hu h1, show y u = 1 by linarith [(hyI u).2], hWr,
        show (1 : ℝ) - 2 = -1 by norm_num, hWl'']
    · have h2 := hqp.trans_le h1
      rw [hνy' u h2, add_sub_cancel_left]
      refine ⟨fun h3 => ?_, fun _ => hhi u hu h2⟩
      rw [hhi u hu h2, show y' u = -1 by linarith [(hyI' u).1], hWl'',
        show (2 : ℝ) + -1 = 1 by norm_num, hWr]

end Manifold3.SeifertIsotopy.Thin
