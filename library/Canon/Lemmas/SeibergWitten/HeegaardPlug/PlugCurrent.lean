/-
Currents of small energy on manifolds with a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel

/-!
# Currents in the plug

A current from the zeros of the curves `a` to those of the curves `b` that vanishes outside the plug
consists of one line for each curve, and of a multiple of the short orbit. So it gives a generator
of the Floer complex of the Heegaard diagram. Currents of small energy are of this kind.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_torus`: the generator of a current.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.vanishesAt_of_notMem`: where a current vanishes.
-/

open Filter HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField.IsVariant

/-- If one point is chosen for each of the sets `A k`, then the points form a tuple in the torus of
these sets. -/
private theorem exists_mem_torus {S : Type*} [TopologicalSpace S] {g : ℕ} {s : Finset S}
    {m : s → ℕ} {i : s → Fin g} {A : Fin g → Set S} (h0 : ∀ p, m p ≠ 0)
    (hA : ∀ p : s, (p : S) ∈ A (i p)) (h1 : ∀ k, ∑ p with i p = k, m p = 1) :
    (∃ y ∈ torus A, points y = s.val) ∧ ∀ p, m p = 1 := by
  have h2 (p : s) : m p = 1 := le_antisymm ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (by simp)).trans_eq (h1 (i p))) (Nat.one_le_iff_ne_zero.2 (h0 p))
  simp only [h2, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_eq_one] at h1
  choose P hP using h1
  have h3 (k : Fin g) (p : s) : i p = k ↔ p = P k := by simpa using Finset.ext_iff.1 (hP k) p
  refine ⟨⟨SymmetricProductSpace.mk fun k => (P k : S), ⟨_, fun k => ?_, rfl⟩, ?_⟩, h2⟩
  · have h4 := hA (P k)
    rwa [(h3 k _).2 rfl] at h4
  · refine (Multiset.Nodup.ext (nodup_points_mk.2 fun k l h => ?_) s.nodup).2 fun p => ?_
    · rw [← (h3 k _).2 rfl, (h3 l _).2 (Subtype.ext h)]
    · rw [mem_points_mk]
      exact ⟨fun ⟨k, hk⟩ => hk ▸ (P k).2, fun hp => ⟨i ⟨p, hp⟩, by rw [← (h3 _ ⟨p, hp⟩).1 rfl]⟩⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o}
  {Λ : (M → Fin 3 → ℝ) → ℝ} {γ : ℝ → M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
private theorem ne_of_mem_range (hD : IsPlugDiagram a b c T) {p : S} {i : Fin g}
    (hp : p ∈ range (a i)) : p ≠ c.symm 0 := fun h =>
  disjoint_left.1 (hD.disjoint_lower i) hp ⟨0, by simp, h.symm⟩

/-- A function that is one near a given zero, and zero near the others. -/
private theorem exists_bump (h : F.IsVariant A G E μ) (e : Fin g ⊕ Fin g) :
    let z : Fin g ⊕ Fin g → M := Sum.elim (fun i => F.lower i 0) fun i => F.upper i 0
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, G.field x = 0 → ∀ᶠ w in 𝓝 x, f w = f x) ∧
      ∀ e', f (z e') = if e' = e then 1 else 0 := by
  intro z
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (z e)).mem_iff.1
    (((toFinite (z '' {e}ᶜ)).isClosed.isOpen_compl).mem_nhds fun ⟨e', he', h1⟩ =>
      he' (h.injective_zero h1))
  have h1 (e' : Fin g ⊕ Fin g) (he : e' ≠ e) : f =ᶠ[𝓝 (z e')] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h2 => hf h2 ⟨e', he, rfl⟩
  have h2 (e' : Fin g ⊕ Fin g) : f (z e') = if e' = e then 1 else 0 := by
    split_ifs with he
    · rw [he, f.eq_one]
    · exact (h1 e' he).self_of_nhds
  refine ⟨f, f.contMDiff, fun x hx => ?_, h2⟩
  obtain ⟨e', rfl⟩ : ∃ e', x = z e' := by
    obtain ⟨i, rfl | rfl⟩ := h.eq_of_field_eq_zero x hx
    exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]
  obtain rfl | he := eq_or_ne e' e
  · filter_upwards [f.eventuallyEq_one] with w hw
    rw [hw, h2, if_pos rfl]
    rfl
  · filter_upwards [h1 e' he] with w hw
    rw [hw, h2, if_neg he]
    rfl

/-- Lines from the zeros of the curves `a` to those of the curves `b` with the same boundary as a
current: there is one line for each curve. -/
private theorem sum_eq_one (h : F.IsVariant A G E μ) {J : Type*} [Fintype J] {m : J → ℕ}
    {i j : J → Fin g} (hf : ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (∀ x, G.field x = 0 → ∀ᶠ w in 𝓝 x, f w = f x) → ∑ l, (f (F.upper l 0) - f (F.lower l 0)) =
        ∑ p, m p * (f (F.upper (j p) 0) - f (F.lower (i p) 0))) :
    (∀ l, ∑ p with i p = l, m p = 1) ∧ ∀ l, ∑ p with j p = l, m p = 1 := by
  have h1 (e : Fin g ⊕ Fin g) :
      ∑ l, ((if .inr l = e then 1 else 0) - if .inl l = e then 1 else 0 : ℝ) =
        ∑ p, m p * ((if .inr (j p) = e then 1 else 0) - if .inl (i p) = e then 1 else 0 : ℝ) := by
    obtain ⟨f, h1, h2, h3⟩ := h.exists_bump e
    simpa only [← h3, Sum.elim_inl, Sum.elim_inr] using hf f h1 h2
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have h2 := h1 (.inl l)
    simp at h2
    rw [Finset.sum_filter]
    exact_mod_cast h2.symm
  · have h2 := h1 (.inr l)
    simp at h2
    rw [Finset.sum_filter]
    exact_mod_cast h2.symm

open Classical in
/-- **Currents that vanish outside the plug** consist of one line for each curve and of the short
orbit. -/
theorem exists_torus [CompactSpace M] [RiemannSurface S] (hD : IsPlugDiagram a b c T)
    (h : F.IsVariant A G E μ)
    (hΛ : G.IsCurrent (fun i => F.lower i 0) (fun i => F.upper i 0) Λ)
    (hm : ∀ x ∈ F.middle, ∃ m : ℕ, G.HasMultiplicity Λ m x)
    (hb : ∀ x ∈ F.outside, G.HasMultiplicity Λ 0 x) :
    ∃ y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j), ∃ k : ℕ,
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (5 / 4) (7 / 4) →
        G.HasMultiplicity Λ (if q.1 ∈ points y then 1 else 0) (F.page q)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ F.short.radius / 2 →
        G.HasMultiplicity Λ (if p.2 = 0 then k else 0) (F.short p)) ∧
      |Λ (fun x k => G.form x fun _ => G.frame k x) - (F.action y + k)| ≤ g * μ := by
  have hI := FloerAnalysis.finite_curves_inter hD.isCurveFamily_lower hD.isCurveFamily_upper
    hD.crosses
  have hr (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ ≤ F.short.radius / 2 := by
    simpa using (half_pos F.short.radius_pos).le
  have hl (i : Fin g) := (h.isSimpleZero_lower i).1
  have hu (i : Fin g) := (h.isSimpleZero_upper i).1
  -- the multiplicities at the points of the curves
  have hp0 (p : S) (hp : p ∈ ⋃ i, range (a i)) : p ≠ c.symm 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ne_of_mem_range hD hi
  have hs0 (p : S) (hp : p ≠ c.symm 0) : (p, 3 / 2) ∈ F.page.source :=
    mem_page_source_of_mem_Ioo hp (by norm_num)
  have hpm (p : S) : ∃ m : ℕ, p ≠ c.symm 0 → G.HasMultiplicity Λ m (F.page (p, 3 / 2)) := by
    by_cases hp : p = c.symm 0
    · exact ⟨0, fun h => absurd hp h⟩
    · obtain ⟨m, h1⟩ := hm _ (F.page_mem_middle (hs0 p hp) (by norm_num))
      exact ⟨m, fun _ => h1⟩
  choose m hpm using hpm
  set s : Finset S := {p ∈ hI.toFinset | m p ≠ 0}
  have hsI (p : S) : p ∈ s ↔ p ∈ (⋃ i, range (a i)) ∩ ⋃ j, range (b j) ∧ m p ≠ 0 := by simp [s]
  have hγ (p : s) : ∃ i j γ, F.IsLine G μ p i j γ := by
    obtain ⟨h1, h2⟩ := (hsI p).1 p.2
    exact h.exists_isLine (hΛ.isInvariant hl hu) hb (hp0 p h1.1) h2 (hpm p (hp0 p h1.1))
  choose i j γ hγ using hγ
  obtain ⟨k, hk⟩ := hm (F.short (0, 0)) (.inr ⟨_, hr 0, rfl⟩)
  let n (e : Option s) : ℕ := e.elim k fun p => m p
  let D (e : Option s) : Set ℝ := e.elim (Ioc 0 1) fun _ => univ
  let C (e : Option s) : ℝ → M := e.elim (fun t => F.short (t, 0)) γ
  have hC (e : Option s) : G.IsOrbit (D e) (C e) := by
    rcases e with _ | p
    · exact h.isOrbit_short
    · have h1 := hγ p
      exact h1.isTrajectory.isOrbit_univ (h1.apply_zero ▸ h.field_ne_zero (F.page_mem_middle
        (hs0 p (hp0 p ((hsI p).1 p.2).1.1)) (by norm_num))) h1.tendsto_atBot h1.tendsto_atTop
          (hl _) (hu _)
  have hpage (q : S × ℝ) (hq : q ∈ F.page.source) (ht : q.2 ∈ Ioo (5 / 4 : ℝ) (7 / 4)) :
      ∑ e, n e * (if F.page q ∈ range (C e) then 1 else 0) = if q.1 ∈ s then m q.1 else 0 := by
    have h1 : F.page q ∉ range (C none) := fun ⟨t, ht⟩ =>
      F.winding_page_ne_zero hq ((F.winding_eq_zero_iff _).2 ⟨t, ht.symm⟩)
    have h2 (p : s) : F.page q ∈ range (C (some p)) ↔ q.1 = p :=
      h.page_mem_range_iff (hγ p) (hp0 p ((hsI p).1 p.2).1.1) hq ht
    rw [Fintype.sum_option, if_neg h1, mul_zero, zero_add]
    simp only [h2, n, Option.elim]
    rw [Finset.sum_coe_sort s fun p => m p * if q.1 = p then 1 else 0]
    simp
  have hshort (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ F.short.radius / 2) :
      ∑ e, n e * (if F.short p ∈ range (C e) then 1 else 0) = if p.2 = 0 then k else 0 := by
    have h1 : F.short p ∈ range (C none) ↔ p.2 = 0 :=
      ⟨fun ⟨t, ht⟩ => ((F.short.eq_iff (t, 0) p (by simpa using F.short.radius_pos)
        (by linarith [F.short.radius_pos])).1 ht).1.symm,
        fun h1 => ⟨p.1, congrArg F.short (Prod.ext rfl h1.symm)⟩⟩
    have h2 (p' : s) : F.short p ∉ range (C (some p')) := h.short_notMem_range (hγ p') hp
    rw [Fintype.sum_option]
    simp [h1, h2, n]
  -- the current is a sum of lines
  obtain ⟨h1, h2⟩ := (hΛ.isInvariant hl hu).eq_sum (n := n) hC fun γ' hγ' h0 => by
    by_cases h1 : ∃ t, γ' t ∈ F.outside
    · obtain ⟨t, ht⟩ := h1
      refine ⟨t, ?_⟩
      rw [Finset.sum_eq_zero]
      · exact hb _ ht
      · rintro (_ | p) -
        · rw [if_neg, mul_zero]
          rintro ⟨r, hr⟩
          exact F.winding_ne_zero_of_mem_outside ht ((F.winding_eq_zero_iff _).2 ⟨r, hr.symm⟩)
        · rw [if_neg, mul_zero]
          rintro ⟨r, hr : γ p r = γ' t⟩
          exact (hγ p).notMem_outside r (hr ▸ ht)
    by_cases h2 : ∃ t, F.winding (γ' t) = 0
    · obtain ⟨t, ht⟩ := h2
      obtain ⟨r, hr'⟩ := (F.winding_eq_zero_iff _).1 ht
      have h3 : γ' (-r + t) = F.short (0, 0) := by
        simpa using hγ'.eq_of_eq h.isOrbit_short.isTrajectory hr' (-r)
      refine ⟨-r + t, ?_⟩
      rwa [h3, hshort _ (hr 0), if_pos rfl]
    · push Not at h1 h2
      obtain ⟨i', j', p, hp, ⟨t, ht⟩, -⟩ := h.exists_mem_range γ' hγ' h0 h1 h2
      have hp' : p ∈ (⋃ i, range (a i)) ∩ ⋃ j, range (b j) :=
        ⟨mem_iUnion.2 ⟨i', hp.1⟩, mem_iUnion.2 ⟨j', hp.2⟩⟩
      refine ⟨t, ?_⟩
      have h3 : (if p ∈ s then m p else 0) = m p := ite_eq_left_iff.2 fun h3 => by
        simpa [hsI, hp', eq_comm] using h3
      rw [ht, hpage _ (hs0 p (hp0 p hp'.1)) (by norm_num), h3]
      exact hpm p (hp0 p hp'.1)
  -- there is one line for each curve
  obtain ⟨h3, h4⟩ := h.sum_eq_one (m := fun p : s => m p) (i := i) (j := j) fun f hf hf0 => by
    have h3 := h1 _ (ExactField.isTestForm_gradient hf hf0)
    have h4 := (ExactField.isInvariant_intervalIntegral h.isOrbit_short.isTrajectory (T := 1)
      ((F.short.eq_iff _ _ (by simpa using F.short.radius_pos)
        (by simpa using F.short.radius_pos)).2 ⟨rfl, -1, by simp [F.short_period]⟩)).2 f hf
    rw [intervalIntegral.integral_of_le zero_le_one] at h4
    have h5 (p : s) := (ExactField.isInvariant_integral (hγ p).isTrajectory (hγ p).tendsto_atBot
      (hγ p).tendsto_atTop (hl _) (hu _)).2 f hf hf0
    rw [hΛ.map_gradient hf hf0, Fintype.sum_option] at h3
    simpa [n, D, C, h4, h5] using h3
  obtain ⟨⟨y, hy, hys⟩, hm1⟩ := exists_mem_torus (A := fun l => range (a l))
    (fun p => ((hsI p).1 p.2).2) (fun p => (hγ p).mem_lower) h3
  obtain ⟨⟨y', hy', hys'⟩, -⟩ := exists_mem_torus (A := fun l => range (b l))
    (fun p => ((hsI p).1 p.2).2) (fun p => (hγ p).mem_upper) h4
  obtain rfl : y = y' := SymmetricProductSpace.ext (hys.trans hys'.symm)
  refine ⟨y, ⟨hy, hy'⟩, k, fun q hq ht => ?_, fun p hp => ?_, ?_⟩
  · have h5 : (if q.1 ∈ points y then 1 else 0) = if q.1 ∈ s then m q.1 else 0 := by
      simp only [hys, Finset.mem_val]
      split_ifs with h5
      exacts [(hm1 ⟨_, h5⟩).symm, rfl]
    rw [h5, ← hpage q hq ht]
    exact h2 _ (h.field_ne_zero (F.page_mem_middle hq ht))
  · rw [← hshort p hp]
    exact h2 _ (h.field_ne_zero (.inr ⟨p, hp, rfl⟩))
  -- the energy
  have h5 : ∫ t in Ioc (0 : ℝ) 1, G.density (F.short (t, 0)) = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans h.integral_short
    have h5 : F.short (t, 0) ∉ A := h.notMem (.inr ⟨_, hr t, rfl⟩)
    simp only [ExactField.density, h.field_eq h5, h.vector_eq h5, h.form_eq _ h5]
  have h6 : F.action y = ∑ p : s, F.lineLength p := by
    rw [action, hys]
    exact (Finset.sum_coe_sort s F.lineLength).symm
  have h7 : s.card = g := (congrArg Multiset.card hys).symm.trans (card_points y)
  have h8 : ∑ e, n e * ∫ t in D e, G.density (C e t) = k + ∑ p : s, ∫ t, G.density (γ p t) := by
    simp [Fintype.sum_option, n, D, C, h5, hm1]
  rw [hΛ.eq_sum_integral h.hasMildZeros hC h1, h8, h6, add_comm (k : ℝ), add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ =>
    (hγ p).abs_integral_sub_le).trans_eq ?_)
  simp [h7]

/-- **Currents vanish off their lines**, if they vanish outside the plug. -/
theorem vanishesAt_of_notMem [CompactSpace M] {y : SymmetricProductSpace S g} {k : ℕ}
    (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ)
    (hΛ : G.IsCurrent (fun i => F.lower i 0) (fun i => F.upper i 0) Λ)
    (hb : ∀ x ∈ F.outside, G.HasMultiplicity Λ 0 x)
    (hy : ∀ q ∈ F.page.source, q.2 ∈ Ioo (5 / 4) (7 / 4) → q.1 ∉ points y →
      G.HasMultiplicity Λ 0 (F.page q))
    (hk : k = 0 → ∀ t, G.HasMultiplicity Λ 0 (F.short (t, 0))) (hγ : G.IsTrajectory γ)
    (h0 : G.field (γ 0) ≠ 0) (hγy : ∀ p ∈ points y, F.page (p, 3 / 2) ∉ range γ)
    (hγk : k ≠ 0 → F.winding (γ 0) ≠ 0) : G.VanishesAt Λ (γ 0) := by
  by_cases h1 : ∃ t, F.winding (γ t) = 0
  · obtain ⟨t, ht⟩ := h1
    obtain ⟨r, hr⟩ := (F.winding_eq_zero_iff _).1 ht
    have h2 : γ 0 = F.short (-t + r, 0) := by
      simpa using hγ.eq_of_eq h.isOrbit_short.isTrajectory hr (-t)
    rw [h2]
    exact (hk (by_contra fun h3 => hγk h3 ((F.winding_eq_zero_iff _).2 ⟨_, h2⟩)) _).vanishesAt
  have hi := hΛ.isInvariant (fun i => (h.isSimpleZero_lower i).1)
    fun i => (h.isSimpleZero_upper i).1
  by_cases h2 : ∃ t, γ t ∈ F.outside
  · obtain ⟨t, ht⟩ := h2
    exact hi.vanishesAt_apply hγ (hb _ ht).vanishesAt 0
  push Not at h1 h2
  obtain ⟨i, j, p, hp, ⟨t, ht⟩, -⟩ := h.exists_mem_range γ hγ h0 h2 h1
  refine hi.vanishesAt_apply hγ (s := t) ?_ 0
  rw [ht]
  exact (hy _ (mem_page_source_of_mem_Ioo (ne_of_mem_range hD hp.1) (by norm_num)) (by norm_num)
    fun hpy => hγy p hpy ⟨t, ht⟩).vanishesAt

end SeibergWitten.HeegaardPlug.PlugField.IsVariant
