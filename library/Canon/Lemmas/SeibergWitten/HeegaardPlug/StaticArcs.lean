/-
The lines of a generator of a Heegaard diagram are arcs from zero to zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField

/-!
# The lines of a generator

If the tori of the curves of a Heegaard diagram meet in the point `x`, the constant disc `x` has a
surface: the product of the line and some arcs, which lead from zero to zero. In the pages these are
the lines of the points of `x`. Behind the pages they run to the axes of the handles.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_arcs`: the arcs.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.mem_of_mem_surface`: they are near the lines of
  the plug.
-/

open Complex HeegaardFloer Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Arcs that meet at their ends only, with the same domain. -/
private theorem exists_unit_arcs {J : Type*} [Finite J] {f : J → ℝ → M} {u v : J → ℝ}
    (huv : ∀ j, u j < v j) (hf : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 (f j) (Icc (u j) (v j)))
    (hi : ∀ j, InjOn (f j) (Icc (u j) (v j)))
    (hd : Pairwise fun i j => ∀ s ∈ Icc (u i) (v i), ∀ t ∈ Icc (u j) (v j), f i s = f j t →
      (s = u i ∨ s = v i) ∧ (t = u j ∨ t = v j)) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M), (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ i) (Icc 0 1)) ∧
      (∀ i, InjOn (γ i) (Icc 0 1)) ∧ (⋃ i, γ i '' Icc 0 1) = ⋃ j, f j '' Icc (u j) (v j) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ j, ∃ s ∈ Icc (u j) (v j), γ i t = f j s ∧
        (s = u j ∨ s = v j → t = 0 ∨ t = 1)) ∧
      ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ i t = γ i' t' →
        (i = i' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let φ (j : J) (t : ℝ) : ℝ := u j + t * (v j - u j)
  have h1 (j : J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ j t ∈ Icc (u j) (v j) := by
    have := sub_pos.2 (huv j)
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 this.le),
      by linarith [mul_le_mul_of_nonneg_right ht.2 this.le]⟩
  have h2 (j : J) {s t : ℝ} (h : φ j s = φ j t) : s = t :=
    mul_right_cancel₀ (sub_pos.2 (huv j)).ne' (add_left_cancel h)
  have h3 (j : J) {t : ℝ} (h : φ j t = u j ∨ φ j t = v j) : t = 0 ∨ t = 1 :=
    h.imp (fun h => h2 j (h.trans (by simp [φ]))) fun h => h2 j (h.trans (by simp [φ]))
  have h4 (j : J) {s : ℝ} (hs : s ∈ Icc (u j) (v j)) : ∃ t ∈ Icc (0 : ℝ) 1, φ j t = s := by
    have := sub_pos.2 (huv j)
    exact ⟨(s - u j) / (v j - u j), ⟨div_nonneg (sub_nonneg.2 hs.1) this.le,
      (div_le_one this).2 (by linarith [hs.2])⟩, by simp only [φ]; field_simp; ring⟩
  refine ⟨n, fun i t => f (e.symm i) (φ (e.symm i) t), fun i => ?_, fun i s hs t ht h => ?_, ?_,
    fun i t ht => ⟨_, _, h1 _ ht, rfl, h3 _⟩, fun i i' t ht t' ht' h => ?_⟩
  · refine (hf _).comp (t := Icc (u (e.symm i)) (v (e.symm i))) (ContDiff.contMDiff ?_).contMDiffOn
      fun t ht => h1 _ ht
    fun_prop
  · exact h2 _ (hi _ (h1 _ hs) (h1 _ ht) h)
  · refine subset_antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)
    · rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨_, mem_image_of_mem _ (h1 _ ht)⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, rfl⟩ := h4 j hs
      exact mem_iUnion.2 ⟨e j, t, ht, by simp⟩
  · obtain rfl | hii := eq_or_ne i i'
    · exact .inl ⟨rfl, h2 _ (hi _ (h1 _ ht) (h1 _ ht') h)⟩
    · exact .inr ((hd (e.symm.injective.ne hii) _ (h1 _ ht) _ (h1 _ ht') h).imp (h3 _) (h3 _))

/-- A continuous function that does not take the values between `a` and `b`. -/
private theorem le_of_isPreconnected {Q : Set ℝ} (hQ : IsPreconnected Q) {τ : ℝ → ℝ}
    (hτ : ContinuousOn τ Q) {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Q, τ t ∉ Ioo a b) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Q) (h₀ : b ≤ τ t₀) {t : ℝ} (ht : t ∈ Q) : b ≤ τ t := by
  by_contra! h1
  have h2 : τ t ≤ a := by
    by_contra! h2
    exact h t ht ⟨h2, h1⟩
  obtain ⟨s, hs, h3⟩ := hQ.intermediate_value ht ht₀ hτ
    (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Icc (τ t) (τ t₀))
  exact h s hs (h3 ▸ ⟨by linarith, by linarith⟩)

variable [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {x : SymmetricProductSpace S g}

/-- The points of a torus of curves are not the basepoint. -/
theorem IsPlugDiagram.notMem_image_closedBall (hD : IsPlugDiagram a b c T)
    (hx : x ∈ torus (range ∘ a)) {p : S} (hp : p ∈ points x) :
    p ∉ c.symm '' Metric.closedBall 0 2 := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
  exact disjoint_left.1 (hD.disjoint_lower k) (hf k)

theorem IsPlugDiagram.ne_basepoint (hD : IsPlugDiagram a b c T) (hx : x ∈ torus (range ∘ a)) {p : S}
    (hp : p ∈ points x) : p ≠ c.symm 0 :=
  fun h => hD.notMem_image_closedBall hx hp ⟨0, by simp, h.symm⟩

/-- The lines of the points of a torus of curves run in the pages. -/
private theorem mem_page_source (hD : IsPlugDiagram a b c T) (hε : ε ∈ Ioo 0 (1 / 4))
    (hx : x ∈ torus (range ∘ a)) {p : S} (hp : p ∈ points x) {t : ℝ}
    (ht : t ∈ Icc (1 + ε) (2 - ε)) : (p, t) ∈ F.page.source := by
  have h1 : 1 < t := by linarith [ht.1, hε.1]
  have h2 : t < 2 := by linarith [ht.2, hε.1]
  rw [F.page_source]
  exact ⟨hD.ne_basepoint hx hp, ⟨by linarith, by linarith⟩, fun h => absurd h1 h.not_gt,
    fun h => absurd h2 h.not_gt⟩

namespace AlignedField.IsGuided

variable {K κ ℓ η : ℝ} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {q : ℂ → SymmetricProductSpace S g}

/-- Behind the pages the lines of a disc begin at the ends of the pages. -/
theorem line_zero_eq_page (hG : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hd : 0 ≤ d)
    (j : Fin g ⊕ Fin g) (s : ℝ) : N.line j (ξ j (s, 0), 0) =
      F.page (P j (ξ j (s, 0)), 3 / 2 - zeroSign j * (1 / 2 - ε)) := by
  have h1 := N.lt_delay j
  have h2 := (hG.curve_mem j hμ s (t := 0) ⟨le_rfl, by nlinarith⟩).2
  have h3 := N.line_eq_page j (ξ j (s, 0)) 0 (by simpa using h2.2) ⟨h2.1.1, by positivity⟩
  rwa [add_zero] at h3

/-- At their ends the lines of a disc run into the axes of the handles. -/
theorem line_curve_eq_axis (hG : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hB : H.radius 1 < B)
    (j : Fin g ⊕ Fin g) (s : ℝ) {t : ℝ} (ht : t ∈ Ico (N.delay j - μ) (N.delay j)) :
    N.line j (ξ j (s, t), t) = N.handle j (spacePoint (H.radius ((N.delay j - t) / μ), 0)) := by
  rw [(hG.isGuide j).curve_eq_zero s t ht, N.line_eq_axis j hμ hB ht]

/-- The lines behind the pages meet the axes of the handles where they arrive. -/
theorem eq_of_line_eq_axis (hG : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hB : H.radius 1 < B)
    {i j : Fin g ⊕ Fin g} {s t : ℝ} (ht : t ∈ Ico 0 (N.delay i)) (hi : μ ≤ N.delay i) {r : ℝ}
    (hr : r ∈ Icc 0 (H.radius 1))
    (h : N.line i (ξ i (s, t), t) = N.handle j (spacePoint (r, 0))) :
    i = j ∧ r = H.radius ((N.delay i - t) / μ) := by
  have h1 := (hG.curve_mem i hμ s ht).2
  obtain rfl | hij := eq_or_ne i j
  · have h2 : H.radius 0 < r := by
      by_contra! h2
      exact N.line_ne_axis ((H.strictMono_radius one_pos).trans hB) h1 ⟨hr.1, h2⟩ h
    obtain ⟨s', hs', rfl⟩ := intermediate_value_Icc zero_le_one
      H.contDiff_radius.continuous.continuousOn ⟨h2.le, hr.2⟩
    have h3 : 0 < s' := H.strictMono_radius.lt_iff_lt.1 h2
    have h4 : N.delay i - μ * s' ∈ Ico 0 (N.delay i) := ⟨by nlinarith [hs'.2], by nlinarith⟩
    have h5 := hG.line_curve_eq_axis hμ hB i s ⟨by nlinarith [hs'.2], h4.2⟩
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hμ.ne'] at h5
    rw [← h5] at h
    obtain ⟨k, hk⟩ := ((N.isLineStrip i).eq_iff _ _ h1 (hG.curve_mem i hμ s h4).2).1 h
    refine ⟨rfl, congrArg H.radius ?_⟩
    rw [eq_div_iff hμ.ne']
    linarith [congrArg Prod.snd hk]
  · refine absurd h fun h => disjoint_left.1 (N.disjoint hij) (.inr ⟨_, h1, rfl⟩) (.inl (h ▸ ?_))
    exact (N.handle j).map_source (N.axis_mem_source j ((abs_of_nonneg hr.1).trans_lt
      (hr.2.trans_lt hB)))

variable (hD : IsPlugDiagram a b c T)
  (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hμ : 0 < μ)
  (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d)
  (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hℓ : 0 < ℓ)
  (hG : N.IsGuided K κ ℓ η (fun _ => x) G ξ V)

include hD hF hμ hε hd hx hℓ hG

/-- The lines of the points of `x` leave the pages at their ends, where they go on behind them. -/
private theorem exists_page_eq_line_of_mem {p : S} (hp : p ∈ points x) {t : ℝ}
    (ht : t ∈ Icc (1 + ε) (2 - ε)) (hA : F.page (p, t) ∈ A) :
    (t = 1 + ε ∨ t = 2 - ε) ∧ ∃ j, F.page (p, t) = N.line j (ξ j (0, 0), 0) := by
  have h1 : t = 1 + ε ∨ t = 2 - ε := by
    by_contra! h
    exact (hF _ (mem_page_source hD hε hx.1 hp ht) ⟨lt_of_le_of_ne ht.1 h.1.symm,
      lt_of_le_of_ne ht.2 h.2⟩).1 hA
  refine ⟨h1, ?_⟩
  obtain ⟨f, -, rfl⟩ := hx.1
  obtain ⟨k, -⟩ := mem_points_mk.1 hp
  have h2 (j : Fin g ⊕ Fin g) (hj : t = 3 / 2 - zeroSign j * (1 / 2 - ε)) :
      ∃ j, F.page (p, t) = N.line j (ξ j (0, 0), 0) := by
    obtain ⟨i, hi, rfl⟩ := (hG.points_eq j 0 0 ⟨neg_neg_of_pos hℓ, le_rfl⟩ p).1 hp
    exact ⟨i, by rw [hG.line_zero_eq_page hμ hd, hi, ← hj]⟩
  rcases h1 with rfl | rfl
  · exact h2 (.inl k) (by simp [zeroSign]; ring)
  · exact h2 (.inr k) (by simp [zeroSign]; ring)

/-- **The lines of a generator** are arcs that end on the axes of the handles. -/
theorem exists_arcs (hB : H.radius (d + 1) + 1 ≤ B) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 (H.radius 0)) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M), (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ i) (Icc 0 1)) ∧
      (∀ i, InjOn (γ i) (Icc 0 1)) ∧
      {y | (0, y) ∈ N.surface (fun _ => x) ξ} = (⋃ i, γ i '' Icc 0 1) ∪
        ⋃ j, (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc 0 r₀ ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ∀ r ∈ Icc 0 r₀, γ i t = N.handle j (spacePoint (r, 0)) →
        r = r₀ ∧ (t = 0 ∨ t = 1)) ∧
      ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ i t = γ i' t' →
        (i = i' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1)) := by
  have hR := H.strictMono_radius
  have h01 : H.radius 0 < H.radius (1 / 2) := hR (by norm_num)
  have h12 : H.radius (1 / 2) < H.radius 1 := hR (by norm_num)
  have hRB : H.radius 1 < B := by
    have := hR.monotone (by linarith : (1 : ℝ) ≤ d + 1)
    linarith
  have hN (j : Fin g ⊕ Fin g) : 2 * μ < N.delay j := by nlinarith [N.lt_delay j]
  let J := {p // p ∈ points x} ⊕ (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)
  let f : J → ℝ → M := Sum.elim (fun p t => F.page (p, t))
    (Sum.elim (fun j t => N.line j (ξ j (0, t), t)) fun j r => N.handle j (spacePoint (r, 0)))
  let u : J → ℝ := Sum.elim (fun _ => 1 + ε) (Sum.elim (fun _ => 0) fun _ => r₀)
  let v : J → ℝ := Sum.elim (fun _ => 2 - ε)
    (Sum.elim (fun j => N.delay j - μ / 2) fun _ => H.radius (1 / 2))
  have : Finite {p // p ∈ points x} := (points x).finite_toSet
  -- the points of the arcs
  have hp {p : S} (hp : p ∈ points x) {t : ℝ} (ht : t ∈ Icc (1 + ε) (2 - ε)) :
      (p, t) ∈ F.page.source := mem_page_source hD hε hx.1 hp ht
  have hl (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Icc 0 (N.delay j - μ / 2)) :
      t ∈ Ico 0 (N.delay j) := ⟨ht.1, by linarith [ht.2]⟩
  have hh (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Icc 0 (H.radius 1)) :
      spacePoint (r, 0) ∈ (N.handle j).source :=
    N.axis_mem_source j ((abs_of_nonneg hr.1).trans_lt (hr.2.trans_lt hRB))
  have hc {r : ℝ} (hr : r ∈ Icc r₀ (H.radius (1 / 2))) : r ∈ Icc 0 (H.radius 1) :=
    ⟨hr₀.1.le.trans hr.1, hr.2.trans h12.le⟩
  have hs {r r' : ℝ} (h : spacePoint (r, 0) = spacePoint (r', 0)) : r = r' := by
    simpa [spacePoint] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  have hjj {i j : Fin g ⊕ Fin g} {r r' : ℝ} (hr : r ∈ Icc 0 (H.radius 1))
      (hr' : r' ∈ Icc 0 (H.radius 1))
      (h : N.handle i (spacePoint (r, 0)) = N.handle j (spacePoint (r', 0))) : i = j ∧ r = r' := by
    obtain rfl | hij := eq_or_ne i j
    · exact ⟨rfl, hs ((N.handle i).injOn (hh i hr) (hh i hr') h)⟩
    · exact absurd ((N.handle j).map_source (hh j hr')) fun h' => disjoint_left.1 (N.disjoint hij)
        (.inl ((N.handle i).map_source (hh i hr))) (.inl (h ▸ h'))
  have hab {p : S} (hp' : p ∈ points x) {t : ℝ} (ht : t ∈ Icc (1 + ε) (2 - ε)) {j : Fin g ⊕ Fin g}
      {t' : ℝ} (ht' : t' ∈ Icc 0 (N.delay j - μ / 2))
      (h : F.page (p, t) = N.line j (ξ j (0, t'), t')) : (t = 1 + ε ∨ t = 2 - ε) ∧ t' = 0 := by
    have h1 := (hG.curve_mem j hμ 0 (hl j ht')).2
    obtain h0 | h0 := ht'.1.eq_or_lt
    · subst h0
      rw [hG.line_zero_eq_page hμ hd] at h
      have h2 := N.page_mem j (ξ j (0, 0)) 0 (by simpa using h1.2) ⟨h1.1.1, by positivity⟩
      rw [add_zero] at h2
      have h3 : t = 3 / 2 - zeroSign j * (1 / 2 - ε) :=
        congrArg Prod.snd (F.page.injOn (hp hp' ht) h2 h)
      refine ⟨?_, rfl⟩
      rcases j with j | j
      · exact .inl (h3.trans (by simp [zeroSign]; ring))
      · exact .inr (h3.trans (by simp [zeroSign]; ring))
    · obtain ⟨h2, i, h3⟩ := hG.exists_page_eq_line_of_mem hD hF hμ hε hd hx hℓ hp' ht
        (h ▸ N.line_mem j _ h1 h0)
      refine ⟨h2, ?_⟩
      have h4 := (hG.curve_mem i hμ 0 (t := 0) ⟨le_rfl, by linarith [hN i]⟩).2
      rw [h3] at h
      obtain rfl | hij := eq_or_ne i j
      · obtain ⟨k, hk⟩ := ((N.isLineStrip i).eq_iff _ _ h4 h1).1 h
        exact congrArg Prod.snd hk
      · exact (disjoint_left.1 (N.disjoint hij) (.inr ⟨_, h4, rfl⟩) (.inr ⟨_, h1, h.symm⟩)).elim
  have hbc {i j : Fin g ⊕ Fin g} {t r : ℝ} (ht : t ∈ Icc 0 (N.delay i - μ / 2))
      (hr : r ∈ Icc 0 (H.radius (1 / 2)))
      (h : N.line i (ξ i (0, t), t) = N.handle j (spacePoint (r, 0))) :
      t = N.delay i - μ / 2 ∧ r = H.radius (1 / 2) := by
    have h1 := (hG.eq_of_line_eq_axis hμ hRB (hl i ht) (by linarith [hN i])
      ⟨hr.1, hr.2.trans h12.le⟩ h).2
    have h2 := (div_le_iff₀ hμ).1 (hR.le_iff_le.1 (h1 ▸ hr.2))
    have h3 : t = N.delay i - μ / 2 := le_antisymm ht.2 (by linarith)
    refine ⟨h3, h1.trans (congrArg H.radius ?_)⟩
    rw [h3]
    field_simp
    ring
  have hac {p : S} (hp : p ∈ points x) {t : ℝ} (ht : t ∈ Icc (1 + ε) (2 - ε)) {j : Fin g ⊕ Fin g}
      {r : ℝ} (hr : r ∈ Icc 0 (H.radius (1 / 2)))
      (h : F.page (p, t) = N.handle j (spacePoint (r, 0))) : False := by
    obtain ⟨-, i, h1⟩ := hG.exists_page_eq_line_of_mem hD hF hμ hε hd hx hℓ hp ht
      (h ▸ N.handle_subset j ((N.handle j).map_source (hh j ⟨hr.1, hr.2.trans h12.le⟩)))
    have h2 := hbc ⟨le_rfl, by linarith [hN i]⟩ hr (h1.symm.trans h)
    linarith [hN i]
  have hbb {i j : Fin g ⊕ Fin g} {t t' : ℝ} (ht : t ∈ Icc 0 (N.delay i - μ / 2))
      (ht' : t' ∈ Icc 0 (N.delay j - μ / 2))
      (h : N.line i (ξ i (0, t), t) = N.line j (ξ j (0, t'), t')) : i = j ∧ t = t' := by
    have h1 := (hG.curve_mem i hμ 0 (hl i ht)).2
    have h2 := (hG.curve_mem j hμ 0 (hl j ht')).2
    obtain rfl | hij := eq_or_ne i j
    · obtain ⟨k, hk⟩ := ((N.isLineStrip i).eq_iff _ _ h1 h2).1 h
      exact ⟨rfl, (congrArg Prod.snd hk).symm⟩
    · exact (disjoint_left.1 (N.disjoint hij) (.inr ⟨_, h1, rfl⟩) (.inr ⟨_, h2, h.symm⟩)).elim
  have hcr {r : ℝ} (hr : r ∈ Icc r₀ (H.radius (1 / 2))) : r ∈ Icc 0 (H.radius (1 / 2)) :=
    ⟨hr₀.1.le.trans hr.1, hr.2⟩
  have huv (k : J) : u k < v k := by
    rcases k with p | j | j
    · exact (by linarith [hε.2] : 1 + ε < 2 - ε)
    · exact (by linarith [hN j] : 0 < N.delay j - μ / 2)
    · exact hr₀.2.trans h01
  have hf (k : J) : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 (f k) (Icc (u k) (v k)) := by
    rcases k with p | j | j
    · exact (F.isSmoothChart_page.contMDiffOn.of_le (by simp)).comp
        (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun t ht => hp p.2 ht
    · intro t ht
      have h1 : ContDiffAt ℝ 1 (fun t => (ξ j (0, t), t)) t := by
        have h2 := ((hG.isGuide j).contDiffOn_curve.contDiffAt (x := (0, t))
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,
            (neg_neg_of_pos hℓ).trans_le (hl j ht).1, (hl j ht).2⟩)).of_le (m := 1) (by simp)
        exact (h2.comp t (by fun_prop)).prodMk contDiffAt_id
      exact (((N.isLineStrip j).contMDiffAt _ ((hG.curve_mem j hμ 0 (hl j ht)).2)).of_le
        (m := 1) (by simp)).comp_contMDiffWithinAt (f := fun t => (ξ j (0, t), t)) t
          h1.contMDiffAt.contMDiffWithinAt
    · refine ((N.isScaled j).isSmoothChart.contMDiffOn.of_le (by simp)).comp
        (ContDiff.contMDiff ?_).contMDiffOn fun r hr => hh j (hc hr)
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      exacts [contDiff_id, contDiff_const, contDiff_const]
  have hi (k : J) : InjOn (f k) (Icc (u k) (v k)) := by
    intro s hs t ht h
    rcases k with p | j | j
    · exact congrArg Prod.snd (F.page.injOn (hp p.2 hs) (hp p.2 ht) h)
    · exact (hbb hs ht h).2
    · exact (hjj (hc hs) (hc ht) h).2
  obtain ⟨n, γ, h1, h2, h3, h4, h5⟩ := exists_unit_arcs huv hf hi <| by
    rintro (p | i | i) (p' | j | j) hij s hs t ht h
    · exact (hij (congrArg Sum.inl (Subtype.ext (congrArg Prod.fst
        (F.page.injOn (hp p.2 hs) (hp p'.2 ht) h))))).elim
    · exact (hab p.2 hs ht h).imp_right .inl
    · exact (hac p.2 hs (hcr ht) h).elim
    · exact ((hab p'.2 ht hs h.symm).imp_right .inl).symm
    · exact (hij (by rw [(hbb hs ht h).1])).elim
    · exact (hbc hs (hcr ht) h).imp .inr .inr
    · exact (hac p'.2 ht (hcr hs) h.symm).elim
    · exact ((hbc ht (hcr hs) h.symm).imp .inr .inr).symm
    · exact (hij (by rw [(hjj (hc hs) (hc ht) h).1])).elim
  refine ⟨n, γ, h1, h2, ?_, fun i t ht j r hr h => ?_, h5⟩
  · rw [h3]
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ((⟨ζ, hζ, p, hp', -, h⟩ | ⟨j, t, ht, h⟩) | ⟨j, r, hr, h⟩)
      · have h6 : 2 - ζ.re ∈ Icc (1 + ε) (2 - ε) := ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
        exact .inl (mem_iUnion.2 ⟨.inl ⟨p, hp'⟩, _, h6, congrArg Prod.snd h⟩)
      · obtain h6 | h6 := le_or_gt t (N.delay j - μ / 2)
        · exact .inl (mem_iUnion.2 ⟨.inr (.inl j), t, ⟨ht.1, h6⟩, h⟩)
        · have h7 : 0 < (N.delay j - t) / μ := div_pos (sub_pos.2 ht.2) hμ
          have h8 : (N.delay j - t) / μ ≤ 1 / 2 := (div_le_iff₀ hμ).2 (by linarith)
          exact .inl (mem_iUnion.2 ⟨.inr (.inr j), H.radius ((N.delay j - t) / μ),
            ⟨hr₀.2.le.trans (hR.monotone h7.le), hR.monotone h8⟩,
            (hG.line_curve_eq_axis hμ hRB j 0 ⟨by linarith, ht.2⟩).symm.trans h⟩)
      · obtain h6 | h6 := le_total r r₀
        · exact .inr (mem_iUnion.2 ⟨j, r, ⟨hr.1, h6⟩, h⟩)
        · exact .inl (mem_iUnion.2 ⟨.inr (.inr j), r, ⟨h6, hr.2.trans h01.le⟩, h⟩)
    · rintro (h | h)
      · obtain ⟨p | j | j, t, ht, rfl⟩ := mem_iUnion.1 h
        · replace ht : t ∈ Icc (1 + ε) (2 - ε) := ht
          have h6 : 2 - t ∈ Icc ε (1 - ε) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          exact .inl (.inl ⟨⟨2 - t, F.height p⟩, h6, p, p.2, hD.ne_basepoint hx.1 p.2,
            Prod.ext (sub_self _) (by simp [discMap, f])⟩)
        · exact .inl (.inr ⟨j, t, hl j ht, rfl⟩)
        · obtain h6 | h6 := le_or_gt t (H.radius 0)
          · exact .inr ⟨j, t, ⟨hr₀.1.le.trans ht.1, h6⟩, rfl⟩
          · obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc one_half_pos.le
              H.contDiff_radius.continuous.continuousOn ⟨h6.le, ht.2⟩
            have h7 : 0 < s := hR.lt_iff_lt.1 h6
            have h8 := hG.line_curve_eq_axis hμ hRB j 0 (t := N.delay j - μ * s)
              ⟨by nlinarith [hs.2], by nlinarith⟩
            rw [sub_sub_cancel, mul_div_cancel_left₀ _ hμ.ne'] at h8
            exact .inl (.inr ⟨j, N.delay j - μ * s, ⟨by nlinarith [hN j, hs.2], by nlinarith⟩, h8⟩)
      · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 h
        exact .inr ⟨j, r, ⟨hr.1, hr.2.trans hr₀.2.le⟩, rfl⟩
  · obtain ⟨k, s, hs, h6, h7⟩ := h4 i t ht
    rw [h6] at h
    have hr' : r ∈ Icc 0 (H.radius (1 / 2)) := ⟨hr.1, by linarith [hr.2, hr₀.2]⟩
    rcases k with p | k | k
    · exact (hac p.2 hs hr' h).elim
    · linarith [(hbc hs hr' h).2, hr.2, hr₀.2]
    · obtain ⟨rfl, rfl⟩ := hjj (hc hs) ⟨hr.1, by linarith [hr.2, hr₀.2]⟩ h
      have h8 := le_antisymm hr.2 hs.1
      exact ⟨h8, h7 (.inl h8)⟩

omit hD hℓ in
/-- **The lines of a generator** are near those of the field of the plug. -/
theorem mem_of_mem_surface (hB : H.radius (d + 1) + 1 ≤ B)
    (hP : ∀ j, ∀ r : ℝ, P j r ∈ range (Sum.elim a b j))
    (hξ : ∀ j, ∀ t ∈ Ico 0 (N.delay j), (ξ j (0, t)).im = 0) {y : M}
    (hy : (0, y) ∈ N.surface (fun _ => x) ξ) :
    (∃ p ∈ points x, y ∈ F.closedLine p) ∨ y ∈ F.rims := by
  have hR := H.strictMono_radius
  have h12 : H.radius (1 / 2) < H.radius 1 := hR (by norm_num)
  have hRB : H.radius 1 < B := by
    have := hR.monotone (by linarith : (1 : ℝ) ≤ d + 1)
    linarith
  have hN (j : Fin g ⊕ Fin g) : 2 * μ < N.delay j := by nlinarith [N.lt_delay j]
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  -- the points behind the pages on the line of the point `r` of the curve
  let E (j : Fin g ⊕ Fin g) (r : ℝ) : Set M := {y | ∃ t, (P j r, t) ∈ F.page.source ∧
    F.page (P j r, t) = y ∧ 1 / 2 - ε ≤ zeroSign j * (3 / 2 - t)}
  have hE (j : Fin g ⊕ Fin g) (r : ℝ) : E j r ⊆ F.rims := by
    rintro _ ⟨t, ht, rfl, h⟩
    have h1 := hP j r
    rw [F.page_source] at ht
    rcases j with j | j
    · refine .inl ⟨(P (.inl j) r, t), ⟨⟨j, h1⟩, ?_, ?_⟩, rfl⟩
      · by_contra! h2
        exact ht.2.2.1 h2 j h1
      · simp only [zeroSign, Sum.elim_inl] at h
        linarith [hε.2]
    · refine .inr ⟨(P (.inr j) r, t), ⟨⟨j, h1⟩, ?_, ?_⟩, rfl⟩
      · simp only [zeroSign, Sum.elim_inr] at h
        linarith [hε.2]
      · by_contra! h2
        exact ht.2.2.2 h2 j h1
  -- paths in the set `A` do not come back to the pages
  have hQ {j : Fin g ⊕ Fin g} {r : ℝ} {γ : ℝ → M} {Q : Set ℝ} (hQ : IsPreconnected Q)
      (hγ : ContinuousOn γ Q)
      (h : ∀ t ∈ Q, ∃ t', (P j r, t') ∈ F.page.source ∧ F.page (P j r, t') = γ t) {t₀ : ℝ}
      (ht₀ : t₀ ∈ Q) (h₀ : γ t₀ ∈ E j r) (hA : ∀ t ∈ Q, t ≠ t₀ → γ t ∈ A) {t : ℝ} (ht : t ∈ Q) :
      γ t ∈ E j r := by
    choose! τ h1 h2 using h
    have h3 {t : ℝ} (ht : t ∈ Q) : τ t = (F.page.symm (γ t)).2 := by
      rw [← h2 t ht, F.page.left_inv (h1 t ht)]
    have h4 : ContinuousOn (fun t => zeroSign j * (3 / 2 - τ t)) Q := by
      refine continuousOn_const.mul (continuousOn_const.sub (.congr ?_ fun t ht => h3 ht))
      exact continuous_snd.comp_continuousOn (F.page.continuousOn_symm.comp hγ fun t ht =>
        h2 t ht ▸ F.page.map_source (h1 t ht))
    have h5 : 1 / 2 - ε ≤ zeroSign j * (3 / 2 - τ t₀) := by
      obtain ⟨t', h5, h6, h7⟩ := h₀
      have h8 : t' = τ t₀ :=
        congrArg Prod.snd (F.page.injOn h5 (h1 t₀ ht₀) (h6.trans (h2 t₀ ht₀).symm))
      rwa [h8] at h7
    refine ⟨τ t, h1 t ht, h2 t ht, le_of_isPreconnected hQ h4 (a := -(1 / 2 - ε))
      (by linarith [hε.2]) (fun t ht h6 => ?_) ht₀ h5 ht⟩
    obtain rfl | h7 := eq_or_ne t t₀
    · exact h6.2.not_ge h5
    · refine (hF _ (h1 t ht) ?_).1 (h2 t ht ▸ hA t ht h7)
      rcases j with j | j
      · simp only [zeroSign, Sum.elim_inl, mem_Ioo] at h6
        exact ⟨by linarith, by linarith⟩
      · simp only [zeroSign, Sum.elim_inr, mem_Ioo] at h6
        exact ⟨by linarith, by linarith⟩
  have hl (j : Fin g ⊕ Fin g) (r : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) :
      N.line j (r, t) ∈ E j r := by
    have h1 := (hG.curve_mem j hμ 0 ht).2.2
    have h2 := (hG.curve_mem j hμ 0 (t := 0) ⟨le_rfl, by linarith [hN j]⟩).2
    have h3 (s : ℝ) (hs : s ∈ Icc 0 t) : ((r : ℂ), s) ∈ lineDomain δ μ (-δ) (N.delay j) :=
      ⟨⟨h2.1.1.trans_le hs.1, hs.2.trans_lt ht.2⟩, by
        simpa using mul_pos (neg_lt_zero.1 h2.1.1) (Real.exp_pos _)⟩
    have h4 := N.page_mem j r 0 (by simpa using h2.1.1) ⟨h2.1.1, by positivity⟩
    refine hQ (γ := fun t => N.line j (r, t)) isPreconnected_Icc (fun s hs => ?_)
      (fun s hs => N.exists_page_eq_line j _ (h3 s hs)) (t₀ := 0) ⟨le_rfl, ht.1⟩
      ⟨_, h4, (N.line_eq_page j r 0 (by simpa using h2.1.1) ⟨h2.1.1, by positivity⟩).symm, ?_⟩
      (fun s hs h0 => N.line_mem j _ (h3 s hs) (lt_of_le_of_ne hs.1 h0.symm)) ⟨ht.1, le_rfl⟩
    · exact (ContinuousAt.comp (f := fun t : ℝ => ((r : ℂ), t))
        ((N.isLineStrip j).contMDiffAt _ (h3 s hs)).continuousAt (by fun_prop)).continuousWithinAt
    · linear_combination (ε - 1 / 2) * hσ j
  rcases hy with ((⟨ζ, hζ, p, hp, -, h⟩ | ⟨j, t, ht, h⟩) | ⟨j, r, hr, h⟩)
  · exact .inl ⟨p, hp, subset_closure ⟨(p, 2 - ζ.re), ⟨rfl, by linarith [hζ.2, hε.1],
      by linarith [hζ.1, hε.1]⟩, congrArg Prod.snd h⟩⟩
  · have h1 : ξ j (0, t) = ((ξ j (0, t)).re : ℂ) := Complex.ext rfl (by simpa using hξ j t ht)
    rw [h1] at h
    exact .inr (hE j _ (h ▸ hl j _ ht))
  obtain rfl : N.handle j (spacePoint (r, 0)) = y := h
  obtain h0 | h0 := hr.1.eq_or_lt
  · -- at the zeros
    have h1 : spacePoint (((0 : ℝ) : ℂ), 0) = 0 := by
      ext i
      fin_cases i <;> simp [spacePoint]
    rw [← h0, h1, N.handle_zero]
    rcases j with j | j
    · obtain ⟨f, hf, h2⟩ := hx.1
      refine .inl ⟨f j, h2 ▸ mem_points_mk.2 ⟨j, rfl⟩, mem_closure_of_tendsto
        (F.tendsto_lower j _ (hf j)) ?_⟩
      filter_upwards [Ioo_mem_nhdsGT one_lt_two] with t ht using ⟨(f j, t), ⟨rfl, ht⟩, rfl⟩
    · obtain ⟨f, hf, h2⟩ := hx.2
      refine .inl ⟨f j, h2 ▸ mem_points_mk.2 ⟨j, rfl⟩, mem_closure_of_tendsto
        (F.tendsto_upper j _ (hf j)) ?_⟩
      filter_upwards [Ioo_mem_nhdsLT one_lt_two] with t ht using ⟨(f j, t), ⟨rfl, ht⟩, rfl⟩
  · -- on the axes
    have h1 : r ≤ H.radius (1 / 2) := hr.2.trans (hR.monotone (by norm_num))
    have h2 {s : ℝ} (hs : s ∈ Icc r (H.radius (1 / 2))) : |s| < B := by
      rw [abs_of_pos (h0.trans_le hs.1)]
      linarith [hs.2]
    refine .inr (hE j 0 (hQ (γ := fun r => N.handle j (spacePoint (r, 0))) isPreconnected_Icc
      (fun s hs => (N.continuousAt_axis j (h2 hs)).continuousWithinAt) (fun s hs => ?_)
      (t₀ := H.radius (1 / 2)) ⟨h1, le_rfl⟩ ?_ (fun s hs _ => N.handle_subset j
        ((N.handle j).map_source (N.axis_mem_source j (h2 hs)))) ⟨le_rfl, h1⟩))
    · simpa using N.exists_page_eq_axis j s ⟨h0.trans_le hs.1, (le_abs_self s).trans_lt (h2 hs)⟩
    · have h3 := hl j 0 (t := N.delay j - μ * (1 / 2)) ⟨by linarith [hN j], by linarith⟩
      have h4 := N.line_eq_axis j hμ hRB (t := N.delay j - μ * (1 / 2)) ⟨by linarith, by linarith⟩
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ hμ.ne'] at h4
      rwa [ofReal_zero, h4] at h3

end AlignedField.IsGuided

end SeibergWitten.HeegaardPlug
