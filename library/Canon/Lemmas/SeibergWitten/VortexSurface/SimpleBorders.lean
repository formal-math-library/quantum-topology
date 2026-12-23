/-
Functions with supports where a current is simple.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexEnd.StartPartition
import Canon.Lemmas.SeibergWitten.VortexSurface.TestBorders

/-!
# Unknowns and equations where a current is simple

The unknowns and equations of the systems of a current are given by functions off its multiple
orbits. Some of them move in time, near orbits which are simple at one end. All of them have their
supports where the current is simple, and they are uniformly bounded.

## Main results

* `SeibergWitten.VortexSurface.exists_forall_subset_simpleRegion`: compact sets off the multiple
  orbits.
* `SeibergWitten.VortexSurface.exists_isBounded_switch`: the unknowns and equations of the systems.
-/

open Manifold SeibergWitten.LargeField SeibergWitten.VortexLine Set Topology
open Filter (eventually_all)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ}

/-- A compact set off a closed orbit does not meet thin tubes about it. -/
private theorem exists_notMem_image [T2Space Y] (T : LinearTube e) {Q : Set Y} (hQ : IsCompact Q)
    (h : Disjoint Q T.orbit) : ∃ r > 0, ∀ y ∈ Q, y ∉ T.image r := by
  have hR := T.radius_pos
  have h0 {a b : ℝ} (hab : a ≤ b) : T.image a ⊆ T.image b :=
    image_mono fun p hp => lt_of_lt_of_le hp hab
  refine hQ.induction_on ⟨1, one_pos, fun y hy => hy.elim⟩
    (fun U V hUV ⟨r, hr, h⟩ => ⟨r, hr, fun y hy => h y (hUV hy)⟩)
    (fun U V ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨min r r', lt_min hr hr', fun y hy hy' => hy.elim
      (fun hy => h y hy (h0 (min_le_left _ _) hy')) fun hy => h' y hy (h0 (min_le_right _ _) hy')⟩)
    fun y hy => ?_
  obtain ⟨r, hr, hrT, hyr⟩ : ∃ r > 0, r < T.radius ∧ y ∉ T '' {p | ‖p.2‖ ≤ r} := by
    by_cases hy' : y ∈ T.image T.radius
    · obtain ⟨q, hq, rfl⟩ := hy'
      have hq : ‖q.2‖ < T.radius := hq
      have hq0 : 0 < ‖q.2‖ := norm_pos_iff.2 fun h0 => disjoint_left.1 h hy ⟨q, h0, rfl⟩
      refine ⟨‖q.2‖ / 2, half_pos hq0, by linarith, ?_⟩
      rintro ⟨p, hp, hpq⟩
      have hp : ‖p.2‖ ≤ ‖q.2‖ / 2 := hp
      rw [((T.eq_iff p q (by linarith) hq).1 hpq).1] at hp
      linarith
    · exact ⟨T.radius / 2, half_pos hR, half_lt_self hR, fun h => hy' (image_mono
        (fun p hp => lt_of_le_of_lt hp (half_lt_self hR)) h)⟩
  exact ⟨_, mem_nhdsWithin_of_mem_nhds ((T.isClosed_image_le hrT).isOpen_compl.mem_nhds hyr), r, hr,
    fun z hz ⟨p, (hp : ‖p.2‖ < r), hpz⟩ => hz ⟨p, hp.le, hpz⟩⟩

/-- A compact set off the multiple orbits is in the region where a current is simple. -/
theorem exists_forall_subset_simpleRegion [T2Space Y] [Finite ι] {Q : Set (ℝ × Y)}
    (hQ : IsCompact Q) (h : Q ⊆ ⋂ i ∈ {i | 1 < k i}, (univ ×ˢ (T i).orbit)ᶜ) : ∃ S₁ r₁ : ℝ, 0 < r₁ ∧
      ∀ S r a, S₁ ≤ S → r ≤ r₁ → Q ⊆ simpleRegion T k m m' S r a := by
  obtain ⟨S₁, hS₁⟩ := (hQ.image continuous_fst).isBounded.exists_norm_le
  have h1 (i : ι) : ∃ r > 0, 1 < k i → ∀ y ∈ Prod.snd '' Q, y ∉ (T i).image r := by
    by_cases hi : 1 < k i
    · obtain ⟨r, hr, h2⟩ := exists_notMem_image (T i) (hQ.image continuous_snd) (by
        rw [disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ h2
        exact mem_iInter₂.1 (h hp) i hi ⟨mem_univ _, h2⟩)
      exact ⟨r, hr, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => (hi h).elim⟩
  choose r hr hrQ using h1
  obtain ⟨r₁, hr₁, h2⟩ : ∃ r₁ > 0, ∀ i, r₁ ≤ r i := by
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, x ≤ r i := eventually_all.2 fun i =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hr i))
    obtain ⟨x, hx, hx'⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨x, hx', hx⟩
  refine ⟨S₁, r₁, hr₁, fun S ρ a hS hρ p hp i =>
    ⟨fun hi hpi => ?_, fun _ hpS => ?_, fun _ hpS => ?_⟩⟩
  · exact hrQ i hi p.2 (mem_image_of_mem _ hp)
      (image_mono (fun q hq => lt_of_lt_of_le hq (hρ.trans (h2 i))) hpi)
  · have h3 := (abs_le.1 (hS₁ p.1 (mem_image_of_mem _ hp))).1
    linarith
  · have h3 := (abs_le.1 (hS₁ p.1 (mem_image_of_mem _ hp))).2
    linarith

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))

include he hTd

/-- Test fields near simple orbits at an end have their supports where a current is simple. -/
theorem isTestField_simpleRegion {n : ι → ℕ} {F : ℝ → Y → ℍ[ℝ]}
    (hF : IsTestField (⋃ i ∈ {i | n i = 1}, univ ×ˢ (T i).image (T i).radius) F) (s : ℝ)
    (hk : ∀ i, k i ≤ n i) {S r a : ℝ} (hr : ∀ i, r ≤ (T i).radius) (ha : a ≤ 1)
    (h : ∀ t y i, F (t - s) y ≠ 0 → n i = 1 → (1 < m i → -S ≤ t) ∧ (1 < m' i → t ≤ S)) :
    IsTestField (simpleRegion T k m m' S r a) fun t => F (t - s) := by
  have h1 : IsTestField univ fun t => F (-s + t) :=
    IsTestField.comp_add ⟨hF.1, hF.2.1, subset_univ _⟩ _
  have h2 : (fun t => F (-s + t)) = fun t => F (t - s) := funext fun t => congrArg F (by ring)
  rw [h2] at h1
  refine ⟨h1.1, h1.2.1, closure_minimal (fun p hp => ?_)
    (VortexEnd.isClosed_simpleRegion he k m m' S hr ha)⟩
  obtain ⟨i, hi, -, hpi⟩ := mem_iUnion₂.1 (hF.2.2 (subset_tsupport _ hp :
    (p.1 - s, p.2) ∈ tsupport fun p : ℝ × Y => F p.1 p.2))
  have h3 := h p.1 p.2 i hp hi
  have hi : n i = 1 := hi
  intro j
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨fun h4 => absurd (hi ▸ hk i) h4.not_ge, fun h4 h5 => absurd (h3.1 h4) h5.not_ge,
      fun h4 h5 => absurd (h3.2 h4) h5.not_ge⟩
  · have h4 {b : ℝ} (hb : b ≤ (T j).radius) : p.2 ∉ (T j).image b := fun h5 =>
      disjoint_left.1 (hTd hij) hpi (image_mono (fun q hq => lt_of_lt_of_le hq hb) h5)
    have h5 := mul_le_of_le_one_left (T j).radius_pos.le ha
    exact ⟨fun _ => h4 (hr j), fun _ _ => h4 h5, fun _ _ => h4 h5⟩

/-- Functions near simple orbits that move with the ends of a switch. -/
private theorem exists_isBounded_move {n : ι → ℕ} {F : FunctionBorder Y} {s₀ : ℝ}
    (hF : let Ω := ⋃ i ∈ {i | n i = 1}, univ ×ˢ (T i).image (T i).radius
      (∀ i, IsTestField Ω (F.unknown i)) ∧ ∀ i, IsTestField Ω (F.equation i))
    (hs₀ : ∀ h ∈ range F.unknown ∪ range F.equation, ∀ t y, h t y ≠ 0 → |t| ≤ s₀)
    (hk : ∀ i, k i ≤ n i) : ∃ K, ∀ {S r a s : ℝ}, (∀ i, r ≤ (T i).radius) → a ≤ 1 →
      (∀ t i, |t - s| ≤ s₀ → n i = 1 → (1 < m i → -S ≤ t) ∧ (1 < m' i → t ≤ S)) →
        (F.move s).IsBounded e (simpleRegion T k m m' S r a) K := by
  obtain ⟨K, Q, -, -, hK⟩ := FunctionBorder.exists_isBounded he hF.1 hF.2
  refine ⟨K, fun {S r a s} hr ha h => ((hK.mono (subset_univ _) le_rfl).move s).of_isTestField
    (fun i => ?_) fun i => ?_⟩
  · exact isTestField_simpleRegion he hTd (hF.1 i) s hk hr ha fun t y j ht =>
      h t j (hs₀ _ (.inl ⟨i, rfl⟩) _ _ ht)
  · exact isTestField_simpleRegion he hTd (hF.2 i) s hk hr ha fun t y j ht =>
      h t j (hs₀ _ (.inr ⟨i, rfl⟩) _ _ ht)

variable [T2Space Y] [Finite ι] {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)

include hv

/-- The unknowns and equations of systems that change from one switch to another are bounded. -/
theorem exists_isBounded_switch (hk : ∀ i, k i ≤ m i ∧ k i ≤ m' i) {F₀ F₀' F₁ C : FunctionBorder Y}
    {χ : ℝ → Y → ℝ} {s₀ : ℝ} (hF₀ : ∀ b ∈ ({F₀, F₀'} : Set (FunctionBorder Y)),
      let Ω := ⋃ i ∈ {i | m i = 1}, univ ×ˢ (T i).image (T i).radius
      (∀ i, IsTestField Ω (b.unknown i)) ∧ ∀ i, IsTestField Ω (b.equation i))
    (hF₁ : let Ω := ⋃ i ∈ {i | m' i = 1}, univ ×ˢ (T i).image (T i).radius
      (∀ i, IsTestField Ω (F₁.unknown i)) ∧ ∀ i, IsTestField Ω (F₁.equation i))
    (hχ : IsTestField (⋂ i ∈ {i | 1 < k i}, (univ ×ˢ (T i).orbit)ᶜ) χ)
    (hC : (∀ i, IsTestField (⋂ i ∈ {i | 1 < k i}, (univ ×ˢ (T i).orbit)ᶜ) (C.unknown i)) ∧
      ∀ i, IsTestField (⋂ i ∈ {i | 1 < k i}, (univ ×ˢ (T i).orbit)ᶜ) (C.equation i))
    (hs₀ : ∀ b ∈ ({F₀, F₀', F₁} : Set (FunctionBorder Y)), ∀ h ∈ range b.unknown ∪ range b.equation,
      ∀ t y, h t y ≠ 0 → |t| ≤ s₀) :
    ∃ K S₁ r₁ : ℝ, 0 < r₁ ∧ ∀ {S r a s s' : ℝ}, S₁ ≤ S → r ≤ r₁ → (∀ i, r ≤ (T i).radius) → a ≤ 1 →
      s₀ ≤ s → s₀ ≤ s' → ∀ b ∈ ({(translationBorder v χ).before F₀ F₀' s s',
        F₁.after (C.double (-v)) F₀' s s'} : Set (FunctionBorder Y)),
          b.IsBounded e (simpleRegion T k m m' S r a) K := by
  obtain ⟨K₀, h0⟩ := exists_isBounded_move (m := m) (m' := m') he hTd (hF₀ F₀ (by simp))
    (hs₀ _ (by simp)) fun i => (hk i).1
  obtain ⟨K₀', h0'⟩ := exists_isBounded_move (m := m) (m' := m') he hTd (hF₀ F₀' (by simp))
    (hs₀ _ (by simp)) fun i => (hk i).1
  obtain ⟨K₁, h1⟩ := exists_isBounded_move (m := m) (m' := m') he hTd hF₁
    (hs₀ _ (by simp)) fun i => (hk i).2
  obtain ⟨K₂, Q, hQ, hQΩ, h2⟩ := FunctionBorder.exists_isBounded he (b := translationBorder v χ)
    (fun i => i.elim0) fun _ => hχ.bilin (.lsmul ℝ ℝ) (g := fun _ y => imQ (v y))
      (imQCLM.contMDiff.comp (hv.comp contMDiff_snd))
  have h3 := FunctionBorder.isTestField_double hv.neg hC
  obtain ⟨K₃, Q', hQ', hQΩ', h3⟩ := FunctionBorder.exists_isBounded he h3.1 h3.2
  obtain ⟨S₁, r₁, hr₁, h4⟩ := exists_forall_subset_simpleRegion (m := m) (m' := m') (hQ.union hQ')
    (union_subset hQΩ hQΩ')
  refine ⟨max (max K₀ K₀') (max K₁ (max K₂ K₃)), max S₁ 0, r₁, hr₁,
    fun {S r a s s'} hS hr hrT ha hs hs' => ?_⟩
  have h5 := h4 S r a ((le_max_left _ _).trans hS) hr
  have hS0 : 0 ≤ S := (le_max_right _ _).trans hS
  have h6 : (F₀'.move (-s')).IsBounded e (simpleRegion T k m m' S r a) K₀' :=
    h0' hrT ha fun t i ht hi => ⟨fun h => absurd hi h.ne', fun _ => by
      linarith [(abs_le.1 ht).2]⟩
  have h7 : (F₀.move (-s)).IsBounded e (simpleRegion T k m m' S r a) K₀ :=
    h0 hrT ha fun t i ht hi => ⟨fun h => absurd hi h.ne', fun _ => by
      linarith [(abs_le.1 ht).2]⟩
  have h8 : (F₁.move s).IsBounded e (simpleRegion T k m m' S r a) K₁ :=
    h1 hrT ha fun t i ht hi => ⟨fun _ => by linarith [(abs_le.1 ht).1], fun h => absurd hi h.ne'⟩
  rintro b (rfl | rfl)
  · exact ((h2.mono (subset_union_left.trans h5) (by simp)).append
      (h7.mono subset_rfl (by simp))).append (h6.mono subset_rfl (by simp))
  · exact ((h8.mono subset_rfl (by simp)).append (h3.mono (subset_union_right.trans h5)
      (by simp))).append (h6.mono subset_rfl (by simp))

end SeibergWitten.VortexSurface
