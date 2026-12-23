/-
The slices of the surface of a disc are taken to each other by small motions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceArcs

/-!
# The slices of the surface of a disc

At late times the slices of the surface of a holomorphic disc are near those of its limit, except
near the short orbit, and the same is true at early times. So small motions take them to each other.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isSmallMotion_end`: the slices at one
  end, and their limit.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_exists_isSmallMotion`: late slices.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_exists_isSmallMotion_atBot`: early
  slices, and their limit.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

namespace AlignedField

/-- **The slices of the surface of a disc** over points of height zero. -/
theorem mem_surface_iff_arcs {q : ℂ → SymmetricProductSpace S g}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {s : ℝ} {y : M}
    (hq : ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ), p ≠ c.symm 0 →
      discMap F.height F.page (ζ, p) = (s, y) → F.height p = 0)
    (hs : ∀ r ∈ Icc ε (1 - ε), ∀ p ∈ points (narrowDisc ε μ q ⟨r, s⟩),
      p ≠ c.symm 0 ∧ F.height p = 0) :
    (s, y) ∈ N.surface q ξ ↔
      y ∈ N.arcs (fun t => narrowDisc ε μ q ⟨2 - t, s⟩) fun j t => ξ j (s, t) := by
  refine or_congr (or_congr ⟨?_, ?_⟩ Iff.rfl) Iff.rfl
  · rintro ⟨ζ, hζ, p, hp, h0, h⟩
    have h1 : ζ.im = s := by simpa [discMap, hq ζ hζ p hp h0 h] using congrArg Prod.fst h
    refine ⟨2 - ζ.re, ⟨by linarith [hζ.2], by linarith [hζ.1]⟩, p, ?_, congrArg Prod.snd h⟩
    simpa only [sub_sub_cancel, ← h1] using hp
  · rintro ⟨t, ht, p, hp, rfl⟩
    have ht' : 2 - t ∈ Icc ε (1 - ε) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨h0, h1⟩ := hs _ ht' p hp
    exact ⟨⟨2 - t, s⟩, ht', p, hp, h0, by simp [discMap, h1]⟩

section Motion

variable {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- Near its ends a disc runs over points of height zero, except near the short orbit. -/
private theorem exists_forall_mem_surface_iff {ς C : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 2)) {z : SymmetricProductSpace S g} {U : Set S}
    (hU : IsOpen U) (hzU : ∀ p ∈ points z, p ∈ U) (hU0 : c.symm 0 ∉ U)
    (hUF : ∀ p ∈ U, F.height p = 0)
    (hz : ∀ W ∈ 𝓝 z, ∃ R, MapsTo (fun x => stripForm f (x.1, ς * x.2)) (halfStrip R) W)
    {E : Set M} (hE : ∀ q ∈ F.page.source, F.page q ∉ E → -C ≤ ς * F.height q.1) :
    ∃ R, ∀ s, R ≤ ς * s → ∀ y ∉ E, (s, y) ∈ N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ ↔
      y ∈ N.arcs (fun t => narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ⟨2 - t, s⟩)
        fun j t => ξ j (s, t) := by
  obtain ⟨R, hR⟩ := exists_forall_narrowDisc_mem hμ hε.2
    (hz _ ((isOpen_setOf_forall_mem hU).mem_nhds hzU))
  have hςς (t : ℝ) : ς * (ς * t) = t := by rcases hς with rfl | rfl <;> ring
  have h1 {e s : ℝ} (he : e ∈ Icc ε (1 - ε)) (hs : R ≤ ς * s) {p : S}
      (hp : p ∈ points (narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ⟨e, s⟩)) : p ∈ U := by
    have h2 := hR e he (ς * s) hs
    rw [hςς] at h2
    exact h2 p hp
  refine ⟨R + |C|, fun s hs y hy => mem_surface_iff_arcs (fun ζ hζ p hp h0 h => ?_) fun r hr p hp =>
    ?_⟩
  · have h2 := hE (p, 2 - ζ.re) (PlugField.mem_page_source_of_mem_Ioo h0 ⟨by linarith [hζ.2, hε.1],
      by linarith [hζ.1, hε.1]⟩) fun h' => hy
        ((show F.page (p, 2 - ζ.re) = y from congrArg Prod.snd h) ▸ h')
    have h3 : ζ.im - F.height p = s := congrArg Prod.fst h
    refine hUF p (h1 hζ (s := ζ.im) ?_ hp)
    rw [← sub_add_cancel ζ.im (F.height p), h3, mul_add]
    linarith [le_abs_self C]
  · have h2 := h1 hr (by linarith [abs_nonneg C]) hp
    exact ⟨fun h => hU0 (h ▸ h2), hUF p h2⟩

variable [RiemannSurface S] [Nonempty S] [T2Space M] [CompactSpace M]
  (hD : IsPlugDiagram a b c T) {K κ ℓ η : ℝ} {G : ℝ → ExactField o}
  {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (hG : N.IsGuided K κ ℓ η (fun ζ => stripForm f (ζ.re, ζ.im)) G ξ V')
  (hκ : 0 < κ) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2))
  (hB : H.radius 0 < B) (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
  {V : Set M} (hVp : ∀ q ∈ F.page.source, q.2 ∈ Icc (1 + ε) (2 - ε) → F.page q ∉ V)
  (hVs : ∀ j, ∀ p ∈ N.strip η j, p.2 ≤ N.delay j - μ → N.line j p ∉ V)
  {O : Set (M × M)} (hO : O ∈ 𝓝ˢ (diagonal M)) {δ' : ℝ} (hδ' : 0 < δ')

include hD hG hκ hℓ hμ hd hε hB hFA hVp hVs hO hδ'

/-- Small motions take the slices of the surface of a disc to their limit, and to each other. -/
theorem IsGuided.exists_isSmallMotion_end {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {z : SymmetricProductSpace S g} (hz : z ∈ torus (range ∘ a))
    (hzc : ConvergesExponentially 𝓘(ℝ, Fin g → ℂ) (fun x => stripForm f (x.1, ς * x.2)) z)
    (hzW : ∀ W ∈ 𝓝 z, ∃ R, MapsTo (fun x => stripForm f (x.1, ς * x.2)) (halfStrip R) W)
    {E : Set M} {C : ℝ} (hE : ∀ q ∈ F.page.source, F.page q ∉ E → -C ≤ ς * F.height q.1)
    (hEF : E ⊆ F.short.image F.short.radius) :
    let X := N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ
    ∃ L : Fin g ⊕ Fin g → ℝ → ℂ,
      (∀ j, ∀ t ∈ Ico 0 (N.delay j), Tendsto (fun s => ξ j (ς * s, t)) atTop (𝓝 (L j t))) ∧
      ∀ᶠ b in atTop, ∀ Y ∈ ({{y | (ς * b, y) ∈ X}, N.arcs (fun _ => z) L} : Set (Set M)),
        ∃ φ : ℝ → M → M, IsSmallMotion N.frame δ' φ ∧ (∀ t, Function.Bijective (φ t)) ∧
          (∀ t y, (y, φ t y) ∈ O) ∧
          (∀ t, ∀ y ∈ V ∪ F.short.image F.short.radius, φ t y = y) ∧
          ∀ s, b ≤ ς * s → ∀ y ∉ E, (s, y) ∈ X ↔ φ s y ∈ Y := by
  intro X
  obtain ⟨p, hp, rfl⟩ := hz
  have hpi : Function.Injective p := fun i j hij => by
    by_contra h
    exact disjoint_left.1 (hD.isCurveFamily_lower.disjoint h) (hp i) (hij ▸ hp j)
  have hct : closedBall 0 1 ⊆ c.target :=
    (closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset
  have hU : IsOpen (c.symm '' closedBall 0 1)ᶜ := ((isCompact_closedBall (0 : ℂ) 1)
    |>.image_of_continuousOn (c.continuousOn_symm.mono hct)).isClosed.isOpen_compl
  have hpU (i : Fin g) : p i ∈ (c.symm '' closedBall 0 1)ᶜ := fun h =>
    disjoint_left.1 (hD.disjoint_lower i) (hp i)
      (image_mono (closedBall_subset_closedBall one_le_two) h)
  have hU0 : c.symm 0 ∉ (c.symm '' closedBall 0 1)ᶜ :=
    fun h => h (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  obtain ⟨L, hL, h1⟩ := hG.exists_isSmallMotion_arcs hD.lt hD.irrational hε hμ hκ hℓ hd hB hFA hς
    hpi hU hpU hU0 (fun x hx => F.height_eq_zero x hx) hzc hzW hVp hVs hO hδ'
  obtain ⟨R, hR⟩ := exists_forall_mem_surface_iff (N := N) (ξ := ξ) hς hμ hε hU (fun x hx => by
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hx
    exact hpU i) hU0 (fun x hx => F.height_eq_zero x hx) hzW hE
  refine ⟨L, hL, ?_⟩
  filter_upwards [h1, eventually_ge_atTop R] with b hb hbR Y hY
  have hςb : ς * (ς * b) = b := by rcases hς with rfl | rfl <;> ring
  rcases hY with rfl | rfl
  · obtain ⟨φ, hφ, hφb, hφO, hφV, hφY⟩ := hb _ (.inl rfl)
    refine ⟨φ, hφ, hφb, hφO, hφV, fun s hs y hy => ?_⟩
    have hy' : φ s y ∉ E := fun h => hy ((hφb s).1 (hφV s _ (.inr (hEF h))) ▸ h)
    rw [hR s (hbR.trans hs) y hy, ← (hφb s).1.mem_set_image, hφY s hs]
    exact (hR (ς * b) (hςb.symm ▸ hbR) _ hy').symm
  · obtain ⟨φ, hφ, hφb, hφO, hφV, hφY⟩ := hb _ (.inr rfl)
    refine ⟨φ, hφ, hφb, hφO, hφV, fun s hs y hy => ?_⟩
    rw [hR s (hbR.trans hs) y hy, ← (hφb s).1.mem_set_image, hφY s hs]

variable {x y : SymmetricProductSpace S g}
  (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
  (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y)

include hf hfe

/-- **Late slices of the surface of a disc** are taken to each other by small motions. -/
theorem IsGuided.eventually_exists_isSmallMotion {r : ℝ} (hr : 0 < r) :
    let X := N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ
    ∀ᶠ s in atTop, ∃ φ : ℝ → M → M, IsSmallMotion N.frame δ' φ ∧
      (∀ t, Function.Bijective (φ t)) ∧ (∀ t z, (z, φ t z) ∈ O) ∧
      (∀ t, ∀ z ∈ V ∪ F.short.image F.short.radius, φ t z = z) ∧
      ∀ t ≥ s, ∀ z ∉ F.short.image r, (t, z) ∈ X ↔ (s, φ t z) ∈ X := by
  intro X
  have hmono {r r' : ℝ} (h : r ≤ r') : F.short.image r ⊆ F.short.image r' :=
    image_mono fun p hp => lt_of_lt_of_le (b := r) hp h
  obtain ⟨C, hC⟩ := PlugField.exists_le_height (F := F) (by linarith [hD.lt])
    (lt_min hr F.short.radius_pos) (min_le_right r _)
  obtain ⟨L, -, h1⟩ := hG.exists_isSmallMotion_end (ς := 1) hD hκ hℓ hμ hd hε hB hFA hVp hVs hO hδ'
    (.inl rfl) (hf.2.1 ⟨I, by simp⟩ rfl ▸ hf.2.2.1 ⟨I, by simp⟩ (by simp) (by simp))
    (by simpa only [one_mul] using hfe.2)
    (fun W hW => by simpa only [one_mul] using StripDisc.exists_mapsTo_halfStrip_top hf hW)
    (E := F.short.image (min r F.short.radius)) (C := -C)
    (by simpa only [one_mul, neg_neg] using hC) (hmono (min_le_right _ _))
  simp only [one_mul] at h1
  filter_upwards [h1] with s h1
  obtain ⟨φ, hφ, hφb, hφO, hφV, hφX⟩ := h1 _ (.inl rfl)
  exact ⟨φ, hφ, hφb, hφO, hφV, fun t ht z hz => hφX t ht z fun h =>
    hz (hmono (min_le_left _ _) h)⟩

/-- **Early slices of the surface of a disc** are taken to their limit by small motions. -/
theorem IsGuided.eventually_exists_isSmallMotion_atBot {ξ₀ : Fin g ⊕ Fin g → ℝ → ℂ}
    (hξ : ∀ j, ∀ t ∈ Ico 0 (N.delay j), Tendsto (fun s => ξ j (s, t)) atBot (𝓝 (ξ₀ j t))) :
    let X := N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) ξ
    ∀ᶠ s in atBot, ∃ φ : ℝ → M → M, IsSmallMotion N.frame δ' φ ∧
      (∀ t, Function.Bijective (φ t)) ∧ (∀ t z, (z, φ t z) ∈ O) ∧
      (∀ t, ∀ z ∈ V ∪ F.short.image F.short.radius, φ t z = z) ∧
      ∀ t ≤ s, ∀ z, (t, z) ∈ X ↔ (0, φ t z) ∈ N.surface (fun _ => x) fun j p => ξ₀ j p.2 := by
  intro X
  obtain ⟨C, hC, -⟩ := F.exists_height_le (by linarith [hD.lt])
  have hx : x ∈ torus (range ∘ a) :=
    hf.1 ⟨-I, by simp⟩ rfl ▸ hf.2.2.1 ⟨-I, by simp⟩ (by simp) (by simp)
  obtain ⟨L, hL, h1⟩ := hG.exists_isSmallMotion_end (ς := -1) hD hκ hℓ hμ hd hε hB hFA hVp hVs hO
    hδ' (.inr rfl) hx (by simpa only [neg_one_mul] using hfe.1)
    (fun W hW => by simpa only [neg_one_mul] using StripDisc.exists_mapsTo_halfStrip_bot hf hW)
    (E := ∅) (C := C) (fun q hq _ => by linarith [hC q hq]) (empty_subset _)
  have h2 (p : S) (hp : p ∈ points x) : p ∉ c.symm '' closedBall 0 1 := fun h => by
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact disjoint_left.1 (hD.disjoint_lower i) (hq i)
      (image_mono (closedBall_subset_closedBall one_le_two) h)
  have h3 (y : M) : y ∈ N.arcs (fun _ => x) L ↔
      (0, y) ∈ N.surface (fun _ => x) fun j p => ξ₀ j p.2 := by
    refine .trans (or_congr (or_congr Iff.rfl (exists_congr fun j => exists_congr fun t =>
      and_congr_right fun ht => ?_)) Iff.rfl) (mem_surface_iff_arcs (q := fun _ => x)
        (fun ζ _ p hp _ _ => F.height_eq_zero p (h2 p hp)) fun r _ p hp => ⟨?_, F.height_eq_zero p
          (h2 p hp)⟩).symm
    · rw [tendsto_nhds_unique (hL j t ht) (((hξ j t ht).comp tendsto_neg_atTop_atBot).congr
        fun s => by simp)]
    · rintro rfl
      exact h2 _ hp (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  filter_upwards [tendsto_neg_atBot_atTop.eventually h1] with s h1
  obtain ⟨φ, hφ, hφb, hφO, hφV, hφX⟩ := h1 _ (.inr rfl)
  refine ⟨φ, hφ, hφb, hφO, hφV, fun t ht z => ?_⟩
  exact (hφX t (by linarith) z (notMem_empty z)).trans (h3 _)

end Motion

end AlignedField

end SeibergWitten.HeegaardPlug
