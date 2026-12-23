/-
Handleslides do not change which marked points lie in one region of the circles.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.Stab.BandNormalForm
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints
import Canon.Lemmas.Manifold.MovePoints

/-!
# Regions and handleslides

A handleslide of a family of circles passes over a pair of pants without marked points.  Two marked
points lie in one component of the complement of the old circles only if they lie in one component
of the complement of the new ones: a component changes by the inside of the pants alone, which has a
connected collar on its free side.

## Main results

* `Links5.mem_connectedComponentIn_of_collar`: components and collars.
* `Links5.mem_connectedComponentIn_of_handleslide`: handleslides keep regions.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open FloerAnalysis

/-- **Collars.**  If the points of `X` outside the open subset `U` have neighbourhoods which meet
`U` in one connected subset of it, then two points of `U` in one component of `X` lie in one
component of `U`. -/
theorem mem_connectedComponentIn_of_collar {S : Type*} [TopologicalSpace S]
    [LocallyConnectedSpace S] {X U C : Set S} (hX : IsOpen X) (hU : IsOpen U) (hUX : U ⊆ X)
    (hC : IsPreconnected C) (hCU : C ⊆ U) (hcol : ∀ q ∈ X \ U, ∃ N ∈ 𝓝 q, N ∩ U ⊆ C) {x y : S}
    (hx : x ∈ U) (hy : y ∈ U) (h : y ∈ connectedComponentIn X x) :
    y ∈ connectedComponentIn U x := by
  set V := connectedComponentIn U x
  have hV : IsOpen V := hU.connectedComponentIn
  have hVU : V ⊆ U := connectedComponentIn_subset _ _
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hUV : IsOpen (U \ V) := isOpen_iff_mem_nhds.2 fun u hu => by
    refine Filter.mem_of_superset (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hu.1))
      fun v hv => ⟨connectedComponentIn_subset _ _ hv, fun hvV => hu.2 ?_⟩
    have h1 := connectedComponentIn_eq hv
    have h2 := connectedComponentIn_eq hvV
    show u ∈ connectedComponentIn U x
    rw [h2.trans h1.symm]
    exact mem_connectedComponentIn hu.1
  have hpre : IsPreconnected (connectedComponentIn X x) := isPreconnected_connectedComponentIn
  have hxX : x ∈ connectedComponentIn X x := mem_connectedComponentIn (hUX hx)
  by_cases hCV : (C ∩ V).Nonempty
  · obtain ⟨c, hc, hcV⟩ := hCV
    have hCsub : C ⊆ V := by
      have := hC.subset_connectedComponentIn hc hCU
      rwa [← connectedComponentIn_eq hcV] at this
    have hW : IsOpen (V ∪ X \ U) := isOpen_iff_mem_nhds.2 fun q hq => by
      rcases hq with hq | hq
      · exact Filter.mem_of_superset (hV.mem_nhds hq) subset_union_left
      · obtain ⟨N, hN, hNC⟩ := hcol q hq
        filter_upwards [hN, hX.mem_nhds hq.1] with v hv hvX
        by_cases hvU : v ∈ U
        · exact Or.inl (hCsub (hNC ⟨hv, hvU⟩))
        · exact Or.inr ⟨hvX, hvU⟩
    have := hpre.subset_left_of_subset_union hW hUV
      (disjoint_left.2 fun v hv hv' => hv.elim hv'.2 fun h => h.2 hv'.1)
      (fun v hv => by
        have hvX := connectedComponentIn_subset _ _ hv
        by_cases hvU : v ∈ U
        · by_cases hvV : v ∈ V
          · exact Or.inl (Or.inl hvV)
          · exact Or.inr ⟨hvU, hvV⟩
        · exact Or.inl (Or.inr ⟨hvX, hvU⟩)) ⟨x, hxX, Or.inl hxV⟩
    exact (this h).elim id fun h' => absurd hy h'.2
  · have hW : IsOpen (X \ V) := isOpen_iff_mem_nhds.2 fun q hq => by
      by_cases hqU : q ∈ U
      · exact Filter.mem_of_superset (hUV.mem_nhds ⟨hqU, hq.2⟩) fun v hv => ⟨hUX hv.1, hv.2⟩
      · obtain ⟨N, hN, hNC⟩ := hcol q ⟨hq.1, hqU⟩
        filter_upwards [hN, hX.mem_nhds hq.1] with v hv hvX
        exact ⟨hvX, fun hvV => hCV ⟨v, hNC ⟨hv, hVU hvV⟩, hvV⟩⟩
    exact hpre.subset_left_of_subset_union hV hW (disjoint_left.2 fun v hv hv' => hv'.2 hv)
      (fun v hv => by
        by_cases hvV : v ∈ V
        · exact Or.inl hvV
        · exact Or.inr ⟨connectedComponentIn_subset _ _ hv, hvV⟩) ⟨x, hxX, hxV⟩ h

/-- Round annuli are connected. -/
theorem isPreconnected_annulus (t : ℂ) {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (ball t R \ closedBall t r) := by
  have h := (Stab.isPreconnected_annulus_of_nonneg (R := R) hr).image (fun z => z + t)
    (continuous_add_const t).continuousOn
  have e : (fun z => z + t) '' (ball (0 : ℂ) R \ closedBall 0 r) = ball t R \ closedBall t r := by
    rw [image_sdiff (add_left_injective t)]
    congr 1 <;> simp
  rwa [e] at h

/-- The disc with two holes. -/
theorem mem_discWithHoles_two {z : ℂ} :
    z ∈ Manifold3.discWithHoles 2 ↔ ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := by
  simp only [Manifold3.discWithHoles, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by norm_num at h1; exact h1, by simpa using h2 0 (by norm_num),
      by simpa using h2 1 (by norm_num)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by norm_num; exact h1, fun k hk => ?_⟩
    interval_cases k
    · simpa using h2
    · simpa using h3

/-- Neighbourhoods of a boundary circle of the disc with two holes, without this disc, are connected
when they are chosen well. -/
theorem exists_collar {t : ℂ} {ρ : ℝ}
    (h : (t = 0 ∧ ρ = 3) ∨ (t = 0 ∧ ρ = 1 / 4) ∨ t = 1 ∧ ρ = 1 / 4) {V : Set ℂ} (hV : IsOpen V)
    (hs : sphere t ρ ⊆ V) : ∃ B C : Set ℂ, IsOpen B ∧ sphere t ρ ⊆ B ∧ B ⊆ V ∧ IsPreconnected C ∧
      C ⊆ V \ Manifold3.discWithHoles 2 ∧ B \ Manifold3.discWithHoles 2 ⊆ C := by
  have hρ : 1 / 4 ≤ ρ := by rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; norm_num
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_sphere t ρ).exists_thickening_subset_open hV hs
  set ε : ℝ := min δ (1 / 8)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hε8 : ε ≤ 1 / 8 := min_le_right _ _
  set B : Set ℂ := ball t (ρ + ε) \ closedBall t (ρ - ε) with hB
  have hBm : ∀ z, z ∈ B ↔ ρ - ε < ‖z - t‖ ∧ ‖z - t‖ < ρ + ε := fun z => by
    simp only [hB, mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le, and_comm]
  have hBV : B ⊆ V := fun z hz => by
    have hz' := (hBm z).1 hz
    have h0 : 0 < ‖z - t‖ := by linarith
    refine hδV (mem_thickening_iff.2 ⟨t + (ρ / ‖z - t‖ : ℝ) * (z - t), ?_, ?_⟩)
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_div,
        norm_norm, div_mul_cancel₀ _ h0.ne', Real.norm_of_nonneg (by linarith)]
    · rw [dist_eq_norm, show z - (t + (ρ / ‖z - t‖ : ℝ) * (z - t)) =
        (1 - ρ / ‖z - t‖ : ℝ) * (z - t) by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul, abs_of_pos h0, sub_mul, one_mul,
        div_mul_cancel₀ _ h0.ne', abs_lt]
      have : ε ≤ δ := min_le_left _ _
      constructor <;> linarith
  have hsB : sphere t ρ ⊆ B := fun z hz => by
    rw [mem_sphere, dist_eq_norm] at hz
    exact (hBm z).2 ⟨by linarith, by linarith⟩
  have hA : ∀ (r R : ℝ) (z : ℂ), z ∈ ball t R \ closedBall t r ↔ r < ‖z - t‖ ∧ ‖z - t‖ < R :=
    fun r R z => by simp only [mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le, and_comm]
  have h01 : ∀ z : ℂ, 1 ≤ ‖z‖ + ‖z - 1‖ ∧ ‖z‖ ≤ ‖z - 1‖ + 1 := fun z => by
    have h1 := norm_sub_le z (z - 1)
    have h2 := norm_add_le (z - 1) 1
    simp only [sub_sub_cancel, sub_add_cancel, norm_one] at h1 h2
    exact ⟨h1, h2⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨B, ball 0 (3 + ε) \ closedBall 0 3, isOpen_ball.sdiff isClosed_closedBall, hsB, hBV,
      isPreconnected_annulus 0 (by norm_num), fun z hz => ?_, fun z hz => ?_⟩
    · rw [hA] at hz
      refine ⟨hBV ((hBm z).2 ⟨by linarith, hz.2⟩), fun h => ?_⟩
      rw [sub_zero] at hz
      linarith [(mem_discWithHoles_two.1 h).1]
    · have hz1 := (hBm z).1 hz.1
      refine (hA _ _ _).2 ⟨not_le.1 fun h => hz.2 (mem_discWithHoles_two.2 ?_), hz1.2⟩
      rw [sub_zero] at hz1 h
      exact ⟨h, by linarith, by linarith [(h01 z).2]⟩
  · refine ⟨B, ball 0 (1 / 4) \ closedBall 0 (1 / 4 - ε), isOpen_ball.sdiff isClosed_closedBall,
      hsB, hBV, isPreconnected_annulus 0 (by linarith), fun z hz => ?_, fun z hz => ?_⟩
    · rw [hA] at hz
      refine ⟨hBV ((hBm z).2 ⟨hz.1, by linarith⟩), fun h => ?_⟩
      rw [sub_zero] at hz
      linarith [(mem_discWithHoles_two.1 h).2.1]
    · have hz1 := (hBm z).1 hz.1
      refine (hA _ _ _).2 ⟨hz1.1, not_le.1 fun h => hz.2 (mem_discWithHoles_two.2 ?_)⟩
      rw [sub_zero] at hz1 h
      exact ⟨by linarith, h, by linarith [(h01 z).1]⟩
  · refine ⟨B, ball 1 (1 / 4) \ closedBall 1 (1 / 4 - ε), isOpen_ball.sdiff isClosed_closedBall,
      hsB, hBV, isPreconnected_annulus 1 (by linarith), fun z hz => ?_, fun z hz => ?_⟩
    · rw [hA] at hz
      refine ⟨hBV ((hBm z).2 ⟨hz.1, by linarith⟩), fun h => ?_⟩
      linarith [(mem_discWithHoles_two.1 h).2.2]
    · have hz1 := (hBm z).1 hz.1
      refine (hA _ _ _).2 ⟨hz1.1, not_le.1 fun h => hz.2 (mem_discWithHoles_two.2 ?_)⟩
      exact ⟨by linarith [(h01 z).2], by linarith [(h01 z).1], h⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Handleslides and regions.**  Two points which a handleslide avoids and which lie in one
component of the complement of the old circles lie in one component of the complement of the new
ones. -/
theorem mem_connectedComponentIn_of_handleslide {avoid : Set S} {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (hγ : ∀ i, Continuous (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j)))
    (h : IsSmoothHandleslide avoid γ γ') {x y : S} (hx : x ∈ avoid) (hy : y ∈ avoid)
    (hxγ : x ∉ ⋃ i, range (γ i)) (hyx : y ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ x) :
    y ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ x := by
  have hyγ : y ∉ ⋃ i, range (γ i) := connectedComponentIn_subset _ _ hyx
  have := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨σ, i, j, hij, hsame, U, f, hU, hDU, hinj, hf, hf', hav, hoth, htri⟩ := h
  obtain ⟨e, heU, hef, -⟩ := Stab.exists_chart_of_injOn hU hf hinj hf'
  have hopen : ∀ B ⊆ U, IsOpen B → IsOpen (f '' B) := fun B hB hBo => by
    rw [← hef]
    exact e.symm.isOpen_image_of_subset_source hBo (hB.trans heU.symm.subset)
  set R : Set S := f '' Manifold3.discWithHoles 2
  set A : Set S := ⋃ l ∈ {l | l ≠ j}, range (γ l)
  have hcirc : ∀ (t : ℂ) (ρ : ℝ), ((t = 0 ∧ ρ = 3) ∨ (t = 0 ∧ ρ = 1 / 4) ∨ t = 1 ∧ ρ = 1 / 4) →
      sphere t ρ ⊆ Manifold3.discWithHoles 2 := by
    intro t ρ h z hz
    have h1 := norm_sub_le z (z - 1)
    have h2 := norm_add_le (z - 1) 1
    simp only [sub_sub_cancel, sub_add_cancel, norm_one] at h1 h2
    rw [mem_sphere, dist_eq_norm] at hz
    rw [mem_discWithHoles_two]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [sub_zero] at hz
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [sub_zero] at hz
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
  have hRc : IsClosed R := ((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
    (hf.continuousOn.mono hDU)).isClosed
  have hA : IsClosed A := (Set.toFinite {l | l ≠ j}).isClosed_biUnion fun l _ =>
    (isCompact_range (hγ l)).isClosed
  -- the three boundary circles
  have hthree : ∀ G ∈ ({range (γ i), range (γ j), range (γ' (σ j))} : Set (Set S)),
      ∃ t ρ, ((t = 0 ∧ ρ = 3) ∨ (t = 0 ∧ ρ = 1 / 4) ∨ t = 1 ∧ ρ = 1 / 4) ∧
        G = f '' sphere (t : ℂ) ρ := by
    intro G hG
    rw [← htri] at hG
    rcases hG with rfl | rfl | rfl
    · exact ⟨0, 3, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨0, 1 / 4, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨1, 1 / 4, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩
  have hsub : ∀ G ∈ ({range (γ i), range (γ j), range (γ' (σ j))} : Set (Set S)), G ⊆ R :=
    fun G hG => by
      obtain ⟨t, ρ, h, rfl⟩ := hthree G hG
      exact image_mono (hcirc t ρ h)
  obtain ⟨t, ρ, htρ, hG'⟩ := hthree (range (γ' (σ j))) (by simp)
  have hAG' : Disjoint A (range (γ' (σ j))) := disjoint_iUnion₂_left.2 fun l hl => by
    rw [← hsame l hl]
    exact hd fun h => hl (σ.injective h)
  obtain ⟨B, C, hB, hsB, hBV, hC, hCV, hBC⟩ := exists_collar htρ (V := U ∩ f ⁻¹' Aᶜ)
    (hf.continuousOn.isOpen_inter_preimage hU hA.isOpen_compl) fun z hz =>
      ⟨hDU (hcirc t ρ htρ hz), fun h => disjoint_left.1 hAG' h (hG' ▸ mem_image_of_mem f hz)⟩
  have hU₀ : ∀ z, z ∈ (A ∪ R)ᶜ → z ∉ ⋃ i, range (γ i) := fun z hz h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    by_cases hlj : l = j
    · exact hz (Or.inr (hsub _ (by simp) (hlj ▸ hl)))
    · exact hz (Or.inl (mem_iUnion₂.2 ⟨l, hlj, hl⟩))
  have hmem : ∀ z ∈ avoid, z ∉ ⋃ i, range (γ i) → z ∈ (A ∪ R)ᶜ := fun z hz hzγ h =>
    h.elim (fun h => by
      obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h
      exact hzγ (mem_iUnion.2 ⟨l, hl⟩)) fun h => disjoint_left.1 hav h hz
  have key : y ∈ connectedComponentIn (A ∪ R)ᶜ x := by
    refine mem_connectedComponentIn_of_collar (C := f '' C)
      (isClosed_iUnion_of_finite fun i => (isCompact_range (hγ i)).isClosed).isOpen_compl
      (hA.union hRc).isOpen_compl hU₀ (hC.image f (hf.continuousOn.mono fun z hz => (hCV hz).1.1))
      ?_ (fun q hq => ?_) (hmem x hx hxγ) (hmem y hy hyγ) hyx
    · rintro _ ⟨ζ, hζ, rfl⟩ (h | ⟨ζ', hζ', h⟩)
      · exact (hCV hζ).1.2 h
      · exact (hCV hζ).2 (hinj (hDU hζ') (hCV hζ).1.1 h ▸ hζ')
    · have hqR : q ∈ R := (not_notMem.1 hq.2).resolve_left fun h => by
        obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 h
        exact hq.1 (mem_iUnion.2 ⟨l, hl⟩)
      obtain ⟨ζ, hζ, rfl⟩ := hqR
      have hζ' := mem_discWithHoles_two.1 hζ
      have hbd : ∀ (s : ℂ) (r : ℝ), f '' sphere s r ∈
          ({range (γ i), range (γ j), range (γ' (σ j))} : Set (Set S)) → ζ ∈ sphere s r →
          ∃ N ∈ 𝓝 (f ζ), N ∩ (A ∪ R)ᶜ ⊆ f '' C := by
        intro s r h hζs
        have hm : f ζ ∈ f '' sphere s r := mem_image_of_mem f hζs
        rcases h with h | h | h
        · exact absurd (mem_iUnion.2 ⟨i, h ▸ hm⟩) hq.1
        · exact absurd (mem_iUnion.2 ⟨j, h ▸ hm⟩) hq.1
        · rw [h, hG'] at hm
          refine ⟨f '' B, (hopen B (hBV.trans inter_subset_left) hB).mem_nhds
            (image_mono hsB hm), ?_⟩
          rintro _ ⟨⟨ξ, hξ, rfl⟩, hξ'⟩
          exact mem_image_of_mem f (hBC ⟨hξ, fun h => hξ' (Or.inr (mem_image_of_mem f h))⟩)
      rw [← htri] at hbd
      by_cases h1 : ‖ζ‖ = 3
      · exact hbd 0 3 (by simp) (by simpa using h1)
      by_cases h2 : ‖ζ‖ = 1 / 4
      · exact hbd 0 (1 / 4) (by simp) (by simpa using h2)
      by_cases h3 : ‖ζ - 1‖ = 1 / 4
      · exact hbd 1 (1 / 4) (by simp) (by simpa [dist_eq_norm] using h3)
      have hO : IsOpen {ξ : ℂ | ‖ξ‖ < 3 ∧ 1 / 4 < ‖ξ‖ ∧ 1 / 4 < ‖ξ - 1‖} :=
        (isOpen_lt continuous_norm continuous_const).inter
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
      have hOD : {ξ : ℂ | ‖ξ‖ < 3 ∧ 1 / 4 < ‖ξ‖ ∧ 1 / 4 < ‖ξ - 1‖} ⊆ Manifold3.discWithHoles 2 :=
        fun ξ hξ => mem_discWithHoles_two.2 ⟨hξ.1.le, hξ.2.1.le, hξ.2.2.le⟩
      refine ⟨_, (hopen _ (hOD.trans hDU) hO).mem_nhds (mem_image_of_mem f
        ⟨lt_of_le_of_ne hζ'.1 h1, lt_of_le_of_ne hζ'.2.1 (Ne.symm h2),
          lt_of_le_of_ne hζ'.2.2 (Ne.symm h3)⟩), ?_⟩
      rintro z ⟨hz, hz'⟩
      exact absurd (Or.inr (image_mono hOD hz)) hz'
  refine connectedComponentIn_mono x (?_ : (A ∪ R)ᶜ ⊆ (⋃ i, range (γ' i))ᶜ) key
  intro z hz h
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  obtain ⟨l, rfl⟩ := σ.surjective l
  by_cases hlj : l = j
  · exact hz (Or.inr (hsub _ (by simp) (hlj ▸ hl)))
  · exact hz (Or.inl (mem_iUnion₂.2 ⟨l, hlj, hsame l hlj ▸ hl⟩))

end Links5
