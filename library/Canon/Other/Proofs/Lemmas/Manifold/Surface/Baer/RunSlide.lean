import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.RunTimes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Slide

/-!
# Sliding the crossings of a run to the circle

A run with a free shadow is changed by moves which keep the curve on the circle of the run, all
quarters and all crossings. By slides along the neighbours its crossings with these come as near
to the circle as wished, and the curve does not change outside the run.

## Main definitions

* `Canon.Necklace.Frame.IsFreeShadow`: a run with a free shadow.

## Main results

* `Canon.Necklace.Frame.IsFreeShadow.of_reaches`: moves keeping it;
* `Canon.Necklace.Frame.IsFreeShadow.exists_slide`: the slides.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n}

/-- A point which does not move keeps its place, and no other point comes to the pinned set. -/
theorem Reaches.mem_iff {P : Set F} {β γ : SimpleClosedCurve (𝓡 2) F} (h : Reaches P β γ)
    (τ : ℝ) : (γ τ ∈ P ↔ β τ ∈ P) ∧ (β τ ∈ P → γ τ = β τ) := by
  obtain ⟨g, ⟨G, G', -, -, hG'G, -, hfix, -, h1⟩, e⟩ := h
  have hkeep : ∀ z ∈ P, g z = z := fun z hz => by rw [← h1, hfix 1 z hz]
  rw [e]
  refine ⟨⟨fun hm => ?_, fun hm => by rwa [hkeep _ hm]⟩, fun hm => hkeep _ hm⟩
  have h2 : G' (1, g (β τ)) = β τ := by rw [← h1, hG'G]
  have h3 : G' (1, g (β τ)) = g (β τ) := by
    conv_lhs => rw [← hkeep _ hm, ← h1 (g (β τ)), hG'G]
  rwa [← h2, h3]

namespace Frame

variable {i : ZMod n} (Φ : N.Frame i)

/-- A run over less than a whole turn with nothing of the curve under it, the curve being in
position and meeting the pinned circles at vertices only. -/
structure IsFreeShadow (J : Set (ZMod n)) (β : SimpleClosedCurve (𝓡 2) F) (l m : ℕ) (t : ℕ → ℝ)
    (a b : ℝ) (s : ℕ → ℝ) : Prop extends Φ.IsShadow β l m t a b s where
  isPosition : N.IsPosition (N.cores J) β
  vertex_of_mem : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k
  lt_add_one : b < a + 1
  band_free : ∀ x ∈ Ioo a b, Φ.band (x, 0) ∉ range β
  arc_free : ∀ k, 1 ≤ k → k ≤ m → ∀ r ∈ Ico 0 (s k),
    Φ.arc (decide (Even (l + k))) (r, 0) ∉ range β

namespace IsFreeShadow

variable {Φ} {J : Set (ZMod n)} {β : SimpleClosedCurve (𝓡 2) F} {l m : ℕ} {t : ℕ → ℝ} {a b : ℝ}
  {s : ℕ → ℝ} (h : Φ.IsFreeShadow J β l m t a b s)
include h

/-- A move which keeps the meetings, the crossings, the quarters and the points on the circle of
the run, and puts its other crossings on free segments of the arcs, keeps it and the count. -/
theorem of_reaches {γ : SimpleClosedCurve (𝓡 2) F} (hr : Reaches (N.cores J) β γ)
    (hgraph : ∀ τ, γ τ ∈ N.graph ↔ β τ ∈ N.graph)
    (hcross : ∀ τ j, N.IsCrossing β τ j → N.IsCrossing γ τ j)
    (hquarter : ∀ τ q, β τ ∈ N.quarter q → γ τ ∈ N.quarter q)
    (hcore : ∀ τ, γ τ ∈ N.core i ∨ β τ ∈ N.core i → γ τ = β τ) {s' : ℕ → ℝ}
    (hs' : ∀ k, 1 ≤ k → k ≤ m → s' k ∈ Ioo (0 : ℝ) (1 / 2) ∧
      γ (t k) = Φ.arc (decide (Even (l + k))) (s' k, 0))
    (hfree : ∀ k, 1 ≤ k → k ≤ m → ∀ r ∈ Ico 0 (s' k),
      Φ.arc (decide (Even (l + k))) (r, 0) ∉ range γ) :
    Φ.IsFreeShadow J γ l m t a b s' ∧
      N.crossingCount (N.cores J) γ = N.crossingCount (N.cores J) β := by
  have h0 : γ (t 0) = Φ.band (a, 0) :=
    (hcore _ (.inr (h.eq_a ▸ Φ.isCircleBand.apply_mem_core a))).trans h.eq_a
  have h1 : γ (t (m + 1)) = Φ.band (b, 0) :=
    (hcore _ (.inr (h.eq_b ▸ Φ.isCircleBand.apply_mem_core b))).trans h.eq_b
  refine ⟨⟨⟨⟨fun k hk => ?_, h.isRun.ne, fun k hk u hu => hquarter u _ (h.isRun.mapsTo k hk hu),
    ⟨a, h.mem_a, h0⟩, fun k hk hkm => ⟨s' k, hs' k hk hkm⟩, ⟨b, h.mem_b, h1⟩⟩, h.mem_a, h0,
    h.mem_b, h1, h.lt, fun k hk hkm => (hs' k hk hkm).1, fun k hk hkm => (hs' k hk hkm).2⟩,
    ⟨fun τ hg hnP => ?_, fun τ hP => ?_⟩, fun τ hP => ?_, h.lt_add_one, fun x hx => ?_, hfree⟩,
    ?_⟩
  · exact (h.isRun.isCrossing k hk).imp fun j hj => hcross _ j hj
  · obtain ⟨j, hj⟩ := h.isPosition.crossing τ ((hgraph τ).1 hg) fun hm =>
      hnP ((hr.mem_iff τ).1.2 hm)
    exact ⟨j, hcross _ j hj⟩
  · filter_upwards [h.isPosition.pin τ ((hr.mem_iff τ).1.1 hP)] with u hu hgu
    exact hu ((hgraph u).1 hgu)
  · obtain ⟨k, hk⟩ := h.vertex_of_mem τ ((hr.mem_iff τ).1.1 hP)
    exact ⟨k, ((hr.mem_iff τ).2 ((hr.mem_iff τ).1.1 hP)).trans hk⟩
  · rintro ⟨τ, hτ⟩
    exact h.band_free x hx
      ⟨τ, (hcore τ (.inl (hτ ▸ Φ.isCircleBand.apply_mem_core x))).symm.trans hτ⟩
  · refine congrArg Set.ncard (Set.ext fun τ => ?_)
    exact and_congr_right fun _ => and_congr (hgraph τ) (hr.mem_iff τ).1.not

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- One crossing of a neighbour slides towards the circle. -/
theorem exists_slide_one {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {r : ℝ} (hr0 : 0 < r)
    (hrs : r ≤ s k) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (N.cores J) β γ ∧
      Φ.IsFreeShadow J γ l m t a b (update s k r) ∧
      N.crossingCount (N.cores J) γ = N.crossingCount (N.cores J) β ∧
      ∀ τ : ℝ, (∀ q : ℤ, τ + q ∉ uIoo (t 0) (t (m + 1))) → γ τ = β τ := by
  set e := Φ.arc (decide (Even (l + k)))
  set j := Φ.nbr (decide (Even (l + k)))
  have he : N.IsCircleBand e j := Φ.isCircleBand_arc _
  have hm := h.toIsShadow.le_two h.lt_add_one
  have hsk := h.mem_s k hk1 hkm
  have hij : i ≠ j := fun e' => Bool.not_ne_self _
    ((Φ.plane_nbr _).symm.trans (congrArg N.plane e'.symm))
  obtain ⟨η, hη, hηt⟩ := Metric.eventually_nhds_iff.1 <|
    (show ∀ᶠ u in 𝓝 (t k), u ∈ uIoo (t 0) (t (m + 1)) from
      isOpen_Ioo.mem_nhds (h.toIsShadow.mem_uIoo hk1 hkm)).and
      (eventually_nhdsWithin_iff.1 (h.isPosition.eventually_notMem (t k)))
  set U : Set F := (β '' Icc (t k + η) (t k + 1 - η))ᶜ
  have hU : IsOpen U :=
    (isCompact_Icc.image β.contMDiff_toFun.continuous).isClosed.isOpen_compl
  have hseg : e '' (Icc r (s k) ×ˢ {0}) ⊆ U := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, rfl⟩, rfl⟩ ⟨τ, hτ, hτx⟩
    rcases hx.2.eq_or_lt with rfl | hlt
    · obtain ⟨q, hq⟩ := β.injective_mod (t k) τ ((h.eq_s k hk1 hkm).trans hτx.symm)
      have h1 : (0 : ℝ) < q := by linarith [hτ.1]
      have h2 : (q : ℝ) < 1 := by linarith [hτ.2]
      have h1' : (0 : ℤ) < q := by exact_mod_cast h1
      have h2' : q < 1 := by exact_mod_cast h2
      omega
    · exact h.arc_free k hk1 hkm x ⟨hr0.le.trans hx.1, hlt⟩ ⟨τ, hτx⟩
  obtain ⟨g, hgU, hgP, hgfix, hgcore, hgsign, hgb⟩ := he.exists_slide hr0 hrs hsk.2 hU hseg
  have hP : N.cores J ⊆ Uᶜ ∪ ⋃ k' ∈ ({j}ᶜ : Set (ZMod n)), N.core k' :=
    subset_union_of_subset_right (iUnion₂_subset fun j' hj' => subset_biUnion_of_mem
      (u := N.core) (show j' ∈ ({j}ᶜ : Set (ZMod n)) from
        fun e' => h.toIsShadow.nbr_notMem h.vertex_of_mem hk1 hkm
          (show j ∈ J from by rw [← mem_singleton_iff.1 e']; exact hj'))) _
  have hiso := hgP _ hP
  obtain ⟨γ, hγ, hγg⟩ := exists_reaches β hiso
  have hmoved : ∀ τ, γ τ ≠ β τ → ∃ q : ℤ, τ + q ∈ uIoo (t 0) (t (m + 1)) ∧
      (τ + q ∈ ({t k}ᶜ : Set ℝ) → β (τ + q) ∉ N.graph) := by
    intro τ hτ
    rw [hγg] at hτ
    have hτU : β τ ∈ U := by_contra fun hU' => hτ (hgU _ hU')
    set q : ℤ := -⌊τ - t k⌋
    have hq : t k ≤ τ + q ∧ τ + q < t k + 1 := by
      constructor <;>
        simp only [q, Int.cast_neg] <;>
        linarith [Int.floor_le (τ - t k), Int.lt_floor_add_one (τ - t k)]
    have hqe : β (τ + q) = β τ := by simpa using β.periodic.int_mul q τ
    by_cases hlo : τ + q < t k + η
    · exact ⟨q, hηt (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
    by_cases hhi : t k + 1 - η < τ + q
    · exact ⟨q - 1, hηt (by push_cast; rw [Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
    exact absurd ⟨τ + q, ⟨not_lt.1 hlo, not_lt.1 hhi⟩, hqe⟩ hτU
  have hfix : ∀ τ : ℝ, (∀ q : ℤ, τ + q ∉ uIoo (t 0) (t (m + 1))) → γ τ = β τ := fun τ hτ =>
    by_contra fun hne => (hmoved τ hne).elim fun q hq => hτ q hq.1
  have hcore : ∀ c, c ≠ j → ∀ τ, γ τ ∈ N.core c ∨ β τ ∈ N.core c → γ τ = β τ :=
    fun c hc τ hτ => by
      rw [hγg] at hτ ⊢
      exact hgfix c hc _ (hτ.elim (hgcore c _).1 id)
  have hgr : ∀ z, g z ∈ N.graph ↔ z ∈ N.graph := fun z => by simp [graph, hgcore]
  have hgq : ∀ z q, z ∈ N.quarter q → g z ∈ N.quarter q := fun z q hz => by
    have key : ∀ c (v : ℝ), 0 < v * N.height c z → 0 < v * N.height c (g z) := fun c v hv => by
      rw [← sign_eq_one_iff, sign_mul, hgsign, ← sign_mul, sign_eq_one_iff]
      exact hv
    exact ⟨key _ _ hz.1, key _ _ hz.2⟩
  have hother : ∀ k', 1 ≤ k' → k' ≤ m → k' ≠ k → Φ.nbr (decide (Even (l + k'))) ≠ j := by
    intro k' h1 h2 hne e'
    have hpar : decide (Even (l + k')) = !decide (Even (l + k)) := by
      rw [← decide_not, decide_eq_decide, Nat.even_add, Nat.even_add, Nat.even_iff, Nat.even_iff,
        Nat.even_iff]
      constructor <;> intro hh <;> omega
    rw [hpar] at e'
    revert e'
    show Φ.nbr _ = Φ.nbr (decide (Even (l + k))) → False
    cases decide (Even (l + k)) <;> intro e' <;>
      first | exact Φ.nbr_ne e' | exact Φ.nbr_ne e'.symm
  obtain ⟨hnew, hcount⟩ := h.of_reaches hγ (fun τ => by rw [hγg, hgr])
    (fun τ j' hj' => by
      rw [show ⇑γ = fun u => g (β u) from funext hγg]
      exact hj'.comp_isotopic hiso hgcore)
    (fun τ q hq => by rw [hγg]; exact hgq _ q hq) (hcore i hij) (s' := update s k r)
    (fun k' h1 h2 => by
      rcases eq_or_ne k' k with rfl | hne
      · rw [update_self]
        exact ⟨⟨hr0, hrs.trans_lt hsk.2⟩, by rw [hγg, h.eq_s k' h1 h2]; exact hgb⟩
      · rw [update_of_ne hne]
        refine ⟨h.mem_s k' h1 h2, (hcore _ (hother k' h1 h2 hne) _ (.inr ?_)).trans
          (h.eq_s k' h1 h2)⟩
        rw [h.eq_s k' h1 h2]
        exact (Φ.isCircleBand_arc _).apply_mem_core _)
    (by
      rintro k' h1 h2 x hx ⟨τ, hτ⟩
      have hcτ : γ τ ∈ N.core (Φ.nbr (decide (Even (l + k')))) :=
        hτ ▸ (Φ.isCircleBand_arc _).apply_mem_core x
      rcases eq_or_ne k' k with rfl | hne
      · rw [update_self] at hx
        by_cases hmv : γ τ = β τ
        · exact h.arc_free k' h1 h2 x ⟨hx.1, hx.2.trans_le hrs⟩ ⟨τ, hmv.symm.trans hτ⟩
        obtain ⟨q, -, hq⟩ := hmoved τ hmv
        have hqe : β (τ + q) = β τ := by simpa using β.periodic.int_mul q τ
        have hgτ : β τ ∈ N.graph := by
          rw [← hgr, ← hγg]; exact mem_iUnion.2 ⟨_, hcτ⟩
        have e1 : τ + q = t k' := by_contra fun hne' => hq hne' (hqe ▸ hgτ)
        have e2 : e (x, 0) = e (r, 0) := hτ.symm.trans (by
          rw [hγg, ← hqe, e1, h.eq_s k' h1 h2]; exact hgb)
        obtain ⟨-, p, hp⟩ := he.isAnnularBand.injective_mod (x, 0) (r, 0) e2
        simp only at hp
        have h3 : (0 : ℝ) < p := by linarith [hx.2]
        have h4 : (p : ℝ) < 1 := by linarith [hx.1, hsk.2]
        have h3' : (0 : ℤ) < p := by exact_mod_cast h3
        have h4' : p < 1 := by exact_mod_cast h4
        omega
      · rw [update_of_ne hne] at hx
        exact h.arc_free k' h1 h2 x hx
          ⟨τ, (hcore _ (hother k' h1 h2 hne) τ (.inl hcτ)).symm.trans hτ⟩)
  exact ⟨γ, hγ, hnew, hcount, hfix⟩

/-- **Slide.** The crossings of the neighbours slide as near to the circle as wished. -/
theorem exists_slide {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (γ : SimpleClosedCurve (𝓡 2) F) (s' : ℕ → ℝ), Reaches (N.cores J) β γ ∧
      Φ.IsFreeShadow J γ l m t a b s' ∧
      N.crossingCount (N.cores J) γ = N.crossingCount (N.cores J) β ∧
      (∀ k, 1 ≤ k → k ≤ m → s' k ≤ ρ) ∧
      ∀ τ : ℝ, (∀ q : ℤ, τ + q ∉ uIoo (t 0) (t (m + 1))) → γ τ = β τ := by
  suffices H : ∀ j ≤ m, ∃ (γ : SimpleClosedCurve (𝓡 2) F) (s' : ℕ → ℝ),
      Reaches (N.cores J) β γ ∧ Φ.IsFreeShadow J γ l m t a b s' ∧
      N.crossingCount (N.cores J) γ = N.crossingCount (N.cores J) β ∧
      (∀ k, 1 ≤ k → k ≤ j → s' k ≤ ρ) ∧
      ∀ τ : ℝ, (∀ q : ℤ, τ + q ∉ uIoo (t 0) (t (m + 1))) → γ τ = β τ from H m le_rfl
  intro j hj
  induction j with
  | zero => exact ⟨β, s, .refl _ _, h, rfl, fun k h1 h2 => absurd h1 (by omega), fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨γ, s', hγ, hsh, hc, hs', hfix⟩ := ih (by omega)
    obtain ⟨γ', hγ', hsh', hc', hfix'⟩ := hsh.exists_slide_one (k := j + 1) (by omega) hj
      (lt_min hρ (hsh.mem_s (j + 1) (by omega) hj).1) (min_le_right ρ _)
    refine ⟨γ', _, hγ.trans hγ', hsh', hc'.trans hc, fun k h1 h2 => ?_,
      fun τ hτ => (hfix' τ hτ).trans (hfix τ hτ)⟩
    rcases h2.eq_or_lt with rfl | hlt
    · rw [update_self]; exact min_le_left _ _
    · rw [update_of_ne hlt.ne]; exact hs' k h1 (by omega)

end IsFreeShadow

end Frame

end Canon.Necklace

end
