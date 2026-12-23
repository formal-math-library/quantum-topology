import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Cancel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Chords

/-!
# The arcs of a least frame keep the height at a core

At a least frame no arc of the sheet returns to a ray of a finger: an innermost one would let two
sections be cancelled. The arcs from the bottom of a square are nested, so one from a level of one
ray to a level of the other has as many levels above either end, and the levels are the same.

## Main results

* `Canon.Sutured.Frame.IsLeast.height_eq_of_arc`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ}
  {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A point of a ray at the core: it is on the discs and, at a level, on the sheet. -/
private theorem ray_spec (he : F.IsFingerChart φ i M Lv e) {v : ℂ} (hv : v ∈ M) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (v, x) ∈ fingerBox ∧ e (v, x) ∈ discSet P F.core F.disc ∧ F.core i (e (v, x)) = 0 ∧
      (x ∈ Lv → φ (e (v, x)) = 1) := by
  have hb : (v, x) ∈ fingerBox := by
    simpa using IsFingerChart.ray_mem_fingerBox (he.norm_ray v hv)
      (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hx
  exact ⟨hb, by simpa using he.ray_mem_discSet hv (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hx,
    (he.core_iff _ hb hx.1).2.2 (he.norm_ray v hv), fun hxL => (he.sheet_iff _ hb hx.1).2 hxL⟩

/-- The bottom of the square at a ray, ordered from this ray to the other one. -/
private theorem exists_rayOrder (he : F.IsFingerChart φ i M Lv e) (h : F.IsCrossed φ)
    (hφ : P.IsSheet φ) {v : ℂ} (hv : v ∈ M) :
    ∃ w ∈ M, ∃ θ : N → ℝ,
      let D := connectedComponentIn (discSet P F.core F.disc) (e (v, 0))
      let B := D ∩ {y | F.core i y = 0}
      (∀ x ∈ Icc (0 : ℝ) 1, e (v, x) ∈ B ∧ e (w, x) ∈ B) ∧
      (∀ u ∈ M, e (u, 0) ∈ D → u = v ∨ u = w) ∧
      StrictMonoOn (fun x => θ (e (v, x))) (Icc 0 1) ∧
      StrictAntiOn (fun x => θ (e (w, x))) (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, θ (e (v, x)) < θ (e (w, y))) ∧
      (∀ z ∈ B, φ z = 1 → ∃ x ∈ Lv, z = e (v, x) ∨ z = e (w, x)) ∧
      ∀ x ∈ B, φ x = 1 → ∀ y ∈ B,
        y ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x →
        ∀ z ∈ B, φ z = 1 → θ z ∈ Ioo (θ x) (θ y) →
          ∃ z' ∈ B, z' ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) z ∧ z' ≠ z ∧
            θ z' ∈ Ioo (θ x) (θ y) := by
  set D := connectedComponentIn (discSet P F.core F.disc) (e (v, 0))
  set B := D ∩ {y | F.core i y = 0}
  obtain ⟨hvs, -, hvk⟩ := he.foot_spec hv
  have hvD : e (v, 0) ∈ D := mem_connectedComponentIn hvs
  have hD : D ∈ F.discs := mem_image_of_mem _ hvs
  obtain ⟨w, hw, hwv, ⟨β, hβ0, hβ1, -⟩, hrays⟩ := he.exists_rays hv
  have hray : ∀ u ∈ M, e (u, 0) ∈ D → ∀ x ∈ Icc (0 : ℝ) 1, e (u, x) ∈ B := fun u hu huD x hx => by
    refine ⟨?_, (ray_spec he hu hx).2.2.1⟩
    have := he.connectedComponentIn_ray hu (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hx
    simp only [Complex.ofReal_one, one_mul] at this
    rw [← F.eq_of_mem_discs hD huD, ← this]
    exact mem_connectedComponentIn (ray_spec he hu hx).2.1
  have hwD : e (w, 0) ∈ D := hβ1 ▸ (β ⟨1, by simp⟩).2.1
  obtain ⟨θ₀, hθ₀c, hθ₀i, hθ₀⟩ := h.exists_bottomOrder hφ hD hvD hvk
  -- turned so that the given foot comes first
  obtain ⟨θ, hθc, hθi, hθ, hmono⟩ : ∃ θ : N → ℝ, ContinuousOn θ B ∧ InjOn θ B ∧
      (∀ x ∈ B, φ x = 1 → ∀ y ∈ B,
        y ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x →
        ∀ z ∈ B, φ z = 1 → θ z ∈ Ioo (θ x) (θ y) →
          ∃ z' ∈ B, z' ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) z ∧ z' ≠ z ∧
            θ z' ∈ Ioo (θ x) (θ y)) ∧
      StrictMonoOn (fun t => θ (β (projIcc 0 1 zero_le_one t) : N)) (Icc 0 1) := by
    have hc : ∀ θ : N → ℝ, ContinuousOn θ B →
        ContinuousOn (fun t => θ (β (projIcc 0 1 zero_le_one t) : N)) (Icc 0 1) := fun θ hθ =>
      hθ.comp ((continuous_subtype_val.comp β.continuous).comp continuous_projIcc).continuousOn
        fun t _ => (β _).2
    have hi : ∀ θ : N → ℝ, InjOn θ B →
        InjOn (fun t => θ (β (projIcc 0 1 zero_le_one t) : N)) (Icc 0 1) :=
          fun θ hθ s hs t ht e => by
      have := β.injective (Subtype.ext (hθ (β _).2 (β _).2 e))
      simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using this
    rcases (hc θ₀ hθ₀c).strictMonoOn_of_injOn_Icc' zero_le_one (hi θ₀ hθ₀i) with hm | hm
    · exact ⟨θ₀, hθ₀c, hθ₀i, hθ₀, hm⟩
    refine ⟨-θ₀, hθ₀c.neg, fun a ha b hb e => hθ₀i ha hb (neg_injective e),
      fun x hx hx1 y hy hyx z hz hz1 hI => ?_, hm.neg⟩
    obtain ⟨z', hz', hzz, hne, hI'⟩ := hθ₀ y hy (connectedComponentIn_subset _ _ hyx).2 x hx
      (connectedComponentIn_eq hyx ▸ mem_connectedComponentIn
        ⟨F.subset_discSet hD hx.1, hx1⟩) z hz hz1 ⟨neg_lt_neg_iff.1 hI.2, neg_lt_neg_iff.1 hI.1⟩
    exact ⟨z', hz', hzz, hne, neg_lt_neg hI'.2, neg_lt_neg hI'.1⟩
  have hβθ : ∀ z ∈ B, θ (e (v, 0)) ≤ θ z ∧ θ z ≤ θ (e (w, 0)) := fun z hz => by
    obtain ⟨t, ht⟩ := β.surjective ⟨z, hz⟩
    have hz' : (β (projIcc 0 1 zero_le_one t) : N) = z := by rw [projIcc_val, ht]
    have h0 : (β (projIcc 0 1 zero_le_one 0) : N) = e (v, 0) := by rw [projIcc_left]; exact hβ0
    have h1 : (β (projIcc 0 1 zero_le_one 1) : N) = e (w, 0) := by rw [projIcc_right]; exact hβ1
    constructor
    · have := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) t.2 t.2.1
      simpa only [h0, hz'] using this
    · have := hmono.monotoneOn t.2 (right_mem_Icc.2 zero_le_one) t.2.2
      simpa only [h1, hz'] using this
  have hec : ∀ u ∈ M, e (u, 0) ∈ D → ContinuousOn (fun x => θ (e (u, x))) (Icc 0 1) ∧
      InjOn (fun x => θ (e (u, x))) (Icc 0 1) := fun u hu huD =>
    ⟨hθc.comp (e.continuousOn.comp (by fun_prop) fun x hx => he.box_subset (ray_spec he hu hx).1)
      (hray u hu huD), fun x hx y hy exy => congrArg Prod.snd (e.injOn
        (he.box_subset (ray_spec he hu hx).1) (he.box_subset (ray_spec he hu hy).1)
        (hθi (hray u hu huD x hx) (hray u hu huD y hy) exy))⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨w, hw, θ, fun x hx => ⟨hray v hv hvD x hx, hray w hw hwD x hx⟩, hrays,
    (hec v hv hvD).1.strictMonoOn_of_injOn_Icc zero_le_one
      (hβθ _ (hray v hv hvD 1 (right_mem_Icc.2 zero_le_one))).1 (hec v hv hvD).2,
    (hec w hw hwD).1.strictAntiOn_of_injOn_Icc zero_le_one
      (hβθ _ (hray w hw hwD 1 (right_mem_Icc.2 zero_le_one))).2 (hec w hw hwD).2,
    fun x hx y hy => ?_, fun z hz hz1 => ?_, hθ⟩
  · by_contra! hle
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hx.1
      ((hec v hv hvD).1.mono (Icc_subset_Icc le_rfl hx.2))
      ⟨(hβθ _ (hray w hw hwD y hy)).1, hle⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    exact hwv (congrArg Prod.fst (e.injOn (he.box_subset (ray_spec he hw hy).1)
      (he.box_subset (ray_spec he hv ht').1)
      (hθi (hray w hw hwD y hy) (hray v hv hvD t ht') hte.symm)))
  · have hzS := F.subset_discSet hD hz.1
    obtain ⟨⟨u, x⟩, hp, rfl⟩ := he.sections_subset z hzS.1.1 hz.2.ge hz1
    have hx0 : 0 ≤ x := hzS.1.1.lt_or_eq.elim
      (fun h => ((he.isLevelChart.pos_iff _ (he.box_subset hp)).1 h).le)
      fun h => ((he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 h.symm).ge
    have hn : ‖u‖ = 1 := (he.core_iff _ hp hx0).2.1 hz.2
    have hu : u ∈ M := by
      simpa [hn] using ((he.disc_iff _ hp hx0).1 hzS).2
    have hxL : x ∈ Lv := (he.sheet_iff _ hp hx0).1 hz1
    have := he.connectedComponentIn_ray hu (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
      (he.level_mem_Icc hxL)
    simp only [Complex.ofReal_one, one_mul] at this
    have huD : e (u, 0) ∈ D := by
      rw [← F.eq_of_mem_discs hD hz.1, this]
      exact mem_connectedComponentIn (he.foot_spec hu).1
    refine ⟨x, hxL, ?_⟩
    rcases hrays u hu huD with rfl | rfl
    exacts [.inl rfl, .inr rfl]

/-- At a least frame no arc of the sheet joins two levels of one ray. -/
private theorem IsLeast.false_of_return (h : F.IsLeast φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (he : F.IsFingerChart φ i M Lv e) {v : ℂ} (hv : v ∈ M) :
    ∀ (n : ℕ), ∀ a ∈ Lv, ∀ b ∈ Lv, a < b → (Lv.filter fun x => x ∈ Ioo a b).card ≤ n →
      e (v, b) ∉ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, a)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro a ha b hb hab hcard hret
    obtain ⟨-, has, hak, ha1⟩ := ray_spec he hv (he.level_mem_Icc ha)
    obtain ⟨hbb, -, hbk, -⟩ := ray_spec he hv (he.level_mem_Icc hb)
    have hne : e (v, b) ≠ e (v, a) := fun h' => hab.ne' (congrArg Prod.snd (e.injOn
      (he.box_subset hbb) (he.box_subset (ray_spec he hv (he.level_mem_Icc ha)).1) h'))
    have hadj : ∀ x ∈ Lv, x ∉ Ioo a b := fun x hx hxI => Finset.notMem_empty x <|
      Finset.card_eq_zero.1 (Nat.le_zero.1 hcard) ▸ Finset.mem_filter.2 ⟨hx, hxI⟩
    obtain ⟨φ₁, F', hswap, hmeas, hcr, hlt⟩ := he.exists_cancel h.toIsCrossed hφ hm hv ha hb hab
      hadj hret (h.toIsCrossed.eq_or_eq_of_arc hφ has (ha1 ha) hak hret hbk hne).1
    exact h.least φ₁ F' hswap hmeas hcr (Prod.Lex.left _ _ hlt)
  | succ n ih =>
    intro a ha b hb hab hcard hret
    by_cases hle : (Lv.filter fun x => x ∈ Ioo a b).card ≤ n
    · exact ih a ha b hb hab hle hret
    obtain ⟨x, hx⟩ : (Lv.filter fun x => x ∈ Ioo a b).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨hxL, hxI⟩ := Finset.mem_filter.1 hx
    obtain ⟨w, hw, θ, hB, -, hmv, -, hvw, hpts, hθ⟩ := exists_rayOrder he h.toIsCrossed hφ hv
    have hI := fun {x} (hx : x ∈ Lv) => he.level_mem_Icc hx
    obtain ⟨z', hz', hzz, hne, hzI⟩ := hθ _ (hB a (hI ha)).1
      ((ray_spec he hv (hI ha)).2.2.2 ha) _ (hB b (hI hb)).1 hret _ (hB x (hI hxL)).1
      ((ray_spec he hv (hI hxL)).2.2.2 hxL)
      ⟨hmv (hI ha) (hI hxL) hxI.1, hmv (hI hxL) (hI hb) hxI.2⟩
    obtain ⟨x', hx', rfl | rfl⟩ := hpts z' hz' (connectedComponentIn_subset _ _ hzz).2
    swap
    · exact (hvw b (hI hb) x' (hI hx')).not_gt hzI.2
    have hx'I : x' ∈ Ioo a b :=
      ⟨(hmv.lt_iff_lt (hI ha) (hI hx')).1 hzI.1, (hmv.lt_iff_lt (hI hx') (hI hb)).1 hzI.2⟩
    have hsmall : ∀ c ∈ Icc a b, ∀ d ∈ Icc a b, (c = x ∨ d = x) →
        (Lv.filter fun y => y ∈ Ioo c d).card ≤ n := fun c hc d hd hcd => by
      have hsub : (Lv.filter fun y => y ∈ Ioo c d) ⊂ Lv.filter fun y => y ∈ Ioo a b := by
        refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.2 ⟨x, hx, fun hy => ?_⟩
        · obtain ⟨hy, hyI⟩ := Finset.mem_filter.1 hy
          exact Finset.mem_filter.2 ⟨hy, hc.1.trans_lt hyI.1, hyI.2.trans_le hd.2⟩
        · obtain ⟨-, hyI⟩ := Finset.mem_filter.1 hy
          rcases hcd with rfl | rfl
          exacts [hyI.1.false, hyI.2.false]
      have := Finset.card_lt_card hsub
      omega
    rcases lt_trichotomy x x' with hlt | rfl | hlt
    · exact ih x hxL x' hx' hlt
        (hsmall x (Ioo_subset_Icc_self hxI) x' (Ioo_subset_Icc_self hx'I) (.inl rfl)) hzz
    · exact hne rfl
    · refine ih x' hx' x hxL hlt
        (hsmall x' (Ioo_subset_Icc_self hx'I) x (Ioo_subset_Icc_self hxI) (.inr rfl)) ?_
      rw [← connectedComponentIn_eq hzz]
      exact mem_connectedComponentIn ⟨(ray_spec he hv (hI hxL)).2.1,
        (ray_spec he hv (hI hxL)).2.2.2 hxL⟩

/-- An arc from a level of one ray to a level of the other has no more levels above its start. -/
private theorem IsLeast.card_above_le (h : F.IsLeast φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (he : F.IsFingerChart φ i M Lv e) {v u : ℂ} (hv : v ∈ M) (hu : u ∈ M) (huv : u ≠ v) {a b : ℝ}
    (ha : a ∈ Lv) (hb : b ∈ Lv)
    (hret : e (u, b) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, a))) :
    (Lv.filter (a < ·)).card ≤ (Lv.filter (b < ·)).card := by
  classical
  obtain ⟨w, hw, θ, hB, hrays, hmv, hmw, hvw, hpts, hθ⟩ := exists_rayOrder he h.toIsCrossed hφ hv
  have hI := fun {x} (hx : x ∈ Lv) => he.level_mem_Icc hx
  have hfoot : ∀ u ∈ M, ∀ {x}, x ∈ Icc (0 : ℝ) 1 →
      connectedComponentIn (discSet P F.core F.disc) (e (u, x)) =
        connectedComponentIn (discSet P F.core F.disc) (e (u, 0)) := fun u hu x hx => by
    simpa using he.connectedComponentIn_ray hu (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hx
  obtain rfl : u = w := (hrays u hu (by
    rw [← hfoot v hv (hI ha),
      connectedComponentIn_eq (connectedComponentIn_mono _ inter_subset_left hret),
      hfoot u hu (hI hb)]
    exact mem_connectedComponentIn (he.foot_spec hu).1)).resolve_left huv
  have hkey : ∀ x ∈ Lv.filter (a < ·), ∃ y ∈ Lv.filter (b < ·),
      e (u, y) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, x)) := by
    intro x hx
    obtain ⟨hxL, hax⟩ := Finset.mem_filter.1 hx
    obtain ⟨z', hz', hzz, hne, hzI⟩ := hθ _ (hB a (hI ha)).1
      ((ray_spec he hv (hI ha)).2.2.2 ha) _ (hB b (hI hb)).2 hret _ (hB x (hI hxL)).1
      ((ray_spec he hv (hI hxL)).2.2.2 hxL)
      ⟨hmv (hI ha) (hI hxL) hax, hvw x (hI hxL) b (hI hb)⟩
    obtain ⟨y, hy, rfl | rfl⟩ := hpts z' hz' (connectedComponentIn_subset _ _ hzz).2
    · rcases lt_trichotomy x y with hlt | rfl | hlt
      · exact absurd hzz (h.false_of_return hφ hm he hv _ x hxL y hy hlt le_rfl)
      · exact absurd rfl hne
      · refine absurd ?_ (h.false_of_return hφ hm he hv _ y hy x hxL hlt le_rfl)
        rw [← connectedComponentIn_eq hzz]
        exact mem_connectedComponentIn ⟨(ray_spec he hv (hI hxL)).2.1,
          (ray_spec he hv (hI hxL)).2.2.2 hxL⟩
    · exact ⟨y, Finset.mem_filter.2 ⟨hy, (hmw.lt_iff_gt (hI hy) (hI hb)).1 hzI.2⟩, hzz⟩
  choose g hg hgA using hkey
  refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ Lv.filter (a < ·) then g x hx else 0)
    (fun x hx => ?_) fun x hx y hy hxy => ?_
  · simpa only [dif_pos (Finset.mem_coe.1 hx), Finset.mem_coe] using hg x hx
  · have hx' := Finset.mem_coe.1 hx
    have hy' := Finset.mem_coe.1 hy
    simp only [dif_pos hx', dif_pos hy'] at hxy
    have hcomp := (connectedComponentIn_eq (hgA x hx')).trans
      (hxy ▸ (connectedComponentIn_eq (hgA y hy')).symm)
    obtain ⟨hxL, -⟩ := Finset.mem_filter.1 hx'
    obtain ⟨hyL, -⟩ := Finset.mem_filter.1 hy'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine h.false_of_return hφ hm he hv _ x hxL y hyL hlt le_rfl ?_
      rw [hcomp]
      exact mem_connectedComponentIn ⟨(ray_spec he hv (hI hyL)).2.1,
        (ray_spec he hv (hI hyL)).2.2.2 hyL⟩
    · refine h.false_of_return hφ hm he hv _ y hyL x hxL hlt le_rfl ?_
      rw [← hcomp]
      exact mem_connectedComponentIn ⟨(ray_spec he hv (hI hxL)).2.1,
        (ray_spec he hv (hI hxL)).2.2.2 hxL⟩

/-- **No arc climbs at a least frame.** A component of the sheet on a disc that joins two points of
a core joins two of the same height. -/
theorem IsLeast.height_eq_of_arc (h : F.IsLeast φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    {x y : N} (hx : x ∈ discSet P F.core F.disc) (hx1 : φ x = 1) (hxi : F.core i x = 0)
    (hy : y ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x)
    (hyi : F.core i y = 0) : P.height y = P.height x := by
  classical
  obtain ⟨M, Lv, e, he, -⟩ := h.toIsCrossed.exists_fingerCharts hφ
  have hy' := connectedComponentIn_subset _ _ hy
  have hpt : ∀ z ∈ discSet P F.core F.disc, φ z = 1 → F.core i z = 0 →
      ∃ u ∈ M i, ∃ c ∈ Lv i, e i (u, c) = z := by
    intro z hz hz1 hzi
    obtain ⟨⟨u, c⟩, hp, rfl⟩ := (he i).sections_subset z hz.1.1 hzi.ge hz1
    have hc : 0 ≤ c := ((he i).isLevelChart.pos_iff _ ((he i).box_subset hp)).1
      (h.toIsCrossed.height_pos_of_core hz.1.1 hzi.ge hz1) |>.le
    refine ⟨u, ?_, c, ((he i).sheet_iff _ hp hc).1 hz1, rfl⟩
    simpa [((he i).core_iff _ hp hc).2.1 hzi] using (((he i).disc_iff _ hp hc).1 hz).2
  obtain ⟨v, hv, a, ha, rfl⟩ := hpt x hx hx1 hxi
  obtain ⟨u, hu, b, hb, rfl⟩ := hpt y hy'.1 hy'.2 hyi
  obtain rfl : a = b := by
    by_contra hab
    rcases eq_or_ne u v with rfl | huv
    · rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact h.false_of_return hφ hm (he i) hv _ a ha b hb hlt le_rfl hy
      · refine h.false_of_return hφ hm (he i) hv _ b hb a ha hlt le_rfl ?_
        rw [← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn ⟨hx, hx1⟩
    · have h1 := h.card_above_le hφ hm (he i) hv hu huv ha hb hy
      have h2 := h.card_above_le hφ hm (he i) hu hv huv.symm hb ha
        (connectedComponentIn_eq hy ▸ mem_connectedComponentIn ⟨hx, hx1⟩)
      have key : ∀ c ∈ Lv i, ∀ d ∈ Lv i, c < d →
          ((Lv i).filter (d < ·)).card < ((Lv i).filter (c < ·)).card := fun c _ d hd hcd => by
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2
          ⟨d, Finset.mem_filter.2 ⟨hd, hcd⟩, fun hz => (Finset.mem_filter.1 hz).2.false⟩)
        obtain ⟨hz, hdz⟩ := Finset.mem_filter.1 hz
        exact Finset.mem_filter.2 ⟨hz, hcd.trans hdz⟩
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact (key a ha b hb hlt).not_ge h1
      · exact (key b hb a ha hlt).not_ge h2
  -- a level crosses the core at one height
  obtain ⟨η, -, -, -, T, -, hiff, -⟩ := h.sectioned i
  have hb0 := (he i).level_mem_Icc ha
  set disc : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ {a}
  have hbox : disc ⊆ fingerBox := fun p hp =>
    ⟨(mem_closedBall_zero_iff.1 hp.1).trans (by norm_num),
      by rw [show p.2 = a from hp.2, abs_le]; exact ⟨by linarith [hb0.1], hb0.2⟩⟩
  have hpre : IsPreconnected ((fun p => P.height (e i p)) '' disc) :=
    ((convex_closedBall _ _).prod (convex_singleton a)).isPreconnected.image _
      (P.continuous_height.comp_continuousOn
        ((e i).continuousOn.mono (hbox.trans (he i).box_subset)))
  refine (T.finite_toSet.countable.isTotallyDisconnected _ ?_ hpre)
    (mem_image_of_mem _ (show (u, a) ∈ disc from
      ⟨mem_closedBall_zero_iff.2 ((he i).norm_ray u hu).le, rfl⟩))
    (mem_image_of_mem _ (show (v, a) ∈ disc from
      ⟨mem_closedBall_zero_iff.2 ((he i).norm_ray v hv).le, rfl⟩))
  rintro _ ⟨p, hp, rfl⟩
  have hp0 : 0 ≤ p.2 := by rw [show p.2 = a from hp.2]; exact hb0.1
  have hh : 0 ≤ P.height (e i p) := ((he i).isLevelChart.pos_iff _
    ((he i).box_subset (hbox hp))).2 (by rw [show p.2 = a from hp.2]; exact ((he i).levels ha).1)
    |>.le
  exact (hiff _ hh (((he i).core_iff _ (hbox hp) hp0).1.2 (mem_closedBall_zero_iff.1 hp.1))).1
    (((he i).sheet_iff _ (hbox hp) hp0).2 (by rw [show p.2 = a from hp.2]; exact ha))

end Canon.Sutured.Frame

end
