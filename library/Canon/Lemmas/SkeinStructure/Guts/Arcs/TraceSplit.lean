/-
Cutting a block along an arc across a track.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.TraceRefine
import Canon.Lemmas.SkeinStructure.Guts.DiscChords

/-!
# Cutting along an arc across a track

A block is cut along a given proper arc that meets each arc of a track once at most, and only
those whose ends it separates.  Each of these is cut in two, so the track stays one of proper arcs
and gains two crossings for each point on the arc.

## Main results

* `SkeinStructure.Guts.Blocks.exists_split_along`: a block cut along a given arc.
* `SkeinStructure.Guts.Blocks.HasTraces.exists_split_across`: the track after the cut.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The reversed run along the horizontal diameter. -/
def diameterPoint (t : I) : closedBall (0 : ℂ) 1 :=
  ⟨((1 - 2 * t : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2])⟩

/-- A homeomorphism of the disc that fixes the rim keeps it. -/
theorem norm_eq_one_iff_of_fix {Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ z = z) (z : closedBall (0 : ℂ) 1) :
    ‖(Φ z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  refine ⟨fun hn => ?_, fun hn => by rw [h z hn, hn]⟩
  rw [← Φ.injective (h (Φ z) hn)]
  exact hn

/-- The interval up to a point is preconnected without it. -/
theorem isPreconnected_setOf_lt (u : I) :
    IsPreconnected {t : I | (t : ℝ) < u} ∧ IsPreconnected {t : I | (u : ℝ) < t} := by
  constructor <;> rw [← IsInducing.subtypeVal.isPreconnected_image]
  · rw [show Subtype.val '' {t : I | (t : ℝ) < u} = Ico (0 : ℝ) u from ?_]
    · exact isPreconnected_Ico
    · ext a
      exact ⟨fun ⟨t, ht, h⟩ => h ▸ ⟨t.2.1, ht⟩,
        fun ha => ⟨⟨a, ha.1, ha.2.le.trans u.2.2⟩, ha.2, rfl⟩⟩
  · rw [show Subtype.val '' {t : I | (u : ℝ) < t} = Ioc (u : ℝ) 1 from ?_]
    · exact isPreconnected_Ioc
    · ext a
      exact ⟨fun ⟨t, ht, h⟩ => h ▸ ⟨ht, t.2.2⟩,
        fun ha => ⟨⟨a, u.2.1.trans ha.1.le, ha.2⟩, ha.1, rfl⟩⟩

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ}

/-- **A block cut along a given proper arc.** -/
theorem exists_split_along (B : Blocks P W b k) (r : Fin b) {φ ψ : ℝ} (h1 : φ < ψ)
    (h2 : ψ < φ + 2 * π) (hφ : ∀ j, B.owner j = r → anglePoint φ ∉ range (B.arc j))
    (hψ : ∀ j, B.owner j = r → anglePoint ψ ∉ range (B.arc j))
    (γ : C(I, closedBall (0 : ℂ) 1)) (hγ : IsProperArc γ) (h0 : γ 0 = anglePoint φ)
    (h1' : γ 1 = anglePoint ψ) :
    ∃ F M, IsSplit B r φ ψ F M ∧
      range (fun t => M.map r.castSucc (rimArc π (2 * π) t)) = range γ := by
  obtain ⟨H₀, hHd, hHc, hHn⟩ := exists_chord_model h1 h2
  let β : C(I, closedBall (0 : ℂ) 1) :=
    ⟨fun t => H₀.symm (diameterPoint t), H₀.symm.continuous.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).subtype_mk _)⟩
  have hβv : ∀ t, (H₀ (β t) : ℂ) = ((1 - 2 * t : ℝ) : ℂ) := fun t => by
    simp [β, diameterPoint]
  have hβe : IsEmbedding β := (β.continuous.isClosedEmbedding fun t u h => by
    have h' := congrArg (fun z => (H₀ z : ℂ)) h
    simp only [hβv, Complex.ofReal_inj] at h'
    exact Subtype.ext (by linarith)).isEmbedding
  have hβp : ∀ t, ‖(β t : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1 := fun t => by
    rw [← hHn, hβv, Complex.norm_real, Real.norm_eq_abs]
    constructor
    · intro h
      rcases eq_or_eq_neg_of_abs_eq h with h | h
      exacts [Or.inl (Subtype.ext (show (t : ℝ) = 0 by linarith)),
        Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))]
    · rintro (rfl | rfl) <;> norm_num
  have hd : ψ - φ ≠ 0 := by linarith
  have hβ0 : β 0 = γ 0 := by
    rw [h0]
    refine H₀.injective (Subtype.ext ?_)
    rw [hβv, hHd φ (left_mem_Icc.2 h1.le)]
    simp [anglePoint]
  have hβ1 : β 1 = γ 1 := by
    rw [h1']
    refine H₀.injective (Subtype.ext ?_)
    rw [hβv, hHd ψ (right_mem_Icc.2 h1.le), mul_div_assoc, div_self hd, mul_one]
    simp [anglePoint, Circle.coe_exp]
    norm_num
  obtain ⟨Φ₁, hΦ₁, hΦ₁β⟩ := exists_homeomorph_chord β hβe hβp
  obtain ⟨Φ₂, hΦ₂, hΦ₂γ⟩ := exists_homeomorph_chord γ hγ.isEmbedding hγ.norm_eq_one_iff
  rw [hβ0, hβ1] at hΦ₁β
  let Φ := Φ₁.trans Φ₂.symm
  have hΦ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ.symm z = z := fun z hz => by
    show Φ₁.symm (Φ₂ z) = z
    rw [hΦ₂ z hz, Φ₁.symm_apply_eq, hΦ₁ z hz]
  obtain ⟨F, M, h, a, c, d, g, g', hch⟩ := B.exists_split_of_model r h1 h2 (Φ.symm.trans H₀)
    (fun θ hθ => by
      show H₀ (Φ.symm _) = _
      rw [hΦ _ (norm_anglePoint θ), hHd θ hθ])
    (fun θ hθ => by
      show H₀ (Φ.symm _) = _
      rw [hΦ _ (norm_anglePoint θ), hHc θ hθ])
    (fun z => (hHn _).trans (norm_eq_one_iff_of_fix hΦ z)) hφ hψ
  refine ⟨F, M, ⟨h, a, c, d, g, g'⟩, hch.trans ?_⟩
  have hβr : range β = H₀ ⁻¹' {w : closedBall (0 : ℂ) 1 | (w : ℂ).im = 0} := by
    have := range_diameter false (g := fun t => H₀ (β t)) fun t => by simpa using hβv t
    rw [← this]
    ext z
    exact exists_congr fun t => H₀.injective.eq_iff.symm
  have hΦim : Φ '' range β = range γ := by
    show (Φ₂.symm ∘ Φ₁) '' range β = _
    rw [image_comp, hΦ₁β, ← hΦ₂γ, ← image_comp, Φ₂.symm_comp_self, image_id]
  rw [← hΦim, hβr, Φ.image_eq_preimage_symm]
  rfl

/-- **The track after a cut across it.**  The arc meets each arc of the track once at most, and
only arcs whose ends it separates. -/
theorem HasTraces.exists_split_across [T2Space X] {B : Blocks P W b k} {K : Set X}
    (hK : B.HasTraces K) (r : Fin b) {φ ψ : ℝ} (h1 : φ < ψ) (h2 : ψ < φ + 2 * π)
    (hφ : ∀ j, B.owner j = r → anglePoint φ ∉ range (B.arc j))
    (hψ : ∀ j, B.owner j = r → anglePoint ψ ∉ range (B.arc j))
    (γ₀ : C(I, closedBall (0 : ℂ) 1)) (hγ₀ : IsProperArc γ₀) (h0 : γ₀ 0 = anglePoint φ)
    (h1' : γ₀ 1 = anglePoint ψ) (hφK : anglePoint φ ∉ B.track K r)
    (hψK : anglePoint ψ ∉ B.track K r)
    (hmeet : ∀ (α : C(I, closedBall (0 : ℂ) 1)), IsProperArc α → range α ⊆ B.track K r →
      (∀ t t', α t ∈ range γ₀ → α t' ∈ range γ₀ → t = t') ∧
      ∀ t, α t ∈ range γ₀ →
        (α 0 ∈ anglePoint '' Ioo φ ψ ↔ α 1 ∉ anglePoint '' Ioo φ ψ)) :
    ∃ F M, IsSplit B r φ ψ F M ∧
      range (fun t => M.map r.castSucc (rimArc π (2 * π) t)) = range γ₀ ∧ F.HasTraces K ∧
      (F.crossings K).ncard = (B.crossings K).ncard + 2 * (B.track K r ∩ range γ₀).ncard := by
  classical
  obtain ⟨F, M, h, hch⟩ := B.exists_split_along r h1 h2 hφ hψ γ₀ hγ₀ h0 h1'
  have hR := h.refines
  let side : Bool → Fin (b + 1) := fun o => if o then Fin.last b else r.castSucc
  let chord : Bool → I → closedBall (0 : ℂ) 1 := fun o t =>
    rimArc (if o then 2 * π else π) (if o then π else 2 * π) t
  have hidx : ∀ o, M.index (side o) = r := fun o => by
    cases o <;> simp [side, h.index_first, h.index_last]
  have hchord : ∀ o, range (fun t => M.map (side o) (chord o t)) = range γ₀ := by
    intro o
    cases o
    · simpa [side, chord] using hch
    · rw [← hch]
      refine congrArg range (funext fun t => ?_)
      simpa [side, chord] using (M.map_chord_eq true t)
  -- the chord ends are off the track
  have hend₀ : ∀ w ∈ range γ₀, ‖(w : ℂ)‖ = 1 → w ∉ B.track K r := by
    rintro _ ⟨t, rfl⟩ hn
    rcases (hγ₀.norm_eq_one_iff t).1 hn with rfl | rfl
    exacts [h0 ▸ hφK, h1' ▸ hψK]
  have hinner : ∀ o u, M.map (side o) (chord o u) ∈ B.track K r → u ≠ 0 ∧ u ≠ 1 := by
    intro o u hu
    by_contra hne
    rw [← not_or, not_not] at hne
    refine hend₀ _ ((hchord o).subset (mem_range_self u)) ?_ hu
    refine (M.norm_map _ _).2 ⟨norm_anglePoint _, fun o' t ho' ht => ?_⟩
    obtain rfl : o = o' := by
      cases o <;> cases o' <;> simp [side, (Fin.castSucc_lt_last r).ne,
        (Fin.castSucc_lt_last r).ne'] at ho' ⊢
    have : t = u := rimArc_injective (by cases o <;> simp [Real.pi_pos.ne'])
      (by cases o <;> simp [abs_of_pos, abs_of_neg, Real.pi_pos]) ht
    exact this ▸ hne
  -- the two sides
  have hcover : ∀ w, ∃ o, w ∈ range (M.map (side o)) := fun w => by
    obtain ⟨x, z, hx, rfl⟩ := M.surjective r w
    rcases h.eq_side hx with rfl | rfl
    exacts [⟨false, z, by simp [side]⟩, ⟨true, z, by simp [side]⟩]
  have hboth : ∀ w, w ∈ range (M.map (side false)) → w ∈ range (M.map (side true)) →
      w ∈ range γ₀ := by
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    rcases M.eq_of_map_eq _ _ _ _ ((hidx false).trans (hidx true).symm) hz'.symm with
      ⟨he, -⟩ | ⟨o, t, ho, hz, -, -⟩
    · exact absurd he (by simp [side, (Fin.castSucc_lt_last r).ne])
    · obtain rfl : o = false := by
        cases o
        · rfl
        · exact absurd ho (by simp [side, (Fin.castSucc_lt_last r).ne])
      rw [hz, ← hchord false]
      exact mem_range_self t
  have hclosed : ∀ o, IsClosed (range (M.map (side o))) := fun o =>
    (isCompact_range (M.map _).continuous).isClosed
  have hone : ∀ S : Set (closedBall (0 : ℂ) 1), IsPreconnected S → Disjoint S (range γ₀) →
      S.Nonempty → ∃ o, S ⊆ range (M.map (side o)) ∧ Disjoint S (range (M.map (side !o))) := by
    intro S hS hd hne
    have hempty : S ∩ (range (M.map (side false)) ∩ range (M.map (side true))) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun w hw =>
        disjoint_left.1 hd hw.1 (hboth w hw.2.1 hw.2.2)
    have hcov : S ⊆ range (M.map (side false)) ∪ range (M.map (side true)) := fun w _ => by
      obtain ⟨o, ho⟩ := hcover w
      cases o
      exacts [Or.inl ho, Or.inr ho]
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ (hclosed false) (hclosed true)
      hcov hempty with hsub | hsub
    · exact ⟨false, hsub, disjoint_left.2 fun w hw hw' =>
        disjoint_left.1 hd hw (hboth w (hsub hw) hw')⟩
    · exact ⟨true, hsub, disjoint_left.2 fun w hw hw' =>
        disjoint_left.1 hd hw (hboth w hw' (hsub hw))⟩
  -- the rim of the two sides
  have hrim : ∀ θ ∈ Icc φ (φ + 2 * π), (anglePoint θ ∈ range (M.map (side false)) ∧ θ ≤ ψ) ∨
      (anglePoint θ ∈ range (M.map (side true)) ∧ ψ ≤ θ) := by
    intro θ hθ
    rcases le_total θ ψ with hle | hle
    · exact Or.inl ⟨⟨_, h.map_first θ ⟨hθ.1, hle⟩⟩, hle⟩
    · exact Or.inr ⟨⟨_, h.map_last θ ⟨hle, hθ.2⟩⟩, hle⟩
  have hrim' : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → w ∉ range γ₀ →
      (w ∈ range (M.map (side false)) ↔ w ∈ anglePoint '' Ioo φ ψ) := by
    intro w hn hw
    obtain ⟨θ, hθ, rfl⟩ := exists_anglePoint_eq hn φ
    have hne : θ ≠ φ ∧ θ ≠ ψ :=
      ⟨fun he => hw ⟨0, by rw [h0, he]⟩, fun he => hw ⟨1, by rw [h1', he]⟩⟩
    constructor
    · intro hA
      rcases hrim θ ⟨hθ.1, hθ.2.le⟩ with ⟨-, hle⟩ | ⟨hZ, -⟩
      · exact ⟨θ, ⟨lt_of_le_of_ne hθ.1 hne.1.symm, lt_of_le_of_ne hle hne.2⟩, rfl⟩
      · exact absurd (hboth _ hA hZ) hw
    · rintro ⟨θ', hθ', he⟩
      obtain rfl := injOn_anglePoint φ ⟨hθ'.1.le, by linarith [hθ'.2]⟩ hθ he
      exact ⟨_, h.map_first θ' ⟨hθ.1, hθ'.2.le⟩⟩
  -- the arcs of the finer track
  choose n γ hγ hdis hends htr using hK.exists_arcs
  have hpiece : ∀ (x : Fin (b + 1)) (i : Fin (n (M.index x))),
      (∀ t, γ (M.index x) i t ∉ range (M.map x)) ∨
        ∃ α, IsProperArc α ∧ range α = M.map x ⁻¹' range (γ (M.index x) i) ∧
          ∀ t, t = 0 ∨ t = 1 → F.IsFreeMark x (α t) ∨ F.IsArcInner x (α t) := by
    intro x i
    set β := γ (M.index x) i with hβ
    have hβK : range β ⊆ B.track K (M.index x) :=
      (subset_iUnion (fun i => range (γ (M.index x) i)) i).trans (htr _).symm.subset
    -- a part of the arc that lies over `x` gives a finer arc
    have build : ∀ a c : I, (a : ℝ) < c →
        (∀ t : I, (a : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ c ↔ β t ∈ range (M.map x)) →
        (∀ t : I, (a : ℝ) < t → (t : ℝ) < c → ∀ o, side o = x → β t ∉ range γ₀) →
        (a = 0 ∨ ∃ o, side o = x ∧ β a ∈ range γ₀) →
        (c = 1 ∨ ∃ o, side o = x ∧ β c ∈ range γ₀) →
        ∃ α, IsProperArc α ∧ range α = M.map x ⁻¹' range β ∧
          ∀ t, t = 0 ∨ t = 1 → F.IsFreeMark x (α t) ∨ F.IsArcInner x (α t) := by
      intro a c hac hJ hoff ha hc
      let aff : C(I, I) := ⟨fun t => ⟨(1 - (t : ℝ)) * a + t * c, by
        constructor <;> nlinarith [t.2.1, t.2.2, a.2.1, a.2.2, c.2.1, c.2.2]⟩, by fun_prop⟩
      have haff : IsEmbedding aff := (aff.continuous.isClosedEmbedding fun t u he => by
        have he' := congrArg Subtype.val he
        simp only [aff, ContinuousMap.coe_mk] at he'
        exact Subtype.ext (by nlinarith)).isEmbedding
      have haffr : ∀ t : I, (a : ℝ) ≤ aff t ∧ (aff t : ℝ) ≤ c := fun t => by
        simp only [aff, ContinuousMap.coe_mk]
        constructor <;> nlinarith [t.2.1, t.2.2]
      have haff0 : aff 0 = a := Subtype.ext (by simp [aff])
      have haff1 : aff 1 = c := Subtype.ext (by simp [aff])
      have hside : ∀ t, t = 0 ∨ t = 1 →
          (aff t = 0 ∨ aff t = 1) ∨ ∃ o u, side o = x ∧ M.map x (chord o u) = β (aff t) := by
        intro t ht
        have hh : (aff t = 0 ∨ aff t = 1) ∨ ∃ o, side o = x ∧ β (aff t) ∈ range γ₀ := by
          rcases ht with rfl | rfl
          · rw [haff0]; exact ha.imp_left Or.inl
          · rw [haff1]; exact hc.imp_left Or.inr
        refine hh.imp_right fun ⟨o, ho, hm⟩ => ?_
        rw [← hchord o] at hm
        obtain ⟨u, hu⟩ := hm
        exact ⟨o, u, ho, by subst ho; exact hu⟩
      obtain ⟨α, hα, hαv⟩ := M.exists_piece x (β.comp aff) ((hγ _ i).isEmbedding.comp haff)
        (range_subset_iff.2 fun t => (hJ _).1 (haffr t))
        (fun t ht => (hside t ht).imp_left ((hγ _ i).norm_eq_one_iff _).2)
        (fun t t0 t1 => by
          have h01 : (a : ℝ) < aff t ∧ (aff t : ℝ) < c := by
            have : (0 : ℝ) < t ∧ (t : ℝ) < 1 :=
              ⟨unitInterval.pos_iff_ne_zero.2 t0, unitInterval.lt_one_iff_ne_one.2 t1⟩
            simp only [aff, ContinuousMap.coe_mk]
            constructor <;> nlinarith
          refine ⟨fun hn => ?_, fun o u ho he => hoff _ h01.1 h01.2 o ho ?_⟩
          · rcases ((hγ _ i).norm_eq_one_iff _).1 hn with he | he
            · exact absurd (congrArg Subtype.val he) (by
                simp only [Icc.coe_zero]; linarith [a.2.1, h01.1])
            · exact absurd (congrArg Subtype.val he) (by
                simp only [Icc.coe_one]; linarith [c.2.2, h01.2])
          · rw [← hchord o]
            exact ⟨u, by subst ho; exact he⟩)
      refine ⟨α, hα, ?_, fun t ht => ?_⟩
      · ext z
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨aff t, (hαv t).symm⟩
        · rintro ⟨t, ht⟩
          have hd : (c : ℝ) - a ≠ 0 := by linarith
          have htJ := (hJ t).2 (ht ▸ mem_range_self z)
          refine ⟨⟨((t : ℝ) - a) / (c - a), div_nonneg (by linarith [htJ.1]) (by linarith),
            (div_le_one (by linarith)).2 (by linarith [htJ.2])⟩, M.map_injective x ?_⟩
          rw [hαv, ← ht]
          refine congrArg β (Subtype.ext ?_)
          simp only [aff, ContinuousMap.coe_mk]
          field_simp
          ring
      · refine hR.fine_end ?_ fun o u ho hu => hinner o u ?_
        · rw [hαv]
          rcases hside t ht with he | ⟨o, u, ho, he⟩
          · exact (hends _ i _ he).elim Or.inl fun h' => Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ⟨o, u, ho, M.map_injective x (he.trans (hαv t).symm)⟩)
        · have := hβK (mem_range_self (aff t))
          rw [show M.index x = r from ho ▸ hidx o] at this
          rw [show M.map (side o) (chord o u) = β (aff t) by
            subst ho; exact (congrArg (M.map _) hu).trans (hαv t)]
          exact this
    by_cases hx : M.index x = r
    · obtain ⟨o, rfl⟩ : ∃ o, side o = x := by
        rcases h.eq_side hx with rfl | rfl
        exacts [⟨false, by simp [side]⟩, ⟨true, by simp [side]⟩]
      have hmr := hmeet β (hγ _ i) (hx ▸ hβK)
      by_cases hm : ∃ u, β u ∈ range γ₀
      · obtain ⟨u, hu⟩ := hm
        have hu01 : (0 : ℝ) < u ∧ (u : ℝ) < 1 := by
          refine ⟨unitInterval.pos_iff_ne_zero.2 fun he => ?_,
            unitInterval.lt_one_iff_ne_one.2 fun he => ?_⟩ <;>
          · refine hend₀ _ hu (((hγ _ i).norm_eq_one_iff u).2 ?_)
              ((hx ▸ hβK) (mem_range_self u))
            simp [he]
        have hoffu : ∀ t : I, t ≠ u → β t ∉ range γ₀ := fun t ht htm => ht (hmr.1 t u htm hu)
        have hparts : ∀ S : Set I, IsPreconnected S → (∀ t ∈ S, t ≠ u) → S.Nonempty →
            ∃ o', β '' S ⊆ range (M.map (side o')) ∧
              Disjoint (β '' S) (range (M.map (side !o'))) :=
          fun S hS hSu hne => hone _ (hS.image _ β.continuous.continuousOn)
            (disjoint_left.2 fun _ ⟨t, ht, he⟩ hm' => hoffu t (hSu t ht) (he ▸ hm'))
            (hne.image _)
        obtain ⟨o₁, ho₁, ho₁'⟩ := hparts {t : I | (t : ℝ) < u} (isPreconnected_setOf_lt u).1
          (fun t (ht : (t : ℝ) < u) he => ht.ne (congrArg _ he)) ⟨0, hu01.1⟩
        obtain ⟨o₂, ho₂, ho₂'⟩ := hparts {t : I | (u : ℝ) < t} (isPreconnected_setOf_lt u).2
          (fun t (ht : (u : ℝ) < t) he => ht.ne' (congrArg _ he)) ⟨1, hu01.2⟩
        -- the two parts are on different sides
        have hne12 : o₂ = !o₁ := by
          have key : ∀ t : I, (t = 0 ∨ t = 1) → ∀ o', β t ∈ range (M.map (side o')) →
              β t ∉ range (M.map (side !o')) →
              (β t ∈ anglePoint '' Ioo φ ψ ↔ o' = false) := by
            intro t ht o' hin hout
            rw [← hrim' _ (((hγ _ i).norm_eq_one_iff t).2 ht) (hoffu t fun he => ?_)]
            · cases o'
              · exact iff_of_true hin rfl
              · exact iff_of_false (by simpa using hout) (by simp)
            · subst he
              rcases ht with he | he <;> simp [he] at hu01
          have k0 := key 0 (Or.inl rfl) o₁ (ho₁ ⟨0, hu01.1, rfl⟩)
            (disjoint_left.1 ho₁' ⟨0, hu01.1, rfl⟩)
          have k1 := key 1 (Or.inr rfl) o₂ (ho₂ ⟨1, hu01.2, rfl⟩)
            (disjoint_left.1 ho₂' ⟨1, hu01.2, rfl⟩)
          have := hmr.2 u hu
          rw [k0, k1] at this
          cases o₁ <;> cases o₂ <;> simp at this ⊢
        subst hne12
        have hβu : ∀ o', β u ∈ range (M.map (side o')) := fun o' => by
          obtain ⟨v, hv⟩ := (hchord o').symm.subset hu
          exact ⟨_, hv⟩
        refine Or.inr ?_
        rcases eq_or_ne o o₁ with rfl | hne
        · refine build 0 u hu01.1 (fun t => ⟨fun ht => ?_, fun ht => ⟨t.2.1, ?_⟩⟩)
            (fun t _ ht _ _ => hoffu t fun he => ht.ne (congrArg _ he)) (Or.inl rfl)
            (Or.inr ⟨o, rfl, hu⟩)
          · rcases ht.2.lt_or_eq with hlt | he
            · exact ho₁ ⟨t, hlt, rfl⟩
            · rw [Subtype.ext he]; exact hβu o
          · by_contra hlt
            exact disjoint_left.1 ho₂' ⟨t, not_le.1 hlt, rfl⟩ (by simpa using ht)
        · obtain rfl : o = !o₁ := by cases o <;> cases o₁ <;> simp at hne ⊢
          refine build u 1 hu01.2 (fun t => ⟨fun ht => ?_, fun ht => ⟨?_, t.2.2⟩⟩)
            (fun t ht _ _ _ => hoffu t fun he => ht.ne' (congrArg _ he))
            (Or.inr ⟨_, rfl, hu⟩) (Or.inl rfl)
          · rcases ht.1.lt_or_eq with hlt | he
            · exact ho₂ ⟨t, hlt, rfl⟩
            · rw [← Subtype.ext he]; exact hβu _
          · by_contra hlt
            exact disjoint_left.1 ho₁' ⟨t, not_le.1 hlt, rfl⟩ ht
      · simp only [not_exists] at hm
        obtain ⟨o', ho', ho''⟩ := hone (range β) (isPreconnected_range β.continuous)
          (disjoint_left.2 fun _ ⟨t, he⟩ hm' => hm t (he ▸ hm')) (range_nonempty _)
        rcases eq_or_ne o o' with rfl | hne
        · exact Or.inr (build 0 1 one_pos
            (fun t => iff_of_true ⟨t.2.1, t.2.2⟩ (ho' (mem_range_self t)))
            (fun t _ _ _ _ => hm t) (Or.inl rfl) (Or.inl rfl))
        · obtain rfl : o = !o' := by cases o <;> cases o' <;> simp at hne ⊢
          exact Or.inl fun t => disjoint_left.1 ho'' (mem_range_self t)
    · have hns : ∀ o, side o ≠ x := fun o he => hx (he ▸ hidx o)
      have hsurj : ∀ w, w ∈ range (M.map x) := fun w => by
        obtain ⟨x', z, hx', rfl⟩ := M.surjective (M.index x) w
        rw [h.eq_castSucc hx hx', ← h.eq_castSucc hx (rfl : M.index x = M.index x)]
        exact mem_range_self z
      exact Or.inr (build 0 1 one_pos (fun t => iff_of_true ⟨t.2.1, t.2.2⟩ (hsurj _))
        (fun t _ _ o ho => absurd ho (hns o)) (Or.inl rfl) (Or.inl rfl))
  refine ⟨F, M, h, hch, ⟨hK.subset, fun x => ?_, fun y hy => hR.markedLines_eq ▸ hK.meets y hy⟩,
    ?_⟩
  · let ι := {i : Fin (n (M.index x)) // ∃ t, γ (M.index x) i t ∈ range (M.map x)}
    have hα : ∀ i : ι, ∃ α, IsProperArc α ∧ range α = M.map x ⁻¹' range (γ (M.index x) i.1) ∧
        ∀ t, t = 0 ∨ t = 1 → F.IsFreeMark x (α t) ∨ F.IsArcInner x (α t) := fun i =>
      (hpiece x i.1).resolve_left fun hno => i.2.elim hno
    choose α hα hαr hαe using hα
    refine ⟨_, fun i => α ((Fintype.equivFin ι).symm i), fun i => hα _, fun i i' hne => ?_,
      fun i => hαe _, ?_⟩
    · show Disjoint (range (α _)) (range (α _))
      rw [hαr, hαr]
      exact (hdis _ fun he => hne ((Fintype.equivFin ι).symm.injective (Subtype.ext he))).preimage _
    · ext ⟨z, s⟩
      rw [mem_preimage, hR.mem_fine_iff hK.mem_iff, htr, mem_prod, and_iff_left (mem_univ s)]
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨Fintype.equivFin ι ⟨i, ?_⟩, ?_⟩
        · obtain ⟨t, ht⟩ := hi
          exact ⟨t, z, ht.symm⟩
        · rw [Equiv.symm_apply_apply, hαr]
          exact hi
      · rintro ⟨i, hi⟩
        rw [hαr] at hi
        exact ⟨_, hi⟩
  · have hfin : (F.crossings K).Finite := by
      refine ((hK.finite_crossings.image fun p : (Fin k × Bool) × I =>
        ((((Fin.last k).succAbove p.1.1 : Fin (k + 1)), p.1.2), p.2)).union
          (t := (univ : Set Bool).prod {t : I | M.map r.castSucc (chord false t) ∈ B.track K r}
            |> fun s => (fun q : Bool × I => ((Fin.last k, q.1), q.2)) '' s) ?_).subset ?_
      · refine (finite_univ.prod ?_).image _
        refine Finite.preimage (fun t _ t' _ he => ?_) (s := B.track K r ∩ range γ₀) ?_ |>.subset
          (s := (fun t => M.map r.castSucc (chord false t)) ⁻¹' (B.track K r ∩ range γ₀))
          fun t ht => ⟨ht, by rw [← hch]; exact ⟨t, by simp [chord]⟩⟩
        · exact rimArc_injective (by simp [Real.pi_pos.ne'])
            (by simp [abs_of_pos, Real.pi_pos]) (M.map_injective _ he)
        · refine (finite_iUnion fun i : Fin (n r) => ?_).subset
            (fun w hw => ?_) (s := ⋃ i, range (γ r i) ∩ range γ₀)
          · refine Subsingleton.finite ?_
            rintro _ ⟨⟨t, rfl⟩, ht⟩ _ ⟨⟨t', rfl⟩, ht'⟩
            rw [(hmeet _ (hγ r i) ((subset_iUnion (fun i => range (γ r i)) i).trans
              (htr r).symm.subset)).1 t t' ht ht']
          · rw [htr] at hw
            obtain ⟨i, hi⟩ := mem_iUnion.1 hw.1
            exact mem_iUnion.2 ⟨i, hi, hw.2⟩
      · rintro ⟨⟨i, o⟩, t⟩ hp
        rcases Fin.eq_self_or_eq_succAbove (Fin.last k) i with rfl | ⟨i, rfl⟩
        · refine Or.inr ⟨(o, t), ⟨trivial, ?_⟩, rfl⟩
          have hp' : F.block _ (F.arc (Fin.last k, o) t, 0) ∈ K := hp
          rw [hR.mem_fine_iff hK.mem_iff, hR.owner_chord, hR.arc_chord] at hp'
          cases o
          · simpa [h.index_first, chord] using hp'
          · show M.map r.castSucc (chord false t) ∈ B.track K r
            have := M.map_chord_eq true t
            simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false] at this hp'
            rw [this, h.index_last] at hp'
            exact hp'
        · exact Or.inl ⟨((i, o), t), (hR.crossing_iff hK.mem_iff i o t).1 hp, rfl⟩
    have hF : ∀ x z s, F.block x (z, s) ∈ K ↔ z ∈ F.track K x := fun x z s =>
      (hR.mem_fine_iff hK.mem_iff x z s).trans (hR.mem_fine_iff hK.mem_iff x z 0).symm
    rw [hR.ncard_crossings hK.mem_iff hfin, ncard_crossings_pair F hF _ hfin false]
    congr 2
    refine ncard_congr (fun t _ => M.map r.castSucc (chord false t)) (fun t ht => ?_)
      (fun t t' _ _ he => rimArc_injective (by simp [Real.pi_pos.ne'])
        (by simp [abs_of_pos, Real.pi_pos]) (M.map_injective _ he)) fun w hw => ?_
    · have ht' : F.block _ (F.arc (Fin.last k, false) t, 0) ∈ K := ht
      rw [hR.mem_fine_iff hK.mem_iff, hR.owner_chord, hR.arc_chord] at ht'
      simp only [Bool.false_eq_true, if_false, h.index_first] at ht'
      refine ⟨by simpa [chord] using ht', ?_⟩
      rw [← hch]
      exact ⟨t, by simp [chord]⟩
    · obtain ⟨t, ht⟩ := hch.symm.subset hw.2
      refine ⟨t, ?_, by simpa [chord] using ht⟩
      show F.block _ (F.arc (Fin.last k, false) t, 0) ∈ K
      rw [hR.mem_fine_iff hK.mem_iff, hR.owner_chord, hR.arc_chord]
      simp only [Bool.false_eq_true, if_false, h.index_first]
      simp only at ht
      rw [ht]
      exact hw.1

end Blocks

end SkeinStructure.Guts

end
