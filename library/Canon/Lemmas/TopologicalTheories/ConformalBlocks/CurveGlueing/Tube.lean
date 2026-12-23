/-
A closed oriented surface in which two discs are joined by a tube.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Cut
import Canon.Lemmas.FurtherTheory.Disorientation.Tubes
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Joining two discs of a surface by a tube

Every closed oriented surface with two disjoint discs, one positive and one negative, is a closed
oriented surface cut along a circle.  The shell about the circle is glued to the surface without
the centres of the discs: its outside to the first disc and its inside to the second.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.exists_isCutAlong_of_discs`: the surface with the tube.
-/

open Set Function Filter Topology TopologicalSpace Metric Manifold
open BordismB (ClosedOrientedManifold)
open BordismB.MarkedSurface (polar)
open FurtherTheory.Disorientation (shell turn norm_inversion one_lt_norm_turn turn_eventuallyEq
  isLocalDiffeomorphAt_turn)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- **A surface with a positive and a negative disc is a surface cut along a circle.** -/
theorem exists_isCutAlong_of_discs (A : ClosedOrientedManifold 2) {i : Bool → E₂ → A.carrier}
    (hi : ∀ k, ∀ x ∈ ball (0 : E₂) 2, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (i k) x)
    (hinj : InjOn (fun z : Bool × E₂ => i z.1 z.2) (univ ×ˢ ball 0 2))
    {w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂))}
    (hw : ∀ x ∈ ball (0 : E₂) 2,
      (Orientation.ofModel (𝓡 2) w).PreservesAt A.orientation (i true) x ∧
        (Orientation.ofModel (𝓡 2) w).PreservesAt (-A.orientation) (i false) x) :
    ∃ (M : ClosedOrientedManifold 2) (φ : E₂ → M.carrier) (ε : ℝ) (c : M.carrier → A.carrier),
      IsCutAlong M.orientation φ A.orientation i 2 ε c ∧
      IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | 2⁻¹ < ‖x‖ ∧ ‖x‖ < 2} ∧
      InjOn φ {x | 2⁻¹ < ‖x‖ ∧ ‖x‖ < 2} := by
  classical
  have ha : (1 : ℝ) < 5 / 4 := by norm_num
  obtain ⟨K, hKl, hKb, hKlt, hKid, hKlog⟩ := exists_radial_squash (E := E₂) ha
    (by norm_num : (5 / 4 : ℝ) < 3 / 2)
  have hdinj : ∀ {k l : Bool} {x y : E₂}, ‖x‖ < 2 → ‖y‖ < 2 → i k x = i l y → k = l ∧ x = y :=
    fun {k l x y} hx hy h => Prod.ext_iff.1 (hinj (x₁ := (k, x)) (x₂ := (l, y))
      ⟨mem_univ _, mem_ball_zero_iff.2 hx⟩ ⟨mem_univ _, mem_ball_zero_iff.2 hy⟩ h)
  have hKR : ∀ {x : E₂}, 1 < ‖x‖ → ‖x‖ < 2 → ‖K x‖ < 2 := fun {x} h1 h2 => by
    rcases lt_or_ge ‖x‖ (3 / 2) with h | h
    · exact (hKlt x h1 h).trans (by norm_num)
    · rwa [hKid x h]
  -- the surface without the two centres
  let W : Opens A.carrier := ⟨{i true 0, i false 0}ᶜ, (Set.toFinite _).isClosed.isOpen_compl⟩
  have hctr : ∀ {k : Bool} {z : E₂}, ‖z‖ < 2 → z ≠ 0 → i k z ∈ W := by
    rintro k z hz hz0 (h | h) <;> exact hz0 (hdinj hz (by simp) h).2
  -- the map of the shell without its middle circle
  let ψ : E₂ → A.carrier := fun x => i (decide (1 < ‖x‖)) (K (turn x))
  have hψW : ∀ x : shell E₂, ‖(x : E₂)‖ ≠ 1 → ψ x ∈ W := fun x hx =>
    hctr (hKR (one_lt_norm_turn x.2 hx).1 (one_lt_norm_turn x.2 hx).2)
      (hKb.mapsTo (one_lt_norm_turn x.2 hx).1)
  let e₀ : shell E₂ := ⟨polar (3 / 2) 0, by
    change 2⁻¹ < ‖_‖ ∧ ‖_‖ < 2
    rw [norm_polar (by norm_num)]
    norm_num⟩
  have he₀ : ‖(e₀ : E₂)‖ ≠ 1 := by
    rw [show ‖(e₀ : E₂)‖ = 3 / 2 from norm_polar (by norm_num) 0]
    norm_num
  have : Nonempty (shell E₂) := ⟨e₀⟩
  let σ : shell E₂ → W := fun x =>
    if h : ‖(x : E₂)‖ ≠ 1 then ⟨ψ x, hψW x h⟩ else ⟨ψ e₀, hψW e₀ he₀⟩
  have hσ : ∀ x : shell E₂, ‖(x : E₂)‖ ≠ 1 → (σ x : A.carrier) = ψ x := fun x hx => by
    simp only [σ, dif_pos hx]
  let U : Opens (shell E₂) := ⟨{x | ‖(x : E₂)‖ ≠ 1},
    isOpen_ne_fun (continuous_norm.comp continuous_subtype_val) continuous_const⟩
  have hσinj : InjOn σ U := fun x hx y hy h => by
    have hx' := one_lt_norm_turn x.2 hx
    have hy' := one_lt_norm_turn y.2 hy
    obtain ⟨h1, h2⟩ := hdinj (hKR hx'.1 hx'.2) (hKR hy'.1 hy'.2)
      ((hσ x hx).symm.trans ((congrArg Subtype.val h).trans (hσ y hy)))
    replace h1 : 1 < ‖(x : E₂)‖ ↔ 1 < ‖(y : E₂)‖ := decide_eq_decide.1 h1
    have h3 := hKb.injOn hx'.1 hy'.1 h2
    rw [turn, turn] at h3
    simp only [h1] at h3
    refine Subtype.ext ?_
    split_ifs at h3
    · exact h3
    · exact EuclideanGeometry.inversion_injective (0 : E₂) one_ne_zero h3
  -- the differentials and the signs
  have hshell0 : ∀ x : shell E₂, (x : E₂) ≠ 0 := fun x h => by
    have := x.2.1
    rw [h, norm_zero] at this
    norm_num at this
  have hKo : ∀ x : E₂, 1 < ‖x‖ →
      (Orientation.ofModel (𝓡 2) w).PreservesAt (Orientation.ofModel (𝓡 2) w) K x := by
    intro x hx
    have hrank : 1 < Module.rank ℝ E₂ := Module.one_lt_rank_of_one_lt_finrank (by simp)
    have hpre : IsPreconnected {y : E₂ | 1 < ‖y‖ ∧ ‖y‖ < ‖x‖ + 2} := by
      simpa using Manifold.isPreconnected_norm_sub_mem_Ioo hrank (0 : E₂) zero_le_one
        (b := ‖x‖ + 2)
    have hx₀ : ‖polar (‖x‖ + 1) 0‖ = ‖x‖ + 1 := norm_polar (by positivity) 0
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) hpre (fun y hy => hKl y hy.1) (x₀ := polar (‖x‖ + 1) 0)
      ⟨by rw [hx₀]; linarith, by rw [hx₀]; linarith⟩ ?_ ⟨hx, by linarith⟩
    refine (Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (3 / 2 : ℝ) < ‖polar (‖x‖ + 1) 0‖ by rw [hx₀]; linarith)] with y hy
    exact (hKid y hy.le).symm
  have hψ : ∀ x : shell E₂, ‖(x : E₂)‖ ≠ 1 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ x ∧
      (Orientation.ofModel (𝓡 2) w).PreservesAt A.orientation ψ x := by
    intro x hx
    obtain ⟨h1, h2⟩ := one_lt_norm_turn x.2 hx
    have hb := mem_ball_zero_iff.2 (hKR h1 h2)
    obtain ⟨hev, het⟩ := turn_eventuallyEq hx
    have hev' : i (decide (1 < ‖(x : E₂)‖)) ∘ K ∘ turn =ᶠ[𝓝 (x : E₂)] ψ := hev.mono fun y hy =>
      congrArg (fun b => i b (K (turn y))) hy.symm
    refine ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq
      (((isLocalDiffeomorphAt_turn (hshell0 x) hx).comp (𝓡 2) E₂ (hKl _ h1)).comp (𝓡 2)
        A.carrier (hi _ _ hb)) hev', ?_⟩
    have hd : ∀ k, MDifferentiableAt (𝓡 2) (𝓡 2) (i k) (K (turn x)) := fun k =>
      (hi k _ hb).mdifferentiableAt (by simp)
    have hKd := (hKl _ h1).mdifferentiableAt (by simp)
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev'
    by_cases hx1 : 1 < ‖(x : E₂)‖
    · rw [decide_eq_true hx1]
      rw [if_pos hx1] at het
      have ht : turn (x : E₂) = x := het.self_of_nhds
      rw [ht] at hb hd hKd
      exact ((hw _ hb).1.comp (hKo x hx1) (hd true) hKd).congr_of_eventuallyEq
        (het.mono fun y hy => congrArg (fun z => i true (K z)) hy.symm)
    · rw [decide_eq_false hx1]
      rw [if_neg hx1] at het
      have ht : turn (x : E₂) = EuclideanGeometry.inversion 0 1 (x : E₂) := het.self_of_nhds
      rw [ht] at hb hd hKd h1
      have h := ((hw _ hb).2.comp (hKo _ h1) (hd false) hKd).comp_inversion (hshell0 x)
        ((hd false).comp _ hKd)
      rw [Orientation.neg_neg] at h
      exact h.congr_of_eventuallyEq (het.mono fun y hy => congrArg (fun z => i false (K z)) hy.symm)
  have hσψ : ∀ x ∈ U, Subtype.val ∘ σ =ᶠ[𝓝 x] ψ ∘ Subtype.val := fun x hx => by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy using hσ y hy
  have hvalW := isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := (∞ : WithTop ℕ∞)) W
  have hvalS := isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := (∞ : WithTop ℕ∞)) (shell E₂)
  have hσl : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ σ x := fun x hx =>
    isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hvalW _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((hvalS x).comp (𝓡 2) A.carrier (hψ x hx).1) (hσψ x hx).symm)
  obtain ⟨D, hU, -, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt U σ hσinj hσl
  have : IsManifold (𝓡 2) ∞ D.Space := OpenGluing.isManifold hD
  have hmemU : ∀ x : shell E₂, x ∈ D.U ↔ ‖(x : E₂)‖ ≠ 1 := fun x => by rw [hU]; rfl
  -- the points of the discs other than the centres are glued
  have hex : ∀ k (z : E₂), ‖z‖ < 2 → z ≠ 0 → ∃ x ∈ D.U, (D.σ x : A.carrier) = i k z ∧
      (‖z‖ < 3 / 2 → 2 / 3 < ‖(x : E₂)‖ ∧ ‖(x : E₂)‖ < 3 / 2) := by
    intro k z hz hz0
    obtain ⟨y, hy, rfl⟩ := hKb.surjOn hz0
    replace hy : 1 < ‖y‖ := hy
    have hy2 : ‖y‖ < 2 := not_le.1 fun h => by
      rw [hKid y (by linarith)] at hz
      exact hz.not_ge h
    have hy3 : ‖K y‖ < 3 / 2 → ‖y‖ < 3 / 2 := fun h => not_le.1 fun h' => by
      rw [hKid y h'] at h
      exact h.not_ge h'
    have h0 : 0 < ‖y‖ := one_pos.trans hy
    cases k
    · have hn := norm_inversion y
      have hlt : ‖y‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy
      let x : shell E₂ := ⟨EuclideanGeometry.inversion 0 1 y, by
        change 2⁻¹ < ‖_‖ ∧ ‖_‖ < 2
        rw [hn]
        exact ⟨(inv_lt_inv₀ two_pos h0).2 hy2, hlt.trans one_lt_two⟩⟩
      have hx : ‖(x : E₂)‖ = ‖y‖⁻¹ := hn
      have hx1 : ‖(x : E₂)‖ ≠ 1 := hx ▸ hlt.ne
      refine ⟨x, (hmemU x).2 hx1, ?_, fun h => ?_⟩
      · rw [hDσ, hσ x hx1]
        have h1 : ¬ 1 < ‖(x : E₂)‖ := hx ▸ hlt.not_gt
        change i (decide (1 < ‖(x : E₂)‖)) (K (turn x)) = _
        rw [turn, if_neg h1, decide_eq_false h1]
        exact congrArg (fun z => i false (K z))
          (EuclideanGeometry.inversion_inversion 0 one_ne_zero y)
      · rw [hx]
        refine ⟨?_, hlt.trans (by norm_num)⟩
        rw [lt_inv_comm₀ (by norm_num) h0]
        linarith [hy3 h]
    · let x : shell E₂ := ⟨y, by change 2⁻¹ < ‖y‖; linarith, hy2⟩
      refine ⟨x, (hmemU x).2 hy.ne', ?_, fun h => ⟨?_, hy3 h⟩⟩
      · rw [hDσ, hσ x hy.ne']
        change i (decide (1 < ‖y‖)) (K (turn y)) = _
        rw [turn, if_pos hy, decide_eq_true hy]
      · change 2 / 3 < ‖y‖
        linarith
  have hσv : ∀ x ∈ D.U, (D.σ x : A.carrier) = ψ x := fun x hx => by
    rw [hDσ, hσ x ((hmemU x).1 hx)]
  have hturn : ∀ x : E₂, ‖turn x‖ = ‖x‖ ∨ ‖turn x‖ = ‖x‖⁻¹ := fun x => by
    rw [turn]
    split_ifs
    · exact .inl rfl
    · exact .inr (norm_inversion x)
  have hcont : ∀ k, ContinuousOn (i k) (ball 0 2) := fun k x hx =>
    (hi k x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hT2 : T2Space D.Space := by
    have hclosed : IsClosed (⋃ k, i k '' closedBall 0 (3 / 2)) := (isCompact_iUnion fun k =>
      (isCompact_closedBall _ _).image_of_continuousOn
        ((hcont k).mono (closedBall_subset_ball (by norm_num)))).isClosed
    refine D.t2Space fun x y hx hy => ⟨{x | 2 / 3 < ‖(x : E₂)‖ ∧ ‖(x : E₂)‖ < 3 / 2},
      Subtype.val ⁻¹' (⋃ k, i k '' closedBall 0 (3 / 2))ᶜ,
      (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const),
      hclosed.isOpen_compl.preimage continuous_subtype_val, ?_, fun h => ?_,
      fun z hz hzU h => h ?_⟩
    · have h1 : ‖(x : E₂)‖ = 1 := not_not.1 fun h => hx ((hmemU x).2 h)
      rw [mem_ofPred_eq, h1]
      norm_num
    · obtain ⟨k, z, hz, hzy⟩ := mem_iUnion.1 h
      rw [mem_closedBall_zero_iff] at hz
      obtain ⟨x', hx', he, -⟩ := hex k z (hz.trans_lt (by norm_num)) fun h0 => y.2 (by
        rw [← hzy, h0]
        cases k <;> simp)
      exact hy ((Subtype.ext (he.trans hzy) : D.σ x' = y) ▸ D.σ_mem x' hx')
    · obtain ⟨h1, -⟩ := one_lt_norm_turn z.2 ((hmemU z).1 hzU)
      refine mem_iUnion.2 ⟨_, _, mem_closedBall_zero_iff.2 (hKlt _ h1 ?_).le, (hσv z hzU).symm⟩
      rcases hturn z with h | h <;> rw [h]
      · exact hz.2
      · rw [inv_lt_comm₀ (norm_pos_iff.2 (hshell0 z)) (by norm_num)]
        linarith [hz.1]
  have hcpt : CompactSpace D.Space := by
    have hopen : IsOpen (⋃ k, i k '' ball 0 (3 / 2)) := isOpen_iUnion fun k =>
      isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun z hz =>
        hi k z (ball_subset_ball (by norm_num) hz)
    refine D.compactSpace (K₁ := Subtype.val ⁻¹' {x | 2 / 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2})
      (K₂ := Subtype.val ⁻¹' (⋃ k, i k '' ball 0 (3 / 2))ᶜ) ?_ ?_ (fun x => ?_) fun y => ?_
    · refine IsInducing.subtypeVal.isCompact_preimage' ((isCompact_closedBall (0 : E₂)
        (3 / 2)).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun x hx => mem_closedBall_zero_iff.2 hx.2) fun x hx => ⟨⟨x, ?_, ?_⟩, rfl⟩
      · change 2⁻¹ < ‖x‖
        linarith [hx.1]
      · linarith [hx.2]
    · refine IsInducing.subtypeVal.isCompact_preimage' hopen.isClosed_compl.isCompact
        fun y hy => ⟨⟨y, fun h => hy ?_⟩, rfl⟩
      rcases h with rfl | rfl <;>
        exact mem_iUnion.2 ⟨_, 0, mem_ball_self (by norm_num), rfl⟩
    · by_cases hx : 2 / 3 ≤ ‖(x : E₂)‖ ∧ ‖(x : E₂)‖ ≤ 3 / 2
      · exact .inl hx
      have hxU : x ∈ D.U := (hmemU x).2 fun h => hx (by rw [h]; norm_num)
      refine .inr ⟨hxU, fun h => hx ?_⟩
      obtain ⟨k, z, hz, hzx⟩ := mem_iUnion.1 h
      rw [mem_ball_zero_iff] at hz
      obtain ⟨h1, h2⟩ := one_lt_norm_turn x.2 ((hmemU x).1 hxU)
      obtain ⟨-, rfl⟩ := hdinj (hz.trans (by norm_num)) (hKR h1 h2) (hzx.trans (hσv x hxU))
      have h3 : ‖turn (x : E₂)‖ < 3 / 2 := not_le.1 fun h' => by
        rw [hKid _ h'] at hz
        exact hz.not_ge h'
      rcases hturn x with h | h <;> rw [h] at h1 h3
      · constructor <;> linarith
      · have h0 := norm_pos_iff.2 (hshell0 x)
        rw [inv_lt_comm₀ h0 (by norm_num)] at h3
        have := (one_lt_inv₀ h0).1 h1
        constructor <;> linarith
    · by_cases hy : (y : A.carrier) ∈ ⋃ k, i k '' ball 0 (3 / 2)
      · obtain ⟨k, z, hz, hzy⟩ := mem_iUnion.1 hy
        rw [mem_ball_zero_iff] at hz
        obtain ⟨x, hx, he, hn⟩ := hex k z (hz.trans (by norm_num)) fun h0 => y.2 (by
          rw [← hzy, h0]
          cases k <;> simp)
        obtain rfl : D.σ x = y := Subtype.ext (he.trans hzy)
        refine .inr ⟨D.σ_mem x hx, ?_⟩
        rw [D.τ_σ x hx]
        exact ⟨(hn hz).1.le, (hn hz).2.le⟩
      · exact .inl hy
  -- the orientation
  have hD1 : D.IsSmooth (𝓡 2) 1 := ⟨fun x hx => (hD.1 x hx).of_le (by simp),
    fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨oS, -, hor⟩ := OpenGluing.exists_orientation hD1
    ((Orientation.ofModel (𝓡 2) w).restrictOpens (shell E₂)) (A.orientation.restrictOpens W)
    fun x hx => by
      have hxU : x ∈ U := by rwa [← hU]
      rw [hDσ]
      refine Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (Orientation.restrictOpens_preserves _ W _) ?_ ((hvalW _).mdifferentiableAt (by simp))
        ((hσl x hxU).mdifferentiableAt (by simp))
      exact (((hψ x hxU).2.comp (Orientation.restrictOpens_preserves _ (shell E₂) x)
        ((hψ x hxU).1.mdifferentiableAt (by simp))
        ((hvalS x).mdifferentiableAt (by simp)))).congr_of_eventuallyEq (hσψ x hxU).symm
  -- the shell and the collapse
  let φ : E₂ → D.Space := fun x => if h : x ∈ shell E₂ then D.inl ⟨x, h⟩ else D.inl e₀
  have hφ : ∀ x : shell E₂, φ x = D.inl x := fun x => dif_pos x.2
  let c : D.Space → A.carrier := fun p =>
    if h : ∃ y, D.inr y = p then (h.choose : A.carrier) else i true 0
  have hc : ∀ y, c (D.inr y) = y := fun y => by
    have h : ∃ y', D.inr y' = D.inr y := ⟨y, rfl⟩
    exact (dif_pos h).trans (congrArg Subtype.val (D.inr_injective h.choose_spec))
  have hcψ : ∀ x : shell E₂, ‖(x : E₂)‖ ≠ 1 → c (φ x) = ψ x := fun x hx => by
    rw [hφ, ← D.inr_σ ((hmemU x).2 hx), hc, hσv x ((hmemU x).2 hx)]
  have hcirc : (φ '' sphere 0 1)ᶜ = range D.inr := by
    ext p
    constructor
    · intro hp
      obtain ⟨x | y, rfl⟩ := D.surjective_proj p
      · refine ⟨D.σ x, D.inr_σ ((hmemU x).2 fun h => hp ?_)⟩
        exact ⟨x, mem_sphere_zero_iff_norm.2 h, hφ x⟩
      · exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩ ⟨x, hx, hxy⟩
      rw [mem_sphere_zero_iff_norm] at hx
      have hxs : x ∈ shell E₂ := by
        change 2⁻¹ < ‖x‖ ∧ ‖x‖ < 2
        rw [hx]
        norm_num
      exact (hmemU ⟨x, hxs⟩).1 (D.inl_eq_inr_iff.1 ((hφ ⟨x, hxs⟩).symm.trans hxy)).1 hx
  have hmem : ∀ p ∉ φ '' sphere 0 1, ∃ y, D.inr y = p := fun p hp => by
    rwa [← mem_range, ← hcirc]
  have hcev : ∀ y, c ∘ D.inr =ᶠ[𝓝 y] Subtype.val := fun y => Eventually.of_forall hc
  have hcl : ∀ y, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c (D.inr y) := fun y =>
    isLocalDiffeomorphAt_of_comp_right (OpenGluing.isLocalDiffeomorphAt_inr hD y)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hvalW y) (hcev y).symm)
  have hccirc : ∀ p ∈ φ '' sphere 0 1, c p = i true 0 := fun p hp =>
    dif_neg fun h => (hcirc.ge h : p ∈ (φ '' sphere 0 1)ᶜ) hp
  have hexp : ∀ {r : ℝ}, |r| < Real.log (5 / 4) → 4 / 5 < Real.exp r ∧ Real.exp r < 5 / 4 :=
    fun {r} hr => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hr
      constructor
      · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4 / 5), Real.exp_lt_exp,
          show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv]
        exact h1
      · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4), Real.exp_lt_exp]
        exact h2
  refine ⟨{ carrier := D.Space, orientation := oS }, φ, Real.log (5 / 4), c,
    ⟨two_pos, Real.log_pos ha, hi, hinj, ⟨w, hw⟩, hccirc, ?_,
      fun p hp => ?_, fun p hp => ?_, fun r θ hr hr' => ?_, fun r θ hr' hr => ?_⟩,
    fun x => ?_, fun x hx y hy h => ?_⟩
  · rw [hcirc]
    refine ⟨?_, ?_, fun y hy => ⟨D.inr ⟨y, hy⟩, mem_range_self _, hc _⟩⟩
    · rintro _ ⟨y, rfl⟩
      rw [hc]
      exact y.2
    · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
      rw [hc, hc] at h
      rw [Subtype.ext h]
  · obtain ⟨y, rfl⟩ := hmem p hp
    exact hcl y
  · obtain ⟨y, rfl⟩ := hmem p hp
    exact Orientation.PreservesAt.of_comp_right (hor y)
      ((Orientation.restrictOpens_preserves _ W y).congr_of_eventuallyEq (hcev y).symm)
      ((hcl y).mdifferentiableAt (by simp))
      ((OpenGluing.isLocalDiffeomorphAt_inr hD y).mdifferentiableAt (by simp))
  · obtain ⟨h1, h2⟩ := hexp (abs_lt.2 ⟨by linarith, hr'⟩)
    have hn : ‖polar (Real.exp r) θ‖ = Real.exp r := norm_polar (Real.exp_pos r).le θ
    have h3 : 1 < ‖polar (Real.exp r) θ‖ := by rwa [hn, Real.one_lt_exp_iff]
    rw [hcψ ⟨polar (Real.exp r) θ, by change 2⁻¹ < ‖_‖; linarith, by linarith⟩ h3.ne']
    change i (decide (1 < ‖polar (Real.exp r) θ‖)) (K (turn (polar (Real.exp r) θ))) = _
    rw [turn, if_pos h3, decide_eq_true h3, hKlog _ (by rw [hn]; exact h2.le), hn, Real.log_exp,
      smul_polar, div_mul_cancel₀ _ (Real.exp_pos r).ne']
  · obtain ⟨h1, h2⟩ := hexp (abs_lt.2 ⟨hr', by linarith⟩)
    have hn : ‖polar (Real.exp r) θ‖ = Real.exp r := norm_polar (Real.exp_pos r).le θ
    have hn' : ‖polar (Real.exp (-r)) θ‖ = Real.exp (-r) := norm_polar (Real.exp_pos _).le θ
    have h3 : ‖polar (Real.exp r) θ‖ < 1 := by rwa [hn, Real.exp_lt_one_iff]
    rw [hcψ ⟨polar (Real.exp r) θ, by change 2⁻¹ < ‖_‖; linarith, by linarith⟩ h3.ne]
    change i (decide (1 < ‖polar (Real.exp r) θ‖)) (K (turn (polar (Real.exp r) θ))) = _
    rw [turn, if_neg h3.not_gt, decide_eq_false h3.not_gt, inversion_polar (Real.exp_pos r),
      ← Real.exp_neg, hKlog _ (by rw [hn']; exact (hexp (r := -r) (by
        rw [abs_neg]; exact abs_lt.2 ⟨hr', by linarith⟩)).2.le), hn', Real.log_exp, smul_polar,
      div_mul_cancel₀ _ (Real.exp_pos _).ne']
  · exact isLocalDiffeomorphAt_of_comp_right (w := (⟨x, x.2⟩ : shell E₂)) (hvalS _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (OpenGluing.isLocalDiffeomorphAt_inl hD _)
        (Eventually.of_forall fun y => (hφ y).symm))
  · exact congrArg Subtype.val (D.inl_injective
      ((hφ ⟨x, hx⟩).symm.trans (h.trans (hφ ⟨y, hy⟩))))

end FarTopology.ConformalBlocks.CurveGlueing

end
