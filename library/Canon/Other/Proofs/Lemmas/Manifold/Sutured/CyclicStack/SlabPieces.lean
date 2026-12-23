import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CapSpheres
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CrossingTurn
import Canon.Other.Proofs.Lemmas.Topology.IntegerValued

/-!
# Pieces of a crossing sheet in a taut slab

When no piece of a taut sheet cut along a crossing sheet has positive Euler characteristic,
neither has, in a thin slab, a part of the crossing sheet: surgery of the edge of the slab along
such a disc would give a surface of larger Euler characteristic, and a sphere in that surface
would give such a piece.

## Main results

* `Canon.Sutured.IsCrossingTurn.slabNonpos`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {φ : M → ℂ} {u : M → ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The turn near the lower edge of the slab is the signed turn. -/
theorem farTurn_eq_nearTurn (hφ : ∀ x, ‖φ x‖ = 1) {δ : ℝ} (hδ : 0 < δ) {x : M}
    (hn : δ ≤ Complex.normSq (φ x - 1)) (hre : 1 / 4 ≤ (φ x).re) (h0 : 0 < nearTurn (φ x)) :
    farTurn δ (φ x) = nearTurn (φ x) := by
  have h1 : φ x ≠ 1 := fun e => by
    rw [e, sub_self, map_zero] at hn
    linarith
  rw [farTurn_eq hδ (hφ x) hn, sheetTurn_eq_nearTurn (hφ x) h1 hre,
    if_neg fun hi => absurd ((nearTurn_neg_iff hre).2 hi) h0.not_gt, add_zero]

namespace IsCrossingTurn

variable (h : IsCrossingTurn φ u)
include h

omit [T2Space M] [CompactSpace M] in
/-- At the crossing sheet in the band the signed turn and the angle are transversal. -/
theorem surjective_angle (b : h.Band) {z : M} (hz : z ∈ b.band) (hf : turn φ u z = 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (nearTurn (φ y), nearTurn (φ y) + u y)) z) := by
  have hre : 3 / 4 < (φ z).re := b.band_subset hz
  have h0 := (h.turn_eq_one_iff_sin (by linarith)).1 hf
  have hp := h.sin_sign_iff b hz 1
  have hn := h.sin_sign_iff b hz (-1)
  rw [h0, mul_zero] at hp hn
  have hfoot : sin (π * u (b.foot z)) = 0 :=
    le_antisymm (by linarith [hn.1 le_rfl]) (by linarith [hp.1 le_rfl])
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hfoot
  have hku : u (b.foot z) = k := mul_left_cancel₀ pi_pos.ne' (by linarith)
  have hG0 : nearTurn (φ (b.foot z)) = 0 := (b.foot_mem z hz).2
  exact b.surjective_pair hz (n := -k)
    (by simp [hG0, hku, b.margin_pos])
    (((contMDiff_nearTurn h.isCircleSheet.contMDiff) z).mdifferentiableAt (by simp))
    ((h.contMDiff_angle z).mdifferentiableAt (by simp))
    (h.mfderiv_angle_ne_zero (by linarith) hf)

/-- The copy of the first sheet at height `η` and its pieces. -/
theorem nonempty_homeomorph_level (b : h.Band) {η : ℝ} (hη : |η| < b.radius) :
    Nonempty (↥{x | x ∈ b.band ∧ nearTurn (φ x) = η} ≃ₜ ↥{x | φ x = 1}) ∧
      (PiecesNonpos φ u → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        EulerNonpos ({x | x ∈ b.band ∧ nearTurn (φ x) = η} ∩
          {x | 0 ≤ σ * sin (π * (nearTurn (φ x) + u x))})) := by
  have hfoot : ∀ z ∈ b.band, φ (b.foot z) = 1 := fun z hz => h.mem_sheet_iff.1 (b.foot_mem z hz)
  refine ⟨?_, fun hp σ hσ => ?_⟩
  · rw [show {x | x ∈ b.band ∧ nearTurn (φ x) = η} =
      {z | z ∈ b.band ∧ b.foot z ∈ {x | φ x = 1} ∧ nearTurn (φ z) = η} from
      Set.ext fun z => ⟨fun hz => ⟨hz.1, hfoot z hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩]
    exact b.nonempty_homeomorph_graph h.isCircleSheet.isCompact_sheet
      (fun p hp => h.mem_sheet_iff.2 hp) continuousOn_const fun _ _ => hη
  · set P := {x | φ x = 1} ∩ {x | 0 ≤ σ * sin (π * u x)}
    have hPc : IsCompact P := h.isCircleSheet.isCompact_sheet.inter_right
      (isClosed_le continuous_const (continuous_const.mul
        (continuous_sin.comp (continuous_const.mul h.contMDiff.continuous))))
    obtain ⟨e⟩ := b.nonempty_homeomorph_graph hPc (fun p hp => h.mem_sheet_iff.2 hp.1)
      continuousOn_const fun _ _ => hη
    refine (hp σ hσ).of_homeomorph hPc ((Homeomorph.setCongr (Set.ext fun z => ?_)).trans e)
    exact ⟨fun hz => ⟨hz.1.1, ⟨hfoot z hz.1.1, (h.sin_sign_iff b hz.1.1 σ).1 hz.2⟩, hz.1.2⟩,
      fun hz => ⟨⟨hz.1, hz.2.2⟩, (h.sin_sign_iff b hz.1 σ).2 hz.2.1.2⟩⟩

/-- A disc of the crossing sheet in the slab with its edge on the lower side cannot exist. -/
theorem false_of_lower_disc (hN : IsOrientableManifold 3 M) (hc : IsConnected {x | φ x = 1})
    {a : ℤ} (ha : a ≤ -1) (hR : HasEulerChar ↥{x | φ x = 1} a)
    (hp : PiecesNonpos φ u) (b : h.Band) {η : ℝ} (h0 : 0 < η) (hηr : η < b.radius)
    (hη8 : η < 1 / 8)
    (hband : ∀ x, (Complex.normSq (φ x - 1) ≤ turnWidth η ↔ x ∈ b.band ∧ |nearTurn (φ x)| ≤ η) ∧
      (Complex.normSq (φ x - 1) = turnWidth η ↔ x ∈ b.band ∧ |nearTurn (φ x)| = η))
    (hband' : ∀ x, Complex.normSq (φ x - 1) = turnWidth (η / 2) ↔
      x ∈ b.band ∧ |nearTurn (φ x)| = η / 2)
    (hcomp : ∀ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      (∀ x, turnWidth (η / 2) ≤ Complex.normSq (φ x - 1) → g x = 0 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) →
      (∀ x, Complex.normSq (φ x - 1) = turnWidth (η / 2) →
        (g x ≠ 0 ∧ (0 < g x ↔ (φ x).im < 0))) →
      SphereFree ({x | turnWidth (η / 2) ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) →
      eulerCharacteristic ↥({x | turnWidth (η / 2) ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) ≤
        eulerCharacteristic ↥{x | φ x = 1})
    {D V : Set M} (hV : IsOpen V)
    (hDV : D = ({x | turn φ u x = 1} ∩ {x | turnWidth η ≤ Complex.normSq (φ x - 1)}) ∩ V)
    (hDc : IsCompact D) (hD : IsConnected D)
    (hne : (D ∩ {x | Complex.normSq (φ x - 1) = turnWidth η}).Nonempty)
    (hlow : ∀ x ∈ D, Complex.normSq (φ x - 1) = turnWidth η → nearTurn (φ x) = η)
    (hχ : HasEulerChar D 1) : False := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ := h.isCircleSheet
  set δ := turnWidth η
  set δ' := turnWidth (η / 2)
  have hδ' : 0 < δ' := turnWidth_pos (by linarith) (by linarith)
  have hδδ : δ' < δ := by
    have h2 : |η / 2| ≤ 1 / 2 := by rw [abs_of_pos (by linarith)]; linarith
    have h3 : |η| ≤ 1 / 2 := by rw [abs_of_pos h0]; linarith
    refine lt_of_not_ge fun hle => ?_
    have := (turnWidth_le_turnWidth_iff h3 (by linarith) (by linarith)).1 hle
    rw [abs_of_pos h0] at this
    linarith
  set n : M → ℝ := fun x => Complex.normSq (φ x - 1)
  have hn : Continuous n :=
    Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)
  set A : M → ℝ := fun x => farTurn δ' (φ x)
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A := (contDiff_farTurn δ').contMDiff.comp hφ.contMDiff
  have hne1 : ∀ x, δ' ≤ n x → φ x ≠ 1 := fun x hx e => by
    simp only [n, e, sub_self, map_zero] at hx
    linarith
  have hAeq : ∀ x, δ' ≤ n x → A x = sheetTurn (φ x) := fun x hx =>
    farTurn_eq hδ' (hφ.norm_eq_one x) hx
  have hAI : ∀ x, δ' ≤ n x → A x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    hAeq x hx ▸ sheetTurn_mem_Ioo _
  have hAexp : ∀ x, δ' ≤ n x → φ x = (Circle.exp (2 * π * A x) : ℂ) := fun x hx => by
    rw [hAeq x hx, exp_sheetTurn (hφ.norm_eq_one x) (hne1 x hx)]
  have hre : ∀ x ∈ b.band, 3 / 4 < (φ x).re := fun x hx => b.band_subset hx
  have hlevel : ∀ x ∈ b.band, nearTurn (φ x) = η → n x = δ ∧ A x = η := fun x hx hG => by
    have hnx : n x = δ := (hband x).2.2 ⟨hx, by rw [hG, abs_of_pos h0]⟩
    exact ⟨hnx, (farTurn_eq_nearTurn hφ.norm_eq_one hδ' (show δ' ≤ n x by rw [hnx]; exact hδδ.le)
      (by linarith [hre x hx]) (hG ▸ h0)).trans hG⟩
  have hAin : ∀ x, δ ≤ n x → A x ∈ Icc η (1 - η) := fun x hx => by
    rw [hAeq x (hδδ.le.trans hx)]
    exact ((turnWidth_le_normSq_sub_one_iff (hφ.norm_eq_one x) h0 (by linarith)).1 hx).2
  have hAtop : ∀ x, δ ≤ n x → (A x = η ∨ A x = 1 - η) → n x = δ := fun x hx hor => by
    refine le_antisymm ?_ hx
    have hcos : turnWidth η = 2 - 2 * cos (2 * π * A x) := by
      rcases hor with e | e
      · rw [e]; rfl
      · rw [e, show 2 * π * (1 - η) = 2 * π - 2 * π * η by ring, cos_two_pi_sub]; rfl
    show Complex.normSq (φ x - 1) ≤ turnWidth η
    rw [normSq_sub_one (hφ.norm_eq_one x), hAexp x (hδδ.le.trans hx), Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, hcos]
  -- the angle is an integer on the disc
  obtain ⟨p, hpD, hpn⟩ := hne
  have hDQ : ∀ x ∈ D, turn φ u x = 1 ∧ δ ≤ n x := fun x hx => (hDV.subset hx).1
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ∀ x ∈ D, A x + u x = j := by
    have hint : ∀ x ∈ D, ∃ k : ℤ, A x + u x = k := fun x hx => by
      obtain ⟨hf, hxn⟩ := hDQ x hx
      rw [turn_eq_exp_sheetTurn (hφ.norm_eq_one x) (hne1 x (hδδ.le.trans hxn)),
        ← hAeq x (hδδ.le.trans hxn), coe_exp_eq_one_iff] at hf
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hf
      exact ⟨k, mul_left_cancel₀ pi_pos.ne' (by linarith)⟩
    obtain ⟨j, hj⟩ := hint p hpD
    exact ⟨j, fun x hx => (eq_of_isPreconnected_of_int hD.isPreconnected
      (hA.continuous.add h.contMDiff.continuous).continuousOn hint hx hpD).trans hj⟩
  set G : M → ℝ := fun x => A x + u x - j
  set H : M → ℝ := fun x => A x - η
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := (hA.add h.contMDiff).sub contMDiff_const
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := hA.sub contMDiff_const
  set U : Set M := V ∩ {x | δ' < n x} ∩ {x | |G x| < 1 / 2} ∩ {x | H x < 1 - 2 * η}
  have hU : IsOpen U := ((hV.inter (isOpen_lt continuous_const hn)).inter
    (isOpen_lt hG.continuous.abs continuous_const)).inter
      (isOpen_lt hH.continuous continuous_const)
  have hUn : ∀ x ∈ U, δ' < n x := fun x hx => hx.1.1.2
  have hfar : ∀ x, δ' ≤ n x → turn φ u x = (Circle.exp (2 * π * (A x + u x)) : ℂ) :=
    fun x hx => by rw [turn_eq_exp_sheetTurn (hφ.norm_eq_one x) (hne1 x hx), hAeq x hx]
  have hDU : D = {x | x ∈ U ∧ G x = 0 ∧ 0 ≤ H x} := by
    ext x
    refine ⟨fun hx => ?_, fun ⟨hxU, hxG, hxH⟩ => ?_⟩
    · obtain ⟨hxf, hxn⟩ := hDQ x hx
      have hG0 : G x = 0 := sub_eq_zero.2 (hj x hx)
      have hAx := hAin x hxn
      have hlt : A x < 1 - η := lt_of_le_of_ne hAx.2 fun e => by
        have hxd := hAtop x hxn (Or.inr e)
        have hb := ((hband x).2.1 hxd).1
        have := (hlevel x hb (hlow x hx hxd)).2
        linarith
      exact ⟨⟨⟨⟨(hDV.subset hx).2, hδδ.trans_le hxn⟩, by simp [hG0]⟩,
        show A x - η < 1 - 2 * η by linarith⟩, hG0, sub_nonneg.2 hAx.1⟩
    · have hn' := (hUn x hxU).le
      refine hDV.symm.subset ⟨⟨?_, ?_⟩, hxU.1.1.1⟩
      · show turn φ u x = 1
        rw [hfar x hn', show A x + u x = j from sub_eq_zero.1 hxG, coe_exp_eq_one_iff, mul_comm,
          sin_int_mul_pi]
      · show turnWidth η ≤ Complex.normSq (φ x - 1)
        rw [turnWidth_le_normSq_sub_one_iff (hφ.norm_eq_one x) h0 (by linarith), ← hAeq x hn']
        exact ⟨hne1 x hn', sub_nonneg.1 hxH,
          by linarith [show A x - η < 1 - 2 * η from hxU.2]⟩
  -- the level at height `η`
  set f₀ := turn φ fun _ => -η
  have hang₀ : ∀ x, δ' ≤ n x → f₀ x = (Circle.exp (2 * π * H x) : ℂ) := fun x hx => by
    show φ x * _ = _
    rw [hAexp x hx, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    ring
  have hf₀T : {x | f₀ x = 1} = {x | x ∈ b.band ∧ nearTurn (φ x) = η} := by
    ext x
    constructor
    · intro (hx : φ x * (Circle.exp (2 * π * -η) : ℂ) = 1)
      have hφx : φ x = (Circle.exp (2 * π * η) : ℂ) := by
        refine mul_right_cancel₀ (Circle.coe_ne_zero (Circle.exp (2 * π * -η))) (hx.trans ?_)
        rw [← Circle.coe_mul, ← Circle.exp_add]
        simp
      have hnx : Complex.normSq (φ x - 1) = turnWidth η := by
        rw [hφx, normSq_sub_one (Circle.norm_coe _), Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, turnWidth]
      have hb := ((hband x).2.1 hnx).1
      refine ⟨hb, ?_⟩
      rw [nearTurn_eq (by linarith [hre x hb]), hφx,
        signedTurn_exp (by rw [abs_of_pos h0]; linarith)]
    · rintro ⟨hb, hG⟩
      obtain ⟨hnx, hAx⟩ := hlevel x hb hG
      show f₀ x = 1
      rw [hang₀ x (by rw [hnx]; exact hδδ.le), show H x = 0 from sub_eq_zero.2 hAx]
      simp
  have hTn : ∀ x, f₀ x = 1 → n x = δ ∧ x ∈ b.band ∧ nearTurn (φ x) = η := fun x hx =>
    ⟨(hlevel x (hf₀T.subset hx).1 (hf₀T.subset hx).2).1, hf₀T.subset hx⟩
  have hnearA : ∀ x ∈ b.band, nearTurn (φ x) = η → A =ᶠ[𝓝 x] fun y => nearTurn (φ y) := by
    intro x hb hG
    have hx := (hlevel x hb hG).1
    filter_upwards [b.isOpen_band.mem_nhds hb,
      (isOpen_lt continuous_const hn).mem_nhds (show δ' < n x by rw [hx]; exact hδδ),
      (isOpen_lt continuous_const (contMDiff_nearTurn hφ.contMDiff).continuous).mem_nhds
        (show 0 < nearTurn (φ x) by rw [hG]; exact h0)] with y hy hny hGy
    exact farTurn_eq_nearTurn hφ.norm_eq_one hδ' (show δ' < n y from hny).le
      (by linarith [hre y hy]) hGy
  have hdH : ∀ x ∈ b.band, nearTurn (φ x) = η →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x := by
    intro x hb hG
    have hd := (((hA x).mdifferentiableAt hd0).hasMFDerivAt.sub (hasMFDerivAt_const η x)).mfderiv
    rw [show H = A - fun _ => η from rfl, hd, (hnearA x hb hG).mfderiv_eq]
    exact sub_zero _
  have hcirc₀ : IsCircleSheet f₀ := by
    refine ⟨contMDiff_turn hφ.contMDiff contMDiff_const, norm_turn hφ.norm_eq_one _,
      fun x hx h0' => ?_⟩
    obtain ⟨hnx, hb, hG⟩ := hTn x hx
    have e := mfderiv_im_of_angle (f := f₀) (θ := H) (n := 0) ((hH x).mdifferentiableAt hd0)
      (eventually_of_mem ((isOpen_lt continuous_const hn).mem_nhds
        (show δ' < n x by rw [hnx]; exact hδδ)) fun y hy => hang₀ y (le_of_lt hy))
      (by rw [Int.cast_zero]; exact sub_eq_zero.2 (hlevel x hb hG).2) (b.field x)
    rw [h0', hdH x hb hG] at e
    have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x (b.field x)) = 1 :=
      b.field_fst x hb
    have e' : (0 : ℝ) = 2 * π * 1 := e.trans (congrArg (2 * π * ·) h1)
    linarith [pi_pos]
  have hF : CapFrame f₀ U G H D (η / 4) 1 := by
    refine ⟨hcirc₀, hU, hG, hH, hDc, hDU, ⟨by linarith, by linarith⟩, Or.inl rfl,
      fun x hx => ?_, fun x hx => by rw [one_mul]; exact hang₀ x (hUn x hx).le⟩
    have := hAI x (hUn x hx).le
    exact ⟨by show (-1 : ℝ) < A x - η; linarith [this.1],
      by show A x - η < 1; linarith [this.2]⟩
  have htr₀ : ∀ x, f₀ x = 1 → turn φ u x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H y, A y + u y)) x) := by
    intro x hx hxf
    obtain ⟨hnx, hb, hGx⟩ := hTn x hx
    have hev : (fun y => A y + u y) =ᶠ[𝓝 x] fun y => nearTurn (φ y) + u y :=
      (hnearA x hb hGx).mono fun y hy => by simp only [hy]
    intro q
    obtain ⟨v, hv⟩ := h.surjective_angle b hb hxf q
    have hNd := ((contMDiff_nearTurn hφ.contMDiff) x).mdifferentiableAt hd0
    have hΘd := (h.contMDiff_angle x).mdifferentiableAt hd0
    refine ⟨v, (mfderiv_pair_apply ((hH x).mdifferentiableAt hd0)
      (((hA.add h.contMDiff) x).mdifferentiableAt hd0) v).trans
      (Eq.trans ?_ ((mfderiv_pair_apply hNd hΘd v).symm.trans hv))⟩
    rw [hdH x hb hGx, show A + u = fun y => A y + u y from rfl, hev.mfderiv_eq]
    rfl
  obtain ⟨S⟩ := nonempty_capSurgery hU hG hH hDc hDU (fun x hx hd => by
      obtain ⟨hxf, hxn⟩ := hDQ x hx
      refine h.isCircleSheet_turn.regular x hxf (ContinuousLinearMap.ext
        fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
      have e := mfderiv_im_of_angle (f := turn φ u) (θ := G) (n := 0)
        ((hG x).mdifferentiableAt hd0)
        (eventually_of_mem ((isOpen_lt continuous_const hn).mem_nhds (hδδ.trans_le hxn))
          fun y (hy : δ' < n y) => by
            rw [hfar y hy.le]
            congr 1
            exact exp_two_pi_eq_iff.2 ⟨j, by show A y + u y = A y + u y - j + j; ring⟩)
        (by rw [Int.cast_zero]; exact sub_eq_zero.2 (hj x hx)) v
      rw [hd] at e
      exact e.trans (mul_zero _))
    (fun x hx hx0 q => by
      obtain ⟨hxU, hxG, -⟩ := hDU.subset hx
      obtain ⟨v, hv⟩ := htr₀ x ((hF.eq_one_iff hxU).2 hx0) (hDQ x hx).1
        (((show ℝ × ℝ from q).2, (show ℝ × ℝ from q).1) : ℝ × ℝ)
      have hAu := ((hA.add h.contMDiff) x).mdifferentiableAt hd0
      have h1 := (mfderiv_pair_apply ((hH x).mdifferentiableAt hd0) hAu v).symm.trans hv
      have hd := (hAu.hasMFDerivAt.sub (hasMFDerivAt_const (j : ℝ) x)).mfderiv
      refine ⟨v, (mfderiv_pair_apply ((hG x).mdifferentiableAt hd0)
        ((hH x).mdifferentiableAt hd0) v).trans (Prod.ext ?_ (congrArg Prod.fst h1 :))⟩
      rw [show G = (A + u) - fun _ => (j : ℝ) from rfl, hd]
      exact (sub_zero _).trans (congrArg Prod.snd h1 :))
    (by linarith : (0 : ℝ) < η / 4)
  set f₁ := hF.newSheet S
  have hf₁ := hF.isCircleSheet_newSheet S
  -- the competitor
  have hang₁ : ∀ x, δ' ≤ n x → f₁ x = (Circle.exp (2 * π * S.newFun x) : ℂ) := fun x hx => by
    show f₀ x * _ = _
    rw [hang₀ x hx, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    ring
  have hrange : ∀ x, δ' ≤ n x → S.newFun x ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
    by_cases hxU : x ∈ U
    · exact hF.newFun_mem_Ioo S hxU
    · rw [S.eqOn (show x ∉ S.support from fun hs => hxU (S.support_subset hs))]
      exact ⟨by show (-1 : ℝ) < A x - η; linarith [(hAI x hx).1],
        by show A x - η < 1; linarith [(hAI x hx).2]⟩
  have hzero : ∀ x, δ' ≤ n x → (f₁ x = 1 ↔ S.newFun x = 0) := fun x hx => by
    rw [hang₁ x hx, coe_exp_eq_one_iff]
    refine ⟨fun h1 => ?_, fun h1 => by rw [h1, mul_zero, sin_zero]⟩
    have hI := hrange x hx
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact (sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos hlt)
        (by nlinarith [pi_pos, hI.1])).ne h1
    · exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hgt) (by nlinarith [pi_pos, hI.2])).ne' h1
  have hout : ∀ x, f₁ x = 1 → δ' < n x := fun x hx => by
    by_contra hle
    have hxU : x ∉ U := fun hU' => hle (hUn x hU')
    change hF.newSheet S x = 1 at hx
    rw [hF.newSheet_eq_of_notMem S fun hs => hxU (S.support_subset hs)] at hx
    exact hle (by rw [(hTn x hx).1]; exact hδδ)
  have hset : {x | δ' ≤ Complex.normSq (φ x - 1)} ∩ S.newFun ⁻¹' {0} = {x | f₁ x = 1} :=
    Set.ext fun x => ⟨fun hx => (hzero x hx.1).2 hx.2,
      fun hx => ⟨(hout x hx).le, (hzero x (hout x hx).le).1 hx⟩⟩
  obtain ⟨χ, hχ0, -, hχ1⟩ := hF.exists_hasEulerChar S hN hχ
  obtain ⟨⟨eT⟩, hpiece⟩ :=
    h.nonempty_homeomorph_level b (by rwa [abs_of_pos h0] : |η| < b.radius)
  have hχa : χ = a := by
    have := hR.of_homeomorph ((Homeomorph.setCongr hf₀T).trans eT).symm
    exact hχ0.eulerCharacteristic_eq.symm.trans this.eulerCharacteristic_eq
  subst hχa
  have hTc : IsConnected {x | f₀ x = 1} := by
    rw [isConnected_iff_connectedSpace]
    have := isConnected_iff_connectedSpace.1 hc
    exact ((Homeomorph.setCongr hf₀T).trans eT).symm.surjective.connectedSpace
      ((Homeomorph.setCongr hf₀T).trans eT).symm.continuous
  suffices hfree : SphereFree {x | f₁ x = 1} by
    have hle := hcomp S.newFun S.contMDiff (fun x hx hx0 hd => by
      have hx1 : f₁ x = 1 := (hzero x hx).2 hx0
      refine hf₁.regular x hx1 (ContinuousLinearMap.ext
        fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
      have e := mfderiv_im_of_angle (f := f₁) (θ := S.newFun) (n := 0)
        ((S.contMDiff x).mdifferentiableAt hd0)
        (eventually_of_mem ((isOpen_lt continuous_const hn).mem_nhds (hout x hx1))
          fun y hy => hang₁ y (le_of_lt hy))
        (by rw [Int.cast_zero]; exact hx0) v
      rw [hd] at e
      exact e.trans (mul_zero _))
      (fun x hx => by
        obtain ⟨hb, hGx⟩ := (hband' x).1 hx
        have hxU : x ∉ U := fun hU' => (hUn x hU').ne' hx
        rw [S.eqOn (show x ∉ S.support from fun hs => hxU (S.support_subset hs))]
        have hAx : A x = nearTurn (φ x) + if (φ x).im < 0 then 1 else 0 := by
          rw [hAeq x hx.ge, sheetTurn_eq_nearTurn (hφ.norm_eq_one x) (hne1 x hx.ge)
            (by linarith [hre x hb])]
        have hiff := nearTurn_neg_iff (z := φ x) (by linarith [hre x hb])
        show A x - η ≠ 0 ∧ (0 < A x - η ↔ (φ x).im < 0)
        rcases abs_eq (by linarith : (0 : ℝ) ≤ η / 2) |>.1 hGx with e | e
        · have him : ¬ (φ x).im < 0 := fun hi => by linarith [hiff.2 hi]
          rw [if_neg him, add_zero, e] at hAx
          exact ⟨by rw [hAx]; linarith,
            ⟨fun hc => absurd hc (by linarith), fun hc => absurd hc him⟩⟩
        · have him : (φ x).im < 0 := hiff.1 (by linarith)
          rw [if_pos him, e] at hAx
          exact ⟨by rw [hAx]; linarith, ⟨fun _ => him, fun _ => by rw [hAx]; linarith⟩⟩)
      (hset ▸ hfree)
    rw [hset, hχ1.eulerCharacteristic_eq, hR.eulerCharacteristic_eq] at hle
    omega
  -- no component is a sphere
  have hpH : H p = 0 := sub_eq_zero.2
    (hlevel p ((hband p).2.1 hpn).1 (hlow p hpD hpn)).2
  have hGs : ∀ x, sin (π * G x) = (-1) ^ j * sin (π * (A x + u x)) := fun x => by
    have e : π * (A x + u x) = π * G x + j * π := by simp only [G]; ring
    rw [e, sin_add_int_mul_pi, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul,
      zpow_mul]
    norm_num
  refine hF.sphereFree_newSheet hN S hD hχ ⟨p, hpD, hpH⟩ hTc ha hχ0
    (s := fun x => sin (π * G x)) (contDiff_sin.contMDiff.comp (contMDiff_const.mul hG))
    (fun x hxU _ => ?_) (fun x hx hx0 => ?_) ?_
  · have hb := abs_lt.1 (show |G x| < 1 / 2 from hxU.1.2)
    have hneg : G x < 0 → sin (π * G x) < 0 := fun hG' =>
      sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos hG') (by nlinarith [pi_pos])
    have hpos : 0 < G x → 0 < sin (π * G x) := fun hG' =>
      sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hG') (by nlinarith [pi_pos])
    refine ⟨⟨fun hs' => not_le.1 fun hle => ?_, hpos⟩, ⟨fun hs' => not_le.1 fun hle => ?_, hneg⟩⟩
    · rcases hle.lt_or_eq with h' | h'
      · linarith [hneg h']
      · rw [h', mul_zero, sin_zero] at hs'
        exact lt_irrefl _ hs'
    · rcases hle.lt_or_eq with h' | h'
      · linarith [hpos h']
      · rw [← h', mul_zero, sin_zero] at hs'
        exact lt_irrefl _ hs'
  · obtain ⟨hnx, hb, hGx⟩ := hTn x hx
    have hsin0 : sin (π * (A x + u x)) = 0 :=
      (mul_eq_zero.1 ((hGs x).symm.trans hx0)).resolve_left (zpow_ne_zero _ (by norm_num))
    have hzf : turn φ u x = 1 := by
      rw [hfar x (by rw [hnx]; exact hδδ.le), coe_exp_eq_one_iff]
      exact hsin0
    have hAu := ((hA.add h.contMDiff) x).mdifferentiableAt hd0
    have hIm := hcirc₀.contMDiff_im.mdifferentiableAt (x := x) hd0
    have hpair : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((f₀ y).im, A y + u y)) x) := fun q => by
      obtain ⟨v, hv⟩ := htr₀ x hx hzf
        (((show ℝ × ℝ from q).1 / (2 * π), (show ℝ × ℝ from q).2) : ℝ × ℝ)
      have h1 := (mfderiv_pair_apply ((hH x).mdifferentiableAt hd0) hAu v).symm.trans hv
      refine ⟨v, (mfderiv_pair_apply hIm hAu v).trans (Prod.ext ?_ (congrArg Prod.snd h1 :))⟩
      refine (mfderiv_im_of_angle (n := 0) ((hH x).mdifferentiableAt hd0) (eventually_of_mem
        ((isOpen_lt continuous_const hn).mem_nhds (show δ' < n x by rw [hnx]; exact hδδ))
          fun y hy => hang₀ y (le_of_lt hy))
        (by rw [Int.cast_zero]; exact sub_eq_zero.2 (hlevel x hb hGx).2) v).trans ?_
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x v) = (show ℝ × ℝ from q).1 / (2 * π) from
        congrArg Prod.fst h1, mul_div_cancel₀ _ two_pi_pos.ne']
    rw [show (fun y => ((f₀ y).im, sin (π * G y))) =
      fun y => ((f₀ y).im, (-1) ^ j * sin (π * (A y + u y))) from funext fun y => by rw [hGs]]
    refine surjective_mfderiv_pair_comp hIm hAu hpair (g := fun t => (-1) ^ j * sin (π * t))
      (((hasDerivAt_id _).const_mul π).sin.const_mul _) ?_
    refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) (mul_ne_zero (fun hcos => ?_)
      (by simp [pi_pos.ne']))
    have := sin_sq_add_cos_sq (π * (A x + u x))
    simp only [id, Pi.add_apply] at hcos
    rw [hsin0, hcos] at this
    norm_num at this
  · obtain ⟨σ, hσ, hTs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z, f₀ z = 1 →
        sin (π * G z) = σ * sin (π * (nearTurn (φ z) + u z)) := by
      refine ⟨(-1) ^ j, (Int.even_or_odd j).imp Even.neg_one_zpow Odd.neg_one_zpow, fun z hz => ?_⟩
      obtain ⟨-, hb, hGz⟩ := hTn z hz
      rw [hGs, (hlevel z hb hGz).2, hGz]
    have hm := hpiece hp (-σ) (by rcases hσ with e | e <;> rw [e] <;> norm_num)
    have hP' := hpiece hp σ hσ
    rw [← hf₀T] at hm hP'
    refine ⟨?_, ?_⟩
    · convert hP' using 1
      ext z
      refine and_congr_right fun hz => ?_
      show 0 ≤ sin (π * G z) ↔ 0 ≤ σ * sin (π * (nearTurn (φ z) + u z))
      rw [hTs z hz]
    · convert hm using 1
      ext z
      refine and_congr_right fun hz => ?_
      show sin (π * G z) ≤ 0 ↔ 0 ≤ -σ * sin (π * (nearTurn (φ z) + u z))
      rw [hTs z hz, neg_mul, neg_nonneg]

/-- In thin slabs about a taut sheet the crossing sheet has no part of positive Euler
characteristic. -/
theorem slabNonpos (hN : IsOrientableManifold 3 M) (hc : IsConnected {x | φ x = 1})
    {a : ℤ} (ha : a ≤ -1) (hR : HasEulerChar ↥{x | φ x = 1} a) (ht : IsTautSlab φ)
    (hQ : IsConnected {x | turn φ u x = 1})
    (hQs : IsEmpty (↥{x | turn φ u x = 1} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hp : PiecesNonpos φ u) : SlabNonpos φ u := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ := h.isCircleSheet
  obtain ⟨b⟩ := h.nonempty_band
  have h' := h.conj
  obtain ⟨b'⟩ := h'.nonempty_band
  obtain ⟨ε, hε, htaut⟩ := ht
  obtain ⟨ε', hε', htaut'⟩ := IsTautSlab.conj hφ.norm_eq_one ⟨ε, hε, htaut⟩
  have hhalf : Tendsto (fun η : ℝ => η / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη using half_pos (show (0 : ℝ) < η from hη)
  have htw : ∀ᶠ η in 𝓝[>] (0 : ℝ), turnWidth η < min ε ε' :=
    nhdsWithin_le_nhds (tendsto_turnWidth.eventually (eventually_lt_nhds (lt_min hε hε')))
  filter_upwards [h.eventually_slab b, h'.eventually_slab b',
    hhalf.eventually (h.eventually_slab b), hhalf.eventually (h'.eventually_slab b'),
    hhalf.eventually htw] with η ⟨h0, hηr, hη8, hband⟩ ⟨_, hηr', _, hband'⟩
      ⟨_, _, _, hhband⟩ ⟨_, _, _, hhband'⟩ htη
  have hpos : 0 < turnWidth (η / 2) := turnWidth_pos (by linarith) (by linarith)
  -- the pieces in the slab
  set n : M → ℝ := fun x => Complex.normSq (φ x - 1)
  set s : M → ℝ := fun x => n x - turnWidth η
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ n := by
    rw [show n = fun x => 2 - 2 * (φ x).re from funext fun x => normSq_sub_one (hφ.norm_eq_one x)]
    exact contMDiff_const.sub (contMDiff_const.mul (Complex.reCLM.contMDiff.comp hφ.contMDiff))
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s := hn.sub contMDiff_const
  obtain ⟨k, hk, hks⟩ := h.isCircleSheet_turn.exists_isLevelPart hs fun x hx hx0 => by
    obtain ⟨hb, hGx⟩ := (hband x).2.1 (sub_eq_zero.1 hx0)
    have hre : 3 / 4 < (φ x).re := b.band_subset hb
    have hd : HasDerivAt (fun t => turnWidth t - turnWidth η)
        (2 * (sin (2 * π * nearTurn (φ x)) * (2 * π))) (nearTurn (φ x)) := by
      have h1 : HasDerivAt (fun t : ℝ => 2 - 2 * cos (2 * π * t) - turnWidth η) _
          (nearTurn (φ x)) :=
        (((((hasDerivAt_id (nearTurn (φ x))).const_mul (2 * π)).cos).const_mul 2).const_sub
          2).sub_const _
      refine h1.congr_deriv ?_
      simp only [id, mul_one]
      ring
    have hne : 2 * (sin (2 * π * nearTurn (φ x)) * (2 * π)) ≠ 0 := by
      refine mul_ne_zero two_ne_zero (mul_ne_zero ?_ two_pi_pos.ne')
      rcases abs_eq h0.le |>.1 hGx with e | e
      · rw [e]
        exact (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
      · rw [e, mul_neg, sin_neg, neg_ne_zero]
        exact (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
    have hev : s =ᶠ[𝓝 x] fun y => turnWidth (nearTurn (φ y)) - turnWidth η :=
      eventually_of_mem (b.isOpen_band.mem_nhds hb) fun y hy => by
        show Complex.normSq (φ y - 1) - _ = _
        rw [normSq_sub_one_eq_turnWidth (hφ.norm_eq_one y)
          (by linarith [show 3 / 4 < (φ y).re from b.band_subset hy])]
    obtain ⟨j, hj⟩ := sin_eq_zero_iff.1 ((h.turn_eq_one_iff_sin (by linarith)).1 hx)
    have hN' := ((contMDiff_nearTurn hφ.contMDiff) x).mdifferentiableAt hd0
    have hΘ := (h.contMDiff_angle x).mdifferentiableAt hd0
    have hIm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turn φ u y).im) x :=
      (h.isCircleSheet_turn.contMDiff_im x).mdifferentiableAt hd0
    have hpair : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((turn φ u y).im, nearTurn (φ y))) x) := fun q => by
      obtain ⟨v, hv⟩ := h.surjective_angle b hb hx
        (((show ℝ × ℝ from q).2, (show ℝ × ℝ from q).1 / (2 * π)) : ℝ × ℝ)
      have h1 := (mfderiv_pair_apply hN' hΘ v).symm.trans hv
      refine ⟨v, (mfderiv_pair_apply hIm hN' v).trans (Prod.ext ?_ (congrArg Prod.fst h1 :))⟩
      refine (mfderiv_im_of_angle (n := j) hΘ (eventually_of_mem
        (b.isOpen_band.mem_nhds hb) fun y hy => turn_eq_exp hφ.norm_eq_one
          (by linarith [show 3 / 4 < (φ y).re from b.band_subset hy]))
        (mul_left_cancel₀ pi_pos.ne' (by linarith)) v).trans ?_
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y) + u y) x v) =
        (show ℝ × ℝ from q).1 / (2 * π) from congrArg Prod.snd h1,
        mul_div_cancel₀ _ two_pi_pos.ne']
    rw [(show (fun y => ((turn φ u y).im, s y)) =ᶠ[𝓝 x]
      fun y => ((turn φ u y).im, turnWidth (nearTurn (φ y)) - turnWidth η) from
        hev.mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact surjective_mfderiv_pair_comp hIm hN' hpair
      (g := fun t => turnWidth t - turnWidth η) hd hne
  have hLe : {x | turn φ u x = 1} ∩ {x | turnWidth η ≤ Complex.normSq (φ x - 1)} =
      {x | turn φ u x = 1} ∩ {x | 0 ≤ s x} :=
    Set.ext fun x => and_congr_right fun _ =>
      (sub_nonneg (a := Complex.normSq (φ x - 1)) (b := turnWidth η)).symm
  rw [hLe]
  rcases hk.eulerNonpos_or_exists_disc hN fun x hx hoff =>
      IsCircleSheet.isEmpty_homeomorph_sphere_of_piece hk hs.continuous hQ hQs hx
        fun y hy h1 => hoff y hy ((hks y (connectedComponentIn_subset _ _ hy).1).trans h1)
    with hgood | ⟨D, V, hV, hDV, hDc, hD, hne, hpre, hχ⟩
  · exact hgood
  exfalso
  have hedge : D ∩ {x | k x = 0} = D ∩ {x | n x = turnWidth η} := by
    ext x
    refine and_congr_right fun hx => ?_
    show k x = 0 ↔ _
    rw [hks x (hDV.subset hx).1.1]
    exact sub_eq_zero
  rw [hedge] at hne hpre
  rw [← hLe] at hDV
  have hG := (contMDiff_nearTurn hφ.contMDiff).continuous
  obtain ⟨p, hp'⟩ := hne
  have habs : ∀ x ∈ D ∩ {x | n x = turnWidth η}, nearTurn (φ x) = η ∨ nearTurn (φ x) = -η :=
    fun x hx => (abs_eq h0.le).1 ((hband x).2.1 hx.2).2
  have hconst : ∀ x ∈ D ∩ {x | n x = turnWidth η}, nearTurn (φ x) = nearTurn (φ p) := by
    intro x hx
    by_contra hne'
    have hzero : (0 : ℝ) ∈ (fun y => nearTurn (φ y)) '' (D ∩ {x | n x = turnWidth η}) := by
      refine (hpre.image _ hG.continuousOn).ordConnected.uIcc_subset ⟨x, hx, rfl⟩ ⟨p, hp', rfl⟩ ?_
      show (0 : ℝ) ∈ uIcc (nearTurn (φ x)) (nearTurn (φ p))
      rcases habs x hx with e | e <;> rcases habs p hp' with e' | e' <;> rw [e, e'] at hne' ⊢
      · exact absurd rfl hne'
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      · exact absurd rfl hne'
    obtain ⟨y, hy, hy0⟩ := hzero
    rcases habs y hy with e | e <;> linarith [show nearTurn (φ y) = 0 from hy0]
  rcases habs p hp' with e | e
  · exact h.false_of_lower_disc hN hc ha hR hp b h0 hηr hη8 hband (fun x => (hhband x).2)
      (fun g hg => ((htaut _ ⟨hpos, htη.le.trans (min_le_left _ _)⟩).2.2 g hg)) hV hDV hDc hD
      ⟨p, hp'⟩ (fun x hx hx' => (hconst x ⟨hx, hx'⟩).trans e) hχ
  -- the upper side is the lower side of the conjugate
  have hnc : ∀ x, Complex.normSq (conj (φ x) - 1) = Complex.normSq (φ x - 1) := fun x => by
    rw [← Complex.normSq_conj, map_sub, Complex.conj_conj, map_one]
  have hone : {x | conj (φ x) = 1} = {x | φ x = 1} :=
    Set.ext fun x => (map_eq_one_iff _ (starRingEnd ℂ).injective :)
  have hfone : {x | turn (fun y => conj (φ y)) (fun y => -u y) x = 1} = {x | turn φ u x = 1} := by
    rw [conj_turn]
    exact Set.ext fun x => (map_eq_one_iff _ (starRingEnd ℂ).injective :)
  refine h'.false_of_lower_disc hN (hone.symm ▸ hc) ha (hone.symm ▸ hR) ?_ b' h0 hηr' hη8 hband'
    (fun x => (hhband' x).2)
    (fun g hg => ((htaut' _ ⟨hpos, htη.le.trans (min_le_right _ _)⟩).2.2 g hg)) hV ?_ hDc hD
    ⟨p, hp'.1, (hnc p).trans hp'.2⟩ (fun x hx hx' => ?_) hχ
  · intro σ hσ
    convert hp (-σ) (by rcases hσ with e | e <;> rw [e] <;> norm_num) using 1
    rw [hone]
    ext x
    simp [mul_neg, sin_neg]
  · rw [hfone, hDV]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, hnc]
  · rw [nearTurn_conj, hconst x ⟨hx, (hnc x).symm.trans hx'⟩, e, neg_neg]

end IsCrossingTurn

end Canon.Sutured

end
