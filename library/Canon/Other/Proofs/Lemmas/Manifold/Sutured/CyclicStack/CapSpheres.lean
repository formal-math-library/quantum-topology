import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CappedSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Minimal

/-!
# Spheres after surgery along a disc

The surgery of a connected sheet of negative Euler characteristic along a disc makes no sphere,
when a function that has the sign of `G` at the disc cuts the sheet transversally into pieces
without parts of positive Euler characteristic: a sphere with one cap would leave a disc made of
these pieces.

## Main results

* `Canon.Sutured.CapFrame.sphereFree_newSheet`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- Surgery along a disc makes no sphere. -/
theorem CapFrame.sphereFree_newSheet (hN : IsOrientableManifold 3 M) {f : M → ℂ} {U D : Set M}
    {G H : M → ℝ} {c ε : ℝ} (hF : CapFrame f U G H D c ε) (S : CapSurgery U G H D c)
    (hD : IsConnected D) (hχ : HasEulerChar D 1) (hne : (D ∩ {x | H x = 0}).Nonempty)
    (hc : IsConnected {x | f x = 1}) {a : ℤ} (ha : a ≤ -1) (hQ : HasEulerChar ↥{x | f x = 1} a)
    {s : M → ℝ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hsign : ∀ x ∈ U, f x = 1 → (0 < s x ↔ 0 < G x) ∧ (s x < 0 ↔ G x < 0))
    (htr : ∀ x, f x = 1 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((f y).im, s y)) x))
    (hp : EulerNonpos ({x | f x = 1} ∩ {x | 0 ≤ s x}) ∧
      EulerNonpos ({x | f x = 1} ∩ {x | s x ≤ 0})) :
    SphereFree {x | hF.newSheet S x = 1} := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hG := hF.contMDiff_fst
  have hH := hF.contMDiff_snd
  have hDc := hF.isCompact
  have hcirc₀ := hF.isCircleSheet
  set f₁ := hF.newSheet S
  have hf₁ := hF.isCircleSheet_newSheet S
  obtain ⟨χ, hχ0, -, hχ1⟩ := hF.exists_hasEulerChar S hN hχ
  have hχa := hχ0.eulerCharacteristic_eq.symm.trans hQ.eulerCharacteristic_eq
  intro x₀ hx₀
  refine ⟨fun eK => ?_⟩
  obtain ⟨k, hk, -⟩ := hf₁.exists_isLevelPart (s := fun _ => (1 : ℝ)) contMDiff_const
    fun _ _ h0' => absurd h0' one_ne_zero
  rw [show {x | f₁ x = 1} ∩ {_x : M | (0 : ℝ) ≤ 1} = {x | f₁ x = 1} by simp] at hk
  obtain ⟨hKc, W, hW, hKW⟩ := hk.exists_isOpen_component hx₀
  set K := connectedComponentIn {x | f₁ x = 1} x₀
  have hK2 : HasEulerChar K 2 := by
    obtain ⟨χK, hK, -⟩ := (hk.restrict hKc hW hKW).exists_hasEulerChar_le_two hN
      ⟨⟨x₀, mem_connectedComponentIn hx₀⟩, isPreconnected_connectedComponentIn⟩
    have h2 := (hK.of_homeomorph eK).eulerCharacteristic_eq
    rw [eulerCharacteristic_sphere (EuclideanSpace ℝ (Fin 3)) (m := 1)
      finrank_euclideanSpace_fin] at h2
    norm_num at h2
    rwa [h2]
  have hKsub : K ⊆ {x | f₁ x = 1} := connectedComponentIn_subset _ _
  have hKf : ∀ z ∈ K, f₁ z = 1 := fun z hz => hKsub hz
  set w := S.width
  have hw := S.width_pos
  have := Subtype.connectedSpace hD
  have hcapPre : ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      IsPreconnected {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ w ∧ 0 < τ * G x} ∧
      HasEulerChar ↥{x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ w ∧ 0 < τ * G x} 1 ∧
      IsCompact {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ w ∧ 0 < τ * G x} := by
    intro τ hτ
    obtain ⟨⟨eP⟩, ⟨eM⟩⟩ := And.intro S.capPlus S.capMinus
    obtain ⟨e⟩ : Nonempty (↥{x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ w ∧ 0 < τ * G x} ≃ₜ D) := by
      rcases hτ with rfl | rfl
      · exact ⟨(Homeomorph.setCongr (Set.ext fun x => by simp [w])).trans eP⟩
      · exact ⟨(Homeomorph.setCongr (Set.ext fun x => by simp [w])).trans eM⟩
    have := isCompact_iff_compactSpace.1 hDc
    exact ⟨isPreconnected_iff_preconnectedSpace.2
        (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous),
      hχ.of_homeomorph e.symm, isCompact_iff_compactSpace.2 e.symm.compactSpace⟩
  have hcapQ : ∀ {y : M}, y ∈ S.zone → S.newFun y = 0 → f₁ y = 1 := fun hz h1 =>
    (hF.newSheet_eq_one_iff S (S.zone_subset hz)).2 h1
  have hinK : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ y ∈ K,
      y ∈ {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ w ∧ 0 < τ * G x} →
      {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ w ∧ 0 < τ * G x} ⊆ K := fun τ hτ y hy hy' => by
    rw [show K = connectedComponentIn {x | f₁ x = 1} y from connectedComponentIn_eq hy]
    exact (hcapPre τ hτ).1.subset_connectedComponentIn hy' fun z hz => hcapQ hz.1 hz.2.1
  have hsplit : ∀ y ∈ S.zone, S.newFun y = 0 → 0 < (1 : ℝ) * G y ∨ 0 < (-1 : ℝ) * G y :=
    fun y hz h1 => by
      rcases lt_or_gt_of_ne (fun e => S.ne_zero y (S.zone_subset hz) e h1) with hlt | hgt
      · right; linarith
      · left; linarith
  obtain ⟨y, hyK, hyz, hy0, hyw⟩ := hF.exists_mem_caps S hc hne hx₀
  obtain ⟨τ, hτ, hτy⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * G y := (hsplit y hyz hy0).elim
    (fun hh => ⟨1, Or.inl rfl, hh⟩) fun hh => ⟨-1, Or.inr rfl, hh⟩
  set P := {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ w ∧ 0 < τ * G x}
  have hPK : P ⊆ K := hinK τ hτ y hyK ⟨hyz, hy0, hyw, hτy⟩
  have hττ : τ * τ = 1 := by rcases hτ with e | e <;> rw [e] <;> norm_num
  have habsτ : ∀ t : ℝ, 0 < τ * t → |t| = τ * t := fun t ht' => by
    rcases hτ with e | e <;> rw [e] at ht' ⊢
    · rw [abs_of_pos (by linarith), one_mul]
    · rw [abs_of_neg (by linarith), neg_one_mul]
  have hsubτ : ∀ z ∈ K, z ∈ S.zone → S.newFun z = 0 → |G z| ≤ w → 0 < τ * G z := by
    intro z hzK hz hz0 hzw
    by_contra hneg
    have hneg' : 0 < -τ * G z := by
      have : τ * G z ≠ 0 := mul_ne_zero (by intro e; simp [e] at hττ)
        fun e => S.ne_zero z (S.zone_subset hz) e hz0
      rw [neg_mul, neg_pos]
      exact lt_of_le_of_ne (not_lt.1 hneg) this
    have hother := hinK (-τ) (by rcases hτ with e | e <;> rw [e] <;> norm_num) z hzK
      ⟨hz, hz0, hzw, hneg'⟩
    -- both caps: the component is everything
    have hall : K = {x | f₁ x = 1} := by
      refine Subset.antisymm (connectedComponentIn_subset _ _) fun x hx => ?_
      obtain ⟨z', hz'K, hz'z, hz'0, hz'w⟩ := hF.exists_mem_caps S hc hne hx
      have hz'' : z' ∈ K := by
        rcases hsplit z' hz'z hz'0 with e | e <;> rcases hτ with t | t <;> subst t
        · exact hPK ⟨hz'z, hz'0, hz'w, e⟩
        · exact hother ⟨hz'z, hz'0, hz'w, by simpa using e⟩
        · exact hother ⟨hz'z, hz'0, hz'w, by simpa using e⟩
        · exact hPK ⟨hz'z, hz'0, hz'w, e⟩
      rw [show K = connectedComponentIn {x | f₁ x = 1} x from
        (connectedComponentIn_eq hz'').trans (connectedComponentIn_eq hz'K).symm]
      exact mem_connectedComponentIn hx
    rw [hall] at hK2
    have := hK2.eulerCharacteristic_eq.symm.trans hχ1.eulerCharacteristic_eq
    omega
  set core : Set M := {x | x ∈ S.zone ∧ |G x| < w}
  set A₀ := K \ core
  have hA₀T : A₀ ⊆ {x | f x = 1} := fun z hz =>
    (hF.newSheet_eq_one_iff_of_notMem S hz.2).1 (hKf _ hz.1)
  have hA₀c : IsClosed A₀ := hKc.sdiff (S.isOpen_zone.inter
    (isOpen_lt hG.continuous.abs continuous_const))
  have hsw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => τ * G z - w :=
    (contMDiff_const.mul hG).sub contMDiff_const
  have htrw : ∀ (F : M → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F → ∀ z, τ * G z = w →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y ^ 2 - w ^ 2, F y)) z) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (τ * G y - w, F y)) z) := by
    intro F hFs z hz hs q
    set q1 := (show ℝ × ℝ from q).1
    obtain ⟨v, hv⟩ := hs ((2 * w * q1, (show ℝ × ℝ from q).2) : ℝ × ℝ)
    have hGd := ((hG z).mdifferentiableAt hd0).hasMFDerivAt
    have hs2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => G y ^ 2 - w ^ 2) z _ :=
      ((hGd.mul hGd).sub (hasMFDerivAt_const (w ^ 2) z)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [sq])
    have hl : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => τ * G y - w) z _ :=
      ((hasMFDerivAt_const τ z).mul hGd).sub (hasMFDerivAt_const w z)
    have h1 := (mfderiv_pair_apply hs2.mdifferentiableAt
      ((hFs z).mdifferentiableAt hd0) v).symm.trans hv
    refine ⟨v, (mfderiv_pair_apply hl.mdifferentiableAt ((hFs z).mdifferentiableAt hd0) v).trans
      (Prod.ext ?_ (congrArg Prod.snd h1 :))⟩
    rw [hl.mfderiv]
    have h2 := congrArg Prod.fst h1
    rw [hs2.mfderiv] at h2
    set d := (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G z v)
    have h2' : G z * d + G z * d - 0 = 2 * w * q1 := h2
    show τ * d + G z * 0 - 0 = q1
    have hw' : G z = τ * w := by
      calc G z = τ * τ * G z := by rw [hττ, one_mul]
        _ = τ * (τ * G z) := by ring
        _ = τ * w := by rw [hz]
    rw [hw'] at h2'
    exact mul_left_cancel₀ hw.ne' (by linarith [show τ * w * d = w * (τ * d) by ring])
  -- the part of the sphere off the zone
  have hχA : HasEulerChar A₀ 1 := by
    obtain ⟨s, hs, hsp⟩ := hF.exists_separator S
    obtain ⟨k', hk', -⟩ := hf₁.exists_isLevelPart hs fun z hz hz0 =>
      ((hsp z (Or.inr hz)).2.2 hz0).2 hz
    have hAe : A₀ = ({x | f₁ x = 1} ∩ {x | 0 ≤ s x}) ∩ W := by
      ext z
      exact ⟨fun hz => ⟨⟨connectedComponentIn_subset _ _ hz.1,
          (hsp z (Or.inr (hKf _ hz.1))).2.1.2 hz.2⟩,
          (hKW.subset hz.1).2⟩,
        fun hz => ⟨hKW.symm.subset ⟨hz.1.1, hz.2⟩, (hsp z (Or.inr hz.1.1)).2.1.1 hz.1.2⟩⟩
    have hlp := hk'.restrict hA₀c hW hAe
    obtain ⟨-, χA, hA, -⟩ := exists_hasEulerChar_levelPart hN hlp.isCompactSide hlp.contMDiff
      hlp.isOpen hlp.eq hlp.isCompact hlp.regular hlp.transverse
    have hsplitK : IsLevelSplit K P A₀ ((S.zone ∩ {z | 0 < τ * G z}) ∩ W) S.newFun
        (fun z => τ * G z - w) := by
      refine ⟨(S.isOpen_zone.inter (isOpen_lt continuous_const
        (continuous_const.mul hG.continuous))).inter hW, S.contMDiff, hsw,
        hf₁.isCompact_sheet.of_isClosed_subset hKc (connectedComponentIn_subset _ _),
        (hcapPre τ hτ).2.2.isClosed, hA₀c, ?_, fun z hz => ?_, fun z hz => ?_,
        fun z hz hzK => ?_, fun z hz hzK => ?_, fun z hz => ?_⟩
      · refine Subset.antisymm (union_subset hPK sdiff_subset) fun z hz => ?_
        by_cases hzc : z ∈ core
        · have hz0 := (hF.newSheet_eq_one_iff S (S.zone_subset hzc.1)).1
            (hKf _ hz)
          exact Or.inl ⟨hzc.1, hz0, hzc.2.le, hsubτ z hz hzc.1 hz0 hzc.2.le⟩
        · exact Or.inr ⟨hz, hzc⟩
      · exact ⟨⟨hz.1.1, hz.1.2.2.2⟩, (hKW.subset hz.2.1).2⟩
      · refine ⟨fun hzK => (hF.newSheet_eq_one_iff S (S.zone_subset hz.1.1)).1
          (hKf _ hzK), fun hz0 => hKW.symm.subset
            ⟨hcapQ hz.1.1 hz0, hz.2⟩⟩
      · have hz0 := (hF.newSheet_eq_one_iff S (S.zone_subset hz.1.1)).1
          (hKf _ hzK)
        refine ⟨fun hP => ?_, fun hle => ⟨hz.1.1, hz0, ?_, hz.1.2⟩⟩
        · linarith [hP.2.2.1, habsτ _ hz.1.2]
        · linarith [habsτ _ hz.1.2]
      · refine ⟨fun hA' => ?_, fun hle => ⟨hzK, fun hc => ?_⟩⟩
        · have := not_lt.1 fun hlt => hA'.2 ⟨hz.1.1, hlt⟩
          linarith [habsτ _ hz.1.2]
        · linarith [hc.2, habsτ _ hz.1.2]
      · obtain ⟨⟨hzz, hz0, hzw, hzp⟩, -, hzc⟩ := hz
        have heq : |G z| = w := le_antisymm hzw (not_lt.1 fun hlt => hzc ⟨hzz, hlt⟩)
        exact htrw _ S.contMDiff z (by rw [← habsτ _ hzp, heq])
          (S.transverse z hzz heq (Or.inr hz0)).2
    have := (hsplitK.hasEulerChar (hcapPre τ hτ).2.1 hA).eulerCharacteristic_eq.symm.trans
      hK2.eulerCharacteristic_eq
    rwa [show (1 : ℤ) = χA by omega]
  set C : Set M := {z | z ∈ S.zone ∧ H z = 0 ∧ |G z| ≤ w ∧ 0 ≤ τ * G z}
  have hC0 : HasEulerChar C 0 := by
    rcases hτ with e | e
    · have hCe : C = {x | x ∈ S.zone ∧ H x = 0 ∧ G x ∈ Icc 0 w} := by
        ext z
        simp only [C, e, one_mul, mem_ofPred_eq, mem_Icc, abs_le]
        exact ⟨fun hh => ⟨hh.1, hh.2.1, hh.2.2.2, hh.2.2.1.2⟩,
          fun hh => ⟨hh.1, hh.2.1, ⟨by linarith [hh.2.2.1], hh.2.2.2⟩, hh.2.2.1⟩⟩
      rw [hCe]
      exact S.hasEulerChar_collar 0 w (by linarith) hw.le le_rfl
    · have hCe : C = {x | x ∈ S.zone ∧ H x = 0 ∧ G x ∈ Icc (-w) 0} := by
        ext z
        simp only [C, e, neg_one_mul, mem_ofPred_eq, mem_Icc, abs_le]
        exact ⟨fun hh => ⟨hh.1, hh.2.1, hh.2.2.1.1, by linarith [hh.2.2.2]⟩, fun hh =>
          ⟨hh.1, hh.2.1, ⟨hh.2.2.1, by linarith [hh.2.2.2]⟩, by linarith [hh.2.2.2]⟩⟩
      rw [hCe]
      exact S.hasEulerChar_collar (-w) 0 le_rfl (by linarith) hw.le
  have hCc : IsClosed C := by
    have := S.isCompact_collar.isClosed.inter (isClosed_le (continuous_const (y := (0 : ℝ)))
      ((continuous_const (y := τ)).mul hG.continuous))
    convert this using 1
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, hz.2.1, hz.2.2.1⟩, hz.2.2.2⟩,
      fun hz => ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2⟩⟩
  have hzT : ∀ z ∈ S.zone, H z = 0 → f z = 1 := fun z hz hz0 =>
    (hF.eq_one_iff (S.zone_subset hz)).2 hz0
  have hCT : C ⊆ {x | f x = 1} := fun z hz => hzT z hz.1 hz.2.1
  have hXT : A₀ ∪ C ⊆ {x | f x = 1} := union_subset hA₀T hCT
  have hXc : IsCompact (A₀ ∪ C) :=
    hcirc₀.isCompact_sheet.of_isClosed_subset (hA₀c.union hCc) hXT
  have hedge : ∀ z ∈ A₀, z ∈ S.zone → |G z| ≤ w → τ * G z = w := fun z hz hzz hzw => by
    have heq : |G z| = w := le_antisymm hzw (not_lt.1 fun hlt => hz.2 ⟨hzz, hlt⟩)
    have hz0 := (hF.newSheet_eq_one_iff S (S.zone_subset hzz)).1
      (hKf _ hz.1)
    rw [← habsτ _ (hsubτ z hz.1 hzz hz0 hzw), heq]
  have hCW : ∀ z ∈ C, τ * G z = w → z ∈ W := fun z hz hzw => by
    have hpos : 0 < τ * G z := by rw [hzw]; exact hw
    have hnc : ¬ (z ∈ S.zone ∧ |G z| < w) := fun hh => by linarith [hh.2, habsτ _ hpos]
    exact (hKW.subset (hPK
      ⟨hz.1, (S.eq_zero_iff z hnc).2 hz.2.1, hz.2.2.1, hpos⟩)).2
  have hχX : HasEulerChar ↥(A₀ ∪ C) 1 := by
    have hs : IsLevelSplit (A₀ ∪ C) C A₀
        ((S.zone ∩ {z | 0 < τ * G z}) ∩ (W ∪ {z | |G z| < w})) H (fun z => τ * G z - w) := by
      refine ⟨(S.isOpen_zone.inter (isOpen_lt continuous_const
        (continuous_const.mul hG.continuous))).inter
          (hW.union (isOpen_lt hG.continuous.abs continuous_const)), hH, hsw, hXc, hCc, hA₀c,
        union_comm _ _, fun z hz => ?_, fun z hz => ?_, fun z hz hzX => ?_, fun z hz hzX => ?_,
        fun z hz => ?_⟩
      · have hzw := hedge z hz.2 hz.1.1 hz.1.2.2.1
        exact ⟨⟨hz.1.1, show 0 < τ * G z by rw [hzw]; exact hw⟩, Or.inl (hKW.subset hz.2.1).2⟩
      · refine ⟨fun hzX => (hF.eq_one_iff (S.zone_subset hz.1.1)).1 (hXT hzX), fun hz0 => ?_⟩
        by_cases hzw : |G z| < w
        · exact Or.inr ⟨hz.1.1, hz0, hzw.le, hz.1.2.le⟩
        · refine Or.inl ⟨hKW.symm.subset ⟨?_, hz.2.resolve_right hzw⟩, fun hh => hzw hh.2⟩
          exact (hF.newSheet_eq_one_iff_of_notMem S fun hh => hzw hh.2).2 (hzT z hz.1.1 hz0)
      · refine ⟨fun hzC => ?_, fun hle => ⟨hz.1.1,
          (hF.eq_one_iff (S.zone_subset hz.1.1)).1 (hXT hzX), ?_, hz.1.2.le⟩⟩
        · linarith [hzC.2.2.1, habsτ _ hz.1.2]
        · linarith [habsτ _ hz.1.2]
      · refine ⟨fun hA' => ?_, fun hle => hzX.elim id fun hzC => ?_⟩
        · have := not_lt.1 fun hlt => hA'.2 ⟨hz.1.1, hlt⟩
          linarith [habsτ _ hz.1.2]
        · have hwz : τ * G z = w := by linarith [hzC.2.2.1, habsτ _ hz.1.2]
          have hnc : ¬ (z ∈ S.zone ∧ |G z| < w) := fun hh => by linarith [hh.2, habsτ _ hz.1.2]
          have hzP : z ∈ P :=
            ⟨hz.1.1, (S.eq_zero_iff z hnc).2 hzC.2.1, hzC.2.2.1, hz.1.2⟩
          exact ⟨hPK hzP, hnc⟩
      · have hzw := hedge z hz.2 hz.1.1 hz.1.2.2.1
        have hpos : 0 < τ * G z := by rw [hzw]; exact hw
        exact htrw H hH z hzw
          (S.transverse z hz.1.1 (by rw [habsτ _ hpos, hzw]) (Or.inl hz.1.2.1)).1
    simpa using hs.hasEulerChar hC0 hχA
  -- the pieces
  set s₀ : M → ℝ := fun z => τ * s z
  have hs₀m : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀ := contMDiff_const.mul hs
  have hs₀c : Continuous s₀ := hs₀m.continuous
  have hpieces : EulerNonpos ({x | f x = 1} ∩ {z | s₀ z ≤ 0}) ∧
      EulerNonpos ({x | f x = 1} ∩ {z | 0 ≤ s₀ z}) := by
    rcases hτ with e | e <;> simp only [s₀, e, one_mul, neg_one_mul, neg_nonpos, neg_nonneg]
    exacts [⟨hp.2, hp.1⟩, hp]
  set Col : Set M := {z | z ∈ S.zone ∧ H z = 0 ∧ |G z| ≤ w}
  have hsin : ∀ z ∈ S.zone, f z = 1 →
      (0 ≤ s₀ z ↔ 0 ≤ τ * G z) ∧ (0 < τ * G z → 0 < s₀ z) := by
    intro z hz hz1
    obtain ⟨h1, h2⟩ := hsign z (S.zone_subset hz) hz1
    rcases hτ with e | e <;> simp only [s₀, e, one_mul, neg_one_mul, neg_nonneg, neg_pos]
    · exact ⟨⟨fun h => not_lt.1 fun h' => h.not_gt (h2.2 h'),
        fun h => not_lt.1 fun h' => h.not_gt (h2.1 h')⟩, h1.2⟩
    · exact ⟨⟨fun h => not_lt.1 fun h' => h.not_gt (h1.2 h'),
        fun h => not_lt.1 fun h' => h.not_gt (h1.1 h')⟩, h2.2⟩
  have hcoreT : ∀ z, f z = 1 → z ∈ core → z ∈ Col := fun z hz hzc =>
    ⟨hzc.1, (hF.eq_one_iff (S.zone_subset hzc.1)).1 hz, hzc.2.le⟩
  have hAW₀ : ∀ z ∈ W, f z = 1 → z ∉ core → z ∈ A₀ := fun z hzW hz hzc =>
    ⟨hKW.symm.subset ⟨(hF.newSheet_eq_one_iff_of_notMem S hzc).2 hz, hzW⟩, hzc⟩
  have hColc : IsClosed Col := S.isCompact_collar.isClosed
  set A' := A₀ ∩ {z | s₀ z ≤ 0}
  set B' := (A₀ ∪ C) ∩ {z | 0 ≤ s₀ z}
  have hA'n : EulerNonpos A' := hpieces.1.of_relOpen (hW.sdiff hColc) <| by
    ext z
    constructor
    · rintro ⟨hzA, hzs⟩
      refine ⟨⟨hA₀T hzA, hzs⟩, (hKW.subset hzA.1).2, fun hzC => ?_⟩
      have hzw := hedge z hzA hzC.1 hzC.2.2
      have hgt := (hsin z hzC.1 (hA₀T hzA)).2 (by rw [hzw]; exact hw)
      exact absurd hzs (not_le.2 hgt)
    · rintro ⟨⟨hz, hzs⟩, hzW, hzC⟩
      exact ⟨hAW₀ z hzW hz fun hc => hzC (hcoreT z hz hc), hzs⟩
  have hB'n : EulerNonpos B' := hpieces.2.of_relOpen
    (((hW.sdiff hColc).union (S.isOpen_zone.inter (isOpen_lt hG.continuous.abs
      (continuous_const (y := w))))).union ((hW.inter S.isOpen_zone).inter
        (isOpen_lt (continuous_const (y := (0 : ℝ))) ((continuous_const (y := τ)).mul
          hG.continuous)))) <| by
    ext z
    constructor
    · rintro ⟨hzX, hzs⟩
      refine ⟨⟨hXT hzX, hzs⟩, ?_⟩
      by_cases hzC : z ∈ Col
      · by_cases hlt : |G z| < w
        · exact Or.inl (Or.inr ⟨hzC.1, hlt⟩)
        · have h' : 0 ≤ τ * G z := (hsin z hzC.1 (hXT hzX)).1.1 hzs
          have h'' : 0 < τ * G z := lt_of_le_of_ne h' fun e => hlt (by
            rw [(mul_eq_zero.1 e.symm).resolve_left (by intro e'; simp [e'] at hττ), abs_zero]
            exact hw)
          refine Or.inr ⟨⟨?_, hzC.1⟩, h''⟩
          exact hCW z ⟨hzC.1, hzC.2.1, hzC.2.2, h'⟩
            (by linarith [habsτ _ h'', not_lt.1 hlt, hzC.2.2])
      · rcases hzX with hzA | hzC'
        · exact Or.inl (Or.inl ⟨(hKW.subset hzA.1).2, hzC⟩)
        · exact absurd ⟨hzC'.1, hzC'.2.1, hzC'.2.2.1⟩ hzC
    · rintro ⟨⟨hz, hzs⟩, (⟨hzW, hzC⟩ | ⟨hzz, hzw⟩) | ⟨⟨hzW, hzz⟩, hzp⟩⟩
      · exact ⟨Or.inl (hAW₀ z hzW hz fun hc => hzC (hcoreT z hz hc)), hzs⟩
      · exact ⟨Or.inr ⟨hzz, (hF.eq_one_iff (S.zone_subset hzz)).1 hz, le_of_lt hzw,
          (hsin z hzz hz).1.1 hzs⟩, hzs⟩
      · refine ⟨?_, hzs⟩
        by_cases hzw : |G z| < w
        · exact Or.inr ⟨hzz, (hF.eq_one_iff (S.zone_subset hzz)).1 hz, hzw.le, le_of_lt hzp⟩
        · exact Or.inl (hAW₀ z hzW hz fun hc => hzw hc.2)
  have hfre : IsOpen {z | 0 < (f z).re} := isOpen_lt continuous_const
    (Complex.continuous_re.comp hcirc₀.contMDiff.continuous)
  have hsplit' : IsLevelSplit (A₀ ∪ C) A' B' ((W \ Col) ∩ {z | 0 < (f z).re})
      (fun z => (f z).im) s₀ := by
    refine ⟨(hW.sdiff hColc).inter hfre, hcirc₀.contMDiff_im, hs₀m, hXc,
      hA₀c.inter (isClosed_le hs₀c continuous_const),
      (hA₀c.union hCc).inter (isClosed_le continuous_const hs₀c), ?_, fun z hz => ?_,
      fun z hz => ?_, fun z hz hzX => ?_, fun z hz hzX => ?_, fun z hz => ?_⟩
    · refine Subset.antisymm (union_subset (inter_subset_left.trans subset_union_left)
        inter_subset_left) fun z hz => ?_
      by_cases hzs : 0 ≤ s₀ z
      · exact Or.inr ⟨hz, hzs⟩
      · rcases hz with hzA | hzC
        · exact Or.inl ⟨hzA, (not_le.1 hzs).le⟩
        · exact absurd ((hsin z hzC.1 (hCT hzC)).1.2 hzC.2.2.2) hzs
    · have hs0 : s₀ z = 0 := le_antisymm hz.1.2 hz.2.2
      refine ⟨⟨(hKW.subset hz.1.1.1).2, fun hzC => ?_⟩,
        show 0 < (f z).re by rw [show f z = 1 from hA₀T hz.1.1]; exact one_pos⟩
      have hzw := hedge z hz.1.1 hzC.1 hzC.2.2
      linarith [(hsin z hzC.1 (hA₀T hz.1.1)).2 (by rw [hzw]; exact hw)]
    · refine ⟨fun hzX => by simp [show f z = 1 from hXT hzX], fun hz0 => ?_⟩
      have hz1 := eq_one_of_im_eq_zero (hcirc₀.norm_eq_one z) hz.2 hz0
      exact Or.inl (hAW₀ z hz.1.1 hz1 fun hc => hz.1.2 (hcoreT z hz1 hc))
    · refine ⟨fun hA' => hA'.2, fun hle => ⟨hzX.resolve_right fun hzC => ?_, hle⟩⟩
      exact hz.1.2 ⟨hzC.1, hzC.2.1, hzC.2.2.1⟩
    · exact ⟨fun hB' => hB'.2, fun hle => ⟨hzX, hle⟩⟩
    · have hs0 : s z = 0 :=
        (mul_eq_zero.1 (show τ * s z = 0 from le_antisymm hz.1.2 hz.2.2)).resolve_left
          (by intro e; simp [e] at hττ)
      have him := hcirc₀.contMDiff_im.mdifferentiableAt (x := z) hd0
      exact surjective_mfderiv_swap_pair (hs₀m.mdifferentiableAt hd0) him
        (surjective_mfderiv_pair_comp him (hs.mdifferentiableAt hd0) (htr z (hA₀T hz.1.1) hs0)
          (g := fun t => τ * t) ((hasDerivAt_id _).const_mul τ) (by intro e; simp_all))
  obtain ⟨χX, hX, hX0⟩ := (EulerNonpos.of_isLevelSplit hsplit' hA'n hB'n).exists_hasEulerChar
    hXc.isClosed
  have := hX.eulerCharacteristic_eq.symm.trans hχX.eulerCharacteristic_eq
  omega

end Canon.Sutured

end
