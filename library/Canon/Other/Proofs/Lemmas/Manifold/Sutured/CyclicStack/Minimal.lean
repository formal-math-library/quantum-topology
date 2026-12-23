import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CappedSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CrossingTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Sheet

/-!
# The crossing sheet of least genus and fewest crossings

Among the sheets in a class that cross a given one take one of least genus and then one with the
fewest crossing curves. No piece of the given sheet cut along it is a disc: surgery along such a
piece gives a sheet of no larger genus with fewer curves.

## Main results

* `Canon.Sutured.exists_crossingTurn_piecesNonpos`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A proper clopen part of a set with finitely many components has fewer. -/
theorem natCard_connectedComponents_lt {M : Type} [TopologicalSpace M] {X Y O : Set M}
    (hO : IsOpen O) (hY : Y = X ∩ O) (hc : IsClosed Y) (hne : Y ≠ X)
    [Finite (ConnectedComponents X)] :
    Nat.card (ConnectedComponents Y) < Nat.card (ConnectedComponents X) := by
  have hYX : Y ⊆ X := hY ▸ inter_subset_left
  let i : Y → X := inclusion hYX
  have hi : Continuous i := continuous_inclusion hYX
  have hclop : IsClopen (Subtype.val ⁻¹' Y : Set X) :=
    ⟨hc.preimage continuous_subtype_val, isOpen_induced_iff.2 ⟨O, hO, Set.ext fun x =>
      ⟨fun hx => hY ▸ ⟨x.2, hx⟩, fun hx => (hY ▸ hx :).2⟩⟩⟩
  have hinj : Injective hi.connectedComponentsMap := by
    intro a b hab
    obtain ⟨y₁, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y₂, rfl⟩ := ConnectedComponents.surjective_coe b
    have hmem : i y₁ ∈ connectedComponent (i y₂) := ConnectedComponents.coe_eq_coe'.1 hab
    have hsub : connectedComponent (i y₂) ⊆ range i := fun x hx =>
      ⟨⟨x.1, hclop.connectedComponent_subset (x := i y₂) y₂.2 hx⟩, rfl⟩
    refine ConnectedComponents.coe_eq_coe'.2
      (IsPreconnected.subset_connectedComponent ?_ (x := y₂) (s := i ⁻¹' connectedComponent (i y₂))
        mem_connectedComponent hmem)
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [show Subtype.val '' (i ⁻¹' connectedComponent (i y₂)) =
      Subtype.val '' connectedComponent (i y₂) from ?_]
    · exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨i y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨y', rfl⟩ := hsub hy
        exact ⟨y', hy, rfl⟩
  refine lt_of_le_of_ne (Nat.card_le_card_of_injective _ hinj) fun he => hne ?_
  have hsurj := ((Nat.bijective_iff_injective_and_card _).2 ⟨hinj, he⟩).2
  refine Subset.antisymm hYX fun x hx => ?_
  obtain ⟨a, ha⟩ := hsurj (ConnectedComponents.mk ⟨x, hx⟩)
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a
  exact hclop.connectedComponent_subset (x := i y) y.2
    (ConnectedComponents.coe_eq_coe'.1 ha.symm)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Turns add up. -/
theorem turn_turn (φ : M → ℂ) (u v : M → ℝ) : turn (turn φ u) v = turn φ (u + v) := by
  funext x
  show φ x * (Circle.exp (2 * π * u x) : ℂ) * (Circle.exp (2 * π * v x) : ℂ) = _
  rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, ← mul_add]
  rfl

omit [T2Space M] in
/-- The crossing curves are finitely many. -/
theorem Crosses.finite_components {φ f : M → ℂ} (hφ : IsCircleSheet φ) (hf : IsCircleSheet f)
    (h : Crosses φ f) : Finite (ConnectedComponents ↥({x | φ x = 1} ∩ {x | f x = 1})) := by
  have hc : IsCompact ({x | φ x = 1} ∩ {x | f x = 1}) :=
    hφ.isCompact_sheet.inter_right hf.isClosed_sheet
  have := isCompact_iff_compactSpace.1 hc
  have hre : ∀ {g : M → ℂ}, IsCircleSheet g → IsOpen {x | 0 < (g x).re} := fun hg =>
    isOpen_lt continuous_const (Complex.continuous_re.comp hg.contMDiff.continuous)
  have := (hasArcs_level_pair (hφ.contMDiff_im.prodMk_space hf.contMDiff_im)
    ((hre hφ).inter (hre hf)) (C := {x | φ x = 1} ∩ {x | f x = 1})
    (Set.ext fun x => ⟨fun ⟨(h1 : φ x = 1), (h2 : f x = 1)⟩ =>
      ⟨⟨by simp [h1], by simp [h2]⟩, Prod.ext (by simp [h1]) (by simp [h2])⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨eq_one_of_im_eq_zero (hφ.norm_eq_one x) h1 (congrArg Prod.fst h3),
        eq_one_of_im_eq_zero (hf.norm_eq_one x) h2 (congrArg Prod.snd h3)⟩⟩)
    fun x hx => h x hx.1 hx.2).locallyConnectedSpace
  exact finite_of_compact_of_discrete

/-- A connected part of a sheet has an Euler characteristic at most two. -/
theorem IsLevelPart.exists_hasEulerChar_le_two (hN : IsOrientableManifold 3 M) {L O : Set M}
    {h F : M → ℝ} (hL : IsLevelPart L O h F) (hc : IsConnected L) :
    ∃ χ, HasEulerChar L χ ∧ χ ≤ 2 := by
  obtain ⟨x, hx⟩ := hc.nonempty
  have : PreconnectedSpace L := Subtype.preconnectedSpace hc.isPreconnected
  obtain ⟨χ, hχ, h2, -⟩ := exists_hasEulerChar_component_levelPart hN hL.isCompactSide
    hL.contMDiff hL.isOpen hL.eq hL.isCompact hL.regular hL.transverse ⟨x, hx⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hχ
  exact ⟨χ, hχ.of_homeomorph (Homeomorph.Set.univ L), h2⟩

variable [ConnectedSpace M] {K : Knot} {φ : M → ℂ}

/-- The sheet in the class with at most the given genus. -/
private def IsCandidate (φ : M → ℂ) (u : M → ℝ) (g : ℕ) : Prop :=
  IsCrossingTurn φ u ∧ IsConnected {x | turn φ u x = 1} ∧ ¬ HasLift (turn φ u) ∧
    HasEulerChar ↥{x | turn φ u x = 1} (2 - 2 * (g : ℤ))

/-- A disc among the pieces gives a sheet of smaller genus or of the same and fewer curves. -/
private theorem exists_smaller (hM : IsZeroSurgery K.1.sphereImage M)
    (hN : IsOrientableManifold 3 M) (hφ : IsCircleSheet φ)
    (hRne : {x | φ x = 1}.Nonempty) (hRns : IsConnected {x | φ x = 1}ᶜ) {u : M → ℝ} {g : ℕ}
    (hu : IsCandidate φ u g) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {D V : Set M} (hV : IsOpen V)
    (hDV : D = ({x | φ x = 1} ∩ {x | 0 ≤ σ * sin (π * u x)}) ∩ V) (hDc : IsCompact D)
    (hD : IsConnected D) (hne : (D ∩ {x | sin (π * u x) = 0}).Nonempty)
    (hpre : IsPreconnected (D ∩ {x | sin (π * u x) = 0})) (hχ : HasEulerChar D 1) :
    ∃ v g', IsCandidate φ v g' ∧ (g' < g ∨ g' ≤ g ∧
      Nat.card (ConnectedComponents ↥({x | φ x = 1} ∩ {x | turn φ v x = 1})) <
        Nat.card (ConnectedComponents ↥({x | φ x = 1} ∩ {x | turn φ u x = 1}))) := by
  obtain ⟨h, hQc, hl, hQχ⟩ := hu
  set R := {x | φ x = 1}
  set f := turn φ u
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hu0 := h.contMDiff.continuous
  obtain ⟨p, hpD, hp0⟩ := hne
  obtain ⟨j, hj⟩ := sin_eq_zero_iff.1 hp0
  have hup : u p = j := mul_left_cancel₀ pi_pos.ne' (by linarith)
  -- the turning function on the piece
  have hconst : ∀ x ∈ D, sin (π * u x) = 0 → u x = j := by
    intro x hx hx0
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hx0
    have hxk : u x = k := mul_left_cancel₀ pi_pos.ne' (by linarith)
    by_contra hne'
    have hoc := (hpre.image u hu0.continuousOn).ordConnected
    have hkj : k ≠ j := fun e => hne' (e ▸ hxk)
    have hmid : ∀ t ∈ Icc (min (k : ℝ) j) (max (k : ℝ) j), ∃ n : ℤ, t = n := fun t ht => by
      obtain ⟨y, hy, rfl⟩ : t ∈ u '' (D ∩ {x | sin (π * u x) = 0}) :=
        hoc.uIcc_subset ⟨x, ⟨hx, hx0⟩, hxk⟩ ⟨p, ⟨hpD, hp0⟩, hup⟩ ht
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hy.2
      exact ⟨n, mul_left_cancel₀ pi_pos.ne' (by linarith)⟩
    obtain ⟨n, hn⟩ := hmid ((min k j : ℤ) + 1 / 2) (by
      rw [Int.cast_min]
      refine ⟨by linarith, ?_⟩
      rcases lt_or_gt_of_ne hkj with hlt | hlt
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        linarith
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        linarith)
    have h1 : (2 * min k j + 1 : ℤ) = 2 * n := by
      have : ((2 * min k j + 1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast at hn ⊢; linarith
      exact_mod_cast this
    omega
  have hrange : ∀ x ∈ D, u x ∈ Ioo ((j : ℝ) - 1) (j + 1) := by
    intro x hx
    have hoc := (hD.isPreconnected.image u hu0.continuousOn).ordConnected
    by_contra hout
    have hcase : u x ≤ (j : ℝ) - 1 ∨ (j : ℝ) + 1 ≤ u x := by
      simp only [mem_Ioo, not_and_or, not_lt] at hout
      exact hout
    obtain ⟨m, hm, hmj⟩ : ∃ m : ℤ, (m : ℝ) ∈ uIcc (u x) (u p) ∧ m ≠ j := by
      rw [hup]
      rcases hcase with hc | hc
      · exact ⟨j - 1, mem_uIcc.2 (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩),
          by omega⟩
      · exact ⟨j + 1, mem_uIcc.2 (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩),
          by omega⟩
    obtain ⟨y, hy, hym⟩ := hoc.uIcc_subset ⟨x, hx, rfl⟩ ⟨p, hpD, rfl⟩ hm
    refine hmj (Int.cast_inj.1 (hym.symm.trans (hconst y hy ?_)))
    rw [hym, mul_comm, sin_int_mul_pi]
  set ε : ℝ := σ * (-1) ^ j
  have hj1 : ((-1 : ℝ) ^ j) = 1 ∨ ((-1 : ℝ) ^ j) = -1 := by
    rcases Int.even_or_odd j with he | ho
    · exact Or.inl he.neg_one_zpow
    · exact Or.inr ho.neg_one_zpow
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hσ with e | e <;> rcases hj1 with e' | e' <;> simp [ε, e, e']
  have hsin : ∀ t : ℝ, σ * sin (π * t) = sin (π * (ε * (t - j))) := fun t => by
    rw [show π * t = π * (t - j) + j * π by ring, sin_add_int_mul_pi, ← mul_assoc]
    rcases hε with e | e <;> rw [show σ * (-1) ^ j = ε from rfl, e] <;> simp [← sin_neg]
    ring_nf
  set G : M → ℝ := fun x => nearTurn (φ x)
  set H : M → ℝ := fun x => ε * (G x + u x - j)
  set U : Set M := V ∩ {x | 3 / 4 < (φ x).re} ∩ {x | H x ∈ Ioo (-1 : ℝ) 1}
  have hG := contMDiff_nearTurn hφ.contMDiff
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    contMDiff_const.mul (h.contMDiff_angle.sub contMDiff_const)
  have hU : IsOpen U := (hV.inter (isOpen_lt continuous_const
    (Complex.continuous_re.comp hφ.contMDiff.continuous))).inter
      (isOpen_Ioo.preimage hH.continuous)
  have hDU : D = {x | x ∈ U ∧ G x = 0 ∧ 0 ≤ H x} := by
    ext x
    refine ⟨fun hx => ?_, fun ⟨⟨⟨hxV, hxre⟩, hxH⟩, hx0, hxpos⟩ => ?_⟩
    · obtain ⟨⟨(hxR : φ x = 1), hxs⟩, hxV⟩ := hDV.subset hx
      obtain ⟨hxre, hx0⟩ := h.mem_sheet_iff.2 hxR
      have hxH : H x ∈ Ioo (-1 : ℝ) 1 := by
        have hr := hrange x hx
        show ε * (G x + u x - j) ∈ _
        rw [show G x = 0 from hx0, zero_add]
        rcases hε with e | e <;> rw [e] <;> constructor <;> linarith [hr.1, hr.2]
      refine ⟨⟨⟨hxV, hxre⟩, hxH⟩, hx0, le_of_not_gt fun hneg => ?_⟩
      have hxs' : 0 ≤ σ * sin (π * u x) := hxs
      rw [hsin, show ε * (u x - j) = H x by simp [H, G, show nearTurn (φ x) = 0 from hx0]] at hxs'
      nlinarith [sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos hneg)
        (by nlinarith [pi_pos, hxH.1])]
    · refine hDV.symm.subset ⟨⟨h.mem_sheet_iff.1 ⟨hxre, hx0⟩, ?_⟩, hxV⟩
      show 0 ≤ σ * sin (π * u x)
      rw [hsin, show ε * (u x - j) = H x by simp [H, G, show nearTurn (φ x) = 0 from hx0]]
      exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hxpos)
        (by nlinarith [pi_pos, hxH.2])
  have hDR : ∀ x ∈ D, φ x = 1 := fun x hx => (hDV.subset hx).1.1
  have hF : CapFrame f U G H D (1 / 2) ε := by
    refine ⟨h.isCircleSheet_turn, hU, hG, hH, hDc, hDU, ⟨by norm_num, by norm_num⟩, hε,
      fun x hx => hx.2, fun x hx => ?_⟩
    have hre : 1 / 4 ≤ (φ x).re := by linarith [show 3 / 4 < (φ x).re from hx.1.2]
    show turn φ u x = _
    rw [turn_eq_exp hφ.norm_eq_one hre]
    congr 1
    refine exp_two_pi_eq_iff.2 ⟨j, ?_⟩
    rcases hε with e | e <;> simp [H, G, e]
  obtain ⟨b⟩ := h.nonempty_band
  obtain ⟨S⟩ := nonempty_capSurgery hU hG hH hDc hDU
    (fun x hx => hφ.nearTurn_level.2 x (hDR x hx)) (fun x hx hx0 => by
      obtain ⟨hxre, hxG⟩ := h.mem_sheet_iff.2 (hDR x hx)
      obtain ⟨hxb, hxf⟩ := b.mem_band_zero hxre hxG
      have hfx : f x = 1 := (hF.eq_one_iff (hDU.subset hx).1).2 hx0
      have hxu : u x = j := by
        have h0 : ε * (G x + u x - j) = 0 := hx0
        rw [show G x = 0 from hxG, zero_add] at h0
        linarith [(mul_eq_zero.1 h0).resolve_left hF.ne_zero_sign]
      exact surjective_mfderiv_pair_comp ((hG x).mdifferentiableAt hd0)
        ((h.contMDiff_angle x).mdifferentiableAt hd0)
        (b.surjective_pair hxb (n := -j) (by
          rw [hxf]
          simp [show nearTurn (φ x) = 0 from hxG, hxu, b.margin_pos])
          ((hG x).mdifferentiableAt hd0) ((h.contMDiff_angle x).mdifferentiableAt hd0)
          (h.mfderiv_angle_ne_zero (by linarith [show 3 / 4 < (φ x).re from hxre]) hfx))
        (g := fun t => ε * (t - j)) (((hasDerivAt_id _).sub_const _).const_mul ε)
        (by simpa using hF.ne_zero_sign)) (by norm_num : (0 : ℝ) < 1 / 2)
  set v : M → ℝ := u + fun x => ε * (S.newFun x - H x)
  have hv : turn φ v = hF.newSheet S := (turn_turn φ u _).symm
  have hvsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v :=
    h.contMDiff.add (contMDiff_const.mul (S.contMDiff.sub hH))
  have hf' := hF.isCircleSheet_newSheet S
  have houtU : ∀ x, φ x = 1 → hF.newSheet S x = 1 → x ∉ U := fun x hxR hx hxU =>
    hF.newSheet_ne_one S hxU (h.mem_sheet_iff.2 hxR).2 hx
  have hcr : Crosses φ (hF.newSheet S) := fun x hxR hx => by
    have hxs : x ∉ S.support := fun hxs => houtU x hxR hx (S.support_subset hxs)
    have he := hF.eventuallyEq_newSheet S hxs
    rw [(show (fun y => ((φ y).im, (hF.newSheet S y).im)) =ᶠ[𝓝 x]
      fun y => ((φ y).im, (f y).im) from he.mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact h.crosses x hxR ((show hF.newSheet S x = f x from he.self_of_nhds).symm.trans hx)
  have hl' : ¬ HasLift (hF.newSheet S) := fun hl' => hl <| by
    rw [← hv] at hl'
    exact (hasLift_turn_iff hu0).2 ((hasLift_turn_iff hvsm.continuous).1 hl')
  obtain ⟨χ, hχf, -, hχ'⟩ := hF.exists_hasEulerChar S hN hχ
  have hχg : χ = 2 - 2 * (g : ℤ) :=
    hχf.eulerCharacteristic_eq.symm.trans hQχ.eulerCharacteristic_eq
  set Q' := {x | hF.newSheet S x = 1}
  by_cases hc' : IsConnected Q'
  · obtain ⟨g', -, hg'⟩ := hf'.exists_genus hN hc'
    have := hg'.eulerCharacteristic_eq.symm.trans hχ'.eulerCharacteristic_eq
    refine ⟨v, g', ⟨⟨hφ, hvsm, hv ▸ hf', hv ▸ hcr⟩, ?_, hv ▸ hl', ?_⟩, Or.inl (by omega)⟩
    · rw [hv]; exact hc'
    · rw [hv]; exact hg'
  obtain ⟨k, hk, -⟩ := hf'.exists_isLevelPart (s := fun _ => (1 : ℝ)) contMDiff_const
    fun _ _ h0 => absurd h0 one_ne_zero
  rw [show Q' ∩ {_x : M | (0 : ℝ) ≤ 1} = Q' by simp] at hk
  obtain ⟨⟨eP⟩, ⟨eM⟩⟩ := And.intro S.capPlus S.capMinus
  have := Subtype.connectedSpace hD
  obtain ⟨hPp, hMp⟩ :
      IsPreconnected {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width ∧ 0 < G x} ∧
      IsPreconnected {x | x ∈ S.zone ∧ S.newFun x = 0 ∧ |G x| ≤ S.width ∧ G x < 0} :=
    ⟨isPreconnected_iff_preconnectedSpace.2
      (eP.symm.surjective.denseRange.preconnectedSpace eP.symm.continuous),
    isPreconnected_iff_preconnectedSpace.2
      (eM.symm.surjective.denseRange.preconnectedSpace eM.symm.continuous)⟩
  set a := (eP.symm ⟨p, hpD⟩).1
  have haQ : ∀ {y : M}, y ∈ S.zone → S.newFun y = 0 → y ∈ Q' := fun hz h0 =>
    (hF.newSheet_eq_one_iff S (S.zone_subset hz)).2 h0
  have ha := (eP.symm ⟨p, hpD⟩).2
  have haQ' : a ∈ Q' := haQ ha.1 ha.2.1
  set m := (eM.symm ⟨p, hpD⟩).1
  have hm := (eM.symm ⟨p, hpD⟩).2
  have hmQ' : m ∈ Q' := haQ hm.1 hm.2.1
  obtain ⟨hAc, W, hW, hAW⟩ := hk.exists_isOpen_component haQ'
  set A := connectedComponentIn Q' a
  set B := Q' ∩ Wᶜ
  have hBc : IsClosed B := hf'.isClosed_sheet.inter hW.isClosed_compl
  have hdAB : Disjoint A B := disjoint_left.2 fun x hx hx' => hx'.2 (hAW.subset hx).2
  have huAB : A ∪ B = Q' := by
    ext x
    exact ⟨fun hx => hx.elim (fun h => connectedComponentIn_subset _ _ h) (·.1),
      fun hx => (em (x ∈ W)).imp (fun hW => hAW.symm.subset ⟨hx, hW⟩) fun hW => ⟨hx, hW⟩⟩
  have hBm : ∀ x ∈ B, connectedComponentIn Q' x = connectedComponentIn Q' m := by
    intro x hx
    obtain ⟨y, hy, hyz, hy0, hyw⟩ := hF.exists_mem_caps S hQc ⟨p, hpD, by
      show ε * (G p + u p - j) = 0
      rw [show G p = 0 from (h.mem_sheet_iff.2 (hDR p hpD)).2, hup]
      ring⟩ hx.1
    rcases (lt_or_gt_of_ne (fun h0 => S.ne_zero y (S.zone_subset hyz) h0 hy0)).symm with hy' | hy'
    · have hyA : y ∈ A := hPp.subset_connectedComponentIn ha
        (fun z hz => haQ hz.1 hz.2.1) ⟨hyz, hy0, hyw, hy'⟩
      refine absurd ?_ (disjoint_right.1 hdAB hx)
      rw [show A = connectedComponentIn Q' x from
        (connectedComponentIn_eq hyA).trans (connectedComponentIn_eq hy).symm]
      exact mem_connectedComponentIn hx.1
    · exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq
        (hMp.subset_connectedComponentIn hm (fun z hz => haQ hz.1 hz.2.1)
          ⟨hyz, hy0, hyw, hy'⟩)).symm
  have hBne : B.Nonempty := by
    by_contra! he
    rw [he, union_empty] at huAB
    exact hc' (huAB ▸ ⟨⟨a, mem_connectedComponentIn haQ'⟩, isPreconnected_connectedComponentIn⟩)
  obtain ⟨b₀, hb₀⟩ := hBne
  have hBC : B = connectedComponentIn Q' m := by
    refine Subset.antisymm (fun x hx => hBm x hx ▸ mem_connectedComponentIn hx.1) ?_
    rw [← hBm b₀ hb₀]
    intro x hx
    refine (huAB.symm.subset (connectedComponentIn_subset _ _ hx)).resolve_left fun hxA => ?_
    refine disjoint_right.1 hdAB hb₀ ?_
    rw [show A = connectedComponentIn Q' b₀ from
      (connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hx).symm]
    exact mem_connectedComponentIn hb₀.1
  obtain ⟨hBcl, W', hW', hBW⟩ := hk.exists_isOpen_component hmQ'
  rw [← hBC] at hBW
  have hAcon : IsConnected A :=
    ⟨⟨a, mem_connectedComponentIn haQ'⟩, isPreconnected_connectedComponentIn⟩
  have hBcon : IsConnected B :=
    hBC ▸ ⟨⟨m, mem_connectedComponentIn hmQ'⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨χA, hχA, hA2⟩ := (hk.restrict hAc hW hAW).exists_hasEulerChar_le_two hN hAcon
  obtain ⟨χB, hχB, hB2⟩ := (hk.restrict hBc hW' hBW).exists_hasEulerChar_le_two hN hBcon
  have hsum := IsLevelSplit.hasEulerChar_of_disjoint (hf'.isCompact_sheet.of_isClosed_subset hAc
    (connectedComponentIn_subset _ _)) (hf'.isCompact_sheet.inter_right hW.isClosed_compl) hdAB
      hχA hχB
  rw [huAB] at hsum
  have hsum' := hsum.eulerCharacteristic_eq.symm.trans hχ'.eulerCharacteristic_eq
  obtain ⟨f'', hf'', hl'', hor, hcr''⟩ :=
    hf'.exists_sheet_of_clopen hl' hAc hBc hdAB huAB
  obtain ⟨P, χP, W₀, hW₀, hPW, hPcl, hfP, hPcon, hχP, hle⟩ : ∃ (P : Set M) (χP : ℤ) (W₀ : Set M),
      IsOpen W₀ ∧ P = Q' ∩ W₀ ∧ IsClosed P ∧ {x | f'' x = 1} = P ∧ IsConnected P ∧
        HasEulerChar P χP ∧ χ ≤ χP := by
    rcases hor with e | e
    · exact ⟨A, χA, W, hW, hAW, hAc, e, hAcon, hχA, by omega⟩
    · exact ⟨B, χB, W', hW', hBW, hBc, e, hBcon, hχB, by omega⟩
  obtain ⟨w, hw, hwc, hweq, hwcr⟩ := IsCircleSheet.exists_turn_eq hM hφ hRne hRns hf'' hl''
    (hfP ▸ hPcon)
  rw [hfP] at hweq
  obtain ⟨g', -, hg'⟩ := hwc.exists_genus hN (hweq ▸ hPcon)
  refine ⟨w, g', ⟨⟨hφ, hw, hwc, hwcr (hcr'' φ hφ.contMDiff hcr)⟩, hweq ▸ hPcon, ?_, hg'⟩,
    Or.inr ⟨?_, ?_⟩⟩
  · exact fun hl => hl'' (by
      exact absurd ((hasLift_turn_iff hw.continuous).1 hl)
        (hφ.not_hasLift hRne hRns))
  · rw [hweq] at hg'
    have := hg'.eulerCharacteristic_eq.symm.trans hχP.eulerCharacteristic_eq
    omega
  have := h.crosses.finite_components hφ h.isCircleSheet_turn
  have hQU : ∀ x, φ x = 1 → x ∉ U → (hF.newSheet S x = 1 ↔ f x = 1) := fun x _ hx => by
    rw [hF.newSheet_eq_of_notMem S fun hs => hx (S.support_subset hs)]
  have hXD : ∀ x, φ x = 1 → f x = 1 → x ∈ U → x ∈ D ∩ {x | H x = 0} := fun x hxR hxf hxU => by
    have h0 := (hF.eq_one_iff hxU).1 hxf
    exact ⟨hDU.symm.subset ⟨hxU, (h.mem_sheet_iff.2 hxR).2, h0.ge⟩, h0⟩
  refine natCard_connectedComponents_lt (hW₀.sdiff
    (hDc.inter_right (isClosed_eq hH.continuous (continuous_const (y := (0 : ℝ))))).isClosed) ?_
    (hφ.isClosed_sheet.inter (isClosed_eq hwc.contMDiff.continuous continuous_const)) ?_
  · rw [hweq]
    ext x
    constructor
    · rintro ⟨hxR, hxP⟩
      obtain ⟨hxQ', hxW⟩ := hPW.subset hxP
      have hxU := houtU x hxR hxQ'
      exact ⟨⟨hxR, (hQU x hxR hxU).1 hxQ'⟩, hxW, fun hxD => hxU (hDU.subset hxD.1).1⟩
    · rintro ⟨⟨hxR, hxf⟩, hxW, hxD⟩
      have hxU : x ∉ U := fun hxU => hxD (hXD x hxR hxf hxU)
      exact ⟨hxR, hPW.symm.subset ⟨(hQU x hxR hxU).2 hxf, hxW⟩⟩
  · intro he
    have hpU : p ∈ U := (hDU.subset hpD).1
    have hpf : f p = 1 := (turn_eq_one_iff (hDR p hpD)).2 ⟨j, hup⟩
    have hpw := (he.symm.subset ⟨hDR p hpD, hpf⟩).2
    rw [hweq] at hpw
    exact houtU p (hDR p hpD) (hPW.subset hpw).1 hpU

/-- Some sheet of no larger genus crosses the given one without pieces of positive Euler
characteristic. -/
theorem exists_crossingTurn_piecesNonpos (hM : IsZeroSurgery K.1.sphereImage M)
    (hN : IsOrientableManifold 3 M) {h g : ℕ} (hh : 1 ≤ h) (hφ : IsCircleSheet φ)
    (hR : IsSurfaceOfType h 0 {x | φ x = 1}) (hRns : IsConnected {x | φ x = 1}ᶜ)
    {f : M → ℂ} (hf : IsCircleSheet f) (hl : ¬ HasLift f)
    (hQ : IsSurfaceOfType g 0 {x | f x = 1}) :
    ∃ u g', IsCrossingTurn φ u ∧ g' ≤ g ∧ IsConnected {x | turn φ u x = 1} ∧
      ¬ HasLift (turn φ u) ∧ HasEulerChar ↥{x | turn φ u x = 1} (2 - 2 * (g' : ℤ)) ∧
      PiecesNonpos φ u := by
  classical
  have hRc : IsConnected {x | φ x = 1} := isConnected_iff_connectedSpace.2 hR.connectedSpace
  have hQc : IsConnected {x | f x = 1} := isConnected_iff_connectedSpace.2 hQ.connectedSpace
  obtain ⟨h', hh', hRχ⟩ := hφ.exists_genus hN hRc
  obtain ⟨g₀, hg₀, hQχ⟩ := hf.exists_genus hN hQc
  obtain ⟨rfl, -⟩ := hR.unique hh'
  obtain ⟨rfl, -⟩ := hQ.unique hg₀
  -- a first candidate
  obtain ⟨u₀, hu₀, hf₀, he₀, -⟩ := IsCircleSheet.exists_turn_eq hM hφ hRc.nonempty hRns hf hl hQc
  obtain ⟨u₁, hu₁, hf₁, hc₁, ⟨e⟩⟩ := hφ.exists_crosses hu₀ hf₀
  have hlu : ∀ {w : M → ℝ}, Continuous w → ¬ HasLift (turn φ w) := fun hw hl' =>
    hφ.not_hasLift hRc.nonempty hRns ((hasLift_turn_iff hw).1 hl')
  have hcand : ∃ n u, IsCandidate φ u n ∧ n ≤ g := by
    refine ⟨g, u₁, ⟨⟨hφ, hu₁, hf₁, hc₁⟩, ?_, hlu hu₁.continuous, ?_⟩, le_rfl⟩
    · rw [isConnected_iff_connectedSpace]
      have : ConnectedSpace ↥{x | turn φ u₀ x = 1} := by rw [he₀]; exact hQ.connectedSpace
      exact e.symm.surjective.connectedSpace e.symm.continuous
    · exact (he₀ ▸ hQχ).of_homeomorph e.symm
  have hmin := Nat.find_spec hcand
  set g' := Nat.find hcand
  obtain ⟨u, hu, hle⟩ := hmin
  have hcount : ∃ n u, IsCandidate φ u g' ∧
      n = Nat.card (ConnectedComponents ↥({x | φ x = 1} ∩ {x | turn φ u x = 1})) := ⟨_, u, hu, rfl⟩
  obtain ⟨w, hw, hwn⟩ := Nat.find_spec hcount
  refine ⟨w, g', hw.1, hle, hw.2.1, hw.2.2.1, hw.2.2.2, fun σ hσ => ?_⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hws : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => σ * sin (π * w x) :=
    contMDiff_const.mul (contDiff_sin.contMDiff.comp (contMDiff_const.mul hw.1.contMDiff))
  have hz : ∀ x, σ * sin (π * w x) = 0 ↔ sin (π * w x) = 0 := fun x => by simp [hσ0]
  obtain ⟨k, hk, hks⟩ := hφ.exists_isLevelPart hws fun x hx hx0 => by
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 ((hz x).1 hx0)
    have hwx : w x = n := mul_left_cancel₀ pi_pos.ne' (by linarith)
    refine surjective_mfderiv_pair_comp (hφ.contMDiff_im.mdifferentiableAt (by simp))
      (hw.1.contMDiff.mdifferentiableAt (by simp))
      (hw.1.crosses.surjective_angle hφ.contMDiff hw.1.contMDiff hx hwx)
      (g := fun t => σ * sin (π * t)) (((hasDerivAt_id _).const_mul π).sin.const_mul σ) ?_
    simp only [id, hwx, mul_one]
    refine mul_ne_zero hσ0 (mul_ne_zero ?_ pi_pos.ne')
    rw [mul_comm, cos_int_mul_pi]
    exact zpow_ne_zero _ (by norm_num)
  rcases hk.eulerNonpos_or_exists_disc hN fun x hx hoff =>
      IsCircleSheet.isEmpty_homeomorph_sphere_of_piece hk hws.continuous hRc ⟨fun e => by
        have := (hRχ.of_homeomorph e).eulerCharacteristic_eq
        rw [eulerCharacteristic_sphere (EuclideanSpace ℝ (Fin 3)) (m := 1)
          finrank_euclideanSpace_fin] at this
        norm_num at this
        omega⟩ hx fun y hy h0 => hoff y hy
          ((hks y (connectedComponentIn_subset _ _ hy).1).trans h0) with hgood | hbad
  · exact hgood
  obtain ⟨D, V, hV, hDV, hDc, hD, hne, hpre, hχ⟩ := hbad
  have hedge : D ∩ {x | k x = 0} = D ∩ {x | sin (π * w x) = 0} := by
    ext x
    refine and_congr_right fun hx => ?_
    show k x = 0 ↔ _
    rw [hks x (hDV.subset hx).1.1]
    exact hz x
  rw [hedge] at hne hpre
  obtain ⟨v, n, hv, hlt⟩ :=
    exists_smaller hM hN hφ hRc.nonempty hRns hw hσ hV hDV hDc hD hne hpre hχ
  exfalso
  rcases hlt with hlt | ⟨hn, hlt⟩
  · exact Nat.find_min hcand hlt ⟨v, hv, hlt.le.trans hle⟩
  · rcases hn.lt_or_eq with hn | rfl
    · exact Nat.find_min hcand hn ⟨v, hv, hn.le.trans hle⟩
    · exact Nat.find_min hcount (hwn ▸ hlt) ⟨v, hv, rfl⟩

end Canon.Sutured

end
