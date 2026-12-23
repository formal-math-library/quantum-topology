/-
Two cuttings with ruled tails that agree near the coupons and at the feet have the same value.
-/
import Canon.Lemmas.RibbonGraph.Tail.NarrowDisjoint
import Canon.Lemmas.RibbonGraph.TailIndep.MixGeneric
import Canon.Lemmas.RibbonGraph.TailIndep.MoveFrame
import Canon.Lemmas.RibbonGraph.TailIndep.MoveOne
import Canon.Lemmas.RibbonGraph.TailIndep.NarrowCut

/-!
# Cuttings with ruled tails

Let `Z` and `Z'` be two cuttings of a ribbon diagram without annular ribbons with the coupons in
the same order, whose tails are ruled below a height, with the same half widths, depths and
shifts, and with the same charts, cores and rows near the coupons. They have the same value:
replacing the core and the rows of the ruled part of one tail of a cutting does not change the
value (`RibbonGraphB.Diagram.Cutting.val_eq_of_update_rule`).

The cores of `Z'` are translated, between the feet and the heights where the two cuttings
agree, by small generic vectors: the translated cores keep off the cores of the other coupons
of `Z`. The tails of `Z` are then replaced by the translated tails of `Z'` one coupon after the
other, through the mixed systems of tails with narrowed bands, and at the end the translations
are undone.

* `RibbonGraphB.exists_rule_heights`: the heights between which the tails are replaced.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear.core_ne`: the cores of two coupons, one of which
  has a leg, do not meet.
* `RibbonGraphB.Diagram.Cutting.exists_rule_val_eq`: replacing the cores and the rows of all the
  tails of a cutting, one coupon after the other.
* `RibbonGraphB.Diagram.Cutting.val_eq_of_isRuled`: the two cuttings have the same value.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- Heights for the replacement of the ruled parts of finitely many tails: for every index
`i`, heights `z₀ i < z₂ i` from `z₁ i` on and below the top `d i` of the ruled part, and common
positive heights `m < m'` below the `z₀ i` and the margins `μ i`. -/
theorem exists_rule_heights {ι : Type*} [Finite ι] {z₁ d μ : ι → ℝ} (hd : ∀ i, z₁ i < d i)
    (hd0 : ∀ i, 0 < d i) (hμ : ∀ i, 0 < μ i) :
    ∃ (m m' : ℝ) (z₀ z₂ : ι → ℝ), 0 < m ∧ m < m' ∧
      ∀ i, m' < z₀ i ∧ z₀ i < z₂ i ∧ z₁ i ≤ z₀ i ∧ z₂ i < d i ∧ m' < μ i := by
  obtain ⟨ε, hε, hle⟩ := TailIndep.exists_pos_forall_le_of_finite
    (f := fun i => min (d i - max (z₁ i) 0) (μ i))
    (fun i => lt_min (sub_pos.2 (max_lt (hd i) (hd0 i))) (hμ i))
  refine ⟨ε / 16, ε / 8, fun i => max (z₁ i) 0 + ε / 4, fun i => max (z₁ i) 0 + ε / 2,
    by positivity, by linarith, fun i => ?_⟩
  have h0 : 0 ≤ max (z₁ i) 0 := le_max_right _ _
  have h1 : z₁ i ≤ max (z₁ i) 0 := le_max_left _ _
  have h2 := (hle i).trans (min_le_left _ _)
  have h3 := (hle i).trans (min_le_right _ _)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

section Tails

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem}

/-- In a system of tails that is clear for all narrower bands, the cores of the ruled parts of
the tails of two coupons, one of which has a leg, do not meet. -/
theorem IsFanClear.core_ne (hτ : τ.IsFanClear) {t₁ : Fin D.graph.coupons → ℝ}
    {K w : Fin D.graph.coupons → ℝ → ℝ × ℝ} (h : ∀ c, (τ c).IsRuled (t₁ c) (K c) (w c))
    {c c' : Fin D.graph.coupons} (hne : c ≠ c')
    (hleg : (∃ ℓ : D.graph.Leg, ℓ.coupon = c) ∨ ∃ ℓ : D.graph.Leg, ℓ.coupon = c') {z : ℝ}
    (h0 : 0 ≤ z) (hz : z ≤ t₁ c + (τ c).depth) (hz' : z ≤ t₁ c' + (τ c').depth) :
    K c z ≠ K c' z := by
  have key : ∀ c c' : Fin D.graph.coupons, c ≠ c' → (∃ ℓ : D.graph.Leg, ℓ.coupon = c') →
      z ≤ t₁ c + (τ c).depth → z ≤ t₁ c' + (τ c').depth → K c z ≠ K c' z := by
    rintro c c' hne ⟨ℓ, rfl⟩ hz hz' he
    have hmid : ((τ ℓ.coupon).column, z - (τ ℓ.coupon).depth) ∈ τ.fan ℓ.coupon :=
      τ.middle_mem_fan ℓ ⟨by linarith, by linarith [(h ℓ.coupon).lt_zero]⟩
    have hband : ((τ c).column, z - (τ c).depth) ∈ (τ c).band :=
      ⟨⟨by simp only; linarith [(τ c).halfWidth_pos],
        by simp only; linarith [(τ c).halfWidth_pos]⟩,
        ⟨by simp only; linarith, by simp only; linarith [(h c).lt_zero]⟩⟩
    refine Set.disjoint_left.1 (hτ.disjoint c ℓ.coupon hne) ⟨_, hband, rfl⟩ ⟨_, hmid, ?_⟩
    rw [(h c).chart_eq _ (by simp only; linarith),
      (h ℓ.coupon).chart_eq _ (by simp only; linarith)]
    simp only [ruledChart, sub_self, zero_smul, add_zero, sub_add_cancel, he]
  rcases hleg with hl | hl
  · exact (key c' c hne.symm hl hz' hz).symm
  · exact key c c' hne hl hz hz'

end TailSystem

end Tails

section Value

open TangleB.RibbonCat TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

namespace Cutting

/-- **Replacing the cores and the rows of all the ruled tails of a cutting of a diagram without
annular ribbons does not change the value.** Let the tail of every coupon `c` of the cutting
`Z` be ruled, and let its core `K c` and rows `w c` be replaced by `K₁ c` and
`w₁ c` strictly between the heights `m'` and `z₀ c`, where `m < m'` and `z₀ c < z₂ c`. If the
system of the replaced tails is clear for all narrower bands and, for two distinct coupons one
of which has a leg, the core `K c` is never the core `K₁ c'` at a common height from `m` up to
`z₂ c` and `z₂ c'`, then the replaced tails are the tails of a cutting with the coupons in the
same order and with the same value. -/
theorem exists_rule_val_eq
    (hann : ∀ r, D.graph.annular r = false)
    (Z : D.Cutting) {t₁ z₂ z₀ : Fin D.graph.coupons → ℝ} {m m' : ℝ}
    {K w K₁ w₁ : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    (h : ∀ c, (Z.tails c).IsRuled (t₁ c) (K c) (w c)) (hK₁ : ∀ c, ContDiff ℝ ∞ (K₁ c))
    (hw₁ : ∀ c, ContDiff ℝ ∞ (w₁ c)) (hz₂ : ∀ c, z₂ c < t₁ c + (Z.tails c).depth)
    (htop : ∀ c z, z₂ c ≤ z → K₁ c z = K c z ∧ w₁ c z = w c z) (hm : 0 < m)
    (hfoot : ∀ c z, z < m → K₁ c z = K c z ∧ w₁ c z = w c z)
    (hrow : ∀ c, ∀ z ∈ Icc 0 (z₂ c), w₁ c z ≠ 0)
    (hsq : ∀ c, ∀ z ∈ Ioc 0 (z₂ c), ∀ ξ ∈ Icc (-(Z.tails c).halfWidth) (Z.tails c).halfWidth,
      K₁ c z + ξ • w₁ c z ∈ openSquare)
    (hT : TailSystem.IsFanClear fun c => (Z.tails c).rule (h c) (K₁ c) (w₁ c) (hK₁ c) (hw₁ c)
      (hz₂ c) (htop c) hm (hfoot c) (hrow c) (hsq c))
    (hm' : m < m') (hz₀ : ∀ c, z₀ c < z₂ c)
    (hmid : ∀ c z, z ∉ Ioo m' (z₀ c) → K₁ c z = K c z ∧ w₁ c z = w c z)
    (hne : ∀ c c', c ≠ c' →
      ((∃ ℓ : D.graph.Leg, ℓ.coupon = c) ∨ ∃ ℓ : D.graph.Leg, ℓ.coupon = c') →
      ∀ z ∈ Icc m (min (z₂ c) (z₂ c')), K c z ≠ K₁ c' z)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ Y : D.Cutting, (Y.tails = fun c => (Z.tails c).rule (h c) (K₁ c) (w₁ c) (hK₁ c) (hw₁ c)
      (hz₂ c) (htop c) hm (hfoot c) (hrow c) (hsq c)) ∧ Y.order = Z.order ∧
      Y.val hθ p hA hB = Z.val hθ p hA hB := by
  classical
  -- the mixed systems are clear for all narrower bands once they are narrowed
  obtain ⟨u, hu, hfan⟩ := Z.isFanClear.exists_forall_isFanClear_ite_rule (m := fun _ => m) h hK₁
    hw₁ hz₂ htop (fun _ => hm) hfoot hrow hsq hT
    (fun c c' hcc hl z hz => hne c c' hcc hl z ⟨by simpa using hz.1, hz.2⟩)
  set T : D.TailSystem := fun c => (Z.tails c).rule (h c) (K₁ c) (w₁ c) (hK₁ c) (hw₁ c)
    (hz₂ c) (htop c) hm (hfoot c) (hrow c) (hsq c) with hTdef
  have hmonoT : ∀ c, (T c).IsMonotone := fun c =>
    Tail.isMonotone_rule (h c) (hK₁ c) (hw₁ c) (hz₂ c) (htop c) hm (hfoot c) (hrow c) (hsq c)
      (Z.isMonotone c)
  -- the cuttings along the mixed systems
  have hdata : ∀ (S : Finset (Fin D.graph.coupons)) c,
      (if c ∈ S then T c else Z.tails c).IsMonotone ∧
      (if c ∈ S then T c else Z.tails c).column = (Z.tails c).column ∧
      (if c ∈ S then T c else Z.tails c).halfWidth = (Z.tails c).halfWidth ∧
      (if c ∈ S then T c else Z.tails c).shift = (Z.tails c).shift := by
    intro S c
    split_ifs
    · exact ⟨hmonoT c, rfl, rfl, rfl⟩
    · exact ⟨Z.isMonotone c, rfl, rfl, rfl⟩
  have hmix : ∀ S : Finset (Fin D.graph.coupons), ∃ Y : D.Cutting,
      Y.tails = TailSystem.narrow (fun c => if c ∈ S then T c else Z.tails c) (fun _ => u) ∧
        Y.order = Z.order := by
    intro S
    have hL : ∀ c, TailSystem.footLeft (fun c => if c ∈ S then T c else Z.tails c) c =
        Z.tails.footLeft c := fun c => by
      unfold TailSystem.footLeft
      rw [(hdata S c).2.1, (hdata S c).2.2.1, (hdata S c).2.2.2]
    have hR : ∀ c, TailSystem.footRight (fun c => if c ∈ S then T c else Z.tails c) c =
        Z.tails.footRight c := fun c => by
      unfold TailSystem.footRight
      rw [(hdata S c).2.1, (hdata S c).2.2.1, (hdata S c).2.2.2]
    have hrf : TailSystem.IsRightFooted (fun c => if c ∈ S then T c else Z.tails c) :=
      fun a ha c => by rw [hL]; exact Z.isRightFooted a ha c
    have hfo : TailSystem.IsFootOrder (fun c => if c ∈ S then T c else Z.tails c) Z.order :=
      ⟨Z.isFootOrder.1, Z.isFootOrder.2.imp fun {c c'} hcc' => by rw [hR, hL]; exact hcc'⟩
    exact ⟨TailSystem.cutting _ Z.order (hfan (· ∈ S) (fun _ => u) fun _ => ⟨hu, le_rfl⟩)
      (fun c => (hdata S c).1.narrow u) (fun c => (hdata S c).2.1.trans (Z.column_eq c))
      (hrf.narrow _) (hfo.narrow _), rfl, rfl⟩
  choose Y hYt hYo using hmix
  -- one coupon after the other
  have key : ∀ S, (Y S).val hθ p hA hB = Z.val hθ p hA hB := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [← Z.val_narrow hθ (fun _ => u) p hA hB]
      refine val_eq_of_chart_eq hθ (X' := Z.narrow fun _ => u) (fun c => ?_) (hYo ∅) p hA hB
      rw [hYt]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | insert c S hc ih =>
      rw [← ih]
      have e : (Y S).tails c = (Z.tails c).narrow u := by
        rw [hYt S]
        show (if c ∈ S then T c else Z.tails c).narrow u = _
        rw [if_neg hc]
      have hX : ((Y S).tails c).IsRuled (t₁ c) (K c) (w c) := e ▸ (h c).narrow u
      have hd : ((Y S).tails c).depth = (Z.tails c).depth := by rw [e]; rfl
      have hwd : ((Y S).tails c).halfWidth ≤ (Z.tails c).halfWidth := by
        rw [e]
        exact (Z.tails c).narrow_halfWidth_le u
      have hz₂' : z₂ c < t₁ c + ((Y S).tails c).depth := by rw [hd]; exact hz₂ c
      have hsq' : ∀ z ∈ Ioc 0 (z₂ c),
          ∀ ξ ∈ Icc (-((Y S).tails c).halfWidth) ((Y S).tails c).halfWidth,
          K₁ c z + ξ • w₁ c z ∈ openSquare := fun z hz ξ hξ =>
        hsq c z hz ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      refine (val_eq_of_update_rule hθ hann (Y S) (Y (insert c S))
        ((hYo S).trans (hYo _).symm) c hX (hK₁ c) (hw₁ c) hz₂' (htop c) hm (hfoot c) (hrow c)
        hsq' ?_ hm' (hz₀ c) (hmid c) p hA hB).symm
      funext c'
      rw [hYt]
      rcases eq_or_ne c' c with rfl | hcc
      · rw [Function.update_self]
        show (if c' ∈ insert c' S then T c' else Z.tails c').narrow u = _
        rw [if_pos (Finset.mem_insert_self _ _)]
        exact Tail.narrow_rule (h c') (hK₁ c') (hw₁ c') (hz₂ c') (htop c') hm (hfoot c')
          (hrow c') (hsq c') u e hX hz₂' hsq'
      · rw [Function.update_of_ne hcc, hYt S]
        show (if c' ∈ insert c S then T c' else Z.tails c').narrow u =
          (if c' ∈ S then T c' else Z.tails c').narrow u
        simp only [Finset.mem_insert, hcc, false_or]
  -- the cutting of the replaced system
  obtain ⟨W, hWt, hWo⟩ : ∃ W : D.Cutting, W.tails = T ∧ W.order = Z.order :=
    ⟨T.cutting Z.order hT hmonoT (fun c => Z.column_eq c) Z.isRightFooted Z.isFootOrder,
      rfl, rfl⟩
  refine ⟨W, hWt, hWo, ?_⟩
  rw [← key Finset.univ, ← W.val_narrow hθ (fun _ => u) p hA hB]
  refine val_eq_of_chart_eq hθ (X := W.narrow fun _ => u) (fun c => ?_)
    (hWo.trans (hYo _).symm) p hA hB
  rw [hYt, narrow_tails, hWt]
  simp only [TailSystem.narrow_apply, Finset.mem_univ, if_true, and_self]

/-- **Two cuttings with ruled tails that agree near the coupons have the same value.** Let `Z`
and `Z'` be cuttings of a diagram without annular ribbons with the coupons in the same order,
whose tails at every coupon `c` are ruled below the same height, with the same half width,
depth and shift, and with the same chart, core and rows from the height `z₁ c` on. Then `Z`
and `Z'` have the same value.

The cores of `Z'` are first translated, between the feet and the heights where the two cuttings
agree, by small generic vectors, so that the translated cores keep off the cores of the other
coupons of `Z`. Then the tails of `Z` are replaced by the translated tails one coupon after the
other, with all the bands narrowed, and at the end the translations are undone. -/
theorem val_eq_of_isRuled
    (hann : ∀ r, D.graph.annular r = false)
    (Z Z' : D.Cutting) (hσ : Z.order = Z'.order) {t₁ z₁ : Fin D.graph.coupons → ℝ}
    {K w K' w' : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    (hZ : ∀ c, (Z.tails c).IsRuled (t₁ c) (K c) (w c))
    (hZ' : ∀ c, (Z'.tails c).IsRuled (t₁ c) (K' c) (w' c))
    (hw : ∀ c, (Z'.tails c).halfWidth = (Z.tails c).halfWidth)
    (hd : ∀ c, (Z'.tails c).depth = (Z.tails c).depth)
    (hs : ∀ c, (Z'.tails c).shift = (Z.tails c).shift)
    (hz₁ : ∀ c, z₁ c < t₁ c + (Z.tails c).depth)
    (htop : ∀ c z, z₁ c ≤ z → K' c z = K c z ∧ w' c z = w c z)
    (hchart : ∀ c (q : ℝ × ℝ), z₁ c ≤ q.2 + (Z.tails c).depth →
      (Z'.tails c).chart q = (Z.tails c).chart q)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    Z.val hθ p hA hB = Z'.val hθ p hA hB := by
  have hdata : ∀ c, (Z'.tails c).column = (Z.tails c).column ∧
      (Z'.tails c).halfWidth = (Z.tails c).halfWidth ∧
      (Z'.tails c).depth = (Z.tails c).depth := fun c =>
    ⟨(Z'.column_eq c).trans (Z.column_eq c).symm, hw c, hd c⟩
  -- the heights of the replacement
  obtain ⟨m, m', z₀, z₂, hm, hm', hz⟩ := exists_rule_heights (z₁ := z₁)
    (d := fun c => t₁ c + (Z.tails c).depth)
    (μ := fun c => min (min (Z.tails c).margin (Z'.tails c).margin) (t₁ c + (Z.tails c).depth))
    hz₁ (fun c => by linarith [(hZ c).neg_depth_lt])
    (fun c => lt_min (lt_min (Z.tails c).margin_pos (Z'.tails c).margin_pos)
      (by linarith [(hZ c).neg_depth_lt]))
  have hz₂ : ∀ c, z₂ c < t₁ c + (Z.tails c).depth := fun c => (hz c).2.2.2.1
  have hchart₂ : ∀ c (q : ℝ × ℝ), z₂ c ≤ q.2 + (Z.tails c).depth →
      (Z'.tails c).chart q = (Z.tails c).chart q := fun c q hq =>
    hchart c q (((hz c).2.2.1.trans (hz c).2.1.le).trans hq)
  -- the two cuttings have the same cores and rows near the feet and from the heights `z₀`
  have hfoot₁ : ∀ c z, z ≤ m' → K' c z = K c z ∧ w' c z = w c z := by
    intro c z hzm
    have h1 := (hz c).2.2.2.2
    have h2 : min (min (Z.tails c).margin (Z'.tails c).margin) (t₁ c + (Z.tails c).depth) ≤
        (Z.tails c).margin := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : min (min (Z.tails c).margin (Z'.tails c).margin) (t₁ c + (Z.tails c).depth) ≤
        (Z'.tails c).margin := (min_le_left _ _).trans (min_le_right _ _)
    have h4 : min (min (Z.tails c).margin (Z'.tails c).margin) (t₁ c + (Z.tails c).depth) ≤
        t₁ c + (Z.tails c).depth := min_le_right _ _
    obtain ⟨e1, e2⟩ := (hZ c).foot (z := z) (by linarith) (by linarith)
    obtain ⟨e1', e2'⟩ := (hZ' c).foot (z := z) (by linarith) (by rw [hd]; linarith)
    exact ⟨by rw [e1, e1', hs, (hdata c).1], by rw [e2, e2']⟩
  have htop₀ : ∀ c z, z₀ c ≤ z → K' c z = K c z ∧ w' c z = w c z := fun c z hzz =>
    htop c z ((hz c).2.2.1.trans hzz)
  -- functions of the height that do not vanish exactly between the heights `m'` and `z₀`
  choose b hb _ hbne using fun c => TailIndep.exists_contDiff_ne_zero_iff m' (z₀ c)
  have hbz : ∀ c z, z ≤ m' ∨ z₀ c ≤ z → b c z = 0 := by
    intro c z hzz
    by_contra hcon
    have h1 := (hbne c z).1 hcon
    rcases hzz with h2 | h2
    · linarith [h1.1]
    · linarith [h1.2]
  have hb0 : ∀ c z, z < m ∨ z₂ c ≤ z → b c z = 0 := fun c z hzz =>
    hbz c z (hzz.imp (fun h1 => by linarith) fun h1 => (hz c).2.1.le.trans h1)
  -- small generic translations of the cores of the second cutting
  obtain ⟨ε, hε, hval⟩ := exists_forall_val_eq_of_tails_eq_rule hθ Z' hZ hZ' hdata hz₂ hchart₂
    hm hb hb0 hA hB
  obtain ⟨v, hv, hgen, hfan⟩ := Z'.isFanClear.exists_mix_generic hZ hZ' hdata hz₂ hchart₂ hm hb
    hb0 hε
  obtain ⟨hsq, hT⟩ := hfan v fun _ => le_rfl
  have hout : ∀ c z, z ≤ m' ∨ z₀ c ≤ z →
      K' c z + b c z • v c = K c z ∧ w' c z = w c z := by
    intro c z hzz
    rw [hbz c z hzz, zero_smul, add_zero]
    rcases hzz with h1 | h1
    · exact hfoot₁ c z h1
    · exact htop₀ c z h1
  have hK : ∀ c, ContDiff ℝ ∞ fun z => K' c z + b c z • v c := fun c =>
    (hZ' c).contDiff_core.add ((hb c).smul contDiff_const)
  have hw' : ∀ c, ContDiff ℝ ∞ (w' c) := fun c => (hZ' c).contDiff_row
  have htopv : ∀ c z, z₂ c ≤ z → K' c z + b c z • v c = K c z ∧ w' c z = w c z :=
    fun c z hzz => hout c z (Or.inr ((hz c).2.1.le.trans hzz))
  have hfootv : ∀ c z, z < m → K' c z + b c z • v c = K c z ∧ w' c z = w c z :=
    fun c z hzz => hout c z (Or.inl (by linarith))
  have hrow : ∀ c, ∀ z ∈ Icc 0 (z₂ c), w' c z ≠ 0 := fun c z hzz =>
    (hZ' c).row_ne_zero hzz.1 (by rw [hd]; linarith [hzz.2, hz₂ c])
  -- all the tails of the first cutting are replaced, one coupon after the other
  obtain ⟨Y, hYt, hYo, hYv⟩ := exists_rule_val_eq hθ hann Z hZ hK hw' hz₂ htopv hm hfootv hrow
    hsq (hT hK hw' htopv hfootv hrow hsq) hm' (fun c => (hz c).2.1)
    (fun c z hzz => hout c z (by
      rcases le_or_gt z m' with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (not_lt.1 fun h2 => hzz ⟨h1, h2⟩)))
    (fun c c' hcc hl z hzz => by
      by_cases hbz' : b c' z = 0
      · have hzo : z ≤ m' ∨ z₀ c' ≤ z := by
          by_contra hcon
          rw [not_or, not_le, not_le] at hcon
          exact (hbne c' z).2 hcon hbz'
        rw [(hout c' z hzo).1]
        exact Z.isFanClear.core_ne hZ hcc hl (hm.le.trans hzz.1)
          (by linarith [hzz.2.trans (min_le_left _ _), hz₂ c])
          (by linarith [hzz.2.trans (min_le_right _ _), hz₂ c'])
      · exact hgen c c' z hbz') p hA hB
  -- the translations are undone
  rw [← hYv]
  exact hval v hv hK hw' htopv hfootv hrow hsq Y hYt (hYo.trans hσ) p

end Cutting

end Value

end Diagram

end RibbonGraphB

end
