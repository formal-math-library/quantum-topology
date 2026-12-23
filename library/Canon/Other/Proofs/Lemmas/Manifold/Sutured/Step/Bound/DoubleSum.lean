import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Euler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.LevelFunction
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdTwo

/-!
# The Euler characteristic of a double sum

The points of the piece where the level function of two transverse sheets is a whole number and a
half are, off the window square, the two sheets, and in the square their crossing curve times the
smoothed crossing. So their Euler characteristic is the sum of those of the sheets.

## Main definitions

* `Canon.Sutured.Piece.doubleSum`

## Main results

* `Canon.Sutured.Piece.IsLiftedPair.mem_doubleSum_iff`
* `Canon.Sutured.Piece.IsLiftedPair.hasEulerChar_doubleSum`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {w r : ℝ}

/-- The points of the piece where the level function is a whole number and a half. -/
def doubleSum (P : Piece N) (w : ℝ) (v : N → ℝ) (φ ψ : N → ℂ) : Set N :=
  {x | 0 ≤ P.height x ∧ ∃ i : ℤ, levelFun w v φ ψ x = i + 1 / 2}

/-- The smoothed crossing and the cross in the square of the turns. -/
theorem abs_riseWindow_sub_eq_half_iff (hw : 0 < w) {a b : ℝ} (hab : ¬(|a| ≤ w ∧ |b| ≤ w)) :
    |riseWindow w a - riseWindow w b| = 1 / 2 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h | h
    · obtain ⟨ha, hb, hA, hB⟩ := nonneg_of_riseWindow_sub_eq hw h
      rw [abs_of_nonneg ha, abs_of_nonpos hb, not_and_or, not_le, not_le] at hab
      exact hab.elim (fun h => .inr (hA h.le)) fun h => .inl (hB (by linarith))
    · obtain ⟨hb, ha, hB, hA⟩ := nonneg_of_riseWindow_sub_eq hw (a := b) (b := a) (by linarith)
      rw [abs_of_nonneg hb, abs_of_nonpos ha, not_and_or, not_le, not_le] at hab
      exact hab.elim (fun h => .inr (hA (by linarith))) fun h => .inl (hB h.le)
  · have key : ∀ t : ℝ, w < |t| → |riseWindow w t - 1 / 2| = 1 / 2 := fun t ht => by
      rcases lt_abs.1 ht with h | h
      · rw [riseWindow_of_ge hw h.le]; norm_num
      · rw [riseWindow_of_le hw (by linarith)]; norm_num
    rintro (rfl | rfl)
    · rw [riseWindow_zero, abs_sub_comm]
      exact key b (lt_of_not_ge fun h => hab ⟨by simp [hw.le], h⟩)
    · rw [riseWindow_zero]
      exact key a (lt_of_not_ge fun h => hab ⟨h, by simp [hw.le]⟩)

namespace IsLiftedPair

variable (hd : P.IsLiftedPair φ ψ v V)
include hd

/-- The double sum is where the rises of the two turns differ by a half. -/
theorem mem_doubleSum_iff (hw : 0 < w) (hw4 : w ≤ 1 / 4) {x : N} (hx : 0 ≤ P.height x) :
    x ∈ P.doubleSum w v φ ψ ↔
      |riseWindow w (turn (φ x)) - riseWindow w (turn (ψ x))| = 1 / 2 := by
  obtain ⟨k, hk⟩ := hd.exists_levelFun_eq hw hw4 (hd.side_subset hx)
  set d := riseWindow w (turn (φ x)) - riseWindow w (turn (ψ x))
  obtain ⟨ha0, ha1⟩ := riseWindow_mem_Icc (w := w) (turn (φ x))
  obtain ⟨hb0, hb1⟩ := riseWindow_mem_Icc (w := w) (turn (ψ x))
  constructor
  · rintro ⟨-, i, hi⟩
    rw [hk] at hi
    have hlo : ((-2 : ℤ) : ℝ) < ((i - k : ℤ) : ℝ) := by push_cast; linarith
    have hhi : ((i - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    replace hlo := Int.cast_lt.1 hlo
    replace hhi := Int.cast_lt.1 hhi
    rcases (show i = k ∨ i = k - 1 by omega) with rfl | rfl
    · rw [show d = 1 / 2 by linarith, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · rw [show d = -(1 / 2) by push_cast at hi; linarith, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · intro h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h | h
    · exact ⟨hx, k, by rw [hk, h]⟩
    · exact ⟨hx, k - 1, by rw [hk, h]; push_cast; ring⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The double sum has the sum of the Euler characteristics of the two sheets. -/
theorem hasEulerChar_doubleSum (hp : P.IsTransversePair φ ψ) :
    ∃ w₀ > (0 : ℝ), w₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 w₀, ∀ a b, HasEulerChar ↥(P.sheet φ) a →
      HasEulerChar ↥(P.sheet ψ) b → HasEulerChar ↥(P.doubleSum w v φ ψ) (a + b) := by
  obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
  obtain ⟨-, e, he⟩ := hbox r ⟨hr, le_rfl⟩
  obtain ⟨c, hc⟩ := hp.exists_hasEulerChar
  refine ⟨r, hr, hr4, fun w ⟨hw, hwr⟩ a b ha hb => ?_⟩
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  set τ : N → ℝ × ℝ := fun x => (turn (φ x), turn (ψ x))
  -- open sets cutting the square of radius `r` from the piece and missing the window square
  have hφc := hp.isSheet_left.contMDiff.continuous
  have hψc := hp.isSheet_right.contMDiff.continuous
  obtain ⟨U₁, U₂, hU₁, hU₂, hU⟩ := exists_isOpen_turns hp.isSheet_left hp.isSheet_right hw.le hwr
    (hr4.trans (by norm_num))
  have hτ : ∀ x, ‖τ x‖ = max |turn (φ x)| |turn (ψ x)| := fun x => rfl
  have hin₁ : ∀ {x : N}, 0 ≤ P.height x → (x ∈ U₁ ↔ ‖τ x‖ < r) := fun {x} hx => by
    rw [(hU x hx).1, hτ, max_lt_iff]
  have hin₂ : ∀ {x : N}, 0 ≤ P.height x → (x ∈ U₂ ↔ w < ‖τ x‖) := fun {x} hx => by
    rw [(hU x hx).2, hτ, ← not_le, max_le_iff]
  have hsq : ∀ {x : N}, w < ‖τ x‖ ↔ ¬(|turn (φ x)| ≤ w ∧ |turn (ψ x)| ≤ w) := fun {x} => by
    rw [← not_le, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hboth : ∀ {x : N}, 0 ≤ P.height x → x ∈ U₁ ∪ U₂ := fun {x} hx =>
    (lt_or_ge ‖τ x‖ r).imp (hin₁ hx).2 fun h => (hin₂ hx).2 (hwr.trans_le h)
  -- a set cut out by the turns, inside the box
  have hprod : ∀ (X : Set N) (p : ℝ × ℝ → Prop),
      (∀ x, 0 ≤ P.height x → ‖τ x‖ < r → (x ∈ X ↔ p (τ x))) → X ⊆ P.side →
      ∀ (U : Set N) (R : Set (ℝ × ℝ)),
        (∀ x, 0 ≤ P.height x → (x ∈ U ↔ ‖τ x‖ < r ∧ τ x ∈ R)) →
        ∀ k, HasEulerChar (↥(P.sheet φ ∩ P.sheet ψ) × {q : ℝ × ℝ | q ∈ ball 0 r ∧ q ∈ R ∧ p q}) k →
          HasEulerChar ↥(X ∩ U) k := fun X p hX hXs U R hU k hk => by
    refine hk.of_homeomorph (Homeomorph.symm ?_)
    have hcb : ∀ x : P.crossBox φ ψ r, ‖τ x.1‖ < r := fun x => by
      simp only [τ, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]; exact x.2.2
    have hbox' : ∀ {x : N}, x ∈ X ∩ U → x ∈ P.crossBox φ ψ r := fun {x} hx => by
      have h := ((hU x (hXs hx.1)).1 hx.2).1
      simp only [τ, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at h
      exact ⟨hXs hx.1, h⟩
    have hev : ∀ x : P.crossBox φ ψ r, ((e x).2 : ℝ × ℝ) = τ x.1 := fun x => (he x).1
    have hsymm : ∀ q, τ (e.symm q).1 = q.2.1 := fun q => by
      rw [← hev, e.apply_symm_apply]
    have hmem : ∀ q : ↥(P.sheet φ ∩ P.sheet ψ) × {q : ℝ × ℝ | q ∈ ball 0 r ∧ q ∈ R ∧ p q},
        (e.symm (q.1, ⟨q.2.1, q.2.2.1⟩)).1 ∈ X ∩ U := fun q => by
      set y := e.symm (q.1, ⟨q.2.1, q.2.2.1⟩)
      have hy : τ y.1 = q.2.1 := hsymm _
      exact ⟨(hX y.1 y.2.1 (hcb y)).2 (hy ▸ q.2.2.2.2),
        (hU y.1 y.2.1).2 ⟨hcb y, hy ▸ q.2.2.2.1⟩⟩
    exact {
      toFun := fun x => ((e ⟨x.1, hbox' x.2⟩).1, ⟨τ x.1, mem_ball_zero_iff.2 (hcb ⟨x.1, hbox' x.2⟩),
        ((hU x.1 (hXs x.2.1)).1 x.2.2).2, (hX x.1 (hXs x.2.1) (hcb ⟨x.1, hbox' x.2⟩)).1 x.2.1⟩)
      invFun := fun q => ⟨(e.symm (q.1, ⟨q.2.1, q.2.2.1⟩)).1, hmem q⟩
      left_inv := fun x => Subtype.ext (by
        show (e.symm ((e ⟨x.1, hbox' x.2⟩).1, _)).1 = x.1
        rw [show ((e ⟨x.1, hbox' x.2⟩).1, (⟨τ x.1, _⟩ : ball (0 : ℝ × ℝ) r)) =
          e ⟨x.1, hbox' x.2⟩ from Prod.ext rfl (Subtype.ext (hev ⟨x.1, hbox' x.2⟩).symm),
          e.symm_apply_apply])
      right_inv := fun q => Prod.ext (by simp) (Subtype.ext (hsymm _))
      continuous_toFun := by
        refine (continuous_fst.comp (e.continuous.comp
          (continuous_subtype_val.subtype_mk _))).prodMk
          (Continuous.subtype_mk ?_ _)
        exact (continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp
          (continuous_subtype_val.subtype_mk _)))).congr fun x => hev ⟨x.1, hbox' x.2⟩
      continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).comp
        (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk hmem }
  -- the planar pieces
  set A₁ : Set (ℝ × ℝ) := {0} ×ˢ Ioo (-r) r
  set A₂ : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ {0}
  have hcontr : ∀ {s : Set (ℝ × ℝ)}, Convex ℝ s → s.Nonempty → ContractibleSpace s :=
    fun hs hne => hs.contractibleSpace hne
  have hone : ∀ {Q : Set (ℝ × ℝ)}, Convex ℝ Q → Q.Nonempty →
      HasEulerChar (↥(P.sheet φ ∩ P.sheet ψ) × Q) c := fun hQ hne =>
    have := hcontr hQ hne
    hc.prod_contractible
  have hball : ∀ {q : ℝ × ℝ}, q ∈ ball (0 : ℝ × ℝ) r ↔ |q.1| < r ∧ |q.2| < r := fun {q} => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hnorm : ∀ q : ℝ × ℝ, ‖q‖ = max |q.1| |q.2| := fun q => rfl
  have hI : (Ioo (-r) r).Nonempty := ⟨0, by constructor <;> linarith⟩
  -- a sheet, split by the two open sets
  have hsheet : ∀ (X : Set N) (k : Bool), X ⊆ P.side →
      (∀ x, 0 ≤ P.height x → ‖τ x‖ < r → (x ∈ X ↔ cond k ((τ x).1 = 0) ((τ x).2 = 0))) →
      ∀ s, HasEulerChar X s → HasEulerChar ↥(X ∩ U₂) (s + c) ∧
        HasEulerChar ↥(X ∩ (U₁ ∩ U₂)) (2 * c) := by
    intro X k hXs hX s hs
    have hU₁' : HasEulerChar ↥(X ∩ U₁) c := by
      refine hprod X (fun q => cond k (q.1 = 0) (q.2 = 0)) hX hXs U₁ univ
        (fun x hx => by simp [hin₁ hx]) c ?_
      cases k
      · rw [show {q : ℝ × ℝ | q ∈ ball 0 r ∧ q ∈ univ ∧ cond false (q.1 = 0) (q.2 = 0)} = A₂ from
          ext fun q => by simp [hball, A₂, abs_lt]; intro h; simp [h, hr]]
        exact hone ((convex_Ioo _ _).prod (convex_singleton _)) (hI.prod (singleton_nonempty _))
      · rw [show {q : ℝ × ℝ | q ∈ ball 0 r ∧ q ∈ univ ∧ cond true (q.1 = 0) (q.2 = 0)} = A₁ from
          ext fun q => by simp [hball, A₁, abs_lt]; constructor <;> intro h <;> simp [h, hr]]
        exact hone ((convex_singleton _).prod (convex_Ioo _ _)) ((singleton_nonempty _).prod hI)
    have hU₁₂ : HasEulerChar ↥(X ∩ (U₁ ∩ U₂)) (2 * c) := by
      refine hprod X (fun q => cond k (q.1 = 0) (q.2 = 0)) hX hXs (U₁ ∩ U₂) {q | w < ‖q‖}
        (fun x hx => by simp [hin₁ hx, hin₂ hx]) _ ?_
      have : ContractibleSpace ↥(({0} : Set ℝ) ×ˢ Ioo w r) :=
        hcontr ((convex_singleton _).prod (convex_Ioo _ _))
          ((singleton_nonempty _).prod (nonempty_Ioo.2 hwr))
      have : ContractibleSpace ↥(({0} : Set ℝ) ×ˢ Ioo (-r) (-w)) :=
        hcontr ((convex_singleton _).prod (convex_Ioo _ _))
          ((singleton_nonempty _).prod (nonempty_Ioo.2 (by linarith)))
      have : ContractibleSpace ↥(Ioo w r ×ˢ ({0} : Set ℝ)) :=
        hcontr ((convex_Ioo _ _).prod (convex_singleton _))
          ((nonempty_Ioo.2 hwr).prod (singleton_nonempty _))
      have : ContractibleSpace ↥(Ioo (-r) (-w) ×ˢ ({0} : Set ℝ)) :=
        hcontr ((convex_Ioo _ _).prod (convex_singleton _))
          ((nonempty_Ioo.2 (by linarith)).prod (singleton_nonempty _))
      cases k
      · refine hc.prod_two (D₁ := Ioo w r ×ˢ {0}) (D₂ := Ioo (-r) (-w) ×ˢ {0})
          (ext fun q => ?_) (isOpen_Ioi.preimage continuous_fst : IsOpen {q : ℝ × ℝ | 0 < q.1})
          (isOpen_Iio.preimage continuous_fst : IsOpen {q : ℝ × ℝ | q.1 < 0})
          (fun q hq => hw.trans hq.1.1) (fun q hq => show q.1 < 0 by linarith [hq.1.2])
          (disjoint_left.2 fun q (h : 0 < q.1) (h' : q.1 < 0) => lt_asymm h h')
        simp only [mem_ofPred_eq, hball, hnorm, Bool.cond_false, mem_union, mem_prod, mem_Ioo,
          mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, -⟩, h2, h3⟩
          rw [h3, abs_zero, lt_max_iff, or_iff_left hw.not_gt, lt_abs] at h2
          obtain ⟨h4, h5⟩ := abs_lt.1 h1
          exact h2.imp (fun h => ⟨⟨h, h5⟩, h3⟩) fun h => ⟨⟨h4, by linarith⟩, h3⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) <;> rw [h3, abs_zero, abs_lt]
          · exact ⟨⟨⟨by linarith, h2⟩, hr⟩, lt_max_of_lt_left (h1.trans_le (le_abs_self _)), rfl⟩
          · exact ⟨⟨⟨h1, by linarith⟩, hr⟩,
              lt_max_of_lt_left (lt_of_lt_of_le (by linarith) (neg_le_abs _)), rfl⟩
      · refine hc.prod_two (D₁ := {0} ×ˢ Ioo w r) (D₂ := {0} ×ˢ Ioo (-r) (-w))
          (ext fun q => ?_) (isOpen_Ioi.preimage continuous_snd : IsOpen {q : ℝ × ℝ | 0 < q.2})
          (isOpen_Iio.preimage continuous_snd : IsOpen {q : ℝ × ℝ | q.2 < 0})
          (fun q hq => hw.trans hq.2.1) (fun q hq => show q.2 < 0 by linarith [hq.2.2])
          (disjoint_left.2 fun q (h : 0 < q.2) (h' : q.2 < 0) => lt_asymm h h')
        simp only [mem_ofPred_eq, hball, hnorm, Bool.cond_true, mem_union, mem_prod, mem_Ioo,
          mem_singleton_iff]
        constructor
        · rintro ⟨⟨-, h1⟩, h2, h3⟩
          rw [h3, abs_zero, lt_max_iff, or_iff_right hw.not_gt, lt_abs] at h2
          obtain ⟨h4, h5⟩ := abs_lt.1 h1
          exact h2.imp (fun h => ⟨h3, h, h5⟩) fun h => ⟨h3, h4, by linarith⟩
        · rintro (⟨h3, h1, h2⟩ | ⟨h3, h1, h2⟩) <;> rw [h3, abs_zero, abs_lt]
          · exact ⟨⟨hr, by linarith, h2⟩, lt_max_of_lt_right (h1.trans_le (le_abs_self _)), rfl⟩
          · exact ⟨⟨hr, h1, by linarith⟩,
              lt_max_of_lt_right (lt_of_lt_of_le (by linarith) (neg_le_abs _)), rfl⟩
    obtain ⟨u, u', hu, hu', hsum⟩ := hs.exists_split hU₁ hU₂ (fun x hx => hboth (hXs hx)) hU₁₂
    exact ⟨(show u' = s + c by linarith [hu.unique hU₁']) ▸ hu', hU₁₂⟩
  have hzero : ∀ {z : ℂ}, ‖z‖ = 1 → (turn z = 0 ↔ z = 1) := fun hz =>
    ⟨eq_one_of_turn_eq_zero hz, fun h => by simp [h, turn]⟩
  have hXφ : ∀ x, 0 ≤ P.height x → ‖τ x‖ < r → (x ∈ P.sheet φ ↔ (τ x).1 = 0) := fun x hx _ =>
    ⟨fun h => (hzero (hp.isSheet_left.norm_eq_one x hx)).2 h.2,
      fun h => ⟨hx, (hzero (hp.isSheet_left.norm_eq_one x hx)).1 h⟩⟩
  have hXψ : ∀ x, 0 ≤ P.height x → ‖τ x‖ < r → (x ∈ P.sheet ψ ↔ (τ x).2 = 0) := fun x hx _ =>
    ⟨fun h => (hzero (hp.isSheet_right.norm_eq_one x hx)).2 h.2,
      fun h => ⟨hx, (hzero (hp.isSheet_right.norm_eq_one x hx)).1 h⟩⟩
  obtain ⟨hφ₂, hφ₁₂⟩ := hsheet (P.sheet φ) true (fun x hx => hx.1) hXφ a ha
  obtain ⟨hψ₂, hψ₁₂⟩ := hsheet (P.sheet ψ) false (fun x hx => hx.1) hXψ b hb
  set L := P.doubleSum w v φ ψ
  have hL₁ : HasEulerChar ↥(L ∩ U₁) (2 * c) := by
    refine hprod L (fun q => |riseWindow w q.1 - riseWindow w q.2| = 1 / 2)
      (fun x hx _ => hd.mem_doubleSum_iff hw hw4 hx) (fun x hx => hx.1) U₁ univ
      (fun x hx => by simp [hin₁ hx]) _ ?_
    obtain ⟨g⟩ := nonempty_homeomorph_stairCross hw hwr
    let sw : stairCross w r ≃ₜ ↥(Prod.swap ⁻¹' stairCross w r) :=
      { toFun := fun q => ⟨q.1.swap, by simp [q.2]⟩
        invFun := fun q => ⟨q.1.swap, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have : ContractibleSpace (Ioo (-r) r) := (convex_Ioo _ _).contractibleSpace hI
    have : ContractibleSpace (stairCross w r) := g.contractibleSpace
    have : ContractibleSpace ↥(Prod.swap ⁻¹' stairCross w r) := sw.symm.contractibleSpace
    refine hc.prod_two (D₁ := stairCross w r) (D₂ := Prod.swap ⁻¹' stairCross w r)
      (ext fun q => ?_) (isOpen_lt continuous_snd continuous_fst)
      (isOpen_lt continuous_fst continuous_snd) (fun q hq => ?_) (fun q hq => ?_)
      (disjoint_left.2 fun q (h : q.2 < q.1) (h' : q.1 < q.2) => lt_asymm h h')
    · simp only [stairCross, mem_ofPred_eq, mem_univ, true_and, mem_union, mem_preimage,
        Prod.fst_swap, Prod.snd_swap, abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2), hball]
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact .inl ⟨h, h'⟩
        · exact .inr ⟨h.symm, by linarith⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨h, .inl h'⟩
        · exact ⟨h.symm, .inr (by linarith)⟩
    · show q.2 < q.1
      by_contra hle
      linarith [hq.2, monotone_riseWindow hw (not_lt.1 hle)]
    · show q.1 < q.2
      by_contra hle
      have h2 : riseWindow w q.2 - riseWindow w q.1 = 1 / 2 := hq.2
      linarith [monotone_riseWindow hw (not_lt.1 hle)]
  have hoff : ∀ x, 0 ≤ P.height x → x ∈ U₂ → (x ∈ L ↔ x ∈ P.sheet φ ∪ P.sheet ψ) ∧
      ¬(x ∈ P.sheet φ ∧ x ∈ P.sheet ψ) := fun x hx hx₂ => by
    have hns := hsq.1 ((hin₂ hx).1 hx₂)
    refine ⟨?_, fun h => hns ⟨by simp [h.1.2, turn, hw.le], by simp [h.2.2, turn, hw.le]⟩⟩
    rw [hd.mem_doubleSum_iff hw hw4 hx, abs_riseWindow_sub_eq_half_iff hw hns,
      hzero (hp.isSheet_left.norm_eq_one x hx), hzero (hp.isSheet_right.norm_eq_one x hx)]
    exact ⟨fun h => h.imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩, fun h => h.imp And.right And.right⟩
  -- off the window square the double sum is the disjoint union of the sheets
  have hunion : ∀ (U : Set N) (_ : U ⊆ U₂) (p q : ℤ), HasEulerChar ↥(P.sheet φ ∩ U) p →
      HasEulerChar ↥(P.sheet ψ ∩ U) q → HasEulerChar ↥(L ∩ U) (p + q) := fun U hU p q hpU hqU => by
    have hsub : ∀ {χ : N → ℂ}, P.sheet χ ∩ U ⊆ L ∩ U ↔ ∀ x ∈ P.sheet χ, x ∈ U → x ∈ L :=
      fun {χ} => ⟨fun h x hx hxU => (h ⟨hx, hxU⟩).1, fun h x hx => ⟨h x hx.1 hx.2, hx.2⟩⟩
    have hl : P.sheet φ ∩ U ⊆ L ∩ U := hsub.2 fun x hx hxU => (hoff x hx.1 (hU hxU)).1.2 (.inl hx)
    have hr' : P.sheet ψ ∩ U ⊆ L ∩ U := hsub.2 fun x hx hxU => (hoff x hx.1 (hU hxU)).1.2 (.inr hx)
    let part : ∀ {W : Set N}, W ⊆ L ∩ U → W ≃ₜ ↥(Subtype.val ⁻¹' W : Set ↥(L ∩ U)) := fun hW =>
      { toFun := fun x => ⟨⟨x.1, hW x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcl : ∀ {χ : N → ℂ}, Continuous χ → IsClosed (P.sheet χ) := fun hχ =>
      (isClosed_le continuous_const P.continuous_height).inter (isClosed_eq hχ continuous_const)
    have hcompl : (Subtype.val ⁻¹' (P.sheet φ ∩ U) : Set ↥(L ∩ U)) =
        (Subtype.val ⁻¹' P.sheet ψ)ᶜ := by
      ext x
      obtain ⟨hiff, hnot⟩ := hoff x.1 x.2.1.1 (hU x.2.2)
      exact ⟨fun h h' => hnot ⟨h.1, h'⟩, fun h => ⟨(hiff.1 x.2.1).resolve_right h, x.2.2⟩⟩
    have hcompl' : (Subtype.val ⁻¹' (P.sheet ψ ∩ U) : Set ↥(L ∩ U)) =
        (Subtype.val ⁻¹' P.sheet φ)ᶜ := by
      ext x
      obtain ⟨hiff, hnot⟩ := hoff x.1 x.2.1.1 (hU x.2.2)
      exact ⟨fun h h' => hnot ⟨h', h.1⟩, fun h => ⟨(hiff.1 x.2.1).resolve_left h, x.2.2⟩⟩
    refine HasEulerChar.of_disjoint (U := Subtype.val ⁻¹' (P.sheet φ ∩ U))
      (V := Subtype.val ⁻¹' (P.sheet ψ ∩ U)) ?_ ?_ (eq_univ_of_forall fun x => ?_)
      (disjoint_left.2 fun x h h' => (hoff x.1 x.2.1.1 (hU x.2.2)).2 ⟨h.1, h'.1⟩)
      (hpU.of_homeomorph (part hl)) (hqU.of_homeomorph (part hr'))
    · rw [hcompl]; exact ((hcl hψc).preimage continuous_subtype_val).isOpen_compl
    · rw [hcompl']; exact ((hcl hφc).preimage continuous_subtype_val).isOpen_compl
    · exact ((hoff x.1 x.2.1.1 (hU x.2.2)).1.1 x.2.1).imp (fun h => ⟨h, x.2.2⟩)
        fun h => ⟨h, x.2.2⟩
  have hsum := hL₁.of_split hU₁ hU₂ (fun x hx => hboth hx.1) (hunion U₂ subset_rfl _ _ hφ₂ hψ₂)
    (hunion (U₁ ∩ U₂) inter_subset_right _ _ hφ₁₂ hψ₁₂)
  exact (show 2 * c + (a + c + (b + c)) - (2 * c + 2 * c) = a + b by ring) ▸ hsum

end IsLiftedPair

end Sutured.Piece

end Canon

end
