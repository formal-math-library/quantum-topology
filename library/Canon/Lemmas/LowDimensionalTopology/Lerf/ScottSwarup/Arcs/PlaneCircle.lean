/-
Deep directions of a matrix group as a circle of chord ends.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.Separation
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Surgery

/-!
# The circle of deep directions

Let a torsion-free group have a lift to hyperbolic matrices with segments near the orbit, and let
two deep directions span a chord that no translate crosses.  Their orbits, with those of the ends
of the covering arcs, form a circle of boundedly many orbits with an invariant cost of pairs and
labels which change by one of finitely many elements from a vertex to its neighbour.

## Main results

* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_chordData`: the circle, cost and labels of a chord.
-/

open Set Filter Topology MulAction
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Lerf.PlaneVec

namespace Lift

variable {G : Type} [Group G] (L : Lift G)

/-- **The circle of a chord.**  Two deep directions whose translates do not separate them are
vertices of a circle of boundedly many orbits, with an invariant cost of pairs and labels that
change by one of finitely many elements between neighbours and bring both directions to depth
one. -/
theorem exists_chordData (htor : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (hhyp : ∀ g : G, g ≠ 1 → 2 < |(L.mat g).1.trace|) (hne : ∃ g : G, g ≠ 1) :
    ∃ F : ℕ, ∃ S : Finset G, ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ v w, L.IsDeep v → L.IsDeep w → det₂ v w ≠ 0 →
      (∀ g, ¬ Separates v w (act (L.mat g) v) (act (L.mat g) w)) →
      ∃ (V : Type) (_ : MulAction G V), Infinite V ∧ ∃ K : Chords.Circle G V,
        Nonempty (Chords.Cost K) ∧
        (∀ g : G, g ≠ 1 → ∀ x, K.cyc x (g • x) (g • g • x) →
          ∃ z, ∀ m : ℤ, z ≠ g ^ m • x ∧ ¬ K.cyc (g ^ m • x) z (g ^ (m + 1) • x)) ∧
        Nat.card (orbitRel.Quotient G V) ≤ F ∧ ∃ Ψ : V → G, (∀ g x, Ψ (g • x) = g * Ψ x) ∧
          (∀ x, (Ψ x)⁻¹ * Ψ (K.next x) ∈ S) ∧ ∃ x y, x ≠ y ∧
            (∀ g : G, ¬ K.Linked x y (g • x) (g • y)) ∧
            L.Deep e₀ (act (L.mat (Ψ x)⁻¹) v) ∧ L.Deep e₀ (act (L.mat (Ψ y)⁻¹) w) := by
  classical
  obtain ⟨t, ht, ε, hε, U, hU, hcov⟩ := L.exists_arcs
  have hSfin := (L.finite_deep_deep (lt_min one_pos hε)).image (fun m : G => m⁻¹)
  refine ⟨2 * U.card + 2, hSfin.toFinset, 1, one_pos, fun v w hv hw hvw hsep => ?_⟩
  set Q : Finset (ℝ × ℝ) := U.image (chart · t) ∪ U.image (chart · (-t)) ∪ {v, w} with hQdef
  have htt : |t| ≤ t ∧ |-t| ≤ t := by simp [abs_of_pos ht]
  obtain ⟨V, act', vec, Ψ, hdeep, hvec, hinj, hQv, hfree, ⟨Sv, hSc, hS⟩, hΨ, hΨ1⟩ :=
    L.exists_vertices htor Q fun q hq => by
      simp only [hQdef, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hq
      rcases hq with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | rfl | rfl
      exacts [⟨ε, hε, (hU u hu).2 _ htt.1⟩, ⟨ε, hε, (hU u hu).2 _ htt.2⟩, hv, hw]
  have hR : ∀ u ∈ U, chart u t ∈ Q := fun u hu =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (chart · t) hu))
  have hLf : ∀ u ∈ U, chart u (-t) ∈ Q := fun u hu =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (chart · (-t)) hu))
  have habs : ∀ {s : ℝ}, s ^ 2 = 1 → |s| = 1 := fun {s} hs => by
    rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hunit : ∀ {s : ℝ}, s ^ 2 = 1 → s ≠ 0 := fun hs h => by simp [h] at hs
  -- given directions are vertices
  have hvert : ∀ q ∈ Q, q ≠ 0 → ∃ x, ∃ r : ℝ, r ≠ 0 ∧ vec x = r • q := by
    intro q hq hq0
    obtain ⟨x, hx⟩ := hQv q hq 1
    have hx' : det₂ q (vec x) = 0 := by
      rcases L.mat_one with h | h <;> rw [h] at hx
      · rw [act_one] at hx; rw [det₂_comm, hx, neg_zero]
      · rw [act_neg, act_one, ← neg_one_smul ℝ q, det₂_smul_right] at hx
        rw [det₂_comm]; linarith
    obtain ⟨r, hr⟩ := exists_smul_of_det₂_eq_zero hq0 hx'
    exact ⟨x, r, fun h => (hdeep x).ne_zero (by rw [← hr, h, zero_smul]), hr.symm⟩
  -- the order is invariant
  have hsmul : ∀ (g : G) {a b c : V}, Cyc (vec (g • a)) (vec (g • b)) (vec (g • c)) ↔
      Cyc (vec a) (vec b) (vec c) := fun g {a b c} => by
    obtain ⟨_, h₁, e₁⟩ := hvec g a
    obtain ⟨_, h₂, e₂⟩ := hvec g b
    obtain ⟨_, h₃, e₃⟩ := hvec g c
    rw [e₁, e₂, e₃, cyc_smul (hunit h₁) (hunit h₂) (hunit h₃), cyc_act]
  -- vertices labelled one lie in covering arcs, which hold finitely many vertices
  have hone : ∀ x, Ψ x = 1 → ∃ u ∈ U, ∃ α : ℝ, α ≠ 0 ∧ ∃ β, |β| < t ∧ vec x = α • chart u β := by
    intro x hx
    refine hcov _ ?_
    have := hΨ1 x
    rw [hx, inv_one] at this
    rcases L.mat_one with h | h <;> rw [h] at this
    · rwa [act_one] at this
    · rw [act_neg, act_one] at this
      simpa using this.smul (neg_ne_zero.2 one_ne_zero)
  have hbetween : ∀ {u}, u ∈ U → ∀ {a b : V} {p q r s : ℝ}, r ≠ 0 → s ≠ 0 → -t ≤ p → p < q →
      q ≤ t → vec a = r • chart u p → vec b = s • chart u q → ∀ z, Cyc (vec a) (vec z) (vec b) →
      ∃ α : ℝ, α ≠ 0 ∧ ∃ γ, |γ| ≤ t ∧ vec z = α • chart u γ := by
    intro u hu a b p q r s hr hs hp hpq hq ha hb z hz
    rw [ha, hb, ← one_smul ℝ (vec z), cyc_smul hr one_ne_zero hs] at hz
    obtain ⟨α, hα, γ, h₁, h₂, e⟩ := exists_eq_smul_chart (hU u hu).1 hpq hz
    exact ⟨α, hα, γ, abs_le.2 ⟨by linarith, by linarith⟩, e⟩
  have hfinV : ∀ {u}, u ∈ U →
      {x | ∃ α : ℝ, α ≠ 0 ∧ ∃ γ, |γ| ≤ t ∧ vec x = α • chart u γ}.Finite := fun hu =>
    L.finite_chart hε hdeep hvec hS (hU _ hu).2
  have hne_of : ∀ {u}, u ∈ U → ∀ {a b : V} {p q r s : ℝ}, r ≠ 0 → s ≠ 0 → p ≠ q →
      vec a = r • chart u p → vec b = s • chart u q → a ≠ b := by
    intro u hu a b p q r s hr hs hpq ha hb hab
    have h := det₂_self (vec a)
    nth_rw 2 [hab] at h
    rw [ha, hb, det₂_smul_left, det₂_smul_right, det₂_chart_chart (hU u hu).1] at h
    simp [hr, hs, sub_eq_zero, hpq.symm] at h
  -- neighbours
  have hnext : ∀ x, ∃ y, y ≠ x ∧ (∀ z, ¬ Cyc (vec x) (vec z) (vec y)) ∧
      L.Deep ε (vec ((Ψ x)⁻¹ • y)) := by
    intro x
    set x₁ := (Ψ x)⁻¹ • x
    obtain ⟨u, hu, α, hα, β, hβ, hx⟩ := hone x₁ (by simp only [x₁, hΨ, inv_mul_cancel])
    obtain ⟨e, r, hr, he⟩ := hvert (chart u t) (hR u hu)
      ((hU u hu).2 t htt.1).1
    obtain ⟨hb₁, hb₂⟩ := abs_lt.1 hβ
    have hsub := hbetween hu hα hr hb₁.le hb₂ le_rfl hx he
    obtain ⟨y, hy, hmin⟩ := exists_first ((hfinV hu).subset fun z hz => hsub z hz)
    refine ⟨Ψ x • y, ?_, fun z hz => hmin ((Ψ x)⁻¹ • z) ?_, ?_⟩
    · intro h
      have hyx : y = x₁ := by simp only [x₁]; rw [eq_inv_smul_iff, h]
      rcases hy with rfl | hy
      · exact hne_of hu hα hr hb₂.ne hx he hyx.symm
      · rw [hyx] at hy; simp [Cyc, det₂_self] at hy
    · have := (hsmul (Ψ x)⁻¹).2 hz
      rwa [inv_smul_smul] at this
    · rw [inv_smul_smul]
      rcases hy with rfl | hy
      · rw [he]; exact ((hU u hu).2 t htt.1).smul hr
      · obtain ⟨α', hα', γ, hγ, e'⟩ := hsub y hy
        rw [e']; exact ((hU u hu).2 γ hγ).smul hα'
  choose next hnext_ne hnext_cyc hnext_deep using hnext
  have hd0 : ∀ {a b : V}, a ≠ b → det₂ (vec a) (vec b) ≠ 0 := fun h h0 => h (hinj _ _ h0)
  -- few translates
  set cost : V → V → ℝ := fun a b => |det₂ (vec a) (vec b)| with hcost
  have hcost_smul : ∀ (g : G) a b, cost (g • a) (g • b) = cost a b := fun g a b => by
    obtain ⟨_, h₁, e₁⟩ := hvec g a
    obtain ⟨_, h₂, e₂⟩ := hvec g b
    simp only [hcost, e₁, e₂, det₂_smul_left, det₂_smul_right, det₂_act, abs_mul]
    rw [habs h₁, habs h₂, one_mul, one_mul]
  have hcost_fin : ∀ (a : V) (C : ℝ), {b | cost a b ≤ C}.Finite := fun a C => by
    refine ((Sv.finite_toSet.biUnion fun q _ =>
      (L.finite_abs_det₂_le (hdeep a) (hdeep q) C).image (· • q))).subset ?_
    intro b (hb : _ ≤ C)
    obtain ⟨g, q, hq, rfl⟩ := hS b
    refine mem_biUnion hq ⟨g, ?_, rfl⟩
    obtain ⟨_, h₁, e₁⟩ := hvec g q
    rw [show cost a (g • q) = |det₂ (vec a) (act (L.mat g) (vec q))| by
      simp only [hcost, e₁, det₂_smul_right, abs_mul, habs h₁, one_mul]] at hb
    exact hb
  have hptol : ∀ {a b c d : V}, Cyc (vec a) (vec c) (vec b) → Cyc (vec b) (vec d) (vec a) →
      cost a b * cost c d = cost a c * cost b d + cost a d * cost b c := fun h₁ h₂ =>
    abs_det₂_mul_of_cyc h₁ h₂
  let K : Chords.Circle G V :=
    { cyc := fun a b c => Cyc (vec a) (vec b) (vec c)
      rot := cyc_rot
      asymm := cyc_asymm
      trans := cyc_trans
      total := fun h₁ h₂ h₃ => cyc_or_cyc (hd0 h₁) (hd0 h₂) (hd0 h₃)
      smul_iff := fun g {a b c} => hsmul g
      free := hfree
      orbits := ⟨Sv, hS⟩
      next := next
      next_ne := hnext_ne
      not_cyc_next := hnext_cyc
      finite_linked := fun a b c d => by
        set B := cost a b * cost c d
        have hinjs : ∀ q : V, Function.Injective fun g : G => g • q := fun q g g' h => by
          have : (g'⁻¹ * g) • q = q := by rw [mul_smul, show g • q = g' • q from h, inv_smul_smul]
          exact (inv_mul_eq_one.1 (hfree _ _ this)).symm
        refine (((hcost_fin a √B).preimage (hinjs c).injOn).union
          ((hcost_fin b √B).preimage (hinjs d).injOn)).subset fun g hg => ?_
        have he : cost a (g • c) * cost b (g • d) + cost a (g • d) * cost b (g • c) = B := by
          rw [← hptol hg.1 hg.2, hcost_smul]
        by_contra hnot
        simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_le] at hnot
        have hB : 0 < B :=
          mul_pos (abs_pos.2 (hd0 fun e => by
              have h := hg.1; rw [e] at h; simp [Cyc, det₂_self] at h))
            (abs_pos.2 (hd0 fun e => cyc_asymm hg.1 (e ▸ hg.2)))
        have h2 : √B * √B < cost a (g • c) * cost b (g • d) :=
          mul_lt_mul hnot.1 hnot.2.le (Real.sqrt_pos.2 hB) (abs_nonneg _)
        rw [Real.mul_self_sqrt (mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h2
        have : 0 ≤ cost a (g • d) * cost b (g • c) := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith }
  let Lc : Chords.Cost K :=
    { toFun := cost
      pos := fun h => abs_pos.2 (hd0 h)
      smul := hcost_smul
      finite_le := hcost_fin
      ptolemy := by
        rintro a b c d (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact hptol h₁ h₂
        · exact abs_det₂_mul_of_cyc' h₁ h₂ }
  obtain ⟨xv, rv, hrv, hxv⟩ := hvert v (by simp [hQdef]) hv.ne_zero
  obtain ⟨xw, rw', hrw, hxw⟩ := hvert w (by simp [hQdef]) hw.ne_zero
  refine ⟨V, act', ?_, K, ⟨Lc⟩, ?_, ?_, Ψ, hΨ, fun x => ?_, xv, xw, ?_, fun g hl => hsep g ?_,
    ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hne
    refine Infinite.of_injective (fun n : ℕ => g ^ n • xv) fun i j
        (hij : g ^ i • xv = g ^ j • xv) => ?_
    wlog hlt : i ≤ j generalizing i j
    · exact (this j i hij.symm (le_of_not_ge hlt)).symm
    by_contra hne'
    refine hg (htor g (j - i) (by omega) (hfree _ (g ^ i • xv) ?_))
    rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hlt, ← hij]
  · intro g hg x hcyc
    set M := L.mat g
    have hstep : ∀ y : V, ∃ s : ℝ, s ≠ 0 ∧ vec (g • y) = s • act M (vec y) := fun y =>
      let ⟨s, hs, e⟩ := hvec g y; ⟨s, hunit hs, e⟩
    have htri : ∀ y : V, K.cyc y (g • y) (g • g • y) →
        Cyc (vec y) (act M (vec y)) (act M (act M (vec y))) := fun y h => by
      obtain ⟨s, hs, e⟩ := hstep y
      obtain ⟨s', hs', e'⟩ := hstep (g • y)
      have h' : Cyc ((1 : ℝ) • vec y) (s • act M (vec y)) ((s' * s) • act M (act M (vec y))) := by
        rw [one_smul, ← smul_smul, show s • act M (act M (vec y)) = act M (s • act M (vec y)) by
          rw [act_smul], ← e, ← e']
        exact h
      rwa [cyc_smul one_ne_zero hs (mul_ne_zero hs' hs)] at h'
    have hQeq : ∀ y : V, det₂ (vec (g • y)) (act M (vec (g • y))) =
        det₂ (vec y) (act M (vec y)) := fun y => by
      obtain ⟨s, hs, e⟩ := hvec g y
      rw [e, det₂_act_smul, hs, one_mul, det₂_act]
    have hpow : ∀ m : ℤ, det₂ (vec (g ^ m • x)) (act M (vec (g ^ m • x))) =
        det₂ (vec x) (act M (vec x)) := by
      intro m
      induction m using Int.induction_on with
      | zero => rw [zpow_zero, one_smul]
      | succ i ih => rw [← ih, add_comm, zpow_one_add, mul_smul, hQeq]
      | pred i ih =>
        have h := hQeq (g ^ (-(i : ℤ) - 1) • x)
        rw [← mul_smul, ← zpow_one_add, add_sub_cancel] at h
        rw [← h, ih]
    have hD : det₂ (vec x) (act M (vec x)) ≠ 0 := fun h0 => by
      have h := htri x hcyc
      simp [Cyc, h0] at h
    obtain ⟨z, hz⟩ := L.exists_vertex_det₂_act_neg htor hdeep hvec hε ht (fun u hu => (hU u hu).2)
      hcov (fun u hu => hvert _ (hR u hu)
        ((hU u hu).2 t htt.1).1) hg (hhyp g hg) hD
    refine ⟨z, fun m => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [h, hpow] at hz
      nlinarith [mul_self_nonneg (det₂ (vec x) (act M (vec x)))]
    · have h1 : K.cyc (g ^ m • x) (g • g ^ m • x) (g • g • g ^ m • x) := by
        have hcomm : ∀ y : V, g • g ^ m • y = g ^ m • g • y := fun y => by
          rw [← mul_smul, ← mul_smul, (Commute.refl g).zpow_right m |>.eq]
        rw [hcomm, hcomm, K.smul_iff]; exact hcyc
      rw [add_comm, zpow_one_add, mul_smul] at h
      obtain ⟨s, hs, e⟩ := hstep (g ^ m • x)
      have h2 : Cyc ((1 : ℝ) • vec (g ^ m • x)) ((1 : ℝ) • vec z)
          (s • act M (vec (g ^ m • x))) := by
        rw [one_smul, one_smul, ← e]; exact h
      rw [cyc_smul one_ne_zero one_ne_zero hs] at h2
      have h3 := det₂_act_mul_pos (htri _ h1) h2
      rw [hpow] at h3
      linarith
  · calc Nat.card (orbitRel.Quotient G V)
        ≤ Nat.card Sv := by
          refine Nat.card_le_card_of_surjective
            (fun q : Sv => (Quotient.mk (orbitRel G V) q.1 : orbitRel.Quotient G V))
            (Quotient.ind fun x => ?_)
          obtain ⟨g, q, hq, rfl⟩ := hS x
          exact ⟨⟨q, hq⟩, Quotient.sound ⟨g⁻¹, inv_smul_smul g q⟩⟩
      _ ≤ Q.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hSc
      _ ≤ (U.image (chart · t)).card + (U.image (chart · (-t))).card + ({v, w} : Finset _).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ 2 * U.card + 2 := by
          have := Finset.card_image_le (s := U) (f := (chart · t))
          have := Finset.card_image_le (s := U) (f := (chart · (-t)))
          have := Finset.card_le_two (a := v) (b := w)
          omega
  · show (Ψ x)⁻¹ * Ψ (next x) ∈ hSfin.toFinset
    rw [Finite.mem_toFinset, ← hΨ]
    set y := (Ψ x)⁻¹ • next x
    exact ⟨(Ψ y)⁻¹, ⟨vec y, (hnext_deep x).mono (min_le_right _ _),
      (hΨ1 y).mono (min_le_left _ _)⟩, inv_inv _⟩
  · intro h
    have h1 := det₂_self (vec xv)
    nth_rw 2 [h] at h1
    rw [hxv, hxw, det₂_smul_left, det₂_smul_right] at h1
    simp [hrv, hrw, hvw] at h1
  · obtain ⟨s, hs, e⟩ := hvec g xv
    obtain ⟨s', hs', e'⟩ := hvec g xw
    have hS' : Separates (vec xv) (vec xw) (vec (g • xv)) (vec (g • xw)) := by
      rcases hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact separates_of_cyc h₁ h₂
      · exact (separates_of_cyc h₁ h₂).swap
    rw [e, e', hxv, hxw, act_smul, act_smul, smul_smul, smul_smul,
      separates_smul hrv hrw (mul_ne_zero (hunit hs) hrv) (mul_ne_zero (hunit hs') hrw)] at hS'
    exact hS'
  · have := (hΨ1 xv).smul (inv_ne_zero hrv)
    rwa [hxv, act_smul, smul_smul, inv_mul_cancel₀ hrv, one_smul] at this
  · have := (hΨ1 xw).smul (inv_ne_zero hrw)
    rwa [hxw, act_smul, smul_smul, inv_mul_cancel₀ hrw, one_smul] at this

end Lift

end LowDimensionalTopology.Lerf.PlaneVec
