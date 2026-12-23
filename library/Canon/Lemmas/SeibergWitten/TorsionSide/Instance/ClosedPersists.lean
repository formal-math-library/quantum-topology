/-
The series of a closed piece persist to nearby classes.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedPush

/-!
# Persistence on a closed piece

A closed piece has for each datum one series, the same for two data whose periods, for first Betti
number one, have the same sign.  For first Betti number one a nearby class is near in proportion;
otherwise data of two opposite classes exist and finitely many terms lie below level zero of
either, so the series is finite and its levels move continuously with the class.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_periods_ne_zero`: the class is non-zero.
* `SeibergWitten.TorsionSide.TorusManifold.Data.eventually_exists_mapSeries_relClass_eq`: the
  series persists.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory Module Manifold GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- Without ends the class of a datum is non-zero, for it pairs with every form. -/
theorem exists_periods_ne_zero (d : P.Data b) (hP : P.numEnds = 0) : ∃ j, d.periods j ≠ 0 := by
  by_contra h
  push Not at h
  simpa [h] using d.chamber hP d.endField d.isEndField

/-- **The series of a closed piece persist to nearby classes.**  Let the signs of every datum be
one sign times those of the monopoles and let every class other than zero have a datum.  Below
each level the series of a nearby class is that of the datum. -/
theorem eventually_exists_mapSeries_relClass_eq [CompactSpace P.carrier] [ConnectedSpace P.carrier]
    (hP : P.numEnds = 0) (m : P.H) {sgn : ∀ d : P.Data b, d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (d : P.Data b) (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn d (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (hex : ∀ x : Fin n → ℝ, x ≠ 0 → ∃ d : P.Data b, d.periods = x) (d : P.Data b) (k : ℝ) :
    ∀ᶠ x in 𝓝 d.periods, ∃ d' : P.Data b, d'.periods = x ∧ ∀ h, b.constr ℤ x h ≤ k →
      mapSeries (d'.relClass m) (sgn d') h =
        if b.constr ℤ d.periods h ≤ k + 1 then mapSeries (d.relClass m) (sgn d) h else 0 := by
  obtain ⟨j₀, hj₀⟩ := d.exists_periods_ne_zero hP
  have hp0 : d.periods ≠ 0 := fun h => hj₀ (by rw [h, Pi.zero_apply])
  have hcont : ∀ h, Continuous fun x : Fin n → ℝ => b.constr ℤ x h := fun h => by
    simp only [Basis.constr_apply_fintype, zsmul_eq_mul]
    fun_prop
  have hsign : n = 1 → ∀ᶠ x in 𝓝 d.periods, ∀ j, 0 < d.periods j * x j := by
    rintro rfl
    obtain rfl := Subsingleton.elim j₀ 0
    filter_upwards [((continuous_const.mul (continuous_apply (0 : Fin 1))).tendsto
      d.periods).eventually_const_lt (mul_self_pos.2 hj₀)] with x hx j
    rwa [Subsingleton.elim j 0]
  have hsum : n = 1 → ∀ (x : Fin n → ℝ) h, b.constr ℤ x h = ∑ j, (b.repr h j : ℝ) * x j :=
    fun _ x h => by simp [Basis.constr_apply_fintype, zsmul_eq_mul]
  -- below the level of the class near it are only terms below the next level
  have key : ∀ᶠ x in 𝓝 d.periods, ∀ h, mapSeries (d.relClass m) (sgn d) h ≠ 0 →
      b.constr ℤ x h ≤ k → b.constr ℤ d.periods h ≤ k + 1 := by
    by_cases hn : n = 1
    · subst hn
      obtain rfl := Subsingleton.elim j₀ 0
      have ht : Tendsto (fun x : Fin 1 → ℝ => k * (d.periods 0 / x 0)) (𝓝 d.periods) (𝓝 k) := by
        have := (tendsto_const_nhds (x := d.periods 0)).div
          ((continuous_apply (0 : Fin 1)).tendsto d.periods) hj₀
        simpa [div_self hj₀] using this.const_mul k
      filter_upwards [ht.eventually_le_const (lt_add_one k), hsign rfl] with x hx hs h _ hk
      simp only [hsum rfl, Fin.sum_univ_one] at hk ⊢
      have hx0 : x 0 ≠ 0 := right_ne_zero_of_mul (hs 0).ne'
      have hratio : 0 ≤ d.periods 0 / x 0 := by
        rw [← mul_div_mul_right _ _ hx0]
        exact div_nonneg (hs 0).le (mul_self_nonneg _)
      calc (b.repr h 0 : ℝ) * d.periods 0
          = (b.repr h 0 : ℝ) * x 0 * (d.periods 0 / x 0) := by field_simp
        _ ≤ k + 1 := (mul_le_mul_of_nonneg_right hk hratio).trans hx
    · obtain ⟨d₂, hd₂⟩ := hex (-d.periods) (neg_ne_zero.2 hp0)
      have heq : mapSeries (d.relClass m) (sgn d) = mapSeries (d₂.relClass m) (sgn d₂) :=
        mapSeries_relClass_eq hP m (fun h => absurd h hn) (hsgn d) (hsgn d₂)
      have hfin := ((d.finite_relClass_le_of_numEnds_eq_zero hP m 0).image (d.relClass m)).union
        ((d₂.finite_relClass_le_of_numEnds_eq_zero hP m 0).image (d₂.relClass m))
      filter_upwards [hfin.eventually_all.2 fun h _ => show ∀ᶠ x in 𝓝 d.periods,
          b.constr ℤ x h ≤ k → b.constr ℤ d.periods h ≤ k + 1 from
        (le_or_gt (b.constr ℤ d.periods h) (k + 1)).elim
          (fun h1 => .of_forall fun _ _ => h1) fun h1 =>
          (((hcont h).tendsto d.periods).eventually_const_lt
            ((lt_add_one k).trans h1)).mono fun _ h2 h3 => absurd h3 h2.not_ge] with x hx h hne
      refine hx h ?_
      rcases le_total (b.constr ℤ d.periods h) 0 with hle | hle
      · obtain ⟨z, -, hz⟩ := exists_of_mapSeries_ne_zero hne
        refine .inl ⟨z, ?_, hz⟩
        show b.constr ℤ d.periods (d.relClass m z) ≤ 0
        rwa [hz]
      · rw [heq] at hne
        obtain ⟨z, -, hz⟩ := exists_of_mapSeries_ne_zero hne
        refine .inr ⟨z, ?_, hz⟩
        show b.constr ℤ d₂.periods (d₂.relClass m z) ≤ 0
        rw [hz, hd₂, map_neg, LinearMap.neg_apply]
        linarith
  have hs' : ∀ᶠ x in 𝓝 d.periods, n = 1 → ∀ j, 0 < d.periods j * x j := by
    by_cases hn : n = 1
    exacts [(hsign hn).mono fun _ hx _ => hx, .of_forall fun _ h => absurd h hn]
  filter_upwards [key, hs', eventually_ne_nhds hp0] with x hkey hs hx0
  obtain ⟨d', hd'⟩ := hex x hx0
  refine ⟨d', hd', fun h hk => ?_⟩
  rw [← congrFun (mapSeries_relClass_eq hP m (fun hn => hd'.symm ▸ hs hn) (hsgn d) (hsgn d')) h]
  split_ifs with h1
  · rfl
  · by_contra h0
    exact h1 (hkey h h0 hk)

end SeibergWitten.TorsionSide.TorusManifold.Data

end
