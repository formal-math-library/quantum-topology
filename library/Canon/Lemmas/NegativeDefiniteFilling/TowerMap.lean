/-
Maps of towers given by coefficients, as the maps of negative definite cobordisms are.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# Maps of towers given by coefficients

The map of a two-handle cobordism sends `[x, i]` to the sum of `f x y n • [y, i - n]`.  When it
commutes with the differentials of the infinity complexes and moves every degree by `t`, it
descends to the plus complexes.  When it is onto on `HF^∞`, the bottom of the first tower plus the
shift of the degrees is at most the bottom of the second.  Such maps compose.

## Main results

* `FloerAnalysis.GradedTower.IsTowerMap`: a homogeneous chain map given by coefficients.
* `FloerAnalysis.GradedTower.IsTowerMap.bottom_add_le`: the inequality of the bottoms.
* `FloerAnalysis.GradedTower.IsTowerMap.comp`: the composite of two such maps.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis

namespace GradedTower

open FlavourLevels PolynomialHomology

variable {R : Type*} [CommRing R] {G G' G'' : Type*}

/-- The coefficients `f` vanish at negative multiplicities, give a chain map of the infinity
complexes with coefficients `c` and `c'`, and send degree `k` to degree `k + t`. -/
structure IsTowerMap (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) (M : G → ℤ) (M' : G' → ℤ)
    (t : ℤ) (f : G → G' → ℤ → R) : Prop where
  /-- No count at a negative multiplicity. -/
  eq_zero_of_neg : ∀ x y n, n < 0 → f x y n = 0
  /-- A count from `[x, i]` to `[y, i - n]` moves the degree by `t`. -/
  degree_eq : ∀ x y n, f x y n ≠ 0 → M' y = M x + t + 2 * n
  /-- The map commutes with the differentials of the infinity complexes. -/
  comm : ∀ v, levelDifferential c' Flavour.infinity.levels
    (levelMap f Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v)

namespace IsTowerMap

variable {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {c'' : G'' → G'' → ℤ → R}
  {M : G → ℤ} {M' : G' → ℤ} {M'' : G'' → ℤ} {t t' : ℤ}
  {f : G → G' → ℤ → R} {f' : G' → G'' → ℤ → R}

/-- Between two generators at most one multiplicity counts. -/
theorem isSummable (hf : IsTowerMap c c' M M' t f) (L : Set ℤ) : IsSummable f L :=
  isSummable_of_finite (fun x y => Set.Subsingleton.finite fun n hn m hm => by
    have := hf.degree_eq x y n hn
    have := hf.degree_eq x y m hm
    omega) L

variable [Finite G']

open Classical in
/-- The map carries the part of degree `k` to the part of degree `k + t`. -/
theorem map_filter (hf : IsTowerMap c c' M M' t f) {L : Set ℤ} (v : G × L →₀ R) (k : ℤ) :
    levelMap f L (v.filter fun p => levelDegree M p = k) =
      (levelMap f L v).filter fun p => levelDegree M' p = k + t := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.filter_zero]
  | add a b ha hb => rw [Finsupp.filter_add, map_add, ha, hb, map_add, Finsupp.filter_add]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [Finsupp.filter_apply, levelMap_single_apply (hf.isSummable L)]
    by_cases h0 : f x y ((i : ℤ) - j) = 0
    · by_cases hx : levelDegree M (x, i) = k
      · rw [Finsupp.filter_single_of_pos (p := fun p => levelDegree M p = k) (h := hx),
          levelMap_single_apply (hf.isSummable L), h0]
        simp
      · rw [Finsupp.filter_single_of_neg (p := fun p => levelDegree M p = k) (h := hx), map_zero,
          h0]
        simp
    · have hd := hf.degree_eq x y _ h0
      by_cases hx : levelDegree M (x, i) = k
      · rw [Finsupp.filter_single_of_pos (p := fun p => levelDegree M p = k) (h := hx),
          levelMap_single_apply (hf.isSummable L), if_pos]
        simp only [levelDegree] at hx ⊢
        omega
      · rw [Finsupp.filter_single_of_neg (p := fun p => levelDegree M p = k) (h := hx), map_zero,
          if_neg, Finsupp.coe_zero, Pi.zero_apply]
        simp only [levelDegree] at hx ⊢
        omega

omit [Finite G'] in
/-- The quotient by the negative levels commutes with the map. -/
theorem projection_levelMap [Finite G'] (hf : IsTowerMap c c' M M' t f)
    (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G' (levelMap f Flavour.infinity.levels v) =
      levelMap f Flavour.plus.levels (plusProjection R G v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    classical
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [projection_apply, levelMap_single_apply (hf.isSummable _)]
    by_cases hi : (i : ℤ) ∈ Flavour.plus.levels
    · have e : plusProjection R G (Finsupp.single (x, i) r) =
          Finsupp.single (x, (⟨(i : ℤ), hi⟩ : Flavour.plus.levels)) r := by
        simp [plusProjection, hi]
      rw [e, levelMap_single_apply (hf.isSummable _)]
    · have e : plusProjection R G (Finsupp.single (x, i) r) = 0 := by
        simp [plusProjection, hi]
      have hk : (0 : ℤ) ≤ k := k.2
      have hi' : (i : ℤ) < 0 := lt_of_not_ge hi
      rw [e, map_zero, hf.eq_zero_of_neg _ _ _ (by dsimp only; omega), mul_zero,
        Finsupp.coe_zero, Pi.zero_apply]

/-- The map commutes with the differentials of the plus complexes. -/
theorem comm_plus [Finite G] (hf : IsTowerMap c c' M M' t f) (H : IsGradedBy c M)
    (H' : IsGradedBy c' M') (w : G × Flavour.plus.levels →₀ R) :
    levelDifferential c' Flavour.plus.levels (levelMap f Flavour.plus.levels w) =
      levelMap f Flavour.plus.levels (levelDifferential c Flavour.plus.levels w) := by
  obtain ⟨v, e⟩ : ∃ v, plusProjection R G v = w := by
    induction w using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' + b', by rw [map_add, ha', hb']⟩
    | single p r =>
      classical
      obtain ⟨x, i⟩ := p
      have e : ∀ (j : Flavour.infinity.levels) (hj : (j : ℤ) ∈ Flavour.plus.levels),
          plusProjection R G (Finsupp.single (x, j) r) =
            Finsupp.single (x, (⟨(j : ℤ), hj⟩ : Flavour.plus.levels)) r := fun j hj => by
        simp [plusProjection, hj]
      exact ⟨_, e ⟨(i : ℤ), trivial⟩ i.2⟩
  rw [← e, ← hf.projection_levelMap, ← projection_differential H', hf.comm,
    hf.projection_levelMap, projection_differential H]

/-- **The inequality of the bottoms**: a homogeneous map given by coefficients that is onto on
`HF^∞` raises the bottom of the tower by no less than the shift of the degrees. -/
theorem bottom_add_le [Finite G] (hf : IsTowerMap c c' M M' t f) (H : IsGradedBy c M)
    (H' : IsGradedBy c' M')
    (hsurj : ∀ v', levelDifferential c' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
        levelMap f Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c' Flavour.infinity.levels))
    {a a' d d' : ℚ} (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') :
    d + (t + a' - a) ≤ d' := by
  classical
  obtain ⟨k', g', hg', hi', hne', rfl⟩ := hd'.1
  obtain ⟨h', hh', hh'g⟩ := exists_mem_infinityPiece H' hg' hi'
  obtain ⟨v', hv', hs', rfl⟩ := exists_of_mem_piece (H'.commute Flavour.infinity) hh'
  obtain ⟨v, hv, w, hw⟩ := hsurj v' hv'
  set v₀ := v.filter fun p => levelDegree M p = k' - t with hv₀def
  have hv₀ : levelDifferential c Flavour.infinity.levels v₀ = 0 :=
    (H.lowersByOne _).filter_cycle hv _
  have e' : levelMap f Flavour.infinity.levels v₀ - v' =
      levelDifferential c' Flavour.infinity.levels
        (w.filter fun p => levelDegree M' p = k' + 1) := by
    rw [(H'.lowersByOne _).map_filter, hw, add_sub_cancel_right, Finsupp.filter_sub, hv₀def,
      hf.map_filter, sub_add_cancel]
    congr 1
    refine ((Finsupp.filter_eq_self_iff _ _).2 fun p hp => ?_).symm
    by_contra hne
    exact hp ((Finsupp.mem_supported' R _).1 hs' p hne)
  have hw₀ : levelDifferential c Flavour.plus.levels (plusProjection R G v₀) = 0 := by
    rw [← projection_differential H, hv₀, map_zero]
  have hgp : cycleClass (H.commute Flavour.plus) (plusProjection R G v₀) hw₀ ∈
      levelPlusPiece c M (k' - t) := by
    refine cycleClass_mem_piece (H.commute Flavour.plus) ?_
    rw [hv₀def, projection_filter H]
    exact filter_mem_supported _ _
  have hgi : cycleClass (H.commute Flavour.plus) (plusProjection R G v₀) hw₀ ∈ levelInfinityImage c :=
    Submodule.subset_span ⟨_, (mapsToPlus_iff H v₀ hv₀ _).2 rfl⟩
  have hgne : ∀ r : R, r ≠ 0 →
      C r • cycleClass (H.commute Flavour.plus) (plusProjection R G v₀) hw₀ ≠ 0 := by
    intro r hr h0
    rw [C_smul_cycleClass (H.commute Flavour.plus) r _ hw₀] at h0
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H.commute Flavour.plus)).1 h0
    apply hne' r hr
    obtain rfl := (mapsToPlus_iff H' v' hv' g').1 hh'g
    refine (C_smul_cycleClass (H'.commute Flavour.plus) r _ _).trans
      ((cycleClass_eq_zero (H'.commute Flavour.plus)).2 ?_)
    refine
      ⟨levelMap f Flavour.plus.levels u -
        r • plusProjection R G' (w.filter fun p => levelDegree M' p = k' + 1), ?_⟩
    rw [map_sub, hf.comm_plus H H', hu, map_smul, ← hf.projection_levelMap, map_smul,
      ← projection_differential H', ← e', map_sub, smul_sub, sub_sub_cancel]
  have := hd.2 ⟨k' - t, _, hgp, hgi, hgne, rfl⟩
  push_cast at this
  linarith

/-- **The composite** of two homogeneous maps given by coefficients is one again, of the sum of
the two shifts. -/
theorem comp [Finite G''] (hf : IsTowerMap c c' M M' t f) (hf' : IsTowerMap c' c'' M' M'' t' f') :
    IsTowerMap c c'' M M'' (t + t') (convolve f f') := by
  have hdeg : ∀ x z n, convolve f f' x z n ≠ 0 → M'' z = M x + (t + t') + 2 * n := by
    intro x z n hn
    obtain ⟨y, hy⟩ : ∃ y, ∑ k ∈ Finset.Icc 0 n, f x y k * f' y z (n - k) ≠ 0 := by
      by_contra h
      refine hn ?_
      simp only [convolve]
      simp only [not_exists, not_not] at h
      simp [h]
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have h1 := hf.degree_eq x y k (left_ne_zero_of_mul hk)
    have h2 := hf'.degree_eq y z _ (right_ne_zero_of_mul hk)
    omega
  refine ⟨fun x z n hn => ?_, hdeg, fun v => ?_⟩
  · simp only [convolve, Finset.Icc_eq_empty_of_lt hn, Finset.sum_empty, finsum_zero]
  · have : (Flavour.infinity.levels).OrdConnected := ordConnected_levels _
    have hs : IsSummable (convolve f f') Flavour.infinity.levels :=
      isSummable_of_finite (fun x z => Set.Subsingleton.finite fun n hn m hm => by
        have := hdeg x z n hn
        have := hdeg x z m hm
        omega) _
    rw [← levelMap_comp hf.eq_zero_of_neg hf'.eq_zero_of_neg (hf.isSummable _)
      (hf'.isSummable _) hs, LinearMap.comp_apply, LinearMap.comp_apply, hf'.comm, hf.comm]

end IsTowerMap

end GradedTower

end FloerAnalysis

end
