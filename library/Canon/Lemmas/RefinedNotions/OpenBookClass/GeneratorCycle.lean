/-
The homogeneous hat cycle over a generator of the plus homology.
-/
import Canon.HeegaardFloer.PlusGenerator
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.RefinedNotions.OpenBookClass.LeadingCycle

/-!
# The cycle over a generator of the plus homology

Let the generators carry degrees modulo `s ≥ 3`, such that arrows of multiplicity `n` raise them by
`2 n - 1`.  Let a hat cycle be homogeneous and let its image generate the plus homology freely.  The
arrows of multiplicity one from this cycle form a hat cycle in the next degree that is no boundary.
So if the hat cycles are, up to boundaries, multiples of one cycle `x` in all degrees but that after
`x`, then the given cycle is a multiple of `x` by a unit.

## Main results

* `RefinedNotions.exists_unit_smul_add`: the cycle.
-/

open HeegaardFloer FloerAnalysis.FlavourLevels

namespace RefinedNotions

section Levels

variable (R G : Type*) [CommRing R]

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

variable {R G} {L L' L'' : Set ℤ} {c : G → G → ℤ → R}

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

open Classical in
/-- A coordinate of a chain that is shifted twice. -/
private theorem levelShift_twice_apply (e e' : ℤ) (v : G × L →₀ R) (x : G) (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0
      else 0 := by
  by_cases h : (k : ℤ) - e' ∈ L'
  · rw [levelShift_apply, dif_pos h, if_pos h]
    exact levelShift_apply e v x ⟨_, h⟩
  · rw [levelShift_apply, dif_neg h, if_neg h]

/-- Multiplication by `U` is the shift of the levels by `-1`. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- On levels bounded below the sums of the differential are finite. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

/-- The coefficients of the differential of a basis element. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    have hinj : Function.Injective fun p : G × L => (p.1, (p.2 : ℤ)) := fun p q h =>
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
    refine (((Set.finite_univ : (Set.univ : Set G).Finite).prod
      (Set.finite_iUnion fun z => hfin x z i i.2)).preimage hinj.injOn).subset fun p hp => ?_
    refine ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun h0 =>
      Function.mem_support.1 hp ?_⟩⟩
    exact (congrArg (Finsupp.single p) h0).trans (Finsupp.single_zero p)
  have h : levelDifferential c L (Finsupp.single (x, i) r) =
      r • (finsum fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) := by
    simp only [levelDifferential, Finsupp.linearCombination_single]
  have h2 : (finsum fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, k) =
      finsum fun p : G × L => Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) :=
    (Finsupp.applyAddHom (y, k) : (G × L →₀ R) →+ R).map_finsum hs
  rw [h, Finsupp.smul_apply, smul_eq_mul, h2, finsum_eq_single _ (y, k)]
  · simp only [Finsupp.single_eq_same]
  · exact fun p hp => Finsupp.single_eq_of_ne hp.symm

open Classical in
/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (h : ∀ i ∈ L, ∀ k ∈ L', k ≤ i + e → i + e ∈ L' ∧ k - e ∈ L) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hs : levelShift R G e L L' (Finsupp.single (x, i) r) =
        r • if h : (i : ℤ) + e ∈ L' then Finsupp.single (x, ⟨(i : ℤ) + e, h⟩) 1 else 0 := by
      rw [levelShift, Finsupp.linearCombination_single]
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply, hs]
    by_cases hk : (k : ℤ) ≤ i + e
    · obtain ⟨h1, h2⟩ := h i i.2 k k.2 hk
      rw [dif_pos h2, dif_pos h1, Finsupp.smul_single, smul_eq_mul, mul_one,
        levelDifferential_single_apply hfin, levelDifferential_single_apply hfin']
      exact congrArg (fun n => r * c x y n)
        (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k by ring)
    · refine Eq.trans (b := (0 : R)) ?_ (Eq.symm ?_)
      · split_ifs with h'
        · rw [levelDifferential_single_apply hfin]
          exact mul_eq_zero_of_right r
            (hneg _ _ _ (show (i : ℤ) - ((k : ℤ) - e) < 0 by omega))
        · rfl
      · split_ifs with h'
        · rw [Finsupp.smul_single, smul_eq_mul, mul_one, levelDifferential_single_apply hfin']
          exact mul_eq_zero_of_right r (hneg _ _ _ (show (i : ℤ) + e - (k : ℤ) < 0 by omega))
        · rw [smul_zero, map_zero, Finsupp.zero_apply]

end Levels

variable {R G : Type*} [CommRing R] [Nontrivial R] [Finite G] {c : G → G → ℤ → R} {deg : G → ℤ}
  {s : ℤ}

/-- **The cycle over a generator** is a multiple of `x` by a unit. -/
theorem exists_unit_smul_add (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0)
    (hdeg : ∀ x y n, c x y n ≠ 0 → deg y ≡ deg x + 2 * n - 1 [ZMOD s]) (hs : 3 ≤ s)
    {x : G × Flavour.hat.levels →₀ R} (hx : levelDifferential c Flavour.hat.levels x = 0) {d : ℤ}
    (h : ∀ (e : ℤ) (z : G × Flavour.hat.levels →₀ R), ¬e ≡ d + 1 [ZMOD s] →
      levelDifferential c Flavour.hat.levels z = 0 → (∀ p, z p ≠ 0 → deg p.1 ≡ e [ZMOD s]) →
        ∃ (u : R) (b : _), (¬e ≡ d [ZMOD s] → u = 0) ∧
          z = u • x + levelDifferential c Flavour.hat.levels b)
    {v : G × Flavour.hat.levels →₀ R} (hv : levelDifferential c Flavour.hat.levels v = 0) {e : ℤ}
    (hve : ∀ p, v p ≠ 0 → deg p.1 ≡ e [ZMOD s])
    (hgen : ∀ w, levelDifferential c Flavour.plus.levels w = 0 → ∃ (k : R) (b : _),
      w = k • levelShift R G 0 Flavour.hat.levels Flavour.plus.levels v +
        levelDifferential c Flavour.plus.levels b)
    (hfree : ∀ (k : R) b, k • levelShift R G 0 Flavour.hat.levels Flavour.plus.levels v =
      levelDifferential c Flavour.plus.levels b → k = 0) :
    ∃ (u : Rˣ) (b : _), v = (u : R) • x + levelDifferential c Flavour.hat.levels b := by
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have hfH := fun x y i (_ : i ∈ Flavour.hat.levels) =>
    finite_of_bddBelow (c := c) hneg ⟨0, fun i hi => ((mH i).1 hi).ge⟩ x y i
  have hfP := fun x y i (_ : i ∈ Flavour.plus.levels) =>
    finite_of_bddBelow (c := c) hneg ⟨0, fun i hi => (mP i).1 hi⟩ x y i
  have : Finite Flavour.hat.levels := Set.finite_singleton (0 : ℤ)
  set δ := levelDifferential c Flavour.plus.levels
  set A := levelDifferential c Flavour.hat.levels
  set ι := levelShift R G 0 Flavour.hat.levels Flavour.plus.levels
  set ρ := levelShift R G 0 Flavour.plus.levels Flavour.hat.levels
  set U := lowerLevel R G Flavour.plus.levels
  set V := levelShift R G 1 Flavour.plus.levels Flavour.plus.levels
  have hι : ∀ v, ι (A v) = δ (ι v) := fun v => levelShift_levelDifferential hfH hfP hneg 0
    (fun i hi k hk => by simp only [mH, mP] at hi hk ⊢; omega) v
  have hUδ : ∀ v, U (δ v) = δ (U v) := fun v => by
    rw [show U = _ from lowerLevel_eq]
    exact levelShift_levelDifferential hfP hfP hneg (-1)
      (fun i hi k hk => by simp only [mP] at hi hk ⊢; omega) v
  have hUι : ∀ v, U (ι v) = 0 := fun v => Finsupp.ext fun ⟨x, k⟩ => by
    rw [show U = _ from lowerLevel_eq, levelShift_twice_apply]
    have := k.2
    simp only [mH, mP] at this ⊢
    split_ifs
    · omega
    all_goals rfl
  have hUV : ∀ u, U (V u) = u := fun u => Finsupp.ext fun ⟨x, k⟩ => by
    rw [show U = _ from lowerLevel_eq, levelShift_twice_apply]
    have := k.2
    simp only [mP] at this ⊢
    rw [if_pos (by omega), dif_pos (by omega)]
    congr
    omega
  have hρι : ∀ v, ρ (ι v) = v := fun u => Finsupp.ext fun ⟨x, k⟩ => by
    rw [levelShift_twice_apply]
    have := k.2
    simp only [mP, mH] at this ⊢
    rw [if_pos (by omega), dif_pos (by omega)]
    congr
    omega
  have hιρ : ∀ {u}, U u = 0 → ι (ρ u) = u := fun {u} hu => Finsupp.ext fun ⟨x, k⟩ => by
    rw [levelShift_twice_apply]
    have := k.2
    simp only [mP, mH] at this ⊢
    by_cases hk : (k : ℤ) = 0
    · rw [if_pos (by omega), dif_pos (by omega)]
      congr
      omega
    · rw [if_neg (by omega)]
      have h := DFunLike.congr_fun hu (x, ⟨(k : ℤ) - 1, (mP _).2 (by omega)⟩)
      rw [show U = _ from lowerLevel_eq, levelShift_apply,
        dif_pos ((mP _).2 (by dsimp only; omega))] at h
      refine h.symm.trans (congrArg u (Prod.ext rfl (Subtype.ext ?_)))
      exact show (k : ℤ) - 1 - -1 = k by ring
  -- the given cycle and the next one
  have hv0 : ∀ b, A b ≠ v := fun b hb => one_ne_zero (hfree 1 (ι b) (by rw [one_smul, ← hb, hι]))
  set t := ρ (δ (V (ι v)))
  have hιt : ι t = δ (V (ι v)) := hιρ (by rw [hUδ, hUV, ← hι, hv, map_zero])
  have ht : A t = 0 := by rw [← hρι (A t), hι, hιt, hsq, map_zero]
  have ht0 : ∀ b, A b ≠ t := fun b hb => by
    obtain ⟨k, b', hb'⟩ := hgen (V (ι v) - ι b) (by rw [map_sub, ← hι, hb, hιt, sub_self])
    have h1 := congrArg U hb'
    rw [map_sub, hUV, hUι, sub_zero, map_add, map_smul, hUι, smul_zero, zero_add, hUδ] at h1
    exact one_ne_zero (hfree 1 _ (by rw [one_smul, h1]))
  have hf : ∀ f : (G × Flavour.hat.levels →₀ R) →ₗ[R] R,
      (∀ p, v p ≠ 0 → f (Finsupp.single p 1) = 0) → f v = 0 := fun f hf => by
    rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [← mul_one (v p), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      hf p (Finsupp.mem_support_iff.1 hp), smul_zero]
  have hte : ∀ p, t p ≠ 0 → deg p.1 ≡ e + 1 [ZMOD s] := fun ⟨y, k⟩ hp => by
    by_contra hd
    refine hp (hf (Finsupp.lapply (y, k) ∘ₗ ρ ∘ₗ δ ∘ₗ V ∘ₗ ι) fun ⟨x, i, hi⟩ hxi => ?_)
    obtain rfl : i = 0 := hi
    have hk : (k : ℤ) = 0 := k.2
    have h1 : V (ι (Finsupp.single (x, ⟨0, (mH _).2 rfl⟩) 1)) =
        Finsupp.single (x, ⟨1, (mP _).2 zero_le_one⟩) 1 := by
      have h0 : (0 : ℤ) + 0 ∈ Flavour.plus.levels := (mP _).2 le_rfl
      have h1 : (0 : ℤ) + 0 + 1 ∈ Flavour.plus.levels := (mP _).2 zero_le_one
      simp only [ι, V, levelShift, Finsupp.linearCombination_single, one_smul, dif_pos h0,
        dif_pos h1]
      congr
    simp only [LinearMap.comp_apply, h1, Finsupp.lapply_apply]
    rw [levelShift_apply, dif_pos ((mP _).2 (by omega)), levelDifferential_single_apply hfP,
      one_mul]
    by_contra hc
    have h2 : deg y ≡ deg x + 2 * (1 - ((k : ℤ) - 0)) - 1 [ZMOD s] := hdeg _ _ _ hc
    rw [hk, show deg x + 2 * (1 - (0 - 0)) - 1 = deg x + 1 by ring] at h2
    exact hd (h2.trans ((hve _ hxi).add_right 1))
  -- the degree
  have hmod : ∀ {i j : ℤ}, i ≡ j [ZMOD s] → |i - j| < 3 → i = j := fun {i j} h h' =>
    sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h.symm.dvd (h'.trans_le hs))
  have hed : e ≡ d [ZMOD s] := by
    by_contra hed
    have hed' : e ≡ d + 1 [ZMOD s] := by
      by_contra hed'
      obtain ⟨u, b, hu, hb⟩ := h e v hed' hv hve
      exact hv0 b (by rw [hb, hu hed, zero_smul, zero_add])
    have h1 : ¬e + 1 ≡ d + 1 [ZMOD s] := fun h1 => hed (Int.ModEq.add_right_cancel' 1 h1)
    obtain ⟨u, b, hu, hb⟩ := h (e + 1) t h1 ht hte
    have h2 : ¬e + 1 ≡ d [ZMOD s] := fun h2 => by
      have h3 := hmod ((hed'.add_right 1).symm.trans h2)
        (by rw [show d + 1 + 1 - d = 2 by ring]; norm_num)
      omega
    exact ht0 b (by rw [hb, hu h2, zero_smul, zero_add])
  obtain ⟨u, b, -, hb⟩ := h e v (fun h1 => by
    have h3 := hmod (hed.symm.trans h1) (by rw [show d - (d + 1) = -1 by ring]; norm_num)
    omega) hv hve
  obtain ⟨k, b', hb'⟩ := hgen (ι x) (by rw [← hι, hx, map_zero])
  have hu : u * k = 1 := by
    refine (sub_eq_zero.1 (hfree (1 - u * k) (ι b + u • b') ?_)).symm
    have h1 := congrArg ι hb
    rw [map_add, map_smul, hb', hι] at h1
    rw [sub_smul, one_smul, map_add, map_smul, ← smul_smul]
    nth_rw 1 [h1]
    rw [smul_add]
    abel
  exact ⟨⟨u, k, hu, (mul_comm k u).trans hu⟩, b, hb⟩

end RefinedNotions
