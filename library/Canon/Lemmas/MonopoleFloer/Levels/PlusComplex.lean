/-
The plus complex of a Heegaard diagram as a complex with levels.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.MonopoleFloer.Levels.MatrixSquare
import Canon.Lemmas.MonopoleFloer.Levels.PlusPart
import Canon.Lemmas.MonopoleFloer.Levels.Shift

/-!
# The plus complex as a complex with levels

If every part of the matrix of a Heegaard diagram belongs to a complex, with the same degrees, then
the pairs of a generator and a natural number span a complex, the plus complex of the diagram.  The
number is the level of the pair, and the action lowers it by one.  The maps that take the pairs to
their counterparts identify parts of this complex with parts of the others.

## Main result

* `MonopoleFloer.LevelComplex.exists_plusComplex`: the plus complex and its correspondences.
-/

open Finsupp HeegaardFloer FloerAnalysis.FlavourLevels Set
open scoped Polynomial

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The generators may be renamed. -/
theorem IsCounterpart.comp_equiv {G G' : Type*} {A : G → ℝ} {n : G → G → R} {d : G → ZMod N}
    {S : Set ℤ} {a η : ℝ} {K : LevelComplex N R} {w ε}
    (h : IsCounterpart A n d S a η K w ε) (e : G' ≃ G) :
    IsCounterpart (A ∘ e) (fun p m => n (e p) (e m)) (d ∘ e) S a η K (w ∘ e) (ε ∘ e) where
  injOn _ hp _ hm hpm := e.injective (h.injOn hp hm hpm)
  degree_eq hm := h.degree_eq hm
  abs_level_sub_le hm _ hk hd := h.abs_level_sub_le hm hk hd
  exists_eq hk _ hx hxa := by
    obtain ⟨m, hm, rfl⟩ := h.exists_eq hk hx hxa
    exact ⟨e.symm m, by simpa using hm, by simp⟩
  differential_apply hp hm := h.differential_apply hp hm
  differential_eq_zero hp _ hx :=
    h.differential_eq_zero hp fun m hm => by simpa using hx (e.symm m) (by simpa using hm)

variable {G : Type} {A : G → ℝ} {c : G → G → ℤ → R} {d : G → ZMod N} {S : Set ℤ} {a η : ℝ}
  {K : LevelComplex N R} {w : G × ℕ → K.Generator} {ε : G × ℕ → Rˣ}

/-- There are finitely many pairs of bounded action. -/
theorem finite_setOf_add_le [Finite G] (A : G → ℝ) (b : ℝ) :
    {p : G × ℕ | A p.1 + p.2 ≤ b}.Finite :=
  (finite_iUnion fun x => (finite_singleton x).prod (finite_Iic ⌊b - A x⌋₊)).subset
    fun p (hp : A p.1 + p.2 ≤ b) => mem_iUnion.2 ⟨p.1, rfl, Nat.le_floor (by linarith)⟩

/-- The levels of the plus flavour are the natural numbers. -/
private def levelsEquiv : Flavour.plus.levels ≃ ℕ where
  toFun i := (i : ℤ).toNat
  invFun n := ⟨n, Int.natCast_nonneg n⟩
  left_inv i := Subtype.ext (Int.toNat_of_nonneg i.2)
  right_inv n := Int.toNat_natCast n

private theorem natCast_levelsEquiv {R : Type*} [Ring R] (i : Flavour.plus.levels) :
    ((levelsEquiv i : ℕ) : R) = ((i : ℤ) : R) := by
  rw [← Int.cast_natCast]
  exact congrArg _ (Int.toNat_of_nonneg i.2)

private theorem IsPlusCounterpart.isCounterpart
    (h : IsPlusCounterpart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S a η K w ε) :
    IsCounterpart (fun p : G × Flavour.plus.levels => A p.1 + (p.2 : ℤ))
      (fun p m => c p.1 m.1 ((p.2 : ℤ) - m.2)) (fun p => d p.1 + 2 * ((p.2 : ℤ) : ZMod N)) S a η K
      (fun p => w (p.1, levelsEquiv p.2)) fun p => ε (p.1, levelsEquiv p.2) := by
  have h1 := h.comp_equiv ((Equiv.refl G).prodCongr levelsEquiv)
  simpa only [Function.comp_def, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    natCast_levelsEquiv, Int.cast_id] using h1

/-- The pair of the next level. -/
private def raise (p : G × Flavour.plus.levels) : G × Flavour.plus.levels :=
  (p.1, ⟨(p.2 : ℤ) + 1, Int.add_nonneg p.2.2 Int.one_nonneg⟩)

private theorem raise_injective : Function.Injective (raise (G := G)) := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :)
    (Subtype.ext (add_right_cancel (congrArg (fun p => (p.2 : ℤ)) h :)))

private theorem exists_raise_eq {p : G × Flavour.plus.levels} (h : (p.2 : ℤ) ≠ 0) :
    ∃ m, raise m = p :=
  ⟨(p.1, ⟨(p.2 : ℤ) - 1, Int.sub_nonneg_of_le (lt_of_le_of_ne p.2.2 h.symm)⟩),
    Prod.ext rfl (Subtype.ext (sub_add_cancel _ _))⟩

private theorem lowerLevel_apply (x : G × Flavour.plus.levels →₀ R) (p : G × Flavour.plus.levels) :
    lowerLevel R G Flavour.plus.levels x p = x (raise p) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.add_apply]
  | single q r =>
    simp only [lowerLevel, linearCombination_single]
    by_cases h : (q.2 : ℤ) - 1 ∈ Flavour.plus.levels
    · have hq : raise (q.1, ⟨(q.2 : ℤ) - 1, h⟩) = q :=
        Prod.ext rfl (Subtype.ext (sub_add_cancel _ _))
      rw [dif_pos h, smul_single, smul_eq_mul, mul_one]
      conv_rhs => rw [← hq]
      exact (single_apply_left raise_injective _ _ _).symm
    · rw [dif_neg h, smul_zero, Finsupp.zero_apply]
      refine (single_eq_of_ne fun h' => h ?_).symm
      have h1 : (q.2 : ℤ) - 1 = p.2 := by
        rw [← h']
        exact add_sub_cancel_right (p.2 : ℤ) 1
      rw [h1]
      exact p.2.2

private theorem lowerLevel_single_eq_zero {p : G × Flavour.plus.levels} (hp : (p.2 : ℤ) = 0) :
    lowerLevel R G Flavour.plus.levels (single p 1) = 0 := by
  ext m
  rw [lowerLevel_apply]
  refine single_eq_of_ne fun h => ?_
  have h3 : (m.2 : ℤ) + 1 = 0 := (congrArg (fun p => (p.2 : ℤ)) h).trans hp
  have h4 : 0 ≤ (m.2 : ℤ) := m.2.2
  linarith

private theorem lowerLevel_single_raise (m : G × Flavour.plus.levels) :
    lowerLevel R G Flavour.plus.levels (single (raise m) 1) = single m 1 := by
  ext p
  rw [lowerLevel_apply, single_apply_left raise_injective]

/-- The action of the complex `K` is that of the plus complex. -/
private theorem IsPlusPart.counterpartMap_lowerLevel [Fact (∀ u : Rˣ, u * u = 1)]
    (h : IsPlusPart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S a η K w ε) {x}
    (hx : x ∈ supported R R {p : G × Flavour.plus.levels | A p.1 + (p.2 : ℤ) ≤ a}) :
    let J := counterpartMap (K := K) (fun p : G × Flavour.plus.levels => w (p.1, levelsEquiv p.2))
      fun p => ε (p.1, levelsEquiv p.2)
    J (lowerLevel R G Flavour.plus.levels x) = K.action (J x) := by
  intro J
  rw [supported_eq_span_single] at hx
  refine LinearMap.eqOn_span (f := J ∘ₗ lowerLevel R G Flavour.plus.levels) (g := K.action ∘ₗ J)
    ?_ hx
  rintro _ ⟨p, hp, rfl⟩
  have h1 (y : K.Generator) (r : R) : K.action (single y r) = r • K.action (single y 1) := by
    rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  dsimp only [LinearMap.comp_apply]
  rw [counterpartMap_single, one_mul, h1]
  obtain hp0 | hp0 := eq_or_ne (p.2 : ℤ) 0
  · have h2 : levelsEquiv p.2 = 0 := congrArg Int.toNat hp0
    rw [lowerLevel_single_eq_zero hp0, map_zero, h2, h.action_zero (by simpa [hp0] using hp),
      smul_zero]
  · obtain ⟨m, rfl⟩ := exists_raise_eq hp0
    have h2 : levelsEquiv (raise m).2 = levelsEquiv m.2 + 1 := Int.toNat_add_nat m.2.2 1
    have h4 : A m.1 + (((m.2 : ℤ) + 1 : ℤ) : ℝ) ≤ a := hp
    rw [lowerLevel_single_raise, counterpartMap_single, h2]
    change _ = _ • K.action (single (w (m.1, levelsEquiv m.2 + 1)) 1)
    rw [h.action_succ (by rw [natCast_levelsEquiv]; exact_mod_cast h4), smul_single, smul_eq_mul,
      ← mul_assoc]
    exact congrArg (single _ <| · * _) (sign_mul_self _).symm

variable [Finite G] (hc0 : ∀ x y n, n < 0 → c x y n = 0)
include hc0

private theorem levelDifferential_apply (p m : G × Flavour.plus.levels) :
    levelDifferential c Flavour.plus.levels (single p 1) m = c p.1 m.1 ((p.2 : ℤ) - m.2) := by
  have hf : Function.Injective fun q : G × Flavour.plus.levels => (q.1, (q.2 : ℤ)) :=
    fun _ _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  have hs : (Function.support fun q : G × Flavour.plus.levels =>
      single q (c p.1 q.1 ((p.2 : ℤ) - q.2))).Finite := by
    refine (((Set.finite_univ (α := G)).prod (Set.finite_Icc (0 : ℤ) (p.2 : ℤ))).preimage
      hf.injOn).subset fun q hq => ⟨trivial, q.2.2, not_lt.1 fun h => hq ?_⟩
    have h1 : c p.1 q.1 ((p.2 : ℤ) - q.2) = 0 := hc0 _ _ _ (sub_neg.2 h)
    change single q (c p.1 q.1 ((p.2 : ℤ) - q.2)) = 0
    rw [h1, single_zero]
  have h1 := (Finsupp.applyAddHom m).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at h1
  simp only [levelDifferential, linearCombination_single, one_smul]
  rw [h1, finsum_eq_single _ m fun q hq => single_eq_of_ne hq.symm, single_eq_same]

private theorem lowerLevel_comp_levelDifferential :
    lowerLevel R G Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels =
      levelDifferential c Flavour.plus.levels ∘ₗ lowerLevel R G Flavour.plus.levels := by
  refine lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun m => ?_)
  change lowerLevel R G Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels (single p 1)) m =
    levelDifferential c Flavour.plus.levels (lowerLevel R G Flavour.plus.levels (single p 1)) m
  rw [lowerLevel_apply, levelDifferential_apply hc0]
  obtain hp0 | hp0 := eq_or_ne (p.2 : ℤ) 0
  · rw [lowerLevel_single_eq_zero hp0, map_zero, Finsupp.zero_apply]
    refine hc0 _ _ _ ?_
    have h1 : 0 ≤ (m.2 : ℤ) := m.2.2
    change (p.2 : ℤ) - ((m.2 : ℤ) + 1) < 0
    linarith
  · obtain ⟨q, rfl⟩ := exists_raise_eq hp0
    rw [lowerLevel_single_raise, levelDifferential_apply hc0]
    exact congrArg (c q.1 m.1) (add_sub_add_right_eq_sub (q.2 : ℤ) (m.2 : ℤ) 1)

variable (hd : ∀ x y n, c x y n ≠ 0 → d y = d x + 2 * n - 1)
  (h0 : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)

/-- The plus complex. -/
private def plusComplex : LevelComplex N R where
  Generator := G × Flavour.plus.levels
  degree p := d p.1 + 2 * (p.2 : ℤ)
  level p _ := (p.2 : ℤ)
  differential := levelDifferential c Flavour.plus.levels
  action := lowerLevel R G Flavour.plus.levels
  differential_mem p m hm := by
    have h1 := mem_support_iff.1 hm
    rw [levelDifferential_apply hc0] at h1
    change d m.1 + 2 * ((m.2 : ℤ) : ZMod N) = d p.1 + 2 * ((p.2 : ℤ) : ZMod N) - 1
    rw [hd _ _ _ h1]
    push_cast
    ring
  action_mem p m hm := by
    have h1 := mem_support_iff.1 hm
    rw [lowerLevel_apply, single_apply_ne_zero] at h1
    change _ = d p.1 + 2 * ((p.2 : ℤ) : ZMod N) - 2
    rw [← h1.1]
    change _ = d m.1 + 2 * (((m.2 : ℤ) + 1 : ℤ) : ZMod N) - 2
    push_cast
    ring
  differential_differential := LinearMap.congr_fun h0
  action_differential := LinearMap.congr_fun (lowerLevel_comp_levelDifferential hc0)

private theorem isShift_plusComplex : (plusComplex hc0 hd h0).IsShift where
  level_eq _ _ _ := rfl
  level_nonneg p _ := Int.cast_nonneg p.2.2
  action_mem_iff {k a} ha (x : G × Flavour.plus.levels →₀ R) hx := by
    refine ⟨fun h (p : G × Flavour.plus.levels) hp => ⟨hx hp, ?_⟩,
      fun h (p : G × Flavour.plus.levels) hp => ⟨action_mem_chains hx hp, ?_⟩⟩
    · change ((p.2 : ℤ) : ℝ) ≤ a + 1
      obtain h1 | h1 := eq_or_ne (p.2 : ℤ) 0
      · rw [h1]
        linarith [Int.cast_zero (R := ℝ)]
      · obtain ⟨m, rfl⟩ := exists_raise_eq h1
        have h2 : lowerLevel R G Flavour.plus.levels x m ≠ 0 :=
          (lowerLevel_apply x m).trans_ne (mem_support_iff.1 hp)
        have h3 : ((m.2 : ℤ) : ℝ) ≤ a := (h (mem_support_iff.2 h2)).2
        change (((m.2 : ℤ) + 1 : ℤ) : ℝ) ≤ a + 1
        push_cast
        linarith
    · have h1 : lowerLevel R G Flavour.plus.levels x p ≠ 0 := mem_support_iff.1 hp
      rw [lowerLevel_apply] at h1
      have h2 : (((p.2 : ℤ) + 1 : ℤ) : ℝ) ≤ a + 1 := (h (mem_support_iff.2 h1)).2
      change ((p.2 : ℤ) : ℝ) ≤ a
      push_cast at h2
      linarith
  exists_action_eq {k} (x : G × Flavour.plus.levels →₀ R) hx := by
    classical
    refine ⟨mapDomain raise x, fun p hp => ?_, Finsupp.ext fun p => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (mapDomain_support hp)
      have h1 : d m.1 + 2 * ((m.2 : ℤ) : ZMod N) = (k - 2 : ℤ) := hx hm
      change d m.1 + 2 * (((m.2 : ℤ) + 1 : ℤ) : ZMod N) = k
      push_cast at h1 ⊢
      linear_combination h1
    · exact (lowerLevel_apply _ p).trans (mapDomain_apply raise_injective x p)

/-- The differential does not raise levels. -/
private theorem differential_plusComplex_mem {k : ℤ} {b : ℝ} {x}
    (hx : x ∈ (plusComplex hc0 hd h0).chainsBelow k b) :
    (plusComplex hc0 hd h0).differential x ∈ (plusComplex hc0 hd h0).chainsBelow (k - 1) b := by
  set C := plusComplex hc0 hd h0
  suffices C.chainsBelow k b ≤ (C.chainsBelow (k - 1) b).comap C.differential from this hx
  rw [chainsBelow, supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩ m hm
  have h1 := (levelDifferential_apply hc0 p m).symm.trans_ne (mem_support_iff.1 hm)
  have h2 : (m.2 : ℤ) ≤ p.2 := by
    by_contra! h
    exact h1 (hc0 _ _ _ (sub_neg.2 h))
  refine ⟨?_, (Int.cast_le.2 h2).trans hp.2⟩
  rw [Int.cast_sub, Int.cast_one, ← hp.1]
  exact C.differential_mem p hm

/-- For integral degrees the chains of one degree have bounded levels, and the action is bijective
in high degrees. -/
private theorem exists_bijOn_plusComplex :
    let C := plusComplex hc0 hd h0
    ∃ M : ℤ, N = 0 → (∀ k < -M, C.chains k = ⊥) ∧
      (∀ k ≥ M, BijOn C.action (C.chains (k + 2)) (C.chains k)) ∧
      ∀ k, ∃ b, C.chains k ≤ C.chainsBelow k b := by
  intro C
  obtain rfl | hN := eq_or_ne N 0
  swap
  · exact ⟨0, fun h => absurd h hN⟩
  let d' : G → ℤ := d
  obtain ⟨M, hM⟩ := (finite_range fun x => |d' x|).bddAbove
  have hdeg (k : ℤ) (p : G × Flavour.plus.levels) (hp : C.degree p = k) :
      0 ≤ k + M ∧ (p.2 : ℤ) ≤ k + M ∧ k ≤ M + 2 * (p.2 : ℤ) := by
    have h1 : d' p.1 + 2 * (p.2 : ℤ) = k := hp
    have h2 := abs_le.1 (hM (mem_range_self p.1))
    have h3 : 0 ≤ (p.2 : ℤ) := p.2.2
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨M, fun _ => ⟨fun k hk => ?_, fun k hk => ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩,
    fun k => ⟨(k + M : ℤ), supported_mono fun p hp => ⟨hp, Int.cast_le.2 (hdeg k p hp).2.1⟩⟩⟩⟩
  · rw [chains, eq_bot_iff, ← supported_empty]
    exact supported_mono fun p hp => by linarith [(hdeg k p hp).1]
  · have h := action_mem_chains hx
    rwa [add_sub_cancel_right] at h
  · intro (x : G × Flavour.plus.levels →₀ R) hx (y : G × Flavour.plus.levels →₀ R) hy hxy
    ext p
    obtain hp | hp := eq_or_ne (p.2 : ℤ) 0
    · have h1 (z : G × Flavour.plus.levels →₀ R) (hz : z ∈ C.chains (k + 2)) : z p = 0 := by
        by_contra! h
        linarith [(hdeg (k + 2) p (hz (mem_support_iff.2 h))).2.2]
      rw [h1 x hx, h1 y hy]
    · obtain ⟨m, rfl⟩ := exists_raise_eq hp
      rw [← lowerLevel_apply, ← lowerLevel_apply]
      exact DFunLike.congr_fun hxy m
  · exact (isShift_plusComplex hc0 hd h0).exists_action_eq (by simpa using hx)

/-- The generators of `K` that belong to the plus complex get the levels of the plus complex. -/
private theorem exists_isCorrespondence [Fact (∀ u : Rˣ, u * u = 1)] {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, |A x| + 1 ≤ B)
    (hA : ∀ b, {p : G × Flavour.plus.levels | A p.1 + (p.2 : ℤ) ≤ b}.Finite)
    (hn : ∀ p m : G × Flavour.plus.levels, c p.1 m.1 ((p.2 : ℤ) - m.2) ≠ 0 →
      A m.1 + (m.2 : ℤ) < A p.1 + (p.2 : ℤ)) (hη : η ≤ 1)
    (h : IsPlusCounterpart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S a η K w ε) :
    ∃ l : K.Generator → ℤ → ℝ, (∀ k ∈ S, ∀ y, K.degree y = k → |l y k - K.level y k| ≤ B) ∧
      ∃ J, IsCorrespondence (plusComplex hc0 hd h0).withoutAction
          (withoutAction { K with level := l }) S (a - B) J ∧
        (IsPlusPart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S a η K w ε →
          IsCorrespondence (plusComplex hc0 hd h0) { K with level := l } S (a - B) J) := by
  have h' := IsPlusCounterpart.isCounterpart h
  set A' : G × Flavour.plus.levels → ℝ := fun p => A p.1 + (p.2 : ℤ)
  set w' : G × Flavour.plus.levels → K.Generator := fun p => w (p.1, levelsEquiv p.2)
  set ε' : G × Flavour.plus.levels → Rˣ := fun p => ε (p.1, levelsEquiv p.2)
  set C := plusComplex hc0 hd h0
  let l (y : K.Generator) (k : ℤ) : ℝ := Function.extend (fun p : {p | A' p ≤ a} => w' p)
    (fun p => ((p.1.2 : ℤ) : ℝ)) (fun y => K.level y k) y
  have hl {p} (hp : A' p ≤ a) (k : ℤ) : l (w' p) k = (p.2 : ℤ) :=
    (injOn_iff_injective.1 h'.injOn).extend_apply _ _ ⟨p, hp⟩
  have hl' {y} (hy : ¬∃ p, A' p ≤ a ∧ w' p = y) (k : ℤ) : l y k = K.level y k :=
    Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy ⟨p, p.2, hp⟩
  have hle (p : G × Flavour.plus.levels) {b : ℝ} (hb : b ≤ a - B) (hp : ((p.2 : ℤ) : ℝ) ≤ b) :
      A' p ≤ a := by
    change A p.1 + (p.2 : ℤ) ≤ a
    linarith [hB p.1, le_abs_self (A p.1)]
  have hmem {k : ℤ} : C.chainsBelow k (a - B) ≤ supported R R {p | A' p ≤ a} :=
    supported_mono fun p hp => hle p le_rfl hp.2
  have key : IsCorrespondence C.withoutAction (withoutAction { K with level := l }) S (a - B)
      (counterpartMap w' ε') :=
    { mem_chainsBelow {k} hk b hb x hx y hy := ?_
      map_differential _ _ _ hx := h'.counterpartMap_matrixEndomorphism hA hn (hmem hx)
      map_action _ _ _ x _ _ := ⟨0, zero_mem _, by
        change counterpartMap w' ε' 0 - 0 = K.differential 0
        rw [map_zero, map_zero, sub_zero]⟩
      injOn _ := h'.injOn_counterpartMap.mono hmem
      exists_eq {k} hk b hb y hy := ?_ }
  · refine ⟨l, fun k hk y hy => ?_, _, key, fun h => ⟨key.mem_chainsBelow, key.map_differential,
      fun _ _ _ x hx _ => ⟨0, zero_mem _, ?_⟩, key.injOn, key.exists_eq⟩⟩
    · by_cases h1 : ∃ p, A' p ≤ a ∧ w' p = y
      · obtain ⟨p, hp, rfl⟩ := h1
        have h2 := abs_le.1 (h'.abs_level_sub_le hp hk ((h'.degree_eq hp).symm.trans hy))
        have h3 := abs_le.1 (le_refl |A p.1|)
        rw [hl hp, abs_le]
        constructor <;> linarith [hB p.1]
      · rw [hl' h1, sub_self, abs_zero]
        exact hB0
    · rw [map_zero]
      exact sub_eq_zero.2 (h.counterpartMap_lowerLevel (hmem hx))
  · obtain ⟨p, hp, rfl⟩ := counterpartMap_mem hx hy
    have hpa := hle p hb hp.2
    exact ⟨(h'.degree_eq hpa).trans hp.1, (hl hpa k).trans_le (hp.2.trans (by linarith))⟩
  · have h1 : LevelComplex.chainsBelow { K with level := l } k b ≤
        (C.chainsBelow k (b + 1)).map (counterpartMap w' ε') := by
      rw [chainsBelow, supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      by_cases h1 : ∃ p, A' p ≤ a ∧ w' p = y
      · obtain ⟨p, hp, rfl⟩ := h1
        refine ⟨single p (ε' p), single_mem_supported R _ ⟨(h'.degree_eq hp).symm.trans hy,
          ((hl hp k).symm.trans_le hy').trans (by linarith)⟩, ?_⟩
        rw [counterpartMap_single, sign_mul_self]
      · exact absurd (h'.exists_eq hk hy (((hl' h1 k).symm.trans_le hy').trans (by linarith))) h1
    exact h1 hy

omit hc0 in
/-- **The plus complex**: the parts of complexes `K` which belong to it fit together. -/
theorem exists_plusComplex [Fact (∀ u : Rˣ, u * u = 1)] {d : G → ZMod N}
    (hc0 : ∀ x y n, n < 0 → c x y n = 0) (hc : ∀ x y n, c x y n ≠ 0 → A y < A x + n)
    (h : ∀ b : ℝ, ∃ a ≥ b, ∃ S η, ∃ K : LevelComplex N R, ∃ w ε,
      IsPlusCounterpart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S a η K w ε) :
    ∃ C : LevelComplex N R, Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[R[X]]
        polynomialHomology C.action C.differential) ∧ C.IsShift ∧
      (∀ (k : ℤ) b, ∀ x ∈ C.chainsBelow k b, C.differential x ∈ C.chainsBelow (k - 1) b) ∧
      (∃ M : ℤ, N = 0 → (∀ k < -M, C.chains k = ⊥) ∧ ∀ k ≥ M,
        Set.BijOn C.action (C.chains (k + 2)) (C.chains k)) ∧
      (N = 0 → ∀ k, ∃ b, C.chains k ≤ C.chainsBelow k b) ∧
      ∃ B ≥ 0, ∀ S a η (K : LevelComplex N R) w ε, η ≤ 1 →
        IsPlusCounterpart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S a η K w ε →
        ∃ l : K.Generator → ℤ → ℝ, (∀ k ∈ S, ∀ y, K.degree y = k → |l y k - K.level y k| ≤ B) ∧
          ∃ J, IsCorrespondence C.withoutAction (withoutAction { K with level := l }) S (a - B) J ∧
            (IsPlusPart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S a η K w ε →
              IsCorrespondence C { K with level := l } S (a - B) J) := by
  obtain ⟨M, hM⟩ := (finite_range fun x => |A x|).bddAbove
  have hA (b : ℝ) : {p : G × Flavour.plus.levels | A p.1 + (p.2 : ℤ) ≤ b}.Finite := by
    simpa [preimage, natCast_levelsEquiv] using (finite_setOf_add_le A b).preimage
      ((Equiv.refl G).prodCongr levelsEquiv).injective.injOn
  have hn (p m : G × Flavour.plus.levels) (hpm : c p.1 m.1 ((p.2 : ℤ) - m.2) ≠ 0) :
      A m.1 + (m.2 : ℤ) < A p.1 + (p.2 : ℤ) := by
    have h1 := hc _ _ _ hpm
    push_cast at h1
    linarith
  have hd (x y n) (hxy : c x y n ≠ 0) : d y = d x + 2 * n - 1 := by
    have hn0 : 0 ≤ n := by
      by_contra! h
      exact hxy (hc0 x y n h)
    obtain ⟨a, ha, S, η, K, w, ε, h⟩ := h (A x + n)
    let p : G × Flavour.plus.levels := (x, ⟨n, hn0⟩)
    let m : G × Flavour.plus.levels := (y, ⟨0, Int.le_refl 0⟩)
    have h1 : c p.1 m.1 ((p.2 : ℤ) - m.2) ≠ 0 := by simpa [p, m] using hxy
    simpa [p, m] using (IsPlusCounterpart.isCounterpart h).degree_eq_sub_one (p := p) ha
      ((hn p m h1).le.trans ha) h1
  have h0 := IsCounterpart.matrixEndomorphism_comp_self hA hn fun b =>
    (h b).imp fun a ⟨ha, S, η, K, w, ε, h⟩ =>
      ⟨ha, _, S, η, K, _, _, IsPlusCounterpart.isCounterpart h⟩
  obtain ⟨M', hM'⟩ := exists_bijOn_plusComplex hc0 hd h0
  exact ⟨plusComplex hc0 hd h0, ⟨.refl _ _⟩, isShift_plusComplex hc0 hd h0,
    fun k b x hx => differential_plusComplex_mem hc0 hd h0 hx,
    ⟨M', fun hN => ⟨(hM' hN).1, (hM' hN).2.1⟩⟩, fun hN => (hM' hN).2.2, max M 0 + 1, by positivity,
    fun S a η K w ε hη h => exists_isCorrespondence hc0 hd h0 (by positivity)
      (fun x => add_le_add_left (le_max_of_le_left (hM (mem_range_self x))) 1) hA hn hη h⟩

end MonopoleFloer.LevelComplex
