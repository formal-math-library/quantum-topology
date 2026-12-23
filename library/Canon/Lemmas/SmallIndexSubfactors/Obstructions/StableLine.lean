import Canon.Lemmas.Subfactor.Gap.WenzlRight
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.StableAlgebra
import Mathlib.Tactic

/-!
# The tail above a stable depth

In the stable algebras of a λ-lattice a branch continues as a line: a pair of projections `h`,
`g` of two consecutive levels, with `g` below `h` and killing the new ideal, is followed by the
pair `g`, `g' = g - (tr h / tr g) • g * e * g`, and the traces obey the three-term recursion.
A projection far along the line compresses the stable algebra of its level, against a projection
earlier on it, to its own multiples.

## Main definitions

* `SmallIndexSubfactors.IsStablePair`: two consecutive projections of a line.
* `SmallIndexSubfactors.IsStableBelow`: the relation of a projection of the line to an earlier one.

## Main results

* `SmallIndexSubfactors.IsStablePair.next`: one step along the line.
* `SmallIndexSubfactors.IsStablePair.exists_line`: the whole line, as long as the traces stay
  positive.
-/

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- `h` and `g` are consecutive projections of a line at the levels `j`, `j + 1` above the
stable depth `k`: `g` is below `h`, `h` is minimal in the stable algebra of level `j`, and `g`
kills `b * e j` for every `b` of that algebra. -/
structure IsStablePair (L : LambdaLattice 𝔄) (k j : ℕ) (h g : 𝔄) : Prop where
  /-- The level is at least the stable depth. -/
  le : k ≤ j
  /-- `h` lies in the stable algebra of level `j`. -/
  fst_mem : h ∈ stableAlg L k j
  /-- `g` lies in the stable algebra of level `j + 1`. -/
  snd_mem : g ∈ stableAlg L k (j + 1)
  /-- `h` is a projection. -/
  fst_proj : IsStarProjection h
  /-- `g` is a projection. -/
  snd_proj : IsStarProjection g
  /-- `g` is not zero. -/
  snd_ne : g ≠ 0
  /-- `g` is below `h`. -/
  mul_fst : g * h = g
  /-- `h` is minimal in the stable algebra of level `j`. -/
  fst_min : ∀ b ∈ stableAlg L k j, ∃ c : ℂ, h * b * h = c • h
  /-- `g` kills `b * e j`. -/
  mul_e : ∀ b ∈ stableAlg L k j, g * b * L.e j = 0

/-- `v` is below `w` and `v * b * w` is a multiple of `v` for every `b` in the stable algebra of
level `j`. -/
def IsStableBelow (L : LambdaLattice 𝔄) (k j : ℕ) (v w : 𝔄) : Prop :=
  v * w = v ∧ ∀ b ∈ stableAlg L k j, ∃ c : ℂ, v * b * w = c • v

variable {L : LambdaLattice 𝔄} {k j : ℕ} {h g w : 𝔄}

namespace IsStablePair

/-- `g` is below `h` on the left as well. -/
theorem fst_mul (P : IsStablePair L k j h g) : h * g = g := by
  have h1 := congrArg star P.mul_fst
  rwa [star_mul, P.fst_proj.isSelfAdjoint.star_eq, P.snd_proj.isSelfAdjoint.star_eq] at h1

/-- `g` does not see the new ideal: multiplying it by an element of level `j + 1` is multiplying
it by one of level `j`. -/
theorem exists_mul_eq (P : IsStablePair L k j h g) (hk : 1 ≤ k) {b : 𝔄}
    (hb : b ∈ stableAlg L k (j + 1)) : ∃ b₀ ∈ stableAlg L k j, g * b = g * b₀ := by
  obtain ⟨b₀, hb₀, hI⟩ := exists_sub_mem_span_of_mem_stableAlg hk P.le hb
  refine ⟨b₀, hb₀, sub_eq_zero.1 ?_⟩
  rw [← mul_sub]
  refine Submodule.span_induction (p := fun a _ => g * a = 0) ?_ (mul_zero _) ?_ ?_ hI
  · rintro _ ⟨y, hy, z, -, rfl⟩
    rw [← mul_assoc, ← mul_assoc, P.mul_e y hy, zero_mul]
  · intro u v _ _ hu hv
    rw [mul_add, hu, hv, add_zero]
  · intro c u _ hu
    rw [mul_smul_comm, hu, smul_zero]

/-- `g` is minimal in the stable algebra of level `j + 1`. -/
theorem snd_min (P : IsStablePair L k j h g) (hk : 1 ≤ k) {b : 𝔄}
    (hb : b ∈ stableAlg L k (j + 1)) : ∃ c : ℂ, g * b * g = c • g := by
  obtain ⟨b₀, hb₀, hgb⟩ := P.exists_mul_eq hk hb
  obtain ⟨c, hc⟩ := P.fst_min b₀ hb₀
  refine ⟨c, ?_⟩
  calc g * b * g = g * h * b₀ * (h * g) := by rw [hgb, P.mul_fst, P.fst_mul]
    _ = g * (h * b₀ * h) * g := by simp only [mul_assoc]
    _ = c • g := by
      rw [hc, mul_smul_comm, P.mul_fst, smul_mul_assoc, P.snd_proj.isIdempotentElem.eq]

/-- The first projection of a pair is below itself. -/
theorem isStableBelow_self (P : IsStablePair L k j h g) : IsStableBelow L k j h h :=
  ⟨P.fst_proj.isIdempotentElem.eq, P.fst_min⟩

/-- The relation to an earlier projection passes to the next projection of the line. -/
theorem isStableBelow (P : IsStablePair L k j h g) (hk : 1 ≤ k)
    (hw : IsStableBelow L k j h w) : IsStableBelow L k (j + 1) g w := by
  have hgw : g * w = g := by rw [← P.mul_fst, mul_assoc, hw.1]
  refine ⟨hgw, fun b hb => ?_⟩
  obtain ⟨b₀, hb₀, hgb⟩ := P.exists_mul_eq hk hb
  obtain ⟨c, hc⟩ := hw.2 b₀ hb₀
  refine ⟨c, ?_⟩
  calc g * b * w = g * (h * b₀ * w) := by
        rw [hgb]
        conv_lhs => rw [← P.mul_fst]
        simp only [mul_assoc]
    _ = c • g := by rw [hc, mul_smul_comm, P.mul_fst]

/-- The expectation of `g` onto `A 0 j` is `(tr g / tr h) • h`. -/
theorem cond_snd (P : IsStablePair L k j h g) (hk : 1 ≤ k) :
    L.cond 0 j g = (L.tr g / L.tr h) • h := by
  have hh := stableAlg_le_alg P.le P.fst_mem
  have hmem : L.cond 0 j g ∈ stableAlg L k j := by
    obtain ⟨b₀, hb₀, hI⟩ := exists_sub_mem_span_of_mem_stableAlg hk P.le P.snd_mem
    rw [← add_sub_cancel b₀ g, map_add, L.cond_of_mem (stableAlg_le_alg P.le hb₀)]
    refine add_mem hb₀ ?_
    refine Submodule.span_induction (p := fun a _ => L.cond 0 j a ∈ stableAlg L k j) ?_ ?_ ?_ ?_ hI
    · rintro _ ⟨y, hy, z, hz, rfl⟩
      rw [L.cond_mul_of_mem_right _ (stableAlg_le_alg P.le hz),
        L.cond_mul_of_mem_left (stableAlg_le_alg P.le hy),
        L.cond_e 0 j (by have := P.le; omega)]
      exact mul_mem (mul_mem hy ((stableAlg L k j).smul_mem (one_mem _) _)) hz
    · rw [map_zero]; exact zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]; exact add_mem hu hv
    · intro c u _ hu
      rw [map_smul]; exact (stableAlg L k j).smul_mem hu c
  obtain ⟨c, hc⟩ := P.fst_min _ hmem
  rw [← L.cond_mul_of_mem_left hh, ← L.cond_mul_of_mem_right _ hh, P.fst_mul, P.mul_fst] at hc
  have ht : L.tr g = c * L.tr h := by rw [← L.tr_cond 0 j g, hc, map_smul, smul_eq_mul]
  have hh0 : h ≠ 0 := fun h0 => P.snd_ne (by rw [← P.mul_fst, h0, mul_zero])
  obtain ⟨r, hr, hr'⟩ := L.exists_tr_eq_pos P.fst_proj hh0
  rw [hc, ht, hr', mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 hr.ne'), mul_one]

/-- The compression of `g` by the next Jones projection. -/
theorem e_mul_snd_mul_e (P : IsStablePair L k j h g) (hk : 1 ≤ k) :
    L.e (j + 1) * g * L.e (j + 1) = (L.tr g / L.tr h) • (h * L.e (j + 1)) := by
  rw [L.e_mul_mul_e 0 (j + 1) (by omega) g (stableAlg_le_alg (by have := P.le; omega) P.snd_mem),
    Nat.add_sub_cancel, P.cond_snd hk, smul_mul_assoc]

/-- The part of `g` outside the ideal of `e (j + 1)` is a projection below `g` which kills that
ideal, of trace `tr g - d⁻² * tr h`. -/
theorem rest (P : IsStablePair L k j h g) (hk : 1 ≤ k) :
    let g' := g - L.wenzl (j + 1) h g
    g' ∈ stableAlg L k (j + 2) ∧ IsStarProjection g' ∧ g' * g = g' ∧
      (∀ b ∈ stableAlg L k (j + 1), g' * b * L.e (j + 1) = 0) ∧
      L.tr g' = L.tr g - (L.modulus : ℂ)⁻¹ ^ 2 * L.tr h := by
  intro g'
  have hh0 : h ≠ 0 := fun h0 => P.snd_ne (by rw [← P.mul_fst, h0, mul_zero])
  obtain ⟨r, hr, hr'⟩ := L.exists_tr_div_tr_eq P.fst_proj hh0 P.snd_proj P.snd_ne
  have hepe := P.e_mul_snd_mul_e hk
  rw [hr'] at hepe
  have hinv : L.tr h / L.tr g = (r : ℂ)⁻¹ := by rw [← hr', inv_div]
  have hπ : L.wenzl (j + 1) h g = (r : ℂ)⁻¹ • (g * L.e (j + 1) * g) := by rw [wenzl, hinv]
  have he := L.e_isStarProjection (j + 1) (by omega)
  have hπp : IsStarProjection ((r : ℂ)⁻¹ • (g * L.e (j + 1) * g)) :=
    isStarProjection_smul_mul_mul P.snd_proj he P.mul_fst hr.ne' hepe
  obtain ⟨hgπ, hπg⟩ := mul_basicPart P.snd_proj (r : ℂ)⁻¹ (L.e (j + 1))
  have hgB : g ∈ stableAlg L k (j + 2) := stableAlg_mono (by omega) P.snd_mem
  have hπB : L.wenzl (j + 1) h g ∈ stableAlg L k (j + 2) := by
    rw [hπ]
    exact (stableAlg L k (j + 2)).smul_mem (mul_mem (mul_mem hgB
      (e_mem_stableAlg (by have := P.le; omega) (by omega))) hgB) _
  refine ⟨sub_mem hgB hπB, ?_, ?_, fun b hb => ?_, ?_⟩
  · change IsStarProjection (g - L.wenzl (j + 1) h g)
    rw [hπ]
    refine ⟨?_, P.snd_proj.isSelfAdjoint.sub hπp.isSelfAdjoint⟩
    change (g - _) * (g - _) = g - _
    rw [sub_mul, mul_sub, mul_sub, P.snd_proj.isIdempotentElem.eq, hgπ, hπg,
      hπp.isIdempotentElem.eq, sub_self, sub_zero]
  · change (g - L.wenzl (j + 1) h g) * g = g - L.wenzl (j + 1) h g
    rw [hπ, sub_mul, P.snd_proj.isIdempotentElem.eq, hπg]
  · change (g - L.wenzl (j + 1) h g) * b * L.e (j + 1) = 0
    obtain ⟨b₀, hb₀, hgb⟩ := P.exists_mul_eq hk hb
    have hcomm : b₀ * L.e (j + 1) = L.e (j + 1) * b₀ :=
      (L.e_mul_comm_of_mem le_rfl (stableAlg_le_alg P.le hb₀)).symm
    have hzero : (g - (r : ℂ)⁻¹ • (g * L.e (j + 1) * g)) * L.e (j + 1) = 0 := by
      have h0 := sub_smul_mul_mul_mul (a := (1 : 𝔄)) (c := (1 : ℂ)) P.mul_fst hr.ne' hepe
        (by rw [mul_one, one_smul])
      rwa [mul_one] at h0
    rw [hπ]
    calc (g - (r : ℂ)⁻¹ • (g * L.e (j + 1) * g)) * b * L.e (j + 1)
        = (g - (r : ℂ)⁻¹ • (g * L.e (j + 1) * g)) * (g * b) * L.e (j + 1) := by
          rw [← mul_assoc, sub_mul (g) _ g, P.snd_proj.isIdempotentElem.eq, hπg]
      _ = (g - (r : ℂ)⁻¹ • (g * L.e (j + 1) * g)) * (b₀ * L.e (j + 1)) := by
          rw [hgb, ← mul_assoc, sub_mul (g) _ g, P.snd_proj.isIdempotentElem.eq, hπg, mul_assoc]
      _ = 0 := by rw [hcomm, ← mul_assoc, hzero, zero_mul]
  · change L.tr (g - L.wenzl (j + 1) h g) = _
    rw [map_sub, wenzl,
      L.tr_basicPart (stableAlg_le_alg (by have := P.le; omega) P.snd_mem) P.snd_proj P.snd_ne]

/-- One step along the line, while the trace stays nonzero. -/
theorem next (P : IsStablePair L k j h g) (hk : 1 ≤ k)
    (ht : L.tr g - (L.modulus : ℂ)⁻¹ ^ 2 * L.tr h ≠ 0) :
    ∃ g', IsStablePair L k (j + 1) g g' ∧
      L.tr g' = L.tr g - (L.modulus : ℂ)⁻¹ ^ 2 * L.tr h := by
  obtain ⟨hmem, hproj, hbelow, hkill, htr⟩ := P.rest hk
  refine ⟨_, ⟨by have := P.le; omega, P.snd_mem, hmem, P.snd_proj, hproj, fun h0 => ?_, hbelow,
    fun b hb => P.snd_min hk hb, hkill⟩, htr⟩
  rw [h0, map_zero] at htr
  exact ht htr.symm

/-- **The line.** If a positive sequence starts with the traces of a pair and obeys the
recursion `t (i + 2) = t (i + 1) - d⁻² * t i`, the line goes on for ever with these traces, and
from any of its projections `w` every later one compresses against `w` to its own multiples. -/
theorem exists_line (P : IsStablePair L k j h g) (hk : 1 ≤ k) {t : ℕ → ℝ}
    (ht0 : L.tr h = (t 0 : ℂ)) (ht1 : L.tr g = (t 1 : ℂ)) (hpos : ∀ i, 0 < t i)
    (hrec : ∀ i, t (i + 2) = t (i + 1) - L.modulus⁻¹ ^ 2 * t i) (a l : ℕ) :
    ∃ w v v', IsStableBelow L k (j + a + l) v w ∧ w ∈ stableAlg L k (j + a) ∧
      IsStarProjection w ∧ IsStablePair L k (j + a + l) v v' ∧
      L.tr v = (t (a + l) : ℂ) ∧ L.tr v' = (t (a + l + 1) : ℂ) := by
  have step : ∀ (j : ℕ) (h g : 𝔄) (i : ℕ), IsStablePair L k j h g → L.tr h = (t i : ℂ) →
      L.tr g = (t (i + 1) : ℂ) →
      ∃ g', IsStablePair L k (j + 1) g g' ∧ L.tr g' = (t (i + 1 + 1) : ℂ) := by
    intro j h g i Q hh hg
    have heq : L.tr g - (L.modulus : ℂ)⁻¹ ^ 2 * L.tr h = (t (i + 2) : ℂ) := by
      rw [hh, hg, hrec i, L.inv_modulus_sq_eq_ofReal]
      push_cast
      ring
    obtain ⟨g', Q', hg'⟩ := Q.next hk (by
      rw [heq]; exact Complex.ofReal_ne_zero.2 (hpos _).ne')
    exact ⟨g', Q', hg'.trans heq⟩
  have hfirst : ∀ a, ∃ v v', IsStablePair L k (j + a) v v' ∧ L.tr v = (t a : ℂ) ∧
      L.tr v' = (t (a + 1) : ℂ) := by
    intro a
    induction a with
    | zero => exact ⟨h, g, P, ht0, ht1⟩
    | succ a ih =>
      obtain ⟨v, v', Q, hv, hv'⟩ := ih
      obtain ⟨v'', Q', hv''⟩ := step _ v v' a Q hv hv'
      exact ⟨v', v'', Q', hv', hv''⟩
  induction l with
  | zero =>
    obtain ⟨v, v', Q, hv, hv'⟩ := hfirst a
    exact ⟨v, v, v', Q.isStableBelow_self, Q.fst_mem, Q.fst_proj, Q, hv, hv'⟩
  | succ l ih =>
    obtain ⟨w, v, v', hB, hw, hwp, Q, hv, hv'⟩ := ih
    obtain ⟨v'', Q', hv''⟩ := step _ v v' (a + l) Q hv hv'
    exact ⟨w, v', v'', Q.isStableBelow hk hB, hw, hwp, Q', hv', hv''⟩

end IsStablePair

end SmallIndexSubfactors
