import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Origin

/-!
# Parameters away from crossings on one side

The parameters of a link in general position at which it passes under are separated from those
at which it passes over. Parameters that keep a margin from the crossings of one kind can have
nearby shadows only when they are nearly the same parameter.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Braiding

variable (L : Link)

/-- A strand pushed on the side `b` (`true` is over) is obstructed at the parameter `x`: another
point of the link lies on that side of it. -/
def Obstructed (b : Bool) (x : Fin L.numComponents × ℝ) : Prop :=
  ∃ p : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow x.1 x.2 ∧
    if b then L.curve x.1 x.2 2 < L.curve p.1 p.2 2
    else L.curve p.1 p.2 2 < L.curve x.1 x.2 2

/-- The parameter `t` keeps the distance `ν` from the obstructions on the side `b`. -/
def Avoids (b : Bool) (ν : ℝ) (i : Fin L.numComponents) (t : ℝ) : Prop :=
  ∀ x, Obstructed L b (i, x) → ν ≤ |x - t|

variable {L} {b : Bool} {i j : Fin L.numComponents} {ν t : ℝ}

theorem Obstructed.add_int {x : ℝ} (h : Obstructed L b (i, x)) (k : ℤ) :
    Obstructed L b (i, x + k) := by
  obtain ⟨p, hp, hz⟩ := h
  exact ⟨p, by rwa [L.shadow_add_int], by simpa [L.curve_add_int] using hz⟩

theorem Avoids.add_int (h : Avoids L b ν i t) (k : ℤ) : Avoids L b ν i (t + k) := fun x hx => by
  have := h (x + (-k : ℤ)) (hx.add_int (-k))
  push_cast at this
  rwa [show x - (t + k) = x + -(k : ℝ) - t by ring]

theorem Avoids.of_near {t' : ℝ} (h : Avoids L b ν i t) {d : ℝ} (hd : |t' - t| ≤ d) :
    Avoids L b (ν - d) i t' := fun x hx => by
  linarith [h x hx, abs_sub_le x t' t]

theorem isClosed_avoids (b : Bool) (ν : ℝ) (i : Fin L.numComponents) :
    IsClosed {t | Avoids L b ν i t} := by
  have : {t | Avoids L b ν i t} = ⋂ x, ⋂ (_ : Obstructed L b (i, x)), {t : ℝ | ν ≤ |x - t|} := by
    ext t
    simp [Avoids]
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.sub continuous_id).abs

theorem not_obstructed_both (hL : L.IsGeneric) {x : Fin L.numComponents × ℝ}
    (h₁ : Obstructed L true x) (h₂ : Obstructed L false x) : False := by
  obtain ⟨p, hp, hzp⟩ := h₁
  obtain ⟨q, hq, hzq⟩ := h₂
  simp only [if_true, Bool.false_eq_true, if_false] at hzp hzq
  rcases hL.sameParam_or hp.symm hq.symm with h | h | h <;>
    rw [L.curve_eq_of_sameParam h] at * <;> linarith

theorem finite_obstructed (hL : L.IsGeneric) (i : Fin L.numComponents) :
    {x ∈ Icc (-1 : ℝ) 2 | ∃ b, Obstructed L b (i, x)}.Finite := by
  refine ((hL.finite_doublePoints.prod (finite_Icc (-1 : ℤ) 2)).image
    fun p : (Fin L.numComponents × ℝ) × ℤ => p.1.2 + p.2).subset ?_
  rintro x ⟨hx, b, p, hp, hz⟩
  refine ⟨((i, Int.fract x), ⌊x⌋), ⟨⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩,
    Int.le_floor.2 (by exact_mod_cast hx.1), ?_⟩, Int.fract_add_floor x⟩
  · refine L.isDoublePoint_of_eq (q := p) (hp.trans (L.shadow_eq_of_sameParam
      (L.sameParam_fract' (i, x)))) fun ⟨hi, k, hk⟩ => ?_
    have h : SameParam p (i, x) :=
      (SameParam.symm (show SameParam (i, Int.fract x) p from ⟨hi.symm, -k, by
        push_cast
        linarith⟩)).trans (L.sameParam_fract' (i, x))
    cases b <;> simp [L.curve_eq_of_sameParam h] at hz
  · exact Int.floor_le_iff.2 (by push_cast; linarith [hx.2])

/-- The two kinds of obstructions keep a distance from each other. -/
theorem eventually_separated (hL : L.IsGeneric) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ i x y, Obstructed L true (i, x) → Obstructed L false (i, y) →
      3 * ν ≤ |x - y| := by
  have hs : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ i : Fin L.numComponents,
      ∀ x ∈ {x ∈ Icc (-1 : ℝ) 2 | ∃ b, Obstructed L b (i, x)},
        ∀ y ∈ {x ∈ Icc (-1 : ℝ) 2 | ∃ b, Obstructed L b (i, x)}, x ≠ y → 3 * ν ≤ |x - y| :=
    eventually_all.2 fun i => (finite_obstructed hL i).eventually_all.2 fun x _ =>
      (finite_obstructed hL i).eventually_all.2 fun y _ => by
        rcases eq_or_ne x y with h | h
        · exact Eventually.of_forall fun _ h' => absurd h h'
        filter_upwards [nhdsWithin_le_nhds
          (Iio_mem_nhds (show 0 < |x - y| / 3 by have := abs_pos.2 (sub_ne_zero.2 h); linarith))]
          with ν hν _
        linarith [show ν < |x - y| / 3 from hν]
  filter_upwards [hs, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))]
    with ν hν hν₁ i x y hx hy
  have hx' := hx.add_int (-⌊x⌋)
  have hy' := hy.add_int (-⌊x⌋)
  push_cast at hx' hy'
  by_contra! hlt
  have hν₁ : ν < 1 / 3 := hν₁
  have hxy := abs_lt.1 hlt
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  refine (hν i (x + -(⌊x⌋ : ℝ)) ⟨⟨by linarith, by linarith⟩, true, hx'⟩ (y + -(⌊x⌋ : ℝ))
    ⟨⟨by linarith, by linarith⟩, false, hy'⟩ fun e => not_obstructed_both hL (e ▸ hx') hy').not_gt
    ?_
  rwa [add_sub_add_right_eq_sub]

/-- Parameters that avoid the obstructions on one side have nearby shadows only when they are
nearly the same. -/
theorem exists_near {ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ η > 0, ∀ b i j s t, Avoids L b ν i s → Avoids L b ν j t →
      ‖L.shadow i s - L.shadow j t‖ < η → i = j ∧ ∃ k : ℤ, |s - t - k| < ρ := by
  have key : ∀ b i j, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      Avoids L b ν i x.1 → Avoids L b ν j x.2 →
      (i = j → ∀ k : ℤ, ρ ≤ |x.1 - x.2 - k|) →
        η ≤ ‖L.shadow i x.1 - L.shadow j x.2‖ := by
    intro b i j
    set K := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ ({x : ℝ × ℝ | Avoids L b ν i x.1} ∩
      ({x | Avoids L b ν j x.2} ∩ {x | i = j → ∀ k : ℤ, ρ ≤ |x.1 - x.2 - k|}))
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
      (((isClosed_avoids b ν i).preimage continuous_fst).inter
        (((isClosed_avoids b ν j).preimage continuous_snd).inter (by
          simp only [ofPred_forall]
          exact isClosed_iInter fun _ => isClosed_iInter fun k =>
            isClosed_le continuous_const (by fun_prop))))
    obtain ⟨η, hη, hmin⟩ : ∃ η > 0, ∀ x ∈ K, η ≤ ‖L.shadow i x.1 - L.shadow j x.2‖ := by
      refine hK.exists_forall_le' ?_ fun x ⟨_, hi, hj, hfar⟩ => norm_sub_pos_iff.2 fun h => ?_
      · exact (((L.contDiff_shadow i).continuous.comp continuous_fst).sub
          ((L.contDiff_shadow j).continuous.comp continuous_snd)).norm.continuousOn
      have hne : ¬ SameParam (i, x.1) (j, x.2) := fun ⟨e, k, hk⟩ => by
        have := hfar e (-k)
        rw [show x.1 - x.2 - ((-k : ℤ) : ℝ) = 0 by simp at hk; push_cast; linarith] at this
        simp at this
        linarith
      rcases lt_or_gt_of_ne (L.height_ne (p := (i, x.1)) (q := (j, x.2)) h hne) with hz | hz
      · cases b
        · simpa [hν.not_ge] using hj x.2 ⟨(i, x.1), h, by simpa using hz⟩
        · simpa [hν.not_ge] using hi x.1 ⟨(j, x.2), h.symm, by simpa using hz⟩
      · cases b
        · simpa [hν.not_ge] using hi x.1 ⟨(j, x.2), h.symm, by simpa using hz⟩
        · simpa [hν.not_ge] using hj x.2 ⟨(i, x.1), h, by simpa using hz⟩
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hη)] with η' hη' x hx hi hj hfar
    exact (le_of_lt hη').trans (hmin x ⟨hx, hi, hj, hfar⟩)
  obtain ⟨η, hη, h⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun b =>
    eventually_all.2 fun i => eventually_all.2 (key b i))).exists
  refine ⟨η, hη, fun b i j s t hs ht hlt => ?_⟩
  by_contra hcon
  have hsh : ∀ i t, L.shadow i (Int.fract t) = L.shadow i t := fun i t => by
    rw [← L.shadow_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have hav : ∀ {i t}, Avoids L b ν i t → Avoids L b ν i (Int.fract t) := fun {i t} h => by
    have := h.add_int (-⌊t⌋)
    push_cast at this
    rwa [Int.fract, sub_eq_add_neg]
  refine (h b i j (Int.fract s, Int.fract t)
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    (hav hs) (hav ht) fun e k => not_lt.1 fun hk => hcon ⟨e, k + ⌊s⌋ - ⌊t⌋, ?_⟩).not_gt ?_
  · rw [Int.fract, Int.fract] at hk
    refine lt_of_eq_of_lt (congrArg abs ?_) hk
    push_cast
    ring
  · simpa [hsh] using hlt

end Canon.Braiding
