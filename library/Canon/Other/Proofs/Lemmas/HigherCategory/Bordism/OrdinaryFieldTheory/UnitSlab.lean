import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.ProductSubspace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Slabs of moving intervals at constant times

The times between the outer third points of the intervals of a family in one direction are carried
to the unit interval by an affine change of time depending on the parameter. The slab of the family
becomes a fibrewise submanifold which is compact over the unit interval and which is, near `0` and
`1`, the product of any set of positions over which the first, respectively the last, interval is.

## Main definitions

* `Canon.Bordism.timeAffine`: an affine change of time depending on the parameter.
* `Canon.Bordism.IntervalFamily.outerStart`, `Canon.Bordism.IntervalFamily.outerStop`: the outer
  third points.
* `Canon.Bordism.unitSlab`: the slab in the time of the unit interval.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.preimage_timeAffine`.
* `Canon.Bordism.exists_unitSlab`.
-/

open CategoryTheory Set Filter Function Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bordism

section TimeAffine

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P]

/-- The change of time `t ↦ c s + t * w s`, depending on the parameter `s`. -/
def timeAffine (c w : C(P, ℝ)) (hw : ∀ s, w s ≠ 0) :
    (F × (Fin 1 → ℝ)) × P ≃ₜ (F × (Fin 1 → ℝ)) × P where
  toFun q := ((q.1.1, fun i ↦ c q.2 + q.1.2 i * w q.2), q.2)
  invFun q := ((q.1.1, fun i ↦ (q.1.2 i - c q.2) * (w q.2)⁻¹), q.2)
  left_inv q := by simp [hw]
  right_inv q := by simp [hw]
  continuous_toFun := by fun_prop
  continuous_invFun :=
    (continuous_fst.fst.prodMk (continuous_pi fun i ↦
      (((continuous_apply i).comp continuous_fst.snd).sub (c.continuous.comp continuous_snd)).mul
        ((w.continuous.inv₀ hw).comp continuous_snd))).prodMk continuous_snd

/-- Fibrewise submanifolds pull back along affine changes of time. -/
theorem IsFibrewiseSubmanifold.preimage_timeAffine [FiniteDimensional ℝ F] {n : ℕ}
    {S : Set ((F × (Fin 1 → ℝ)) × P)} (hS : IsFibrewiseSubmanifold n S) (c w : C(P, ℝ))
    (hw : ∀ s, w s ≠ 0) : IsFibrewiseSubmanifold n (timeAffine c w hw ⁻¹' S) := by
  rw [← (timeAffine c w hw).image_symm]
  exact hS.image_openPartialHomeomorph (timeAffine c w hw).symm.toOpenPartialHomeomorph
    (subset_univ _) (fun _ _ ↦ rfl)
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : (F × (Fin 1 → ℝ)) × ℝ × ℝ ↦ (x.1.1, fun i ↦ (x.1.2 i - x.2.1) * x.2.2))
      (by fun_prop) (c.continuous.prodMk (w.continuous.inv₀ hw)) _)
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : (F × (Fin 1 → ℝ)) × ℝ × ℝ ↦ (x.1.1, fun i ↦ x.2.1 + x.1.2 i * x.2.2))
      (by fun_prop) (c.continuous.prodMk w.continuous) _)

end TimeAffine

variable {D l : ℕ} {k : Fin 1 → ℕ}

namespace IntervalFamily

variable {k : ℕ} (I : IntervalFamily k l)

/-- The lower third point of the first interval. -/
def outerStart : C(TopologicalSimplex l, ℝ) :=
  ⟨fun s ↦ (2 * I.lo 0 s + I.hi 0 s) / 3, by
    have := I.continuous_lo 0; have := I.continuous_hi 0; fun_prop⟩

/-- The upper third point of the last interval. -/
def outerStop : C(TopologicalSimplex l, ℝ) :=
  ⟨fun s ↦ (I.lo (Fin.last k) s + 2 * I.hi (Fin.last k) s) / 3, by
    have := I.continuous_lo (Fin.last k); have := I.continuous_hi (Fin.last k); fun_prop⟩

/-- The outer third points are in order. -/
theorem outerStart_lt_outerStop (s : TopologicalSimplex l) : I.outerStart s < I.outerStop s := by
  show (2 * I.lo 0 s + I.hi 0 s) / 3 < (I.lo (Fin.last k) s + 2 * I.hi (Fin.last k) s) / 3
  linarith [I.lo_lt_hi 0 s, I.lo_lt_hi (Fin.last k) s, I.monotone_lo s (Fin.zero_le (Fin.last k)),
    I.monotone_hi s (Fin.zero_le (Fin.last k))]

/-- The first interval starts before its outer third point. -/
theorem lo_lt_outerStart (s : TopologicalSimplex l) : I.lo 0 s < I.outerStart s := by
  show I.lo 0 s < (2 * I.lo 0 s + I.hi 0 s) / 3
  linarith [I.lo_lt_hi 0 s]

/-- The lower outer third point lies inside the first interval. -/
theorem outerStart_lt_hi (s : TopologicalSimplex l) : I.outerStart s < I.hi 0 s := by
  show (2 * I.lo 0 s + I.hi 0 s) / 3 < I.hi 0 s
  linarith [I.lo_lt_hi 0 s]

/-- The upper outer third point lies inside the last interval. -/
theorem lo_lt_outerStop (s : TopologicalSimplex l) : I.lo (Fin.last k) s < I.outerStop s := by
  show I.lo (Fin.last k) s < (I.lo (Fin.last k) s + 2 * I.hi (Fin.last k) s) / 3
  linarith [I.lo_lt_hi (Fin.last k) s]

/-- The last interval ends after its outer third point. -/
theorem outerStop_lt_hi (s : TopologicalSimplex l) : I.outerStop s < I.hi (Fin.last k) s := by
  show (I.lo (Fin.last k) s + 2 * I.hi (Fin.last k) s) / 3 < I.hi (Fin.last k) s
  linarith [I.lo_lt_hi (Fin.last k) s]

/-- The distance between the outer third points. -/
def outerLength : C(TopologicalSimplex l, ℝ) :=
  ⟨fun s ↦ I.outerStop s - I.outerStart s, I.outerStop.continuous.sub I.outerStart.continuous⟩

/-- The distance between the outer third points is positive. -/
theorem outerLength_pos (s : TopologicalSimplex l) : 0 < I.outerLength s :=
  sub_pos.2 (I.outerStart_lt_outerStop s)

end IntervalFamily

variable (v : BordismFamilyOfDim D 1 1 k l)

/-- The slab of a family in one direction, in `ℝ^R` and with the outer third points at the times
`0` and `1`. -/
def unitSlab (R : ℕ) : Set (((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l) :=
  timeAffine (v.intervals 0).outerStart (v.intervals 0).outerLength
      (fun s ↦ ((v.intervals 0).outerLength_pos s).ne') ⁻¹' (inclPoint R ⁻¹' v.part 0)

/-- The slab consists of the points which, at the rescaled time, lie in the family. -/
theorem mem_unitSlab_iff {R : ℕ} {q : ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l} :
    q ∈ unitSlab v R ↔ inclPoint R ((q.1.1, fun i ↦ (v.intervals 0).outerStart q.2 +
      q.1.2 i * (v.intervals 0).outerLength q.2), q.2) ∈ v.part 0 :=
  Iff.rfl

/-- The slab at constant times is a fibrewise submanifold in some `ℝ^R`, compact over the unit
interval, and a product near `0` and `1` where the outer intervals are. -/
theorem exists_unitSlab {a : SimplexCategory} (v : BordismFamilyOfDim D 1 1 k a.len)
    {k₀ k₁ : Fin 1 → ℕ} {g₀ : ∀ i, Fin (k₀ i + 1) →o Fin (k i + 1)}
    {g₁ : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1)} {A B : Set (ℕ → ℝ)}
    (h₀ : (v.reindex some g₀ (𝟙 a)).IsProductOver fun _ ↦ A) (hlo₀ : g₀ 0 0 = 0)
    (hhi₀ : g₀ 0 (Fin.last (k₀ 0)) = 0)
    (h₁ : (v.reindex some g₁ (𝟙 a)).IsProductOver fun _ ↦ B)
    (hlo₁ : g₁ 0 0 = Fin.last (k 0)) (hhi₁ : g₁ 0 (Fin.last (k₁ 0)) = Fin.last (k 0)) :
    ∃ (R : ℕ) (δ : ℝ), 0 < δ ∧ (∀ p ∈ v.part 0, ∀ j, R ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold D (unitSlab v R) ∧
      IsCompact (unitSlab v R ∩ {q | q.1.2 0 ∈ Icc (0 : ℝ) 1}) ∧
      (∀ q : ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex a.len,
        q.1.2 0 ∈ Ioo (-δ) δ → (q ∈ unitSlab v R ↔ extendByZero q.1.1 ∈ A)) ∧
      ∀ q : ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex a.len,
        q.1.2 0 ∈ Ioo (1 - δ) (1 + δ) → (q ∈ unitSlab v R ↔ extendByZero q.1.1 ∈ B) := by
  set I := v.intervals 0
  obtain ⟨R, hR, hfam⟩ := (v.isBordismFamily 0).exists_chart
  obtain ⟨δ, hδ, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ s, δ < min
      (min (I.outerStart s - I.lo 0 s) (I.hi 0 s - I.outerStart s))
      (min (I.outerStop s - I.lo (Fin.last _) s) (I.hi (Fin.last _) s - I.outerStop s)) /
        I.outerLength s := by
    have hc : Continuous fun s ↦ min
        (min (I.outerStart s - I.lo 0 s) (I.hi 0 s - I.outerStart s))
        (min (I.outerStop s - I.lo (Fin.last _) s) (I.hi (Fin.last _) s - I.outerStop s)) /
          I.outerLength s := by
      have := I.continuous_lo 0; have := I.continuous_hi 0
      have := I.continuous_lo (Fin.last (k 0)); have := I.continuous_hi (Fin.last (k 0))
      exact Continuous.div (by fun_prop) I.outerLength.continuous fun s ↦
        (I.outerLength_pos s).ne'
    obtain ⟨δ, hδ, hle⟩ := isCompact_univ.exists_forall_le' hc.continuousOn
      (a := (0 : ℝ)) fun s _ ↦ div_pos (lt_min
        (lt_min (sub_pos.2 (I.lo_lt_outerStart s)) (sub_pos.2 (I.outerStart_lt_hi s)))
        (lt_min (sub_pos.2 (I.lo_lt_outerStop s)) (sub_pos.2 (I.outerStop_lt_hi s))))
        (I.outerLength_pos s)
    exact ⟨δ / 2, by linarith, fun s ↦ by linarith [hle s (mem_univ s)]⟩
  have hbound : ∀ s, δ * I.outerLength s < I.outerStart s - I.lo 0 s ∧
      δ * I.outerLength s < I.hi 0 s - I.outerStart s ∧
      δ * I.outerLength s < I.outerStop s - I.lo (Fin.last _) s ∧
      δ * I.outerLength s < I.hi (Fin.last _) s - I.outerStop s := fun s ↦ by
    have h := (lt_div_iff₀ (I.outerLength_pos s)).1 (hle s)
    simp only [lt_min_iff] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  refine ⟨R, δ, hδ, hR, hfam.preimage_timeAffine _ _ _, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · let f : ℝ × TopologicalSimplex a.len → (Fin 1 → ℝ) × TopologicalSimplex a.len := fun x ↦
      (fun _ ↦ I.outerStart x.2 + x.1 * I.outerLength x.2, x.2)
    have hK : IsCompact (f '' (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (isCompact_Icc.prod isCompact_univ).image (by fun_prop)
    have hbox : f '' (Icc (0 : ℝ) 1 ×ˢ univ) ⊆ v.intervals.box := by
      rintro _ ⟨⟨t, s⟩, ⟨⟨ht₀, ht₁⟩, -⟩, rfl⟩ i
      rw [Subsingleton.elim i 0]
      have h₁' : t * I.outerLength s ≤ I.outerLength s :=
        mul_le_of_le_one_left (I.outerLength_pos s).le ht₁
      have hlen : I.outerLength s = I.outerStop s - I.outerStart s := rfl
      exact ⟨by nlinarith [I.lo_lt_outerStart s, I.outerLength_pos s],
        by linarith [I.outerStop_lt_hi s]⟩
    have hp := (v.isBordismFamily 0).proper _ hK hbox
    let π : Point 1 a.len → ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex a.len :=
      fun p ↦ (timeAffine (v.intervals 0).outerStart (v.intervals 0).outerLength
        fun s ↦ ((v.intervals 0).outerLength_pos s).ne').symm ((fun j ↦ p.1.1 j, p.1.2), p.2)
    convert hp.image (f := π) ((Homeomorph.continuous _).comp (by fun_prop)) using 1
    ext q
    constructor
    · rintro ⟨hq, ht⟩
      refine ⟨_, ⟨hq, ⟨(q.1.2 0, q.2), ⟨ht, mem_univ _⟩, ?_⟩⟩, ?_⟩
      · refine Prod.ext (funext fun i ↦ ?_) rfl
        rw [Subsingleton.elim i 0]
        rfl
      · refine (Homeomorph.symm_apply_eq _).2 ?_
        refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
        show (inclPoint R _).1.1 (j : ℕ) = _
        simp [inclPoint, timeAffine]
    · rintro ⟨p, ⟨hpv, ⟨x, hx, hxp⟩⟩, rfl⟩
      obtain ⟨q, rfl⟩ := exists_inclPoint (hR p hpv)
      refine ⟨?_, ?_⟩
      · rw [mem_unitSlab_iff]
        convert hpv using 1
        refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)) rfl
        · by_cases hj : j < R <;> simp [inclPoint, π, timeAffine, hj]
        · simp [inclPoint, π, timeAffine, ((v.intervals 0).outerLength_pos _).ne']
      · show (π (inclPoint R q)).1.2 0 ∈ Icc (0 : ℝ) 1
        have ht : I.outerStart q.2 + x.1 * I.outerLength q.2 = q.1.2 0 := by
          have hs : x.2 = q.2 := congrArg Prod.snd hxp
          have := congrFun (congrArg Prod.fst hxp) 0
          simp only [f, hs] at this
          exact this
        have hπ : (π (inclPoint R q)).1.2 0 = x.1 := by
          simp only [π, timeAffine, inclPoint]
          show (q.1.2 0 - I.outerStart q.2) * (I.outerLength q.2)⁻¹ = x.1
          rw [← ht, add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ (I.outerLength_pos _).ne',
            mul_one]
        rw [hπ]
        exact hx.1
  · rw [mem_unitSlab_iff, h₀.mem_part_iff_of_reindex]
    · exact Iff.rfl
    · rw [hlo₀, hhi₀]
      obtain ⟨ha, hb, -, -⟩ := hbound q.2
      show I.outerStart q.2 + q.1.2 0 * I.outerLength q.2 ∈ Ioo (I.lo 0 q.2) (I.hi 0 q.2)
      constructor <;> nlinarith [hq.1, hq.2, I.outerLength_pos q.2]
  · rw [mem_unitSlab_iff, h₁.mem_part_iff_of_reindex]
    · exact Iff.rfl
    · rw [hlo₁, hhi₁]
      obtain ⟨-, -, ha, hb⟩ := hbound q.2
      have hlen : I.outerLength q.2 = I.outerStop q.2 - I.outerStart q.2 := rfl
      show I.outerStart q.2 + q.1.2 0 * I.outerLength q.2 ∈
        Ioo (I.lo (Fin.last _) q.2) (I.hi (Fin.last _) q.2)
      constructor <;> nlinarith [hq.1, hq.2, I.outerLength_pos q.2]

/-- The slab of a family pulled back along a map of parameters is the pullback of the slab. -/
theorem unitSlab_reindex {a b : SimplexCategory} (v : BordismFamilyOfDim D 1 1 k b.len) (θ : a ⟶ b)
    (R : ℕ) :
    unitSlab (v.reindex some (fun _ ↦ OrderHom.id) θ) R =
      (fun q : ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex a.len ↦
        (q.1, TopologicalSimplex.map θ q.2)) ⁻¹' unitSlab v R := by
  ext q
  rw [mem_unitSlab_iff, v.mem_reindex_part_iff θ]
  rfl

end Canon.Bordism
