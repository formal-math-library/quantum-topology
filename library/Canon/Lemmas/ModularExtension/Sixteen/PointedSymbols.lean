/-
The F-symbols and R-symbols of pointed braided fusion data: their description by an abelian
3-cocycle on the group of labels, and their normal forms on the cyclic group of order four and
on the Klein four-group.
-/
import Canon.Lemmas.ModularExtension.Sixteen.CyclicNormalForm
import Canon.Lemmas.ModularExtension.Sixteen.GroupData
import Canon.Lemmas.ModularExtension.Sixteen.KleinNormalForm

/-!
# Pointed F-symbols and R-symbols

Let `G` be a finite abelian group, written additively, with the fusion rules
`TensorCat.Sixteen.groupFusion G`.

* `TensorCat.Sixteen.exists_cocycle_of_groupFusion`: F-symbols `F` with invertible blocks and
  R-symbols `R` of a braiding, with the R-symbols `R'` of the inverse braiding, are of the form
  `groupF ω` and `groupR c` for an abelian 3-cocycle `(ω, c)` with values in the non-zero
  complex numbers: the pentagon equation for `F` and the hexagon equations for `R` and `R'`
  become the pentagon and hexagon equations for `(ω, c)`.
* `TensorCat.Sixteen.gauge_groupF`, `TensorCat.Sixteen.rescale_groupR`: a gauge depending on
  two labels changes `(ω, c)` by its coboundary.
* `TensorCat.Sixteen.exists_gauge_cyclicF`: on `ℤ/4`, if `R^{22}_0 = -1` then
  `κ = R^{11}_2` satisfies `κ ^ 4 = -1` and a unital gauge carries `F` and `R` to
  `cyclicF` and `cyclicR κ`.
* `TensorCat.Sixteen.exists_gauge_kleinF`: on `ℤ/2 × ℤ/2` with `a = (1, 0)` and
  `ψ = (0, 1)`, if `R^{ψψ}_0 = -1` and `R^{aψ} R^{ψa} = -1` then `κ = R^{aa}_0` satisfies
  `κ ^ 4 = 1` and a unital gauge carries `F` and `R` to `kleinF κ` and `kleinR κ`.
-/

namespace TensorCat.Sixteen

open FSymbol

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Gauging pointed F-symbols by a gauge that depends on two labels multiplies the
associativity scalars by the coboundary of the gauge. -/
theorem gauge_groupF (γ : G → G → ℂˣ) (ω : G → G → G → ℂˣ) (ω' : G → G → G → ℂ)
    (h : ∀ s t u,
      ((γ s t * γ (s + t) u * (γ t u)⁻¹ * (γ s (t + u))⁻¹ * ω s t u : ℂˣ) : ℂ) = ω' s t u) :
    gauge (fun s t _ => γ s t) (groupF fun s t u => (ω s t u : ℂ)) = groupF ω' := by
  funext s t u v x y
  by_cases hc : s + t = x ∧ t + u = y ∧ x + u = v
  · obtain ⟨rfl, rfl, rfl⟩ := hc
    rw [groupF_of_eq ω' ⟨rfl, rfl, rfl⟩, ← h s t u, Units.val_mul, gauge,
      groupF_of_eq _ ⟨rfl, rfl, rfl⟩]
  · rw [gauge, groupF, groupF, if_neg hc, if_neg hc, mul_zero]

/-- Rescaling pointed R-symbols by a gauge that depends on two labels multiplies the braiding
scalars by the quotient of the gauge and its transpose. -/
theorem rescale_groupR (γ : G → G → ℂˣ) (c : G → G → ℂˣ) (c' : G → G → ℂ)
    (h : ∀ s t, ((γ s t * (γ t s)⁻¹ * c s t : ℂˣ) : ℂ) = c' s t) (s t u : G) :
    ((γ s t * (γ t s)⁻¹ : ℂˣ) : ℂ) * groupR (fun s t => (c s t : ℂ)) s t u = groupR c' s t u := by
  by_cases hc : s + t = u
  · rw [groupR_of_eq _ hc, groupR_of_eq _ hc, ← h s t]
    exact (Units.val_mul _ _).symm
  · rw [groupR, groupR, if_neg hc, if_neg hc, mul_zero]

variable [Fintype G]

/-- Pointed braided fusion data are given by an abelian 3-cocycle.  Let `F` be F-symbols for
the fusion rules of the abelian group `G`, supported on the admissible labels, with invertible
blocks, satisfying the pentagon equation and normalised at the unit label `0`; let `R` and
`R'` be inverse to each other and satisfy the hexagon equation, with `R` vanishing outside the
admissible labels.  Then `F = groupF ω` and `R = groupR c` for functions `ω` and `c` with
values in the non-zero complex numbers such that `ω(s, 0, u) = 1` and the pentagon equation
and the two hexagon equations of an abelian 3-cocycle hold. -/
theorem exists_cocycle_of_groupFusion {F Finv : G → G → G → G → G → G → ℂ}
    {R R' : G → G → G → ℂ} (hs : Supported (groupFusion G) F)
    (hinv : IsInverse (groupFusion G) F Finv) (hp : Pentagon F)
    (hn : Normalized (groupFusion G) 0 F) (hh : HexagonForward F R) (hh' : HexagonForward F R')
    (hi : IsInverseBraiding (groupFusion G) R R')
    (hR : ∀ s t u, ¬groupFusion G s t u → R s t u = 0) :
    ∃ (ω : G → G → G → ℂˣ) (c : G → G → ℂˣ),
      F = groupF (fun s t u => (ω s t u : ℂ)) ∧ R = groupR (fun s t => (c s t : ℂ)) ∧
      (∀ s u, ω s 0 u = 1) ∧
      (∀ s t u w, ω (s + t) u w * ω s t (u + w) = ω s t u * ω s (t + u) w * ω t u w) ∧
      (∀ s t u, ω s t u * c s (t + u) * ω t u s = c s t * ω t s u * c s u) ∧
      ∀ s t u, ω s t u * (c (t + u) s)⁻¹ * ω t u s = (c t s)⁻¹ * ω t s u * (c u s)⁻¹ := by
  have hF0 : ∀ s t u, F s t u (s + t + u) (s + t) (t + u) ≠ 0 := fun s t u =>
    hinv.ne_zero hs (x := s + t) rfl rfl fun y h1 _ => h1.symm
  have hR0 : ∀ s t, R s t (s + t) ≠ 0 := by
    intro s t h
    have h1 := hi s t (s + t)
    rw [h, zero_mul, if_pos (show groupFusion G s t (s + t) from rfl)] at h1
    exact zero_ne_one h1
  let ω : G → G → G → ℂˣ := fun s t u => Units.mk0 _ (hF0 s t u)
  let c : G → G → ℂˣ := fun s t => Units.mk0 _ (hR0 s t)
  have hF : F = groupF (fun s t u => (ω s t u : ℂ)) := by
    funext s t u v x y
    by_cases h : s + t = x ∧ t + u = y ∧ x + u = v
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact (groupF_of_eq (fun s t u => (ω s t u : ℂ)) ⟨rfl, rfl, rfl⟩).symm
    · rw [groupF, if_neg h]
      exact hs.eq_zero fun h' => h ⟨h'.1, h'.2.2.1, h'.2.1⟩
  have hRg : R = groupR (fun s t => (c s t : ℂ)) := by
    funext s t u
    by_cases h : s + t = u
    · subst h
      exact (groupR_of_eq (fun s t => (c s t : ℂ)) rfl).symm
    · rw [groupR, if_neg h]
      exact hR s t u h
  have hω : ∀ {s t u v x y : G}, s + t = x → t + u = y → s + t + u = v →
      F s t u v x y = ω s t u := by
    intro s t u v x y hx hy hv
    rw [hF]
    exact groupF_of_eq _ ⟨hx, hy, hx ▸ hv⟩
  have hz : ∀ {s t u v x y : G}, t + u ≠ y → F s t u v x y = 0 := by
    intro s t u v x y hy
    rw [hF]
    by_contra h
    exact hy (groupF_ne_zero h).2.1
  have hc : ∀ {s t u : G}, s + t = u → R s t u = c s t := by
    intro s t u h
    rw [hRg]
    exact groupR_of_eq _ h
  have hc' : ∀ {s t u : G}, s + t = u → R' s t u = ((c t s)⁻¹ : ℂˣ) := by
    intro s t u h
    have h1 := hi t s u
    rw [if_pos (show groupFusion G t s u from (add_comm t s).trans h),
      hc ((add_comm t s).trans h)] at h1
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h1
  refine ⟨ω, c, hF, hRg, fun s u => ?_, fun s t u w => ?_, fun s t u => ?_, fun s t u => ?_⟩
  · apply Units.ext
    rw [← hω (add_zero s) (zero_add u) (by rw [add_zero]), Units.val_one]
    exact hn s u (s + u) rfl
  · apply Units.ext
    have h := hp s t u w (s + t + u + w) (s + t) (s + t + u) (u + w) (t + u + w)
    rw [Finset.sum_eq_single (t + u) (fun r _ hr => by rw [hz (Ne.symm hr), zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
      hω (s := s + t) (t := u) (u := w) rfl rfl rfl,
      hω (s := s) (t := t) (u := u + w) rfl (add_assoc t u w).symm (add_assoc (s + t) u w).symm,
      hω (s := s) (t := t) (u := u) rfl rfl rfl,
      hω (s := s) (t := t + u) (u := w) (add_assoc s t u).symm rfl
        (show s + (t + u) + w = s + t + u + w by rw [← add_assoc s t u]),
      hω (s := t) (t := u) (u := w) rfl rfl rfl] at h
    simpa only [Units.val_mul] using h
  · apply Units.ext
    have h := hh s t u (s + t + u) (s + t) (s + u)
    rw [Finset.sum_eq_single (t + u) (fun r _ hr => by rw [hz (Ne.symm hr), zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
      hω (s := s) (t := t) (u := u) rfl rfl rfl, hc (add_assoc s t u).symm,
      hω (s := t) (t := u) (u := s) rfl (add_comm u s) (show t + u + s = s + t + u by abel),
      hc (s := s) (t := t) rfl,
      hω (s := t) (t := s) (u := u) (add_comm t s) rfl (show t + s + u = s + t + u by abel),
      hc (s := s) (t := u) rfl] at h
    simpa only [Units.val_mul] using h
  · apply Units.ext
    have h := hh' s t u (s + t + u) (s + t) (s + u)
    rw [Finset.sum_eq_single (t + u) (fun r _ hr => by rw [hz (Ne.symm hr), zero_mul, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
      hω (s := s) (t := t) (u := u) rfl rfl rfl, hc' (add_assoc s t u).symm,
      hω (s := t) (t := u) (u := s) rfl (add_comm u s) (show t + u + s = s + t + u by abel),
      hc' (s := s) (t := t) rfl,
      hω (s := t) (t := s) (u := u) (add_comm t s) rfl (show t + s + u = s + t + u by abel),
      hc' (s := s) (t := u) rfl] at h
    simpa only [Units.val_mul] using h

end Group

section Cyclic

/-- **Normal form of pointed braided fusion data on `ℤ/4`.**  Let `F` be F-symbols for the
fusion rules of `ℤ/4`, supported on the admissible labels, with invertible blocks, satisfying
the pentagon equation and normalised at `0`; let `R` and `R'` be inverse to each other and
satisfy the hexagon equation, with `R` vanishing outside the admissible labels and
`R^{22}_0 = -1`.  Then `κ = R^{11}_2` satisfies `κ ^ 4 = -1`, and a unital gauge carries `F` to
`cyclicF` and `R` to `cyclicR κ`. -/
theorem exists_gauge_cyclicF {F Finv : ZMod 4 → ZMod 4 → ZMod 4 → ZMod 4 → ZMod 4 → ZMod 4 → ℂ}
    {R R' : ZMod 4 → ZMod 4 → ZMod 4 → ℂ} (hs : Supported (groupFusion (ZMod 4)) F)
    (hinv : IsInverse (groupFusion (ZMod 4)) F Finv) (hp : Pentagon F)
    (hn : Normalized (groupFusion (ZMod 4)) 0 F) (hh : HexagonForward F R)
    (hh' : HexagonForward F R') (hi : IsInverseBraiding (groupFusion (ZMod 4)) R R')
    (hR : ∀ s t u, ¬groupFusion (ZMod 4) s t u → R s t u = 0) (hψ : R 2 2 0 = -1) :
    R 1 1 2 ^ 4 = -1 ∧
      ∃ g : ZMod 4 → ZMod 4 → ZMod 4 → ℂˣ, UnitalGauge 0 g ∧ gauge g F = cyclicF ∧
        ∀ s t u, ((g s t u * (g t s u)⁻¹ : ℂˣ) : ℂ) * R s t u = cyclicR (R 1 1 2) s t u := by
  obtain ⟨ω, c, rfl, rfl, hN, hP, hH, hH'⟩ :=
    exists_cocycle_of_groupFusion hs hinv hp hn hh hh' hi hR
  obtain ⟨-, γ, hγl, hγr, hω, hc⟩ := exists_gauge_cyclic ω c hN hP hH hH'
  have hval : ∀ s t u, s + t = u → groupR (fun s t => (c s t : ℂ)) s t u = c s t :=
    fun s t u h => groupR_of_eq _ h
  have hκ : groupR (fun s t => (c s t : ℂ)) 1 1 2 = c 1 1 := hval _ _ _ (by decide)
  have h22 : c 2 2 = -1 := by
    apply Units.ext
    rw [← hval _ _ _ (show (2 : ZMod 4) + 2 = 0 by decide), hψ, Units.val_neg, Units.val_one]
  have hκ4 : c 1 1 ^ 4 = -1 := by
    have h := hc 2 2
    rw [mul_inv_cancel, one_mul, h22] at h
    exact h.symm
  refine ⟨?_, fun s t _ => γ s t, fun s => ⟨hγl s, hγr s⟩, ?_, ?_⟩
  · rw [hκ, ← Units.val_pow_eq_pow_val, hκ4, Units.val_neg, Units.val_one]
  · rw [cyclicF]
    refine gauge_groupF γ ω cyclicAssoc fun s t u => ?_
    rw [hω s t u, cyclicAssoc]
    split_ifs
    · rw [hκ4, Units.val_neg, Units.val_one]
    · rfl
  · intro s t u
    rw [cyclicR, hκ]
    exact rescale_groupR γ c _
      (fun s t => by rw [hc s t, cyclicBraid, Units.val_pow_eq_pow_val]) s t u

end Cyclic

section Klein

/-- **Normal form of pointed braided fusion data on `ℤ/2 × ℤ/2`.**  Write `a = (1, 0)` and
`ψ = (0, 1)`.  Let `F` be F-symbols for the fusion rules of `ℤ/2 × ℤ/2`, supported on the
admissible labels, with invertible blocks, satisfying the pentagon equation and normalised at
`0`; let `R` and `R'` be inverse to each other and satisfy the hexagon equation, with `R`
vanishing outside the admissible labels, `R^{ψψ}_0 = -1` and `R^{aψ} R^{ψa} = -1`.  Then
`κ = R^{aa}_0` satisfies `κ ^ 4 = 1`, and a unital gauge carries `F` to `kleinF κ` and `R` to
`kleinR κ`. -/
theorem exists_gauge_kleinF
    {F Finv : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 →
      ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ℂ}
    {R R' : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ℂ}
    (hs : Supported (groupFusion (ZMod 2 × ZMod 2)) F)
    (hinv : IsInverse (groupFusion (ZMod 2 × ZMod 2)) F Finv) (hp : Pentagon F)
    (hn : Normalized (groupFusion (ZMod 2 × ZMod 2)) 0 F) (hh : HexagonForward F R)
    (hh' : HexagonForward F R') (hi : IsInverseBraiding (groupFusion (ZMod 2 × ZMod 2)) R R')
    (hR : ∀ s t u, ¬groupFusion (ZMod 2 × ZMod 2) s t u → R s t u = 0)
    (hψ : R (0, 1) (0, 1) 0 = -1) (hb : R (1, 0) (0, 1) (1, 1) * R (0, 1) (1, 0) (1, 1) = -1) :
    R (1, 0) (1, 0) 0 ^ 4 = 1 ∧
      ∃ g : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ℂˣ,
        UnitalGauge 0 g ∧ gauge g F = kleinF (R (1, 0) (1, 0) 0) ∧
          ∀ s t u, ((g s t u * (g t s u)⁻¹ : ℂˣ) : ℂ) * R s t u =
            kleinR (R (1, 0) (1, 0) 0) s t u := by
  obtain ⟨ω, c, rfl, rfl, hN, hP, hH, hH'⟩ :=
    exists_cocycle_of_groupFusion hs hinv hp hn hh hh' hi hR
  have hval : ∀ s t u, s + t = u → groupR (fun s t => (c s t : ℂ)) s t u = c s t :=
    fun s t u h => groupR_of_eq _ h
  have hψ' : c (0, 1) (0, 1) = -1 := by
    apply Units.ext
    rw [← hval _ _ _ (show ((0, 1) : ZMod 2 × ZMod 2) + (0, 1) = 0 by decide), hψ,
      Units.val_neg, Units.val_one]
  have hb' : c (1, 0) (0, 1) * c (0, 1) (1, 0) = -1 := by
    apply Units.ext
    rw [Units.val_mul, ← hval _ _ _ (show ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) by decide),
      ← hval _ _ _ (show ((0, 1) : ZMod 2 × ZMod 2) + (1, 0) = (1, 1) by decide), hb,
      Units.val_neg, Units.val_one]
  obtain ⟨h4, γ, hγl, hγr, hω, hc⟩ :=
    exists_gauge_klein ω c (-1) hN hP hH hH' neg_one_sq hψ' hb'
  have hκ : groupR (fun s t => (c s t : ℂ)) (1, 0) (1, 0) 0 = c (1, 0) (1, 0) :=
    hval _ _ _ (by decide)
  refine ⟨?_, fun s t _ => γ s t, fun s => ⟨hγl s, hγr s⟩, ?_, ?_⟩
  · rw [hκ, ← Units.val_pow_eq_pow_val, h4, Units.val_one]
  · rw [kleinF, hκ]
    refine gauge_groupF γ ω _ fun s t u => ?_
    rw [hω s t u, kleinAssoc]
    split_ifs
    · rw [Units.val_pow_eq_pow_val]
    · rfl
  · intro s t u
    rw [kleinR, hκ]
    refine rescale_groupR γ c _ (fun s t => ?_) s t u
    rw [hc s t, kleinBraid]
    simp only [Units.val_mul, apply_ite Units.val, Units.val_neg, Units.val_one]

end Klein

end TensorCat.Sixteen
