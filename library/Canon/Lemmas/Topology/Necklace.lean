/-
Rectangles glued cyclically along their short sides form an annulus.
-/
import Canon.Lemmas.Topology.AnnulusEdges
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Skein.BandAnnulus

/-!
# Necklaces of rectangles

A necklace is a cyclic chain of `k` rectangles `ρ q : [0, 1] × [-1, 1] → X`, `q` in `ZMod k`, in
a Hausdorff space, each glued along its side `u = 1` to the side `u = 0` of the next one, without
other coincidences.  The union of the rectangles is an embedded annulus: the strip map
`(s, t) ↦ ρ ⌊k s⌋ (k s - ⌊k s⌋, t)` is continuous, has period `1` in `s`, and descends to an
injective continuous map of `Circle × [-1, 1]` (`Necklace.exists_annulus`).

## Main definitions and results

* `Necklace.param`: a parameter with stops, which rests at the points `q / k` where consecutive
  rectangles are glued; it is continuous (`Necklace.continuous_param`) and advances by `1` over a
  period (`Necklace.param_add_one`).
* `Necklace.stripFun`: the strip map of a necklace, with `Necklace.continuous_stripFun`.
* `Necklace.exists_annulus`: a necklace of rectangles is an annulus.
-/

open Set Topology

noncomputable section

namespace Necklace

/-- The parameter of a necklace of `k` rectangles with stops: on the `q`-th of the `k` equal parts
of a period it rests at `q / k`, moves to `(q + 1) / k` and rests there. -/
def param (k : ℕ) (s : ℝ) : ℝ :=
  (⌊(k : ℝ) * s⌋ + Real.smoothTransition (2 * (k * s - ⌊(k : ℝ) * s⌋) - 1)) / k

/-- The parameter with stops is the staircase function of the integers, rescaled. -/
theorem param_eq_stair (k : ℕ) (s : ℝ) :
    param k s = Real.stair (fun q : ℤ => (q : ℝ)) (2 * k * s) / k := by
  have h1 : (2 : ℝ) * k * s / 2 = k * s := by ring
  have h2 : 2 * ((k : ℝ) * s - ⌊(k : ℝ) * s⌋) - 1 = 2 * k * s - 2 * ⌊(k : ℝ) * s⌋ - 1 := by ring
  rw [param, Real.stair, h1, h2]
  push_cast
  ring

/-- The parameter with stops is continuous. -/
theorem continuous_param (k : ℕ) [NeZero k] : Continuous (param k) := by
  have h : param k = fun s => Real.stair (fun q : ℤ => (q : ℝ)) (2 * k * s) / k :=
    funext (param_eq_stair k)
  rw [h]
  exact ((Real.contDiff_stair _).continuous.comp (by fun_prop)).div_const _

/-- The parameter with stops advances by `1` over a period. -/
theorem param_add_one (k : ℕ) [NeZero k] (s : ℝ) : param k (s + 1) = param k s + 1 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have h : ⌊(k : ℝ) * (s + 1)⌋ = ⌊(k : ℝ) * s⌋ + k := by
    rw [mul_add, mul_one, Int.floor_add_natCast]
  have h' : (k : ℝ) * (s + 1) - ((⌊(k : ℝ) * s⌋ + k : ℤ) : ℝ) = k * s - ⌊(k : ℝ) * s⌋ := by
    push_cast
    ring
  simp only [param, h, h']
  push_cast
  field_simp
  ring

variable {X : Type*} [TopologicalSpace X]

/-- The strip map of a necklace of `k` rectangles: on the `q`-th of the `k` equal parts of a
period of the first variable it runs through the rectangle `ρ q`. -/
def stripFun (k : ℕ) (ρ : ZMod k → ℝ × ℝ → X) (p : ℝ × Icc (-1 : ℝ) 1) : X :=
  ρ ((⌊(k : ℝ) * p.1⌋ : ℤ) : ZMod k) ((k : ℝ) * p.1 - ⌊(k : ℝ) * p.1⌋, p.2)

omit [TopologicalSpace X] in
/-- On the closed strip `q ≤ k s ≤ q + 1` the strip map of a necklace is the rectangle `ρ q`,
also on the side where the next rectangle begins. -/
theorem stripFun_eq {k : ℕ} (ρ : ZMod k → ℝ × ℝ → X)
    (hj : ∀ q, ∀ t ∈ Icc (-1 : ℝ) 1, ρ q (1, t) = ρ (q + 1) (0, t)) {q : ℤ}
    {p : ℝ × Icc (-1 : ℝ) 1} (h1 : (q : ℝ) ≤ k * p.1) (h2 : (k : ℝ) * p.1 ≤ q + 1) :
    stripFun k ρ p = ρ (q : ZMod k) ((k : ℝ) * p.1 - q, p.2) := by
  have hf : ⌊(k : ℝ) * p.1⌋ = q ∨ ⌊(k : ℝ) * p.1⌋ = q + 1 := by
    have h3 : q ≤ ⌊(k : ℝ) * p.1⌋ := Int.le_floor.2 h1
    have h4 : ⌊(k : ℝ) * p.1⌋ < q + 2 := Int.floor_lt.2 (by push_cast; linarith)
    omega
  rcases hf with hf | hf
  · simp only [stripFun, hf]
  · have h5 : ((q + 1 : ℤ) : ℝ) ≤ k * p.1 := by
      rw [← hf]
      exact Int.floor_le _
    push_cast at h5
    have h6 : (k : ℝ) * p.1 = q + 1 := le_antisymm h2 h5
    simp only [stripFun, hf]
    rw [h6]
    push_cast
    rw [sub_self, add_sub_cancel_left]
    exact (hj q p.2 p.2.2).symm

/-- The strip map of a necklace is continuous. -/
theorem continuous_stripFun {k : ℕ} [NeZero k] (ρ : ZMod k → ℝ × ℝ → X)
    (hc : ∀ q, ContinuousOn (ρ q) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hj : ∀ q, ∀ t ∈ Icc (-1 : ℝ) 1, ρ q (1, t) = ρ (q + 1) (0, t)) :
    Continuous (stripFun k ρ) := by
  refine LocallyFinite.continuous
    (f := fun q : ℤ => {p : ℝ × Icc (-1 : ℝ) 1 | (q : ℝ) ≤ k * p.1 ∧ (k : ℝ) * p.1 ≤ q + 1})
    ?_ ?_ ?_ ?_
  · intro p
    refine ⟨{p' | |(k : ℝ) * p'.1 - k * p.1| < 1}, ?_, ?_⟩
    · have ho : IsOpen {p' : ℝ × Icc (-1 : ℝ) 1 | |(k : ℝ) * p'.1 - k * p.1| < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      exact ho.mem_nhds (by simp)
    · refine (finite_Icc (⌊(k : ℝ) * p.1⌋ - 2) (⌊(k : ℝ) * p.1⌋ + 2)).subset ?_
      rintro q ⟨p', ⟨h1, h2⟩, h3⟩
      have h3' : |(k : ℝ) * p'.1 - k * p.1| < 1 := h3
      rw [abs_lt] at h3'
      have h4 := Int.floor_le ((k : ℝ) * p.1)
      have h5 := Int.lt_floor_add_one ((k : ℝ) * p.1)
      have h6 : ((⌊(k : ℝ) * p.1⌋ - 2 : ℤ) : ℝ) < q := by
        push_cast
        linarith
      have h7 : (q : ℝ) < ((⌊(k : ℝ) * p.1⌋ + 2 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact ⟨(Int.cast_lt.1 h6).le, (Int.cast_lt.1 h7).le⟩
  · ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⌊(k : ℝ) * p.1⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · intro q
    exact (isClosed_le (f := fun _ : ℝ × Icc (-1 : ℝ) 1 => (q : ℝ)) (g := fun p => (k : ℝ) * p.1)
      continuous_const (by fun_prop)).inter
      (isClosed_le (f := fun p : ℝ × Icc (-1 : ℝ) 1 => (k : ℝ) * p.1) (g := fun _ => (q : ℝ) + 1)
        (by fun_prop) continuous_const)
  · intro q
    have h : ContinuousOn
        (fun p : ℝ × Icc (-1 : ℝ) 1 => ρ (q : ZMod k) ((k : ℝ) * p.1 - q, (p.2 : ℝ)))
        {p : ℝ × Icc (-1 : ℝ) 1 | (q : ℝ) ≤ k * p.1 ∧ (k : ℝ) * p.1 ≤ q + 1} := by
      refine (hc q).comp (by fun_prop) ?_
      rintro p ⟨h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, p.2.2⟩
    refine h.congr ?_
    rintro p ⟨h1, h2⟩
    exact stripFun_eq ρ hj h1 h2

omit [TopologicalSpace X] in
/-- The strip map of a necklace has period `1` in the first variable. -/
theorem stripFun_add_int {k : ℕ} (ρ : ZMod k → ℝ × ℝ → X) (s : ℝ) (t : Icc (-1 : ℝ) 1) (m : ℤ) :
    stripFun k ρ (s + m, t) = stripFun k ρ (s, t) := by
  have h : ⌊(k : ℝ) * (s + m)⌋ = ⌊(k : ℝ) * s⌋ + k * m := by
    rw [mul_add, show (k : ℝ) * (m : ℝ) = ((k * m : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
  have h' : (k : ℝ) * (s + m) - ((⌊(k : ℝ) * s⌋ + k * m : ℤ) : ℝ) = k * s - ⌊(k : ℝ) * s⌋ := by
    push_cast
    ring
  have h'' : ((⌊(k : ℝ) * s⌋ + k * m : ℤ) : ZMod k) = ((⌊(k : ℝ) * s⌋ : ℤ) : ZMod k) := by
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero]
  simp only [stripFun, h, h', h'']

/-- The strip map of a necklace descends to a continuous map of the annulus. -/
theorem exists_lift_stripFun {k : ℕ} [NeZero k] (ρ : ZMod k → ℝ × ℝ → X)
    (hc : ∀ q, ContinuousOn (ρ q) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hj : ∀ q, ∀ t ∈ Icc (-1 : ℝ) 1, ρ q (1, t) = ρ (q + 1) (0, t)) :
    ∃ β : C(Circle × Icc (-1 : ℝ) 1, X), ∀ p, β (Skein.stripToAnnulus p) = stripFun k ρ p := by
  have hfac : Function.FactorsThrough
      (⟨stripFun k ρ, continuous_stripFun ρ hc hj⟩ : C(ℝ × Icc (-1 : ℝ) 1, X))
      Skein.stripToAnnulus := by
    intro p p' hpp'
    obtain ⟨h2, m, hm⟩ := Skein.stripToAnnulus_eq_iff.1 hpp'
    change stripFun k ρ p = stripFun k ρ p'
    have hp : p = (p'.1 + m, p'.2) := Prod.ext hm h2
    rw [hp, stripFun_add_int]
  exact ⟨Skein.isQuotientMap_stripToAnnulus.lift _ hfac, fun p =>
    congrArg (fun f : C(ℝ × Icc (-1 : ℝ) 1, X) => f p)
      (Skein.isQuotientMap_stripToAnnulus.lift_comp _ hfac)⟩

/-- **A necklace of rectangles is an annulus.**  Let `ρ q`, for `q` in `ZMod k` with `k ≥ 2`, be
continuous injective maps of the rectangle `[0, 1] × [-1, 1]` into a Hausdorff space such that
the side `u = 1` of each rectangle is glued to the side `u = 0` of the next
(`ρ q (1, t) = ρ (q + 1) (0, t)`), and two different rectangles meet only along such sides.  Then
there is an injective continuous map `β` of the annulus `Circle × [-1, 1]` onto the union of the
rectangles, which on the `q`-th of the `k` equal arcs of the circle is the rectangle `ρ q`:
`β (exp (2πi (q + u) / k), t) = ρ q (u, t)`. -/
theorem exists_annulus {k : ℕ} [NeZero k] (_hk : 2 ≤ k) (ρ : ZMod k → ℝ × ℝ → X)
    (hc : ∀ q, ContinuousOn (ρ q) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hinj : ∀ q, InjOn (ρ q) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hj : ∀ q, ∀ t ∈ Icc (-1 : ℝ) 1, ρ q (1, t) = ρ (q + 1) (0, t))
    (hne : ∀ q r, q ≠ r → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (-1 : ℝ) 1, ρ q (u, t) = ρ r (u', t') →
        (r = q + 1 ∧ u = 1) ∨ (q = r + 1 ∧ u = 0)) :
    ∃ β : C(Circle × Icc (-1 : ℝ) 1, X), Function.Injective β ∧
      range β = ⋃ q, ρ q '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ (q : ℤ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        β (AnnulusCore.point ((q + u) / k, t)) = ρ (q : ZMod k) (u, t)) ∧
      ∀ s : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, β (AnnulusCore.point (param k s, t)) =
        ρ ((⌊(k : ℝ) * s⌋ : ℤ) : ZMod k)
          (Real.smoothTransition (2 * (k * s - ⌊(k : ℝ) * s⌋) - 1), t) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  obtain ⟨β, hβ⟩ := exists_lift_stripFun ρ hc hj
  -- the value on the `q`-th arc
  have hval : ∀ (q : ℤ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      β (AnnulusCore.point ((q + u) / k, t)) = ρ (q : ZMod k) (u, t) := by
    intro q u hu t ht
    have h1 : AnnulusCore.point ((q + u) / k, t) = Skein.stripToAnnulus ((q + u) / k, ⟨t, ht⟩) :=
      AnnulusCore.point_of_mem _ ht
    have h2 : (k : ℝ) * ((q + u) / k) = q + u := mul_div_cancel₀ _ hk0
    rw [h1, hβ, stripFun_eq ρ hj (q := q) (by rw [h2]; linarith [hu.1])
      (by rw [h2]; linarith [hu.2])]
    simp only [h2, add_sub_cancel_left]
  -- the fractional coordinates of a point of the strip
  have hfr : ∀ s : ℝ, (k : ℝ) * s - ⌊(k : ℝ) * s⌋ ∈ Ico (0 : ℝ) 1 := fun s =>
    ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one ((k : ℝ) * s)]⟩
  refine ⟨β, ?_, ?_, hval, ?_⟩
  · -- injectivity
    intro x y hxy
    obtain ⟨⟨s, t⟩, rfl⟩ := Skein.isQuotientMap_stripToAnnulus.surjective x
    obtain ⟨⟨s', t'⟩, rfl⟩ := Skein.isQuotientMap_stripToAnnulus.surjective y
    rw [hβ, hβ] at hxy
    simp only [stripFun] at hxy
    have hu := hfr s
    have hu' := hfr s'
    by_cases hq : ((⌊(k : ℝ) * s⌋ : ℤ) : ZMod k) = ((⌊(k : ℝ) * s'⌋ : ℤ) : ZMod k)
    · rw [hq] at hxy
      have h3 := hinj _ ⟨⟨hu.1, hu.2.le⟩, t.2⟩ ⟨⟨hu'.1, hu'.2.le⟩, t'.2⟩ hxy
      rw [Prod.mk.injEq] at h3
      obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).1 hq
      refine Skein.stripToAnnulus_eq_iff.2 ⟨Subtype.ext h3.2, -m, ?_⟩
      have h4 : ((⌊(k : ℝ) * s'⌋ - ⌊(k : ℝ) * s⌋ : ℤ) : ℝ) = ((k * m : ℤ) : ℝ) := by rw [hm]
      push_cast at h4
      have h5 : (k : ℝ) * s = k * (s' + (-m : ℤ)) := by
        push_cast
        linarith [h3.1]
      exact mul_left_cancel₀ hk0 h5
    · exfalso
      rcases hne _ _ hq _ ⟨hu.1, hu.2.le⟩ _ t.2 _ ⟨hu'.1, hu'.2.le⟩ _ t'.2 hxy with h | h
      · exact absurd h.2 hu.2.ne
      · rw [h.1, h.2, ← hj _ _ t.2] at hxy
        have h3 := hinj _ ⟨⟨zero_le_one, le_rfl⟩, t.2⟩ ⟨⟨hu'.1, hu'.2.le⟩, t'.2⟩ hxy
        rw [Prod.mk.injEq] at h3
        exact absurd h3.1.symm hu'.2.ne
  · -- the image
    ext x
    simp only [mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨⟨s, t⟩, rfl⟩ := Skein.isQuotientMap_stripToAnnulus.surjective y
      rw [hβ]
      exact ⟨_, _, ⟨⟨(hfr s).1, (hfr s).2.le⟩, t.2⟩, rfl⟩
    · rintro ⟨q, ⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      refine ⟨AnnulusCore.point (((q.cast : ℤ) + u) / k, t), ?_⟩
      rw [hval _ u hu t ht, ZMod.intCast_zmod_cast]
  · -- along the parameter with stops
    intro s t ht
    exact hval _ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ t ht

end Necklace
