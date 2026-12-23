/-
Crossing data given at one time are carried along a family of transverse multicurves.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.CrossingPaths
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.LinkFamily
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Heights on a family of transverse multicurves

Let numbers be given at the crossings and at the ends of the first multicurve of a smooth family,
different at the two strands of a crossing. They are carried along the paths of the crossings, and
continuous functions on the curves take the values thus given. So the family becomes a family of
links.

## Main results

* `Published3.Links.MarkedLink.exists_isFamilyHeight`: the heights.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

/-- If values of a function are prescribed at some points in a locally constant way, compatibly with
a quotient map, then there is a continuous function with these values on the quotient. -/
theorem exists_continuous_of_eventually_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace Y] [ParacompactSpace Y] {q : X → Y} (hq : IsOpenQuotientMap q) {V : X → ℝ → Prop}
    (hV : ∀ x x', q x = q x' → V x = V x')
    (hc : ∀ x₀, ∃ c, ∀ᶠ x in 𝓝 x₀, ∀ y, V x y → y = c) :
    ∃ g : C(Y, ℝ), ∀ x y, V x y → g (q x) = y := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun z : Y => {r : ℝ | ∀ x, q x = z → ∀ y, V x y → r = y})
    (fun z r hr r' hr' a b _ _ hab x hx y hy => by
      rw [hr x hx y hy, hr' x hx y hy, ← add_smul, hab, one_smul])
    fun z => by
      obtain ⟨x₀, rfl⟩ := hq.surjective z
      obtain ⟨c, hc⟩ := hc x₀
      refine ⟨c, mem_of_superset (hq.isOpenMap.image_mem_nhds hc) ?_⟩
      rintro _ ⟨x₁, h₁, rfl⟩ x hx y hy
      exact (h₁ y (hV x x₁ hx ▸ hy)).symm
  exact ⟨g, fun x y hy => hg (q x) x rfl y hy⟩

/-- A smooth motion of the time through the unit interval, back and forth. -/
def clock (s : ℝ) : ℝ := (1 - Real.cos (Real.pi * s)) / 2

theorem contDiff_clock : ContDiff ℝ ∞ clock :=
  (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 2

theorem clock_mem (s : ℝ) : clock s ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.cos_le_one (Real.pi * s)
  have h2 := Real.neg_one_le_cos (Real.pi * s)
  constructor <;> unfold clock <;> linarith

@[simp] theorem clock_zero : clock 0 = 0 := by simp [clock]

@[simp] theorem clock_one : clock 1 = 1 := by norm_num [clock]

variable {S : Canon.MarkedSurface} {n : ℕ}

/-- Heights which make a smooth family of transverse multicurves a family of links. -/
structure IsFamilyHeight (isArc : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier)
    (h : Fin n → ℝ → ℝ → ℝ) : Prop where
  continuous : ∀ i, Continuous fun q : ℝ × ℝ => h i q.1 q.2
  periodic : ∀ i s, isArc i = false → Function.Periodic (h i s) 1
  ne : ∀ s i j, ∀ t ∈ innerDomain (isArc i), ∀ u ∈ innerDomain (isArc j),
    Φ i s t = Φ j s u → ¬(i = j ∧ ∃ k : ℤ, u = t + k) → h i s t ≠ h j s u
  end_eq : ∀ i, isArc i = true → ∀ b s s', h i s (endParam b) = h i s' (endParam b)

variable {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
    (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s) {i : Fin n}

/-- A family of multicurves with heights as a family of links. -/
def IsFamilyHeight.family {h : Fin n → ℝ → ℝ → ℝ} (hh : IsFamilyHeight isArc Φ h) :
    LinkFamily S where
  numCurves := n
  isArc := isArc
  curve := Φ
  height := h
  isTransverse := hT
  continuous_height i s := (hh.continuous i).comp (Continuous.prodMk_right s)
  periodic_height := hh.periodic
  height_ne := hh.ne
  contMDiffOn i := by
    have h := hΦ i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  continuousOn_height i := (hh.continuous i).continuousOn
  height_end_lt_iff s s' i j a b hi hj _ := by
    rw [hh.end_eq i hi a s s', hh.end_eq j hj b s s']

/-- The value at the parameter `p.2` of the curve `i` at the time `p.1` is `y`: along a path of
crossings it is the given value at the first time, and at an end of an arc it is the given value. -/
def IsValueAt (isArc : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier) (v : Fin n → ℝ → ℝ)
    (i : Fin n) (p : unitInterval × ℝ) (y : ℝ) : Prop :=
  (∃ (j : Fin n) (γ : ℝ → ℝ × ℝ), Continuous γ ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (s, γ s) ∈ crossingSet isArc Φ i j) ∧ (γ p.1).1 = p.2 ∧
    v i (γ 0).1 = y) ∨
  (isArc i = true ∧ ∃ b, p.2 = endParam b ∧ v i (endParam b) = y)

variable {v : Fin n → ℝ → ℝ}

/-- The two ends of an arc are different parameters. -/
theorem endParam_injective : Function.Injective endParam := by
  rintro (_ | _) (_ | _) h <;> simp_all [endParam]

/-- An end is not an interior parameter. -/
theorem endParam_notMem_innerDomain (b : Bool) : endParam b ∉ innerDomain true := by
  cases b <;> simp [endParam, innerDomain]

include hΦ hT

/-- The value at a place is unique. -/
theorem IsValueAt.unique {p : unitInterval × ℝ} {y y' : ℝ} (h : IsValueAt isArc Φ v i p y)
    (h' : IsValueAt isArc Φ v i p y') : y = y' := by
  rcases h with ⟨j, γ, hγ, hZ, hp, rfl⟩ | ⟨hi, b, hb, rfl⟩
  · rcases h' with ⟨j', γ', hγ', hZ', hp', rfl⟩ | ⟨hi, b, hb, rfl⟩
    · have h1 := hZ p.1 p.1.2
      have h2 := hZ' p.1 p.1.2
      have he : (γ' p.1).1 = (γ p.1).1 := hp'.trans hp.symm
      rcases (hT p.1).2.2.2.2.2.2.1 i j j' _ h1.1 _ h1.2.1 _ h2.2.1 h1.2.2.1.symm
        (h1.2.2.1.trans ((congrArg (Φ i p.1) he.symm).trans h2.2.2.1.symm)) with h3 | h3 | h3
      · exact absurd h3 h1.2.2.2
      · obtain ⟨rfl, m, hm⟩ := h3
        have hm0 : isArc j = true → -m = 0 := fun hj => by
          have h4 := h1.2.1
          have h5 := h2.2.1
          simp only [hj, innerDomain, cond_true, mem_Ioo] at h4 h5
          have h6 : ((m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
          have h7 : (((-1) : ℤ) : ℝ) < m := by push_cast; linarith
          rw [Int.cast_lt] at h6 h7
          omega
        have h4 := crossingPath_unique hΦ hT (γ := γ)
          (γ' := fun s => ((γ' s).1 + (0 : ℤ), (γ' s).2 + (-m : ℤ))) hγ (by fun_prop) hZ
          (fun s hs => add_int_mem_crossingSet hT (fun _ => rfl) hm0 (hZ' s hs)) p.1.2
          (Prod.ext (by simpa using he.symm) (by rw [hm]; simp))
          (left_mem_Icc.2 zero_le_one)
        rw [h4]
        simp
      · refine absurd ⟨h3.1, ?_⟩ h2.2.2.2
        obtain ⟨m, hm⟩ := h3.2
        exact ⟨m, by rw [hm]; exact congrArg (· + (m : ℝ)) he.symm⟩
    · exact absurd (hi ▸ hb ▸ hp ▸ (hZ p.1 p.1.2).1) (endParam_notMem_innerDomain b)
  · rcases h' with ⟨j', γ', hγ', hZ', hp', rfl⟩ | ⟨-, b', hb', rfl⟩
    · exact absurd (hi ▸ hb ▸ hp' ▸ (hZ' p.1 p.1.2).1) (endParam_notMem_innerDomain b)
    · rw [endParam_injective (hb.symm.trans hb')]

/-- The values are locally constant. -/
theorem exists_eventually_isValueAt (v : Fin n → ℝ → ℝ) (i : Fin n) (p₀ : unitInterval × ℝ) :
    ∃ c, ∀ᶠ p in 𝓝 p₀, ∀ y, IsValueAt isArc Φ v i p y → y = c := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ y, IsValueAt isArc Φ v i p₀ y → y = c := by
    by_cases h : ∃ c, IsValueAt isArc Φ v i p₀ c
    · exact ⟨h.choose, fun y hy => hy.unique hΦ hT h.choose_spec⟩
    · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ h⟩
  refine ⟨c, ?_⟩
  have hcross : ∀ j, ∀ᶠ p in 𝓝 p₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ γ : ℝ → ℝ × ℝ, Continuous γ →
      (∀ s ∈ Icc (0 : ℝ) 1, (s, γ s) ∈ crossingSet isArc Φ i j) → γ p.1 = (p.2, u) →
      v i (γ 0).1 = c := by
    refine fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun u₀ _ => ?_
    have hq : Tendsto (fun z : (unitInterval × ℝ) × ℝ => ((z.1.1 : ℝ), z.1.2, z.2)) (𝓝 (p₀, u₀))
        (𝓝 ((p₀.1 : ℝ), p₀.2, u₀)) := ((continuous_subtype_val.comp continuous_fst.fst).prodMk
      (continuous_fst.snd.prodMk continuous_snd)).tendsto _
    by_cases hZ : ((p₀.1 : ℝ), p₀.2, u₀) ∈ crossingSet isArc Φ i j
    · obtain ⟨γ₀, hγ₀, h0, hZ₀⟩ := exists_crossingPath hΦ hT p₀.1.2 hZ
      obtain ⟨τ, -, -, hu⟩ := exists_local_crossingPath hΦ hT hZ
      have h1 : Tendsto (fun z : (unitInterval × ℝ) × ℝ => ((z.1.1 : ℝ), γ₀ z.1.1)) (𝓝 (p₀, u₀))
          (𝓝 ((p₀.1 : ℝ), p₀.2, u₀)) := by
        rw [← h0]
        exact ((continuous_subtype_val.comp continuous_fst.fst).prodMk
          (hγ₀.comp (continuous_subtype_val.comp continuous_fst.fst))).tendsto _
      filter_upwards [hq.eventually hu, h1.eventually hu] with z e1 e2 γ hγ hZγ hz
      have h2 : γ z.1.1 = γ₀ z.1.1 := by
        rw [e2 (hZ₀ _ z.1.1.2), hz]
        exact e1 (hz ▸ hZγ _ z.1.1.2)
      rw [crossingPath_unique hΦ hT hγ hγ₀ hZγ hZ₀ z.1.1.2 h2 (left_mem_Icc.2 zero_le_one)]
      exact hc _ (.inl ⟨j, γ₀, hγ₀, hZ₀, by rw [h0], rfl⟩)
    · filter_upwards [hq.eventually ((isClosed_crossingSet hΦ hT).isOpen_compl.mem_nhds hZ)]
        with z hz γ hγ hZγ h
      exact absurd (h ▸ hZγ _ z.1.1.2) hz
  have hend : ∀ b, ∀ᶠ p in 𝓝 p₀, isArc i = true → p.2 = endParam b → v i (endParam b) = c := by
    intro b
    by_cases hb : p₀.2 = endParam b
    · exact .of_forall fun p hi _ => hc _ (.inr ⟨hi, b, hb, rfl⟩)
    · filter_upwards [continuous_snd.continuousAt.eventually_ne hb] with p hp _ h
      exact absurd h hp
  filter_upwards [eventually_all.2 hcross, eventually_all.2 hend] with p h1 h2 y hy
  rcases hy with ⟨j, γ, hγ, hZ, hp, rfl⟩ | ⟨hi, b, hb, rfl⟩
  · obtain ⟨m, hm, hm'⟩ := exists_add_int_mem_Icc (hZ p.1 p.1.2).2.1
    have := h1 j ((γ p.1).2 + m) hm' (fun s => ((γ s).1 + (0 : ℤ), (γ s).2 + m)) (by fun_prop)
      (fun s hs => add_int_mem_crossingSet hT (fun _ => rfl) hm (hZ s hs)) (by simp [hp])
    simpa using this
  · exact h2 b hi hb

omit hΦ in
/-- The values on a loop depend on the parameter modulo one. -/
theorem IsValueAt.add_int (hi : isArc i = false) (hv : Function.Periodic (v i) 1)
    {s : unitInterval} {t y : ℝ} (h : IsValueAt isArc Φ v i (s, t) y) (k : ℤ) :
    IsValueAt isArc Φ v i (s, t + k) y := by
  rcases h with ⟨j, γ, hγ, hZ, hp, rfl⟩ | ⟨hi', -⟩
  · refine .inl ⟨j, fun s => ((γ s).1 + k, (γ s).2 + (0 : ℤ)), by fun_prop, fun s hs =>
      add_int_mem_crossingSet hT (by simp [hi]) (fun _ => rfl) (hZ s hs), by simp [hp], ?_⟩
    simpa using hv.int_mul k (γ 0).1
  · simp [hi] at hi'

/-- There are continuous functions with the values. -/
theorem exists_continuous_isValueAt (hv : ∀ i, isArc i = false → Function.Periodic (v i) 1)
    (i : Fin n) : ∃ g : unitInterval × ℝ → ℝ, Continuous g ∧
      (isArc i = false → ∀ s t, g (s, t + 1) = g (s, t)) ∧
      ∀ p y, IsValueAt isArc Φ v i p y → g p = y := by
  cases hi : isArc i
  · have hq : IsOpenQuotientMap (Prod.map id (fun t : ℝ => (t : UnitAddCircle)) :
        unitInterval × ℝ → unitInterval × UnitAddCircle) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    obtain ⟨g, hg⟩ := exists_continuous_of_eventually_eq hq (V := IsValueAt isArc Φ v i) (by
      rintro ⟨s, t⟩ ⟨s', t'⟩ h
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1
        (show ((t' - t : ℝ) : UnitAddCircle) = 0 by
          rw [AddCircle.coe_sub, sub_eq_zero]; exact h2.symm)
      obtain rfl : t' = t + k := by simp at hk; linarith
      exact funext fun y => propext ⟨fun h => h.add_int hT hi (hv i hi) k, fun h => by
        simpa using h.add_int hT hi (hv i hi) (-k)⟩)
      (exists_eventually_isValueAt hΦ hT v i)
    exact ⟨fun p => g (p.1, p.2), g.continuous.comp hq.continuous, fun _ s t => by simp,
      fun p y h => hg p y h⟩
  · obtain ⟨g, hg⟩ := exists_continuous_of_eventually_eq (IsOpenQuotientMap.id (X := _))
      (V := IsValueAt isArc Φ v i) (fun x x' h => congrArg _ h)
      (exists_eventually_isValueAt hΦ hT v i)
    exact ⟨g, g.continuous, by simp, hg⟩

/-- **Heights on a family.** Numbers given at the first time, different at the two strands of each
crossing, are carried by heights which make the family a family of links. -/
theorem exists_isFamilyHeight (hv : ∀ i, isArc i = false → Function.Periodic (v i) 1)
    (hne : ∀ i j t u, (0, t, u) ∈ crossingSet isArc Φ i j → v i t ≠ v j u) :
    ∃ h, IsFamilyHeight isArc (fun i s => Φ i (clock s)) h ∧
      ∀ i j, ∀ t ∈ paramDomain (isArc i), ∀ u ∈ paramDomain (isArc j), Φ i 0 t = Φ j 0 u →
        (h j 0 u ≤ h i 0 t ↔ v j u ≤ v i t) := by
  choose g hg hper hval using exists_continuous_isValueAt hΦ hT hv
  have hswap : ∀ {s t u i j}, (s, t, u) ∈ crossingSet isArc Φ i j →
      (s, u, t) ∈ crossingSet isArc Φ j i := fun {s t u i j} h =>
    ⟨h.2.1, h.1, h.2.2.1.symm, fun ⟨e, k, hk⟩ => h.2.2.2 ⟨e.symm, -k, by
      have hk' : t = u + k := hk
      push_cast; linarith⟩⟩
  -- the values at the two strands of a crossing
  have hcross : ∀ {s t u i j} (hs : s ∈ Icc (0 : ℝ) 1), (s, t, u) ∈ crossingSet isArc Φ i j →
      ∃ γ : ℝ → ℝ × ℝ, γ s = (t, u) ∧ (0, γ 0) ∈ crossingSet isArc Φ i j ∧
        g i (⟨s, hs⟩, t) = v i (γ 0).1 ∧ g j (⟨s, hs⟩, u) = v j (γ 0).2 := by
    intro s t u i j hs h
    obtain ⟨γ, hγ, h0, hZ⟩ := exists_crossingPath hΦ hT hs h
    exact ⟨γ, h0, hZ 0 (left_mem_Icc.2 zero_le_one),
      hval i _ _ (.inl ⟨j, γ, hγ, hZ, by simp [h0], rfl⟩),
      hval j _ _ (.inl ⟨i, fun s => (γ s).swap, hγ.snd.prodMk hγ.fst, fun s hs => hswap (hZ s hs),
        by simp [h0], rfl⟩)⟩
  have hend : ∀ i, isArc i = true → ∀ b s, g i (s, endParam b) = v i (endParam b) :=
    fun i hi b s => hval i _ _ (.inr ⟨hi, b, rfl, rfl⟩)
  refine ⟨fun i s t => g i (⟨clock s, clock_mem s⟩, t), ⟨fun i => ?_, fun i s hi t => hper i hi _ t,
    fun s i j t ht u hu he h => ?_, fun i hi b s s' => ?_⟩, fun i j t ht u hu he => ?_⟩
  · exact (hg i).comp (((contDiff_clock.continuous.comp continuous_fst).subtype_mk _).prodMk
      continuous_snd)
  · obtain ⟨γ, -, hZ, h1, h2⟩ := hcross (clock_mem s) ⟨ht, hu, he.symm, h⟩
    rw [h1, h2]
    exact hne _ _ _ _ hZ
  · rw [hend i hi, hend i hi]
  · show g j (⟨clock 0, clock_mem 0⟩, u) ≤ g i (⟨clock 0, clock_mem 0⟩, t) ↔ v j u ≤ v i t
    rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hi, a, rfl⟩
    · have hu' : u ∈ innerDomain (isArc j) :=
        (mem_innerDomain_or_eq_endParam hu).resolve_right fun h =>
          (hT 0).notMem_marked ht' (he ▸ ((hT 0).mem_marked_iff hu).2 h)
      by_cases hsame : i = j ∧ ∃ k : ℤ, u = t + k
      · obtain ⟨rfl, k, rfl⟩ := hsame
        cases hi : isArc i
        · have h1 : Function.Periodic (fun t => g i (⟨clock 0, clock_mem 0⟩, t)) 1 :=
            fun t => hper i hi _ t
          have h2 := h1.int_mul k t
          have h3 := (hv i hi).int_mul k t
          simp only [mul_one] at h2 h3
          rw [h2, h3]
          simp
        · rw [hi] at ht' hu'
          have h1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht'.1, hu'.2]
          have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [ht'.2, hu'.1]
          rw [Int.cast_lt] at h1 h2
          obtain rfl : k = 0 := by omega
          simp
      · obtain ⟨γ, h0, -, h1, h2⟩ := hcross (clock_mem 0) (t := t) (u := u)
          ⟨ht', hu', by simpa using he.symm, hsame⟩
        rw [clock_zero] at h0
        rw [h1, h2, h0]
    · obtain ⟨hj, b, rfl⟩ := ((hT 0).mem_marked_iff hu).1 (he ▸ (hT 0).end_mem_marked hi a)
      rw [hend i hi, hend j hj]

end Published3.Links.MarkedLink
