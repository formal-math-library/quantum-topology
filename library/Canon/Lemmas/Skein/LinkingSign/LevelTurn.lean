/-
The level curves of a band are freely homotopic off the centre lines.
-/
import Canon.Lemmas.Skein.LinkingSign.DoublePushOff

/-!
# Level curves of a band off the centre lines

Let `b` be a family of bands of an oriented three-manifold.  The closed curves
`s ↦ b i (s, t)` of one band at the levels `t ≠ 0` are all freely homotopic in the complement of
the centre lines of the family: a level is moved inside the band as long as it stays on one side
of the centre line, and the level `-ε` is carried to the level `ε` by a half turn around the
centre line in a tube along it.  Hence a path transport with values in a commutative group on
the complement of the centre lines takes the same value on any two such curves, in particular on
the two edges of a band.

## Main results

* `Skein.exists_freeHomotopy_symm`, `Skein.exists_freeHomotopy_trans`: families of closed curves
  off a set can be reversed and composed.
* `Skein.IsBandFamily.exists_freeHomotopy_levelLoop_slide`,
  `Skein.IsBandFamily.exists_freeHomotopy_levelLoop_turn`: the two moves.
* `Skein.IsBandFamily.exists_freeHomotopy_levelLoop`: the level curves of one band at nonzero
  levels are freely homotopic off the centre lines.
* `Skein.IsBandFamily.toFun_eq_of_levelLoop`: a path transport with values in a commutative
  group on the complement of the centre lines has the same value on them.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section Families

variable {X : Type*} [TopologicalSpace X] {C : Set X} {f g h : unitInterval → X}

/-- A family of closed curves off the set `C` from `f` to `g`, run backwards, is such a family
from `g` to `f`. -/
theorem exists_freeHomotopy_symm
    (hfg : ∃ K : C(unitInterval × unitInterval, X), (∀ r, K (r, 0) = K (r, 1)) ∧
      (∀ s, K (0, s) = f s) ∧ (∀ s, K (1, s) = g s) ∧ ∀ p, K p ∉ C) :
    ∃ K : C(unitInterval × unitInterval, X), (∀ r, K (r, 0) = K (r, 1)) ∧ (∀ s, K (0, s) = g s) ∧
      (∀ s, K (1, s) = f s) ∧ ∀ p, K p ∉ C := by
  obtain ⟨K, hK, h0, h1, hC⟩ := hfg
  refine ⟨⟨fun p => K (unitInterval.symm p.1, p.2), by fun_prop⟩, fun r => hK _, fun s => ?_,
    fun s => ?_, fun p => hC _⟩
  · change K (unitInterval.symm 0, s) = g s
    rw [unitInterval.symm_zero, h1]
  · change K (unitInterval.symm 1, s) = f s
    rw [unitInterval.symm_one, h0]

/-- Two families of closed curves off the set `C`, from `f` to `g` and from `g` to `h`, run
one after the other, form such a family from `f` to `h`. -/
theorem exists_freeHomotopy_trans
    (hfg : ∃ K : C(unitInterval × unitInterval, X), (∀ r, K (r, 0) = K (r, 1)) ∧
      (∀ s, K (0, s) = f s) ∧ (∀ s, K (1, s) = g s) ∧ ∀ p, K p ∉ C)
    (hgh : ∃ K : C(unitInterval × unitInterval, X), (∀ r, K (r, 0) = K (r, 1)) ∧
      (∀ s, K (0, s) = g s) ∧ (∀ s, K (1, s) = h s) ∧ ∀ p, K p ∉ C) :
    ∃ K : C(unitInterval × unitInterval, X), (∀ r, K (r, 0) = K (r, 1)) ∧ (∀ s, K (0, s) = f s) ∧
      (∀ s, K (1, s) = h s) ∧ ∀ p, K p ∉ C := by
  obtain ⟨K₁, hK₁, h₁0, h₁1, hC₁⟩ := hfg
  obtain ⟨K₂, hK₂, h₂0, h₂1, hC₂⟩ := hgh
  let fc : C(unitInterval, X) := ⟨fun s => K₁ (0, s), by fun_prop⟩
  let gc : C(unitInterval, X) := ⟨fun s => K₁ (1, s), by fun_prop⟩
  let hc : C(unitInterval, X) := ⟨fun s => K₂ (1, s), by fun_prop⟩
  let F₁ : fc.Homotopy gc :=
    { toContinuousMap := K₁
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let F₂ : gc.Homotopy hc :=
    { toContinuousMap := K₂
      map_zero_left := fun s => (h₂0 s).trans (h₁1 s).symm
      map_one_left := fun _ => rfl }
  have happ : ∀ p : unitInterval × unitInterval, (∃ q : unitInterval, F₁.trans F₂ p = K₁ (q, p.2)) ∨
      ∃ q : unitInterval, F₁.trans F₂ p = K₂ (q, p.2) := by
    intro p
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with hp
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  refine ⟨(F₁.trans F₂).toContinuousMap, fun r => ?_, fun s => ?_, fun s => ?_, fun p => ?_⟩
  · change F₁.trans F₂ (r, 0) = F₁.trans F₂ (r, 1)
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs with hp
    · exact hK₁ _
    · exact hK₂ _
  · exact ((F₁.trans F₂).apply_zero s).trans (h₁0 s)
  · exact ((F₁.trans F₂).apply_one s).trans (h₂1 s)
  · change F₁.trans F₂ p ∉ C
    rcases happ p with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hq]
      exact hC₁ _
    · rw [hq]
      exact hC₂ _

end Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {b : Fin n → ℝ × ℝ → M}

namespace IsBandFamily

/-- **Sliding a level on one side of the centre line.**  Two level curves of one band such that
no level between them is `0` are joined by a family of closed curves in the complement of the
centre lines: the level curves between them. -/
theorem exists_freeHomotopy_levelLoop_slide (hb : IsBandFamily I b) (i : Fin n) {t₁ t₂ : ℝ}
    (h : ∀ t ∈ uIcc t₁ t₂, |t| ≤ 1 ∧ t ≠ 0) :
    ∃ K : C(unitInterval × unitInterval, M), (∀ r, K (r, 0) = K (r, 1)) ∧
      (∀ s : unitInterval, K (0, s) = b i (s, t₁)) ∧
      (∀ s : unitInterval, K (1, s) = b i (s, t₂)) ∧ ∀ p, K p ∉ coreSet b := by
  refine ⟨⟨fun p : unitInterval × unitInterval =>
      b i ((p.2 : ℝ), (1 - (p.1 : ℝ)) * t₁ + (p.1 : ℝ) * t₂),
    (hb.1 i).continuous.comp (by fun_prop)⟩, fun r => ?_, fun s => ?_, fun s => ?_, fun p => ?_⟩
  · have h1 := hb.2.1 i 0 ((1 - (r : ℝ)) * t₁ + (r : ℝ) * t₂)
    rw [zero_add] at h1
    simpa using h1.symm
  · simp
  · simp
  · have hm : (1 - (p.1 : ℝ)) * t₁ + (p.1 : ℝ) * t₂ ∈ uIcc t₁ t₂ := by
      have h0 := p.1.2.1
      have h1 := p.1.2.2
      rcases le_total t₁ t₂ with h12 | h12
      · rw [uIcc_of_le h12]
        constructor <;> nlinarith
      · rw [uIcc_of_ge h12]
        constructor <;> nlinarith
    obtain ⟨ha, hb0⟩ := h _ hm
    exact hb.notMem_coreSet i _ ha hb0

variable [T2Space M] [IsManifold I ∞ M]

/-- **A half turn around the centre line.**  In an oriented three-manifold there is `ε > 0` such
that the curves of a band at the levels `-ε` and `ε` are joined by a family of closed curves in
the complement of the centre lines of the family: the curves at distance `ε` from the centre
line of the band, in a tube along it, on a half circle around it. -/
theorem exists_freeHomotopy_levelLoop_turn (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (i : Fin n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ K : C(unitInterval × unitInterval, M),
      (∀ r, K (r, 0) = K (r, 1)) ∧ (∀ s : unitInterval, K (0, s) = b i (s, -ε)) ∧
      (∀ s : unitInterval, K (1, s) = b i (s, ε)) ∧ ∀ p, K p ∉ coreSet b := by
  have h01 : |(0 : ℝ)| ≤ 1 := by simp
  have hcore : ∀ s s', b i (s, 0) = b i (s', 0) → ∃ k : ℤ, s' = s + k := fun s s' h =>
    (hb.2.2.2.1 i i s 0 s' 0 h01 h01 h).2.2
  obtain ⟨Ψ, hΨ, hΨper, hΨb, hpres⟩ := CoreTube.exists_preservesAt_axis o hE (hb.1 i)
    (hb.2.1 i) (fun s => hb.2.2.1 i s 0 h01) (fun s => hb.2.2.2.2 i s 0 h01)
  have hax : ∀ s : ℝ, Ψ !₂[s, 0, 0] = b i (s, 0) := fun s => by
    rw [hΨb _ (by simp)]
    simp
  -- the other centre lines
  set D : Set M := ⋃ j ∈ {j : Fin n | j ≠ i}, range fun s : ℝ => b j (s, 0) with hD
  have hDc : IsClosed D :=
    ((Set.toFinite {j : Fin n | j ≠ i}).isCompact_biUnion fun j _ =>
      hb.isCompact_range_level j 0).isClosed
  have hbD : ∀ s, b i (s, 0) ∈ Dᶜ := by
    intro s hs
    obtain ⟨j, hj, s', h⟩ := mem_iUnion₂.1 hs
    exact hj (hb.2.2.2.1 j i s' 0 s 0 h01 h01 h).1
  have hDcore : ∀ x ∈ coreSet b, x ∈ D ∨ ∃ s, x = b i (s, 0) := by
    rintro x ⟨j, s, h⟩
    by_cases hj : j = i
    · subst hj
      exact Or.inr ⟨s, h.symm⟩
    · exact Or.inl (mem_iUnion₂.2 ⟨j, hj, s, h⟩)
  obtain ⟨r₀, hr₀, hbox, hinjbox⟩ := CoreTube.exists_pos_forall_preservesAt_box hΨ hΨper hax
    hpres hcore hDc.isOpen_compl hbD
  set ε : ℝ := min r₀ 1 with hε
  have hε0 : 0 < ε := lt_min hr₀ one_pos
  have hεr : ε ≤ r₀ := min_le_left _ _
  -- the family of curves
  have hq : Continuous fun p : unitInterval × unitInterval =>
      (!₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
        ε * Real.sin (Real.pi * (p.1 : ℝ))] : EuclideanSpace ℝ (Fin 3)) := by
    have h : (fun p : unitInterval × unitInterval =>
        (!₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
          ε * Real.sin (Real.pi * (p.1 : ℝ))] : EuclideanSpace ℝ (Fin 3))) = fun p =>
        (p.2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
          (-ε * Real.cos (Real.pi * (p.1 : ℝ))) •
            (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) +
          (ε * Real.sin (Real.pi * (p.1 : ℝ))) •
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
      funext p
      ext j
      fin_cases j <;> simp
    rw [h]
    fun_prop
  have hy : ∀ r : ℝ, |-ε * Real.cos (Real.pi * r)| ≤ r₀ := fun r => by
    rw [abs_mul, abs_neg, abs_of_pos hε0]
    nlinarith [Real.abs_cos_le_one (Real.pi * r), abs_nonneg (Real.cos (Real.pi * r))]
  have hz : ∀ r : ℝ, |ε * Real.sin (Real.pi * r)| ≤ r₀ := fun r => by
    rw [abs_mul, abs_of_pos hε0]
    nlinarith [Real.abs_sin_le_one (Real.pi * r), abs_nonneg (Real.sin (Real.pi * r))]
  refine ⟨ε, hε0, min_le_right _ _, ⟨fun p => Ψ !₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
    ε * Real.sin (Real.pi * (p.1 : ℝ))], hΨ.continuous.comp hq⟩, fun r => ?_, fun s => ?_,
    fun s => ?_, fun p hp => ?_⟩
  · change Ψ !₂[((0 : unitInterval) : ℝ), _, _] = Ψ !₂[((1 : unitInterval) : ℝ), _, _]
    rw [← hΨper]
    congr 1
    ext j
    fin_cases j <;> simp
  · change Ψ !₂[(s : ℝ), -ε * Real.cos (Real.pi * ((0 : unitInterval) : ℝ)),
      ε * Real.sin (Real.pi * ((0 : unitInterval) : ℝ))] = _
    rw [hΨb _ (by simp)]
    congr 2
    simp
  · change Ψ !₂[(s : ℝ), -ε * Real.cos (Real.pi * ((1 : unitInterval) : ℝ)),
      ε * Real.sin (Real.pi * ((1 : unitInterval) : ℝ))] = _
    rw [hΨb _ (by simp)]
    congr 2
    simp
  · change Ψ !₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
      ε * Real.sin (Real.pi * (p.1 : ℝ))] ∈ coreSet b at hp
    set q : EuclideanSpace ℝ (Fin 3) := !₂[(p.2 : ℝ), -ε * Real.cos (Real.pi * (p.1 : ℝ)),
      ε * Real.sin (Real.pi * (p.1 : ℝ))] with hqdef
    have hq1 : |q 1| ≤ r₀ := by
      simpa [hqdef] using hy (p.1 : ℝ)
    have hq2 : |q 2| ≤ r₀ := by
      simpa [hqdef] using hz (p.1 : ℝ)
    rcases hDcore _ hp with hD' | ⟨s', hs'⟩
    · exact (hbox q hq1 hq2).2 hD'
    · rw [← hax s'] at hs'
      obtain ⟨k, hk⟩ := hinjbox q !₂[s', 0, 0] hq1 hq2 (by simp [hr₀.le]) (by simp [hr₀.le]) hs'
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
      simp [hqdef] at h1 h2
      have hcs := Real.sin_sq_add_cos_sq (Real.pi * (p.1 : ℝ))
      rcases h1 with h1 | h1
      · exact hε0.ne' h1
      · rcases h2 with h2 | h2
        · exact hε0.ne' h2
        · rw [h1, h2] at hcs
          norm_num at hcs

/-- **Level curves of a band are freely homotopic off the centre lines.**  In an oriented
three-manifold, the closed curves of one band of a family at two levels other than `0` are
joined by a family of closed curves in the complement of the centre lines of the family. -/
theorem exists_freeHomotopy_levelLoop (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (i : Fin n) {t₁ t₂ : ℝ}
    (ht₁ : |t₁| ≤ 1) (h₁ : t₁ ≠ 0) (ht₂ : |t₂| ≤ 1) (h₂ : t₂ ≠ 0) :
    ∃ K : C(unitInterval × unitInterval, M), (∀ r, K (r, 0) = K (r, 1)) ∧
      (∀ s : unitInterval, K (0, s) = b i (s, t₁)) ∧
      (∀ s : unitInterval, K (1, s) = b i (s, t₂)) ∧ ∀ p, K p ∉ coreSet b := by
  obtain ⟨ε, hε0, hε1, hturn⟩ := hb.exists_freeHomotopy_levelLoop_turn o hE i
  -- levels on one side of the centre line
  have hpos : ∀ {t t' : ℝ}, 0 < t → t ≤ 1 → 0 < t' → t' ≤ 1 →
      ∀ u ∈ uIcc t t', |u| ≤ 1 ∧ u ≠ 0 := by
    intro t t' h0 h1 h0' h1' u hu
    have hlo : min t t' ≤ u := hu.1
    have hhi : u ≤ max t t' := hu.2
    have hu0 : 0 < u := (lt_min h0 h0').trans_le hlo
    exact ⟨by rw [abs_of_pos hu0]; exact hhi.trans (max_le h1 h1'), hu0.ne'⟩
  have hneg : ∀ {t t' : ℝ}, t < 0 → -1 ≤ t → t' < 0 → -1 ≤ t' →
      ∀ u ∈ uIcc t t', |u| ≤ 1 ∧ u ≠ 0 := by
    intro t t' h0 h1 h0' h1' u hu
    have hlo : min t t' ≤ u := hu.1
    have hhi : u ≤ max t t' := hu.2
    have hu0 : u < 0 := hhi.trans_lt (max_lt h0 h0')
    exact ⟨by rw [abs_of_neg hu0]; linarith [le_min h1 h1'], hu0.ne⟩
  rw [abs_le] at ht₁ ht₂
  rcases lt_or_gt_of_ne h₁ with h₁n | h₁p <;> rcases lt_or_gt_of_ne h₂ with h₂n | h₂p
  · exact hb.exists_freeHomotopy_levelLoop_slide i (hneg h₁n ht₁.1 h₂n ht₂.1)
  · exact exists_freeHomotopy_trans
      (exists_freeHomotopy_trans
        (hb.exists_freeHomotopy_levelLoop_slide i
          (hneg h₁n ht₁.1 (neg_lt_zero.2 hε0) (neg_le_neg hε1)))
        hturn)
      (hb.exists_freeHomotopy_levelLoop_slide i (hpos hε0 hε1 h₂p ht₂.2))
  · exact exists_freeHomotopy_trans
      (exists_freeHomotopy_trans
        (hb.exists_freeHomotopy_levelLoop_slide i (hpos h₁p ht₁.2 hε0 hε1))
        (exists_freeHomotopy_symm hturn))
      (hb.exists_freeHomotopy_levelLoop_slide i
        (hneg (neg_lt_zero.2 hε0) (neg_le_neg hε1) h₂n ht₂.1))
  · exact hb.exists_freeHomotopy_levelLoop_slide i (hpos h₁p ht₁.2 h₂p ht₂.2)

/-- **Level curves of a band have the same transport off the centre lines.**  In an oriented
three-manifold, a path transport with values in a commutative group on the complement of the
centre lines of a family of bands takes the same value on any two loops which run once along
curves of one band at levels other than `0`; in particular on its two edges. -/
theorem toFun_eq_of_levelLoop {G : Type*} [CommGroup G] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (τ : PathTransport ↥(coreSet b)ᶜ G)
    (i : Fin n) {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ 1) (h₁ : t₁ ≠ 0) (ht₂ : |t₂| ≤ 1) (h₂ : t₂ ≠ 0)
    {y₁ y₂ : ↥(coreSet b)ᶜ} (g₁ : Path y₁ y₁) (g₂ : Path y₂ y₂)
    (hg₁ : ∀ s : unitInterval, (g₁ s : M) = b i (s, t₁))
    (hg₂ : ∀ s : unitInterval, (g₂ s : M) = b i (s, t₂)) : τ.toFun g₁ = τ.toFun g₂ := by
  obtain ⟨K, hK, hK0, hK1, hKC⟩ := hb.exists_freeHomotopy_levelLoop o hE i ht₁ h₁ ht₂ h₂
  exact τ.toFun_eq_of_freeHomotopy_compl K hK hKC g₁ g₂ (fun s => (hg₁ s).trans (hK0 s).symm)
    fun s => (hg₂ s).trans (hK1 s).symm

end IsBandFamily

end Skein
