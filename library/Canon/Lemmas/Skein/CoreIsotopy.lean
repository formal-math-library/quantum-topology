/-
Central curves of one band, for two parametrisations, are isotopic inside the band.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandTransition

/-!
# Central curves of an embedded annulus are isotopic

An embedded annulus has a central curve for each way of parametrising it.  This file shows that
two of them are joined by an isotopy inside the annulus: a continuous family of embedded circles.
The isotopy pushes the first central curve along the levels of the first parametrisation to an
edge of the annulus, and then comes back along the levels of the second.  It uses that the two
parametrisations have the same edges, which for smooth bands is
`Skein.IsBandFamily.bandHeight_edges`.

## Main results

* `AnnulusCore.exists_isotopy_core`: two injective continuous maps of the annulus
  `Circle × [-1, 1]` into a Hausdorff space, for which the upper edge of the first is an edge of
  the second, have cores joined by a continuous family of injective loops.
* `Skein.IsBandFamily.range_coreLoop`: the image of a core loop is the centre line of its band.
* `Skein.IsBandFamily.exists_isotopy_coreLoop`: the core loops of two bands which are the same
  set are joined by a continuous family of injective loops inside the band.
* `Skein.IsBandFamily.exists_isotopy_coreLoops`: if two band families sweep out the same set,
  then the links formed by their centre lines are isotopic inside that set.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace AnnulusCore

/-- The upper edge height `1` of the annulus. -/
def top : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩

/-- The height `min (2 t) 1`: it rises from `0` to `1` while `t` runs from `0` to `1 / 2`. -/
def rise (t : unitInterval) : Icc (-1 : ℝ) 1 :=
  ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) (by norm_num), min_le_right _ _⟩

/-- The height `ε * min (2 - 2 t) 1`, for a sign `ε`: it goes from `ε` to `0` while `t` runs from
`1 / 2` to `1`. -/
def fall (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (t : unitInterval) : Icc (-1 : ℝ) 1 :=
  ⟨ε * min (2 - 2 * (t : ℝ)) 1, by
    have h0 : 0 ≤ min (2 - 2 * (t : ℝ)) 1 := le_min (by linarith [t.2.2]) (by norm_num)
    have h1 : min (2 - 2 * (t : ℝ)) 1 ≤ 1 := min_le_right _ _
    rcases hε with rfl | rfl <;> constructor <;> linarith⟩

/-- The height `rise` depends continuously on the time. -/
theorem continuous_rise : Continuous rise :=
  Continuous.subtype_mk (by fun_prop) _

/-- The height `fall ε` depends continuously on the time. -/
theorem continuous_fall (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : Continuous (fall ε hε) :=
  Continuous.subtype_mk (by fun_prop) _

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Cores of an embedded annulus are isotopic.**  Let `β`, `β'` be injective continuous maps of
the annulus `Circle × [-1, 1]` into a Hausdorff space such that the upper edge of `β` is, as a
set, the edge of `β'` at the height `ε = ±1`.  Then the core of `β` is joined to the core of `β'`
by a continuous family of injective loops, all inside the two images: a loop `G (t, ·)` for each
`t ∈ [0, 1]`, equal to the core of `β` for `t = 0` and with the image of the core of `β'` for
`t = 1`. -/
theorem exists_isotopy_core (β β' : C(Circle × Icc (-1 : ℝ) 1, X))
    (hβ : Function.Injective β) (hβ' : Function.Injective β') {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hedge : ∀ z, ∃ w, β (z, top) = β' (w, fall ε hε ⟨1 / 2, by norm_num, by norm_num⟩))
    (hedge' : ∀ w, ∃ z, β (z, top) = β' (w, fall ε hε ⟨1 / 2, by norm_num, by norm_num⟩)) :
    ∃ G : C(unitInterval × Circle, X), (∀ z, G (0, z) = β (core z)) ∧
      (range fun z => G (1, z)) = range (β'.comp core) ∧
      (∀ t, Function.Injective fun z => G (t, z)) ∧
      ∀ t z, G (t, z) ∈ range β ∪ range β' := by
  set half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hhalf
  have hemb : Topology.IsEmbedding β' := (β'.continuous.isClosedEmbedding hβ').isEmbedding
  let e := hemb.toHomeomorph
  have hmem : ∀ z, β (z, top) ∈ range β' := fun z => by
    obtain ⟨w, hw⟩ := hedge z
    exact ⟨_, hw.symm⟩
  -- the point of the annulus of `β'` over the point `(z, 1)` of the upper edge of `β`
  let η : Circle → Circle × Icc (-1 : ℝ) 1 := fun z => e.symm ⟨β (z, top), hmem z⟩
  have hηc : Continuous η :=
    e.symm.continuous.comp (Continuous.subtype_mk (β.continuous.comp (by fun_prop)) _)
  have hη : ∀ z, β' (η z) = β (z, top) := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨β (z, top), hmem z⟩)
  have hη2 : ∀ z, η z = ((η z).1, fall ε hε half) := fun z => by
    obtain ⟨w, hw⟩ := hedge z
    have h1 : η z = (w, fall ε hε half) := hβ' (by rw [hη, hw])
    rw [h1]
  have hηinj : Function.Injective fun z => (η z).1 := fun z z' hzz => by
    have h1 : η z = η z' := by
      rw [hη2 z, hη2 z']
      exact congrArg (fun w => (w, fall ε hε half)) hzz
    have h2 : β (z, top) = β (z', top) := by rw [← hη, ← hη, h1]
    exact congrArg Prod.fst (hβ h2)
  have hηsurj : Function.Surjective fun z => (η z).1 := fun w => by
    obtain ⟨z, hz⟩ := hedge' w
    refine ⟨z, ?_⟩
    have h1 : η z = (w, fall ε hε half) := hβ' (by rw [hη, hz])
    exact congrArg Prod.fst h1
  have hrise : ∀ t : unitInterval, (t : ℝ) = 1 / 2 → rise t = top := fun t ht => by
    apply Subtype.ext
    simp [rise, top, ht]
  have hfall : ∀ t : unitInterval, (t : ℝ) = 1 / 2 → fall ε hε t = fall ε hε half := fun t ht => by
    apply Subtype.ext
    simp [fall, hhalf, ht]
  refine ⟨⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then β (p.2, rise p.1)
      else β' ((η p.2).1, fall ε hε p.1), ?_⟩, fun z => ?_, ?_, fun t => ?_, fun t z => ?_⟩
  · refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp => ?_
    · exact β.continuous.comp (continuous_snd.prodMk (continuous_rise.comp continuous_fst))
    · exact β'.continuous.comp (((continuous_fst.comp hηc).comp continuous_snd).prodMk
        ((continuous_fall ε hε).comp continuous_fst))
    · rw [hrise p.1 hp, hfall p.1 hp, ← hη2, hη]
  · have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : rise 0 = ⟨0, by norm_num⟩ := by
      apply Subtype.ext
      simp [rise]
    simp only [ContinuousMap.coe_mk, if_pos h0, h1]
    rfl
  · have h0 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    have h1 : fall ε hε 1 = ⟨0, by norm_num⟩ := by
      apply Subtype.ext
      simp [fall]
    ext x
    simp only [ContinuousMap.coe_mk, if_neg h0, h1, mem_range, ContinuousMap.comp_apply]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(η z).1, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, hz⟩ := hηsurj w
      exact ⟨z, by rw [← hz]; rfl⟩
  · intro z z' hzz
    simp only [ContinuousMap.coe_mk] at hzz
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [if_pos ht, if_pos ht] at hzz
      exact congrArg Prod.fst (hβ hzz)
    · rw [if_neg ht, if_neg ht] at hzz
      have h3 := hβ' hzz
      exact hηinj (Prod.mk.inj h3).1
  · simp only [ContinuousMap.coe_mk]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [if_pos ht]
      exact Or.inl ⟨_, rfl⟩
    · rw [if_neg ht]
      exact Or.inr ⟨_, rfl⟩

end AnnulusCore

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

namespace IsBandFamily

omit [IsManifold I ∞ M] in
/-- The image of the core loop of a band is its centre line. -/
theorem range_coreLoop (hb : IsBandFamily I b) (i : Fin n) :
    range (hb.coreLoop i) = {x | ∃ s, b i (s, 0) = x} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact ⟨s, (hb.coreLoop_exp i s).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * s), hb.coreLoop_exp i s⟩

/-- **Central curves of one band are isotopic inside it.**  If the `i`-th band of `b` and the
`i'`-th band of `b'` are the same set, their core loops are joined by a continuous family of
injective loops inside the band: the loop `G (t, ·)` is the core loop of the first band for
`t = 0` and has the image of the core loop of the second for `t = 1`. -/
theorem exists_isotopy_coreLoop [T2Space M] (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    {i : Fin n} {i' : Fin n'} (h : band b i = band b' i') :
    ∃ G : C(unitInterval × Circle, M), (∀ z, G (0, z) = hb.coreLoop i z) ∧
      (range fun z => G (1, z)) = range (hb'.coreLoop i') ∧
      (∀ t, Function.Injective fun z => G (t, z)) ∧ ∀ t z, G (t, z) ∈ band b i := by
  -- the height `ε` in the second band of the upper edge of the first
  obtain ⟨ε, hε, htop, hbot⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ s, bandHeight b' i' (b i (s, 1)) = ε) ∧ ∀ s, bandHeight b' i' (b i (s, -1)) = -ε := by
    rcases hb.bandHeight_edges hb' h with hs | hs
    · exact ⟨1, Or.inl rfl, fun s => (hs s).2, fun s => (hs s).1⟩
    · exact ⟨-1, Or.inr rfl, fun s => (hs s).2, fun s => by rw [(hs s).1, neg_neg]⟩
  have hεabs : |ε| ≤ 1 := by rcases hε with rfl | rfl <;> simp
  have hhalf : AnnulusCore.fall ε hε ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨ε, abs_le.1 hεabs⟩ := by
    apply Subtype.ext
    show ε * min (2 - 2 * (1 / 2 : ℝ)) 1 = ε
    norm_num
  have hedge : ∀ z, ∃ w, hb.annulus i (z, AnnulusCore.top) =
      hb'.annulus i' (w, AnnulusCore.fall ε hε ⟨1 / 2, by norm_num, by norm_num⟩) := by
    intro z
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    have hx : b i (s, 1) ∈ band b' i' := h ▸ ⟨(s, 1), ⟨mem_univ _, by norm_num⟩, rfl⟩
    obtain ⟨-, s', hs'⟩ := exists_apply_bandHeight hx
    rw [htop s] at hs'
    refine ⟨Circle.exp (2 * Real.pi * s'), ?_⟩
    rw [hhalf, hb.annulus_exp, hb'.annulus_exp]
    exact hs'.symm
  have hedge' : ∀ w, ∃ z, hb.annulus i (z, AnnulusCore.top) =
      hb'.annulus i' (w, AnnulusCore.fall ε hε ⟨1 / 2, by norm_num, by norm_num⟩) := by
    intro w
    obtain ⟨s', rfl⟩ := Circle.exists_exp_two_pi_mul w
    have hx : b' i' (s', ε) ∈ band b i := h ▸ ⟨(s', ε), ⟨mem_univ _, abs_le.1 hεabs⟩, rfl⟩
    obtain ⟨-, s, hs⟩ := exists_apply_bandHeight hx
    have hheight : bandHeight b i (b' i' (s', ε)) = 1 := by
      have hcases : bandHeight b i (b' i' (s', ε)) = 1 ∨ bandHeight b i (b' i' (s', ε)) = -1 := by
        rcases hb'.bandHeight_edges hb h.symm with hs2 | hs2 <;> rcases hε with rfl | rfl
        · exact Or.inl (hs2 s').2
        · exact Or.inr (hs2 s').1
        · exact Or.inr (hs2 s').2
        · exact Or.inl (hs2 s').1
      rcases hcases with h1 | h1
      · exact h1
      · exfalso
        rw [h1] at hs
        have h2 := hbot s
        rw [hs, hb'.bandHeight_apply i' (p := (s', ε)) hεabs] at h2
        rcases hε with rfl | rfl <;> norm_num at h2
    rw [hheight] at hs
    refine ⟨Circle.exp (2 * Real.pi * s), ?_⟩
    rw [hhalf, hb.annulus_exp, hb'.annulus_exp]
    exact hs
  obtain ⟨G, hG0, hG1, hGinj, hGmem⟩ := AnnulusCore.exists_isotopy_core (hb.annulus i)
    (hb'.annulus i') (hb.annulus_injective i) (hb'.annulus_injective i') hε hedge hedge'
  refine ⟨G, hG0, hG1, hGinj, fun t z => ?_⟩
  have := hGmem t z
  rw [hb.range_annulus, hb'.range_annulus, ← h, union_self] at this
  exact this

/-- **The links of centre lines of one framed link are isotopic.**  If two band families sweep
out the same set, the link formed by the centre lines of the first is joined to the link formed
by the centre lines of the second by an isotopy inside the bands: for each `t ∈ [0, 1]` the loops
`G i (t, ·)` are injective with pairwise disjoint images, they are the core loops of the first
family for `t = 0`, and for `t = 1` their images make up the centre lines of the second. -/
theorem exists_isotopy_coreLoops [T2Space M] (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ G : Fin n → C(unitInterval × Circle, M), (∀ i z, G i (0, z) = hb.coreLoop i z) ∧
      (⋃ i, range fun z => G i (1, z)) = ⋃ j, range (hb'.coreLoop j) ∧
      (∀ t, Function.Injective fun p : Fin n × Circle => G p.1 (t, p.2)) ∧
      ∀ i t z, G i (t, z) ∈ band b i := by
  rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hb'.isConnected_band
    (fun i => (hb'.isCompact_band i).isClosed) hb'.pairwise_disjoint_band h
  choose G hG0 hG1 hGinj hGmem using fun i => hb.exists_isotopy_coreLoop hb' (he i)
  refine ⟨G, hG0, ?_, fun t p q hpq => ?_, hGmem⟩
  · simp only [hG1]
    exact e.surjective.iUnion_comp fun j => range (hb'.coreLoop j)
  · have hi : p.1 = q.1 := by
      by_contra hne
      have hq : G p.1 (t, p.2) ∈ band b q.1 := by
        have hpq' : G p.1 (t, p.2) = G q.1 (t, q.2) := hpq
        rw [hpq']
        exact hGmem q.1 t q.2
      exact (hb.pairwise_disjoint_band hne).le_bot ⟨hGmem p.1 t p.2, hq⟩
    obtain ⟨i, z⟩ := p
    obtain ⟨j, w⟩ := q
    obtain rfl : i = j := hi
    exact Prod.ext rfl (hGinj i t hpq)

end IsBandFamily

end Skein
