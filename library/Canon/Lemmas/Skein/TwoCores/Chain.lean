/-
An isotopy of bands whose cores meet two disjoint closed sets at disjoint sets of times.
-/
import Canon.Lemmas.Skein.PunctureIsotopy
import Canon.Lemmas.Skein.TwoCores.Cut

/-!
# Cutting an isotopy of bands along two closed sets

Let `c₁`, `c₂` be closed subsets of a manifold `M` (two disjoint circles in the application) and
`G u`, `u ∈ [0, 1]`, an isotopy of bands of `M` whose two end links miss `c₁ ∪ c₂`.  Suppose that
at no time the core curves meet both `c₁` and `c₂`.  Then the times at which they meet `c₁` and
the times at which they meet `c₂` are disjoint closed sets, and the isotopy can be cut at times
outside both into pieces along which the cores miss `c₁`, or miss `c₂`.  Thin bands about the
cores at the cutting times miss `c₁ ∪ c₂`, and along each piece they move in the complement of
`c₁`, or of `c₂` (`Skein.FramedLink.isotopicB_opens_of_core_mem`).

So the end links, which are framed links of the complement `U` of `c₁ ∪ c₂`, are joined by a
finite chain of framed links of `U` in which consecutive links are isotopic in the complement of
`c₁` or in the complement of `c₂`.

## Main results

* `Skein.FramedLink.map_inclusion_eq`: the image of a framed link of an open subset in a larger
  open subset is the framed link with the same points.
* `Skein.FramedLink.isotopicB_opens_thinBand_of_core_mem`: thin bands at two times of an isotopy
  are isotopic in an open subset which contains them and the cores at the times in between.
* `Skein.FramedLink.reflTransGen_of_band_family`: the chain.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The image of a framed link `X` of an open subset `U` under the inclusion into a larger open
subset `V` is the framed link of `V` with the same points. -/
theorem FramedLink.map_inclusion_eq [IsManifold I ∞ M] [T2Space M] {U V : TopologicalSpace.Opens M} (h : U ≤ V)
    {X : FramedLink I U} {X' : FramedLink I V}
    (hX : Subtype.val '' (X' : Set V) = Subtype.val '' (X : Set U)) :
    (X.map (TopologicalSpace.Opens.inclusion h) : FramedLink I V) = X' := by
  have h1 : TopologicalSpace.Opens.inclusion h '' (X : Set U) = (X' : Set V) := by
    apply Set.image_injective.2 Subtype.val_injective
    rw [hX, image_image]
  unfold FramedLink.map
  rw [h1]
  exact FramedLink.ofSet_coe X'

/-- A family of bands of `M` inside the open subset `V` sweeps out the image of a framed link of
`V`. -/
theorem IsBandFamily.exists_framedLink_opens [IsManifold I ∞ M] [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {V : TopologicalSpace.Opens M} (h : bandSet b ⊆ V) :
    ∃ X : FramedLink I V, Subtype.val '' (X : Set V) = bandSet b := by
  obtain ⟨b', hb', hbb'⟩ := hb.exists_opens (U := V) fun i s t ht => h ⟨i, s, t, ht, rfl⟩
  exact ⟨⟨bandSet b', n, b', hb', rfl⟩, image_val_bandSet hbb'⟩

/-- **Thin bands at two times.**  Let `G` be a smooth family of families of bands, `a` and `b`
two times, and `V` an open subset which contains the bands of width `wa` about the cores at the
time `a`, the bands of width `wb` about the cores at the time `b`, and the cores at all times
between `a` and `b`.  Then the framed links of `V` swept out by these two families of thin bands
are isotopic in `V`. -/
theorem FramedLink.isotopicB_opens_thinBand_of_core_mem [IsManifold I ∞ M] [T2Space M] {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) {a b : ℝ}
    (hband : ∀ u ∈ uIcc a b, IsBandFamily I (G u)) {wa wb : ℝ} (hwa : wa ∈ Ioc (0 : ℝ) 1)
    (hwb : wb ∈ Ioc (0 : ℝ) 1) {V : TopologicalSpace.Opens M}
    (ha : bandSet (thinBand wa (G a)) ⊆ V) (hb : bandSet (thinBand wb (G b)) ⊆ V)
    (hcore : ∀ u ∈ uIcc a b, ∀ i s, G u i (s, 0) ∈ V) {X Y : FramedLink I V}
    (hX : Subtype.val '' (X : Set V) = bandSet (thinBand wa (G a)))
    (hY : Subtype.val '' (Y : Set V) = bandSet (thinBand wb (G b))) : X.IsotopicB Y := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * a + u * b ∈ uIcc a b := fun u hu =>
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hw : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * wa + u * wb ∧ (1 - u) * wa + u * wb ≤ 1 := by
    intro u hu
    have h1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    constructor
    · rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hwa.1
      · have := mul_pos h0 hwb.1
        have := mul_nonneg h1 hwa.1.le
        linarith
    · have := mul_le_mul_of_nonneg_left hwa.2 h1
      have := mul_le_mul_of_nonneg_left hwb.2 hu.1
      linarith
  have hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun q : ℝ × ℝ × ℝ => G ((1 - q.1) * a + q.1 * b) i q.2 := fun i =>
    (hG i).comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((1 - q.1) * a + q.1 * b, q.2)))
  have e0 : thinBand ((1 - 0) * wa + 0 * wb) (G ((1 - 0) * a + 0 * b)) = thinBand wa (G a) := by
    simp
  have e1 : thinBand ((1 - 1) * wa + 1 * wb) (G ((1 - 1) * a + 1 * b)) = thinBand wb (G b) := by
    simp
  refine FramedLink.isotopicB_opens_of_core_mem
    (F := fun u => thinBand ((1 - u) * wa + u * wb) (G ((1 - u) * a + u * b)))
    (fun i => contMDiff_thinBand_family (F := fun u => G ((1 - u) * a + u * b)) hF
      (w := fun u => (1 - u) * wa + u * wb) (by fun_prop) i)
    (fun u hu => (hband _ (hmem u hu)).thinBand (hw u hu).1 (hw u hu).2) ?_ ?_
    (fun u hu i s => ?_) ?_ ?_
  · rw [e0]
    exact ha
  · rw [e1]
    exact hb
  · show thinBand ((1 - u) * wa + u * wb) (G ((1 - u) * a + u * b)) i (s, 0) ∈ V
    rw [thinBand_apply, mul_zero]
    exact hcore _ (hmem u hu) i s
  · rw [e0]
    exact hX
  · rw [e1]
    exact hY

/-- The times of `[0, 1]` at which a core curve of a continuous family of maps of the strip
meets a closed set form a closed set. -/
theorem isClosed_setOf_core_mem {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => G q.1 i q.2) {c : Set M} (hc : IsClosed c) :
    IsClosed {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, G u i (s, 0) ∈ c} := by
  have hset : {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, G u i (s, 0) ∈ c} =
      ⋃ i, Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        (fun q : ℝ × ℝ => G q.1 i (q.2, 0)) ⁻¹' c) := by
    ext u
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff, mem_prod, mem_preimage,
      Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hu, i, s, hs, h⟩
      exact ⟨i, s, ⟨hu, hs⟩, h⟩
    · rintro ⟨i, s, ⟨hu, hs⟩, h⟩
      exact ⟨hu, i, s, hs, h⟩
  rw [hset]
  refine isClosed_iUnion_of_finite fun i => ?_
  have hcont : Continuous fun q : ℝ × ℝ => G q.1 i (q.2, 0) :=
    (hG i).comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, (q.2, (0 : ℝ))))
  exact (((isCompact_Icc.prod isCompact_Icc).inter_right (hc.preimage hcont)).image
    continuous_fst).isClosed

variable {c₁ c₂ : Set M} {U U₁ U₂ : TopologicalSpace.Opens M}

/-- **The chain.**  Let `c₁`, `c₂` be closed subsets of `M`, `U` the complement of `c₁ ∪ c₂`, and
`U₁`, `U₂` the complements of `c₁` and of `c₂`.  Let `G u`, `u ∈ [0, 1]`, be an isotopy of bands
of `M` between the images of two framed links `K`, `K'` of `U`, such that at no time of `[0, 1]`
the core curves meet both `c₁` and `c₂`.  Then `K` and `K'` are joined by a finite chain of
framed links of `U` in which consecutive links have isotopic images in `U₁` or isotopic images in
`U₂`. -/
theorem FramedLink.reflTransGen_of_band_family [IsManifold I ∞ M] [T2Space M] {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u)) (hc₁ : IsClosed c₁) (hc₂ : IsClosed c₂)
    (hU : (U : Set M) = (c₁ ∪ c₂)ᶜ) (hU₁ : (U₁ : Set M) = c₁ᶜ) (hU₂ : (U₂ : Set M) = c₂ᶜ)
    (h₁ : U ≤ U₁) (h₂ : U ≤ U₂)
    (hdisj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s i' s', G u i (s, 0) ∈ c₁ → G u i' (s', 0) ∉ c₂)
    {K K' : FramedLink I U} (hK : Subtype.val '' (K : Set U) = bandSet (G 0))
    (hK' : Subtype.val '' (K' : Set U) = bandSet (G 1)) :
    Relation.ReflTransGen (fun X Y : FramedLink I U =>
      (X.map (TopologicalSpace.Opens.inclusion h₁) : FramedLink I U₁).IsotopicB
        (Y.map (TopologicalSpace.Opens.inclusion h₁)) ∨
      (X.map (TopologicalSpace.Opens.inclusion h₂) : FramedLink I U₂).IsotopicB
        (Y.map (TopologicalSpace.Opens.inclusion h₂))) K K' := by
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hGc : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => G q.1 i q.2 := fun i => (hG i).continuous
  -- the two sets of times
  set A₁ : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, G u i (s, 0) ∈ c₁}
    with hA₁
  set A₂ : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, G u i (s, 0) ∈ c₂}
    with hA₂
  have hA₁c : IsClosed A₁ := isClosed_setOf_core_mem hGc hc₁
  have hA₂c : IsClosed A₂ := isClosed_setOf_core_mem hGc hc₂
  have hd : Disjoint A₁ A₂ := by
    rw [disjoint_left]
    rintro u ⟨hu, i, s, -, h⟩ ⟨-, i', s', -, h'⟩
    exact hdisj u hu i s i' s' h h'
  -- outside these sets the cores miss the closed sets
  have hfract : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, G u i (Int.fract s, 0) = G u i (s, 0) := by
    intro u hu i s
    have h := apply_add_int_of_periodic (f := G u i) ((hband u hu).2.1 i) (-⌊s⌋) s 0
    rw [← h, Int.fract]
    push_cast
    ring_nf
  have hcore₁ : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ A₁ → ∀ i s, G u i (s, 0) ∉ c₁ := by
    intro u hu huA i s h
    refine huA ⟨hu, i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    rwa [hfract u hu]
  have hcore₂ : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ A₂ → ∀ i s, G u i (s, 0) ∉ c₂ := by
    intro u hu huA i s h
    refine huA ⟨hu, i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    rwa [hfract u hu]
  have hmemU : ∀ {x : M}, x ∈ U ↔ x ∉ c₁ ∧ x ∉ c₂ := by
    intro x
    rw [← SetLike.mem_coe, hU, mem_compl_iff, mem_union, not_or]
  have hmemU₁ : ∀ {x : M}, x ∈ U₁ ↔ x ∉ c₁ := by
    intro x
    rw [← SetLike.mem_coe, hU₁, mem_compl_iff]
  have hmemU₂ : ∀ {x : M}, x ∈ U₂ ↔ x ∉ c₂ := by
    intro x
    rw [← SetLike.mem_coe, hU₂, mem_compl_iff]
  have h0U : bandSet (G 0) ⊆ U := by
    rw [← hK]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have h1U : bandSet (G 1) ⊆ U := by
    rw [← hK']
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hcoremem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, G u i (s, 0) ∈ bandSet (G u) := fun u _ i s =>
    ⟨i, s, 0, by simp, rfl⟩
  have h0A : (0 : ℝ) ∉ A₁ ∪ A₂ := by
    rintro (⟨-, i, s, -, h⟩ | ⟨-, i, s, -, h⟩)
    · exact (hmemU.1 (h0U (hcoremem 0 hu0 i s))).1 h
    · exact (hmemU.1 (h0U (hcoremem 0 hu0 i s))).2 h
  have h1A : (1 : ℝ) ∉ A₁ ∪ A₂ := by
    rintro (⟨-, i, s, -, h⟩ | ⟨-, i, s, -, h⟩)
    · exact (hmemU.1 (h1U (hcoremem 1 hu1 i s))).1 h
    · exact (hmemU.1 (h1U (hcoremem 1 hu1 i s))).2 h
  -- thin bands at a time outside both sets miss the two closed sets
  have hthin : ∀ a ∈ Icc (0 : ℝ) 1, a ∉ A₁ ∪ A₂ →
      ∃ w ∈ Ioc (0 : ℝ) 1, bandSet (thinBand w (G a)) ⊆ U := by
    intro a ha haA
    obtain ⟨ε, hε, hεU⟩ := exists_pos_forall_mem_of_core_mem (F := fun _ => G a)
      (fun i => (hGc i).comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (a, q.2)))
      (fun _ _ => (hband a ha).2.1) U.isOpen
      (fun _ _ i s => hmemU.2 ⟨hcore₁ a ha (fun h => haA (Or.inl h)) i s,
        hcore₂ a ha (fun h => haA (Or.inr h)) i s⟩)
    refine ⟨min (ε / 2) 1, ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩, ?_⟩
    rintro _ ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    refine hεU 0 hu0 i s _ ?_
    rw [abs_mul, abs_of_pos (lt_min (half_pos hε) one_pos)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (lt_min (half_pos hε) one_pos).le ht)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  -- one link of the chain: thin bands at two times, in an open subset containing the cores
  have hlink : ∀ {V : TopologicalSpace.Opens M} (hV : U ≤ V), ∀ a ∈ Icc (0 : ℝ) 1,
      ∀ b ∈ Icc (0 : ℝ) 1, (∀ u ∈ uIcc a b, ∀ i s, G u i (s, 0) ∈ V) →
      ∀ wa ∈ Ioc (0 : ℝ) 1, ∀ wb ∈ Ioc (0 : ℝ) 1, bandSet (thinBand wa (G a)) ⊆ U →
      bandSet (thinBand wb (G b)) ⊆ U → ∀ X Y : FramedLink I U,
      Subtype.val '' (X : Set U) = bandSet (thinBand wa (G a)) →
      Subtype.val '' (Y : Set U) = bandSet (thinBand wb (G b)) →
      (X.map (TopologicalSpace.Opens.inclusion hV) : FramedLink I V).IsotopicB
        (Y.map (TopologicalSpace.Opens.inclusion hV)) := by
    intro V hV a ha b hb hcore wa hwa wb hwb haU hbU X Y hX hY
    have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset ha hb
    have haV : bandSet (thinBand wa (G a)) ⊆ V := fun x hx => hV (haU hx)
    have hbV : bandSet (thinBand wb (G b)) ⊆ V := fun x hx => hV (hbU hx)
    obtain ⟨X', hX'⟩ := ((hband a ha).thinBand hwa.1 hwa.2).exists_framedLink_opens haV
    obtain ⟨Y', hY'⟩ := ((hband b hb).thinBand hwb.1 hwb.2).exists_framedLink_opens hbV
    rw [FramedLink.map_inclusion_eq hV (hX'.trans hX.symm),
      FramedLink.map_inclusion_eq hV (hY'.trans hY.symm)]
    exact FramedLink.isotopicB_opens_thinBand_of_core_mem hG (fun u hu => hband u (hsub hu))
      hwa hwb haV hbV hcore hX' hY'
  -- the induction along the times
  have key := induction_Icc_of_disjoint_isClosed hA₁c hA₂c hd
    (P := fun t => ∀ w ∈ Ioc (0 : ℝ) 1, bandSet (thinBand w (G t)) ⊆ U →
      ∀ X : FramedLink I U, Subtype.val '' (X : Set U) = bandSet (thinBand w (G t)) →
      Relation.ReflTransGen (fun X Y : FramedLink I U =>
        (X.map (TopologicalSpace.Opens.inclusion h₁) : FramedLink I U₁).IsotopicB
          (Y.map (TopologicalSpace.Opens.inclusion h₁)) ∨
        (X.map (TopologicalSpace.Opens.inclusion h₂) : FramedLink I U₂).IsotopicB
          (Y.map (TopologicalSpace.Opens.inclusion h₂))) K X) ?_ h0A h1A ?_
  · exact key 1 ⟨one_pos, le_rfl⟩ (by rwa [thinBand_one]) K' (by rwa [thinBand_one])
  · -- from one time to another
    intro a ha b hb haA hbA hdis hPa w hw hwU X hX
    obtain ⟨wa, hwa, hwaU⟩ := hthin a ha haA
    obtain ⟨Xa, hXa⟩ := ((hband a ha).thinBand hwa.1 hwa.2).exists_framedLink_opens hwaU
    have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset ha hb
    refine (hPa wa hwa hwaU Xa hXa).tail ?_
    rcases hdis with hdis | hdis
    · exact Or.inl (hlink h₁ a ha b hb (fun u hu i s => hmemU₁.2
        (hcore₁ u (hsub hu) (fun h => disjoint_left.1 hdis hu h) i s)) wa hwa w hw hwaU hwU
        Xa X hXa hX)
    · exact Or.inr (hlink h₂ a ha b hb (fun u hu i s => hmemU₂.2
        (hcore₂ u (hsub hu) (fun h => disjoint_left.1 hdis hu h) i s)) wa hwa w hw hwaU hwU
        Xa X hXa hX)
  · -- the start: the first link shrinks to its thin bands
    intro w hw hwU X hX
    refine Relation.ReflTransGen.single (Or.inl ?_)
    refine hlink h₁ 0 hu0 0 hu0 (fun u hu i s => ?_) 1 ⟨one_pos, le_rfl⟩ w hw
      (by rwa [thinBand_one]) hwU K X (by rwa [thinBand_one]) hX
    rw [uIcc_self, mem_singleton_iff] at hu
    rw [hu]
    exact h₁ (h0U (hcoremem 0 hu0 i s))

end Skein
