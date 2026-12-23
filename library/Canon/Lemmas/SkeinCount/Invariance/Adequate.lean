/-
Lemmas only: the groups of curves along a generic path.
-/
import Canon.Lemmas.SkeinCount.Invariance.PathCount
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Invariance of the count along a generic path from local terms

Along a generic path the times with an irregular curve from a smooth domain are countable.  At every
time the curves above a bound on the Euler characteristic are finite in number: curves from smooth
domains, each with the nodal curves over it.  So the counts at the ends agree in the completed skein
as soon as transverse embeddings and crossings have local terms
(`SkeinsOnBranes.WeightedScheme.IsGenericPath.mk_eq_mk_of_local`).
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {γ : ℝ → S.Param}

/-- The curves of one parameter over a path and with one Euler characteristic form a compact set
when those over the path do. -/
theorem isCompact_slice {γ : ℝ → S.Param} {n : ℤ} (h : IsCompact (S.moduliOver γ n)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsCompact {c ∈ S.moduli (γ t) | (S.curve c).smoothedEuler = n} := by
  convert (h.inter_right ((isClosed_singleton (x := t)).preimage continuous_fst)).image
    continuous_snd using 1
  ext c
  refine ⟨fun hc => ⟨(t, c), ⟨⟨ht, hc.1, hc.2⟩, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨⟨z, c'⟩, ⟨⟨-, hc, hn⟩, hz⟩, rfl⟩
  obtain rfl : z = t := hz
  exact ⟨hc, hn⟩

variable [ConnectedSpace M] {k : S.Param → S.Point → ℤ}

/-- A local term at the times of a set is one at those of a smaller set. -/
theorem HasLocalTermWith.mono {T T' : Set ℝ} {t₀ : ℝ} {C : Set S.Point}
    {P : OrientedLinkClass IM M →₀ Scalars M} (h : S.HasLocalTermWith k γ T t₀ C P) (hT : T' ⊆ T) :
    S.HasLocalTermWith k γ T' t₀ C P :=
  fun V hV hC =>
    let ⟨Ω, h₁, h₂, h₃, h₄⟩ := h V hV hC
    ⟨Ω, h₁, h₂, h₃, h₄.filter_mono (nhdsWithin_mono _ hT)⟩

/-- **Invariance from local terms.**  Let the path be generic.  Suppose that transverse embeddings
have framed boundary links and no nodal curves over them and local terms where their weights have
local sums, that a nodal curve lies over a curve from a smooth domain of no smaller Euler
characteristic and over only one, and that over each crossing the nodal curves are finitely many
isolated ones with a common local term.  Then two counts at the ends have one class in the completed
skein. -/
theorem IsGenericPath.mk_eq_mk_of_local (hγ : S.IsGenericPath γ)
    (hlink : ∀ l, ∀ c ∈ S.moduli l, (S.curve c).IsEmbedded →
      (S.curve c).IsTransverse B (S.time l) → ∃ L, (S.curve c).HasLink B (S.time l) L)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c' ∈ S.moduli (γ t), (S.curve c').nodes ≠ ∅ →
      ∃ c ∈ S.moduli (γ t), (S.curve c).nodes = ∅ ∧ c' ∈ S.nodalOver (γ t) c ∧
        (S.curve c').smoothedEuler ≤ (S.curve c).smoothedEuler)
    (hover : ∀ l, ∀ c ∈ S.moduli l, (S.curve c).IsEmbedded →
      (S.curve c).IsTransverse B (S.time l) → S.nodalOver l c = ∅)
    (huniq : ∀ l c₁ c₂ c', c' ∈ S.nodalOver l c₁ → c' ∈ S.nodalOver l c₂ → c₁ = c₂)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t),
      (S.curve c).IsEmbedded → (S.curve c).IsTransverse B (S.time (γ t)) →
      ∀ (T : Set ℝ) (w : ℤ), T ⊆ Icc 0 1 → S.HasLocalWeight γ T t c w →
        ∃ P, S.HasLocalTermWith k γ T t {c} P)
    (hcross : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t), S.IsCrossing γ t c →
      (S.nodalOver (γ t) c).Finite ∧
        (∀ c' ∈ S.nodalOver (γ t) c, ∃ U, IsOpen U ∧ c' ∈ U ∧ U ∩ S.moduli (γ t) ⊆ {c'}) ∧
        ∃ P, S.HasLocalTermWith k γ (Icc 0 1 \ {t}) t (insert c (S.nodalOver (γ t) c)) P)
    {f₀ f₁ : SeriesSpace IM M} (hf₀ : S.IsCountWith k (γ 0) f₀) (hf₁ : S.IsCountWith k (γ 1) f₁) :
    CompletedSkein.mk B.orientation f₀ = CompletedSkein.mk B.orientation f₁ := by
  classical
  obtain ⟨hK, ⟨Nmax, hN⟩, -, hreg, hweight, hfin, hwall⟩ := hγ
  -- a nodal curve lies over a curve that is not a regular point
  have hnonreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t),
      (S.nodalOver (γ t) c).Nonempty → ¬ S.IsRegularPoint γ t c := by
    intro t _ c hc hne hr
    rw [hover _ c hc hr.1 hr.2.1] at hne
    exact not_nonempty_empty hne
  have hcrossing : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t), (S.curve c).nodes = ∅ →
      (S.nodalOver (γ t) c).Nonempty → S.IsCrossing γ t c := by
    intro t ht c hc hn hne
    refine hwall t ht c hc hn fun h => ?_
    rw [hover _ c hc h.1 h.2] at hne
    exact not_nonempty_empty hne
  let D : Set ℝ := {z ∈ Icc (0 : ℝ) 1 | ∀ c ∈ S.moduli (γ z), (S.curve c).nodes = ∅ →
    S.IsRegularPoint γ z c}
  have hdense : Icc (0 : ℝ) 1 ⊆ closure D := by
    have hbad : (⋃ n : ℤ, {t ∈ Icc (0 : ℝ) 1 | ∃ c ∈ S.moduli (γ t),
        (S.curve c).nodes = ∅ ∧ (S.curve c).smoothedEuler = n ∧
          ¬ S.IsRegularPoint γ t c}).Countable :=
      countable_iUnion fun n => (hfin n).countable
    conv_lhs => rw [← closure_Ioo (zero_ne_one (α := ℝ))]
    refine closure_minimal ?_ isClosed_closure
    refine ((hbad.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo).trans
      (closure_mono fun x hx => ⟨Ioo_subset_Icc_self hx.1, fun c hc hn => ?_⟩)
    by_contra hr
    exact hx.2 (mem_iUnion.2 ⟨_, Ioo_subset_Icc_self hx.1, c, hc, hn, rfl, hr⟩)
  refine S.mk_eq_mk_of_hasLocalTerm γ hK hN (D := D) (fun z hz => hz.1) hdense
    ⟨left_mem_Icc.2 zero_le_one, fun c hc _ => hreg 0 (Or.inl rfl) c hc⟩
    ⟨right_mem_Icc.2 zero_le_one, fun c hc _ => hreg 1 (Or.inr rfl) c hc⟩ (fun z hz c hc => ?_) ?_
    hf₀ hf₁
  · by_cases hn : (S.curve c).nodes = ∅
    · exact ⟨(hz.2 c hc hn).1, (hz.2 c hc hn).2.1,
        hlink _ c hc (hz.2 c hc hn).1 (hz.2 c hc hn).2.1⟩
    · obtain ⟨c₀, hc₀, hn₀, hmem, -⟩ := hnorm _ hz.1 c hc hn
      exact absurd (hz.2 c₀ hc₀ hn₀) (hnonreg z hz.1 c₀ hc₀ ⟨c, hmem⟩)
  intro t ht n₀
  let Z : Set S.Point := {c ∈ S.moduli (γ t) | n₀ < (S.curve c).smoothedEuler}
  have hiso : ∀ c ∈ S.moduli (γ t),
      ∃ U, IsOpen U ∧ c ∈ U ∧ U ∩ S.moduli (γ t) ⊆ {c} := by
    intro c hc
    by_cases hn : (S.curve c).nodes = ∅
    · obtain ⟨w, hw⟩ := hweight t ht c hc hn
      obtain ⟨U, hU, hcU, -, hUc, -⟩ := hw univ univ_mem
      exact ⟨U, hU, hcU, hUc⟩
    · obtain ⟨c₀, hc₀, hn₀, hmem, -⟩ := hnorm _ ht c hc hn
      exact (hcross t ht c₀ hc₀ (hcrossing t ht c₀ hc₀ hn₀ ⟨c, hmem⟩)).2.1 c hmem
  have hZ : Z.Finite := by
    have hZc : IsCompact (⋃ n ∈ Finset.Ioc n₀ Nmax,
        {c ∈ S.moduli (γ t) | (S.curve c).smoothedEuler = n}) :=
      (Finset.Ioc n₀ Nmax).finite_toSet.isCompact_biUnion fun n _ =>
        S.isCompact_slice (hK n) ht
    refine (hZc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun c hc => ?_)).subset
      fun c hc => mem_biUnion (Finset.mem_coe.2 (Finset.mem_Ioc.2 ⟨hc.2, hN t ht c hc.1⟩))
        ⟨hc.1, rfl⟩
    have hsub := iUnion₂_subset (s := fun n (_ : n ∈ Finset.Ioc n₀ Nmax) =>
      {c ∈ S.moduli (γ t) | (S.curve c).smoothedEuler = n}) fun n _ => sep_subset _ _
    obtain ⟨U, hU, hcU, hUc⟩ := hiso c (hsub hc)
    exact ⟨U, hU, ((inter_subset_inter_right U hsub).trans hUc).antisymm
      (singleton_subset_iff.2 ⟨hcU, hc⟩)⟩
  let K : Finset S.Point := (hZ.subset (sep_subset Z fun c => (S.curve c).nodes = ∅)).toFinset
  have hKmem : ∀ {c}, c ∈ K ↔ c ∈ Z ∧ (S.curve c).nodes = ∅ := fun {c} => Finite.mem_toFinset _
  refine ⟨K, fun c => insert c (S.nodalOver (γ t) c), ?_, fun c hc => ?_, ?_⟩
  · intro c hc d hd hcd
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx with rfl | hx <;> rcases hx' with h | h
    · exact hcd h
    · exact h.2.1 (hKmem.1 hc).2
    · exact hx.2.1 (h ▸ (hKmem.1 hd).2)
    · exact hcd (huniq _ _ _ _ hx h)
  · obtain ⟨⟨hcm, -⟩, hn⟩ := hKmem.1 hc
    by_cases he : (S.curve c).IsEmbedded ∧ (S.curve c).IsTransverse B (S.time (γ t))
    · simp only [hover _ c hcm he.1 he.2, insert_empty_eq]
      refine ⟨finite_singleton c, ?_⟩
      by_cases hr : S.IsRegularPoint γ t c
      · obtain ⟨P, hP⟩ := hemb t ht c hcm he.1 he.2 _ _ subset_rfl hr.2.2
        exact ⟨P, hP.mono fun z hz => hz.1⟩
      · obtain ⟨w, hw⟩ := hweight t ht c hcm hn
        obtain ⟨P, hP⟩ := hemb t ht c hcm he.1 he.2 _ _ sdiff_subset hw
        exact ⟨P, hP.mono fun z hz => ⟨hz.1, fun h => hr ((h ▸ hz).2 c hcm hn)⟩⟩
    · obtain ⟨hf, -, P, hP⟩ := hcross t ht c hcm (hwall t ht c hcm hn he)
      refine ⟨hf.insert c, P, hP.mono fun z hz => ⟨hz.1, fun h => he ?_⟩⟩
      have := (show t ∈ D from h ▸ hz).2 c hcm hn
      exact ⟨this.1, this.2.1⟩
  · intro x hx
    by_cases hn : (S.curve x).nodes = ∅
    · exact mem_biUnion (Finset.mem_coe.2 (hKmem.2 ⟨hx, hn⟩)) (mem_insert _ _)
    · obtain ⟨c, hc, hcn, hmem, hle⟩ := hnorm _ ht x hx.1 hn
      exact mem_biUnion (Finset.mem_coe.2 (hKmem.2 ⟨⟨hc, lt_of_lt_of_le hx.2 hle⟩, hcn⟩))
        (mem_insert_of_mem _ hmem)

end SkeinsOnBranes.WeightedScheme

end
