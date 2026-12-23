/-
The cores of the arcs of a crossingless link, and disjoint neighbourhoods of all cores.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.CoreLoop
import Canon.Lemmas.Skein.RogerYang.Span.Induction

/-!
# The cores of crossingless arcs

With simple ends the projected cores of all components of a crossingless link are pairwise
disjoint compact sets of the closed surface, so they have pairwise disjoint open neighbourhoods,
which hold no punctures but the ends of their arcs.

## Main results

* `Skein.RogerYang.Link.IsCrossingless.exists_isOpen_cores`: the neighbourhoods.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

/-- Finitely many pairwise disjoint compact sets of a Hausdorff space have pairwise disjoint open
neighbourhoods. -/
theorem exists_isOpen_pairwise_disjoint {X I : Type*} [TopologicalSpace X] [T2Space X] [Finite I]
    {K : I → Set X} (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Function.onFun Disjoint K)) :
    ∃ O : I → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, K i ⊆ O i) ∧
      Pairwise (Function.onFun Disjoint O) := by
  classical
  have h : ∀ i j, i ≠ j → ∃ U W : Set X,
      IsOpen U ∧ IsOpen W ∧ K i ⊆ U ∧ K j ⊆ W ∧ Disjoint U W :=
    fun i j hij => SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
  choose U W hU hW hiU hjW hUW using h
  refine ⟨fun i => (⋂ j, ⋂ hj : i ≠ j, U i j hj) ∩ ⋂ j, ⋂ hj : j ≠ i, W j i hj,
    fun i => (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hj => hU i j hj).inter
      (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hj => hW j i hj),
    fun i => subset_inter (subset_iInter₂ fun j hj => hiU i j hj)
      (subset_iInter₂ fun j hj => hjW j i hj), fun i j hij => ?_⟩
  exact (hUW i j hij).mono (inter_subset_left.trans (iInter₂_subset j hij))
    (inter_subset_right.trans (iInter₂_subset i hij))

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {L : Link V} {p q : ℕ}
  {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ}

/-- The point of the rectangle on the core over a parameter. -/
theorem core_mem_bandRect {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((t, 0) : ℝ × ℝ) ∈ bandRect :=
  ⟨ht, by norm_num, by norm_num⟩

/-- The core of an arc of a crossingless link is a smooth curve of the surface. -/
theorem Link.IsCrossingless.contMDiffOn_arcCore (hL : L.IsCrossingless c a) (j : Fin q) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => (a j (t, 0)).1) (Icc 0 1) :=
  contMDiff_fst.comp_contMDiffOn ((hL.1.2.2.1 j).comp
    (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)).contMDiffOn
    fun _ ht => core_mem_bandRect ht)

/-- A point of the core of an arc lies over a puncture exactly at its two ends. -/
theorem Link.IsCrossingless.arcCore_mem_iff (hL : L.IsCrossingless c a) (j : Fin q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (a j (t, 0)).1 ∈ V ↔ t = 0 ∨ t = 1 :=
  hL.1.2.2.2.2.2.1 j _ (core_mem_bandRect ht)

/-- With simple ends the cores of the arcs are embedded and pairwise disjoint. -/
theorem Link.IsCrossingless.arcCore_eq_imp (hL : L.IsCrossingless c a)
    (ha : Span.HasSimpleEnds a) {j j' : Fin q} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (e : (a j (t, 0)).1 = (a j' (t', 0)).1) : j = j' ∧ t = t' := by
  by_cases hv : (a j (t, 0)).1 ∈ V
  · -- both points are ends
    have hend : ∀ {j : Fin q} {t : ℝ}, (t = 0 ∨ t = 1) → ∃ b : Bool,
        Straighten.endPoint (a j) b = (a j (t, 0)).1 ∧ t = if b then 1 else 0 := by
      rintro j t (rfl | rfl)
      · exact ⟨false, by simp [Straighten.endPoint, Straighten.endFlip]⟩
      · exact ⟨true, by simp [Straighten.endPoint, Straighten.endFlip]⟩
    obtain ⟨b, hb, rfl⟩ := hend ((hL.arcCore_mem_iff j ht).1 hv)
    obtain ⟨b', hb', rfl⟩ := hend ((hL.arcCore_mem_iff j' ht').1 (e ▸ hv))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
      (@ha (j, b) (j', b') (hb.trans (e.trans hb'.symm)))
    exact ⟨rfl, rfl⟩
  · have hx : ∀ (j : Fin q) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → a j (t, 0) ∈
        (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 :=
      fun j t ht => Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
    obtain ⟨h1, h2⟩ := hL.1.2.2.2.2.1 j j' _ (core_mem_bandRect ht) _ (core_mem_bandRect ht')
      (hL.2.2.2.2 _ (hx j t ht) _ (hx j' t' ht') e hv)
    exact ⟨h1, congrArg Prod.fst h2⟩

/-- The cores of the loops and of the arcs are disjoint. -/
theorem Link.IsCrossingless.core_ne_arcCore (hL : L.IsCrossingless c a) (i : Fin p) (j : Fin q)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (c i (s, 0)).1 ≠ (a j (t, 0)).1 := by
  intro e
  have h := hL.2.2.2.2 _ (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)) _
    (Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)) e (hL.core_notMem i s)
  refine Set.disjoint_left.1 hL.1.2.2.2.2.2.2.2.2 ⟨i, s, 0, by simp, rfl⟩ ?_
  exact mem_iUnion.2 ⟨j, (t, 0), core_mem_bandRect ht, h.symm⟩

/-- The projected core of an arc is compact. -/
theorem Link.IsCrossingless.isCompact_arcCore (hL : L.IsCrossingless c a) (j : Fin q) :
    IsCompact ((fun t => (a j (t, 0)).1) '' Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn (hL.contMDiffOn_arcCore j).continuousOn

/-- **Neighbourhoods of the cores.**  With simple ends the projected cores have pairwise disjoint
open neighbourhoods, those of loops without punctures and those of arcs with their two ends as
only punctures. -/
theorem Link.IsCrossingless.exists_isOpen_cores (hV : V.Finite) (hL : L.IsCrossingless c a)
    (ha : Span.HasSimpleEnds a) :
    ∃ (O : Fin p → Set Sbar) (P : Fin q → Set Sbar),
      (∀ i, IsOpen (O i) ∧ coreSet (c i) ⊆ O i ∧ Disjoint (O i) V) ∧
      (∀ j, IsOpen (P j) ∧ (fun t => (a j (t, 0)).1) '' Icc 0 1 ⊆ P j ∧
        P j ∩ V ⊆ {Straighten.endPoint (a j) false, Straighten.endPoint (a j) true}) ∧
      (∀ i i', i ≠ i' → Disjoint (O i) (O i')) ∧ (∀ i j, Disjoint (O i) (P j)) ∧
      ∀ j j', j ≠ j' → Disjoint (P j) (P j') := by
  let K : Fin p ⊕ Fin q → Set Sbar :=
    Sum.elim (fun i => coreSet (c i)) fun j => (fun t => (a j (t, 0)).1) '' Icc 0 1
  have hKc : ∀ x, IsCompact (K x) := by
    rintro (i | j)
    · exact (hL.periodic_core i).compact_of_continuous one_ne_zero (hL.contMDiff_core i).continuous
    · exact hL.isCompact_arcCore j
  have hKd : Pairwise (Function.onFun Disjoint K) := by
    rintro (i | j) (i' | j') hne
    · exact hL.pairwise_disjoint_coreSet fun e => hne (congrArg _ e)
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht, e⟩
      exact hL.core_ne_arcCore i j' s ht e.symm
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨s, e⟩
      exact hL.core_ne_arcCore i' j s ht e
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      exact hne (congrArg _ (hL.arcCore_eq_imp ha ht ht' e.symm).1)
  obtain ⟨O, hO, hKO, hOd⟩ := exists_isOpen_pairwise_disjoint hKc hKd
  refine ⟨fun i => O (.inl i) \ V,
    fun j => O (.inr j) \ (V \ {Straighten.endPoint (a j) false, Straighten.endPoint (a j) true}),
    fun i => ⟨(hO _).sdiff hV.isClosed, fun y hy => ⟨hKO (.inl i) hy, ?_⟩, disjoint_sdiff_left⟩,
    fun j => ⟨(hO _).sdiff (hV.subset sdiff_subset).isClosed, fun y hy => ⟨hKO (.inr j) hy, ?_⟩,
      fun y hy => by_contra fun h => hy.1.2 ⟨hy.2, h⟩⟩,
    fun i i' h => ((hOd (by simpa using h)).mono sdiff_subset sdiff_subset),
    fun i j => ((hOd (by simp)).mono sdiff_subset sdiff_subset),
    fun j j' h => ((hOd (by simpa using h)).mono sdiff_subset sdiff_subset)⟩
  · obtain ⟨s, rfl⟩ := hy
    exact hL.core_notMem i s
  · obtain ⟨t, ht, rfl⟩ := hy
    rintro ⟨hv, hn⟩
    rcases (hL.arcCore_mem_iff j ht).1 hv with rfl | rfl
    · exact hn (Or.inl (by simp [Straighten.endPoint, Straighten.endFlip]))
    · exact hn (Or.inr (by simp [Straighten.endPoint, Straighten.endFlip]))

end Skein.RogerYang

end
