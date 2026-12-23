/-
Maps into the complex of orbits given by labels of cells.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ChainSides
import Canon.Lemmas.LowDimensionalTopology.Tower.ModelPoint

/-!
# Labels of cells and the complex of orbits

A set labelled by cells, with a subset of a group for each cell, has at each point weights on the
subsets, the weights of its chain of cells pushed forward.  Where these are weights on a chain of
labels they give a point of the complex of orbits.  The weights are affine on each chain of cells
and a weight of the subdivision is, at each point, zero or a multiple of one weight or of the
difference of two, so the map has boundedly many affine pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_secondWeight_eq`: the three forms of a weight of the subdivision.
* `LowDimensionalTopology.Tower.IsCellLabelling.continuousOn_modelPoint`,
  `LowDimensionalTopology.Tower.IsCellLabelling.hasPiecesOn_modelPoint`: the map into the complex.
-/

open Set
open scoped Classical

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α : Type*} [DecidableEq α] {S c : Finset α} {w : α → ℝ}

/-- A weight of the subdivision is a multiple of zero, of a weight, or of the difference of two. -/
theorem exists_secondWeight_eq :
    secondWeight S w c = 0 ∨ ∃ a ∈ c, secondWeight S w c = c.card * w a ∨
      ∃ b ∈ S, secondWeight S w c = c.card * (w a - w b) := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hpos, hne⟩ := hne
  have hpos : 0 < secondWeight S w c := secondWeight_nonneg.lt_of_ne' hpos
  obtain ⟨hc, hlt⟩ := outerBound_lt_of_secondWeight_pos hpos
  obtain ⟨a, ha, hinf⟩ := c.exists_mem_eq_inf' hc w
  have heq : secondWeight S w c = c.card * (w a - outerBound S w c) := by
    rw [secondWeight, dif_pos hc, hinf, max_eq_right (sub_nonneg.2 (hlt a ha).le)]
  refine hne ⟨a, ha, ?_⟩
  rcases (Finset.le_fold_max (outerBound S w c)).1 le_rfl with h0 | ⟨b, hb, hle⟩
  · exact .inl (by rw [heq, le_antisymm h0 outerBound_nonneg, sub_zero])
  · rw [Finset.mem_sdiff] at hb
    exact .inr ⟨b, hb.1, by rw [heq, le_antisymm hle (le_outerBound hb.1 hb.2)]⟩

variable {G E L : Type*} [Group G] [PartialOrder L] [Fintype L] {Λ : Set (Set G)}

/-- The point of the complex is read off from the weights of the cells. -/
def cellPoint (Λ : Set (Set G)) (η : L → Set G) (u : L → ℝ) (v : ChainOrbit Λ) : ℝ :=
  ∑ c ∈ (Finset.univ.image η).powerset,
    if ∃ d : LabelChain Λ, d.1 = c ∧ d.orbit = v then
      secondWeight (Finset.univ.image η) (fun A => ∑ σ with η σ = A, u σ) c else 0

omit [PartialOrder L] in
theorem modelPoint_mapDomain_eq_cellPoint (η : L → Set G) (u : L →₀ ℝ) :
    modelPoint Λ (u.mapDomain η) = cellPoint Λ η u := by
  funext v
  rw [cellPoint, IsLabelWeight.modelPoint_eq_sum (S := Finset.univ.image η)
    (Finsupp.mapDomain_support.trans (Finset.image_subset_image (Finset.subset_univ _))) v]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hw : ∀ A, u.mapDomain η A = ∑ σ with η σ = A, u σ := fun A => by
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _]
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_filter]
  split_ifs
  · exact secondWeight_congr (Finset.mem_powerset.1 hc) fun A _ => hw A
  · rfl

omit [PartialOrder L] in
theorem continuous_cellPoint (η : L → Set G) : Continuous (cellPoint Λ η) := by
  refine continuous_pi fun v => continuous_finsetSum _ fun c _ => ?_
  split_ifs
  · exact continuous_secondWeight.comp
      (continuous_pi fun A => continuous_finsetSum _ fun σ _ => continuous_apply σ)
  · exact continuous_const

omit [PartialOrder L] in
/-- The point has one affine form for each choice of two cells at each set of cells. -/
theorem hasPiecesOn_cellPoint [Fintype (ChainOrbit Λ)] (η : L → Set G) :
    HasPiecesOn (((Fintype.card L + 1) * (Fintype.card L + 1)) ^ 2 ^ Fintype.card L)
      (cellPoint Λ η) univ := by
  let ι := Finset L → Option L × Option L
  let val : (L → ℝ) → Option L → ℝ := fun u o => o.elim 0 fun σ => ∑ τ with η τ = η σ, u τ
  let f : ι → (L → ℝ) →ₗ[ℝ] ChainOrbit Λ → ℝ := fun p =>
    LinearMap.pi fun v => ∑ c ∈ (Finset.univ.image η).powerset,
      if ∃ d : LabelChain Λ, d.1 = c ∧ d.orbit = v then (c.card : ℝ) •
        let o := p (Finset.univ.filter fun σ => η σ ∈ c)
        (o.1.elim 0 (fun σ => ∑ τ with η τ = η σ, LinearMap.proj τ) -
          o.2.elim 0 (fun σ => ∑ τ with η τ = η σ, LinearMap.proj τ))
      else 0
  have hι : Fintype.card ι =
      ((Fintype.card L + 1) * (Fintype.card L + 1)) ^ 2 ^ Fintype.card L := by
    simp [ι]
  rw [← hι]
  refine ⟨fun i => (f ((Fintype.equivFin ι).symm i)).toAffineMap, fun u _ => ?_⟩
  have key : ∀ b : Finset L, ∃ o : Option L × Option L, ∀ c ⊆ Finset.univ.image η,
      b = Finset.univ.filter (fun σ => η σ ∈ c) →
        secondWeight (Finset.univ.image η) (fun A => ∑ σ with η σ = A, u σ) c =
          c.card * (val u o.1 - val u o.2) := by
    intro b
    by_cases hb : ∃ c ⊆ Finset.univ.image η, b = Finset.univ.filter fun σ => η σ ∈ c
    · obtain ⟨c, hc, rfl⟩ := hb
      have hinj : ∀ c' ⊆ Finset.univ.image η,
          Finset.univ.filter (fun σ => η σ ∈ c) = Finset.univ.filter (fun σ => η σ ∈ c') →
          c = c' := fun c' hc' he => by
        ext A
        refine ⟨fun hA => ?_, fun hA => ?_⟩
        · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (hc hA)
          simpa [hA] using Finset.ext_iff.1 he σ
        · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (hc' hA)
          simpa [hA] using Finset.ext_iff.1 he σ
      have hpre : ∀ A ∈ Finset.univ.image η, ∃ σ, η σ = A := fun A hA => by simpa using hA
      rcases exists_secondWeight_eq (S := Finset.univ.image η) (c := c)
          (w := fun A => ∑ σ with η σ = A, u σ) with h | ⟨A, hA, h⟩
      · exact ⟨(none, none), fun c' hc' he => by rw [← hinj c' hc' he, h]; simp [val]⟩
      · obtain ⟨σ, rfl⟩ := hpre A (hc hA)
        rcases h with h | ⟨A', hA', h⟩
        · exact ⟨(some σ, none), fun c' hc' he => by rw [← hinj c' hc' he, h]; simp [val]⟩
        · obtain ⟨σ', rfl⟩ := hpre A' hA'
          exact ⟨(some σ, some σ'), fun c' hc' he => by rw [← hinj c' hc' he, h]; simp [val]⟩
    · exact ⟨(none, none), fun c hc he => absurd ⟨c, hc, he⟩ hb⟩
  choose o ho using key
  refine ⟨Fintype.equivFin ι o, ?_⟩
  funext v
  simp only [Equiv.symm_apply_apply, LinearMap.coe_toAffineMap, f, LinearMap.pi_apply,
    LinearMap.sum_apply, cellPoint]
  refine Finset.sum_congr rfl fun c hc => ?_
  split_ifs
  · rw [ho _ c (Finset.mem_powerset.1 hc) rfl]
    cases (o _).1 <;> cases (o _).2 <;> simp [val, LinearMap.sum_apply]
  · rfl

namespace IsCellLabelling

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {C X : Set E} {l : E → L} {p : L → E}
  {f : E → ChainOrbit Λ → ℝ} (η : L → Set G) (hl : IsCellLabelling C l p) (hX : X ⊆ C)
  (hf : ∀ x ∈ X, ∀ u, IsChainWeight C l u → (u.sum fun σ a => a • p σ) = x →
    f x = modelPoint Λ (u.mapDomain η))
include hl hX hf

/-- A map given by labels of cells is, at each point, read off from the weights of the cells. -/
theorem exists_eq_cellPoint : ∃ g : E → L → ℝ, ContinuousOn g C ∧
    HasPiecesOn (2 ^ Fintype.card L) g C ∧ EqOn f (cellPoint Λ η ∘ g) X := by
  choose! W hW hWp using fun x (hx : x ∈ C) => (hl.existsUnique_weight hx).exists
  have hg : ∀ x ∈ C, ∀ u, IsChainWeight C l u → (u.sum fun σ a => a • p σ) = x →
      ⇑(W x) = u.sum fun σ a => a • (Pi.single σ (1 : ℝ) : L → ℝ) := fun x hx u hu hux => by
    rw [hl.weight_unique (hW x hx) hu ((hWp x hx).trans hux.symm)]
    funext τ
    rw [Finsupp.sum_fintype u (fun σ a => a • (Pi.single σ (1 : ℝ) : L → ℝ))
      fun σ => zero_smul ℝ _]
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun x => ⇑(W x), hl.continuousOn hg (toFinite _),
    hl.hasPiecesOn hg (toFinite _) ((ncard_le_ncard (subset_univ _)).trans ?_), fun x hx => ?_⟩
  · rw [ncard_univ, Nat.card_eq_fintype_card]
  · rw [hf x hx _ (hW x (hX hx)) (hWp x (hX hx)), modelPoint_mapDomain_eq_cellPoint]
    rfl

/-- A map given by labels of cells is continuous. -/
theorem continuousOn_modelPoint : ContinuousOn f X := by
  obtain ⟨g, hg, -, hfg⟩ := hl.exists_eq_cellPoint η hX hf
  exact ((continuous_cellPoint η).comp_continuousOn (hg.mono hX)).congr hfg

/-- **A map given by labels of cells** has boundedly many pieces. -/
theorem hasPiecesOn_modelPoint [Fintype (ChainOrbit Λ)] :
    HasPiecesOn (((Fintype.card L + 1) * (Fintype.card L + 1)) ^ 2 ^ Fintype.card L *
      2 ^ Fintype.card L) f X := by
  obtain ⟨g, -, hg, hfg⟩ := hl.exists_eq_cellPoint η hX hf
  exact ((hasPiecesOn_cellPoint η).comp (hg.mono_set hX) (mapsTo_univ _ _)).congr hfg.symm

end IsCellLabelling

end LowDimensionalTopology.Tower
