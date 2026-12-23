import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan

/-!
# Restriction of families of bordisms along continuous maps of parameters

A family of bordisms over a simplex is pulled back along a continuous map of simplices and cut to a
grid each of whose intervals lies in one of the intervals of the given grid. Reindexing and the
shrinking of intervals are restrictions of this kind.

## Main definitions

* `Canon.Bordism.IntervalGrid.Refines`: each interval of the finer grid lies inside one of the
  coarser grid.
* `Canon.Bordism.BordismFamily.restrict`: the restricted family.
-/

open CategoryTheory Set Filter
open scoped Topology

namespace Canon.Bordism

variable {n m l l' l'' : ℕ} {k k' k'' : Fin n → ℕ} {a b : SimplexCategory}

/-- The vertical tangent space depends only on the set near the point, pulled back along a map of
parameters. -/
theorem verticalTangent_eq_of_eventually {M : Set (Point n l)} {M' : Set (Point n l')}
    {c : TopologicalSimplex l' → TopologicalSimplex l} {p : Point n l'}
    (h : ∀ᶠ q in 𝓝 p, q ∈ M' ↔ (q.1, c q.2) ∈ M) :
    verticalTangent M' p = verticalTangent M (p.1, c p.2) := by
  have h' := (Continuous.prodMk_left (X := Ambient n) p.2).continuousAt.eventually h
  unfold verticalTangent
  congr 1
  refine tangentConeAt_congr ?_
  exact nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 (h'.mono fun e he ↦ he))

namespace IntervalGrid

/-- Over every parameter each interval of `J` lies inside an interval of `I` over its image. -/
def Refines (J : IntervalGrid k' l') (I : IntervalGrid k l)
    (c : C(TopologicalSimplex l', TopologicalSimplex l)) : Prop :=
  ∀ i j s, ∃ j', (I i).lo j' (c s) ≤ (J i).lo j s ∧ (J i).hi j s ≤ (I i).hi j' (c s)

variable {J : IntervalGrid k' l'} {I : IntervalGrid k l}
  {c : C(TopologicalSimplex l', TopologicalSimplex l)}

theorem Refines.mapsTo_box (h : J.Refines I c) {q : (Fin n → ℝ) × TopologicalSimplex l'}
    (hq : q ∈ J.box) : (q.1, c q.2) ∈ I.box := fun i ↦ by
  obtain ⟨j₀, h₀, -⟩ := h i 0 q.2
  obtain ⟨j₁, -, h₁⟩ := h i (Fin.last _) q.2
  exact ⟨(((I i).monotone_lo _ (Fin.zero_le j₀)).trans h₀).trans_lt (hq i).1,
    (hq i).2.trans_le (h₁.trans ((I i).monotone_hi _ (Fin.le_last j₁)))⟩

theorem Refines.trans {K : IntervalGrid k'' l''}
    {d : C(TopologicalSimplex l'', TopologicalSimplex l')} (h' : K.Refines J d)
    (h : J.Refines I c) : K.Refines I (c.comp d) := fun i j s ↦ by
  obtain ⟨j', h₁, h₂⟩ := h' i j s
  obtain ⟨j'', h₃, h₄⟩ := h i j' (d s)
  exact ⟨j'', h₃.trans h₁, h₂.trans h₄⟩

theorem refines_reindex (I : IntervalGrid k b.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) : (I.reindex g f).Refines I (TopologicalSimplex.map f) :=
  fun i j _ ↦ ⟨g i j, le_rfl, le_rfl⟩

end IntervalGrid

namespace IsBordismFamilyOfDim

variable {D : ℕ} {I : IntervalGrid k l} {M : Set (Point n l)} {J : IntervalGrid k' l'}
  {c : C(TopologicalSimplex l', TopologicalSimplex l)}

/-- A family of bordisms pulled back along a continuous map of parameters and cut to a finer grid
is a family of bordisms of the same dimension. -/
theorem restrict (hM : IsBordismFamilyOfDim D I M) (h : J.Refines I c) :
    IsBordismFamilyOfDim D J {p | timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ M} := by
  set S := {p : Point n l' | timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ M}
  have hpull : Continuous fun q : Point n l' ↦ ((q.1, c q.2) : Point n l) :=
    continuous_fst.prodMk (c.continuous.comp continuous_snd)
  have hclosed : ∀ p ∈ closure S, timeParam p ∈ J.box → p ∈ S := fun p hp hbox ↦
    ⟨hbox, hM.isClosed _
        (map_mem_closure (f := fun q : Point n l' ↦ ((q.1, c q.2) : Point n l)) hpull hp
        fun q hq ↦ hq.2)
      (h.mapsTo_box (q := timeParam p) hbox)⟩
  have hbdd : Bornology.IsBounded ((fun p : Point n l' ↦ p.1.1) '' S) := by
    refine hM.bounded.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp.2, rfl⟩
  refine
    .intro (mem_box := fun p hp ↦ hp.1)
      (exists_chart := ?_)
      (isClosed := hclosed)
      (proper := fun K hK hKJ ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKJ)
      (bounded := hbdd)
      (submersive := fun p hp i j ht ↦ ?_)
  · obtain ⟨N, hN, hfam⟩ := hM.exists_chart
    refine ⟨N, fun p hp ↦ hN _ hp.2, IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩
    exact ⟨_, inclPoint N ⁻¹' (timeParam ⁻¹' J.box), hfam.preimage c.continuous, hq.2,
      (J.isOpen_box.preimage continuous_timeParam).preimage (continuous_inclPoint N), hq.1,
      fun x hx ↦ and_iff_right hx⟩
  · obtain ⟨j', h₁, h₂⟩ := h i j p.2
    rw [verticalTangent_eq_of_eventually (M := M) (M' := S) (c := c) (((J.isOpen_box.preimage
      continuous_timeParam).eventually_mem hp.1).mono fun _ hq ↦ and_iff_right hq)]
    exact hM.submersive _ hp.2 i j' ⟨h₁.trans ht.1, ht.2.trans h₂⟩

end IsBordismFamilyOfDim

namespace BordismFamily

/-- The part of the restricted family with a given label. -/
def restrictPart (σ : BordismFamily n m k l)
    (c : C(TopologicalSimplex l', TopologicalSimplex l)) (J : IntervalGrid k' l') (β : Fin m) :
    Set (Point n l') :=
  {p | timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ σ.part β}

variable {σ : BordismFamily n m k l} {c : C(TopologicalSimplex l', TopologicalSimplex l)}
  {J : IntervalGrid k' l'}

theorem isBordismFamily_restrictPart (h : J.Refines σ.intervals c) (β : Fin m) :
    IsBordismFamily J (σ.restrictPart c J β) :=
  have h' := ((σ.toOfDim.isBordismFamily β).restrict (J := J) (c := c) h)
  ⟨h'.mem_box, h'.exists_chart, h'.isClosed, h'.proper, h'.bounded, h'.submersive⟩

/-- A family pulled back along a continuous map of parameters and cut to a finer grid. -/
noncomputable def restrict (σ : BordismFamily n m k l)
    (c : C(TopologicalSimplex l', TopologicalSimplex l)) (J : IntervalGrid k' l')
    (h : J.Refines σ.intervals c) : BordismFamily n m k' l' where
  intervals := J
  part := σ.restrictPart c J
  isBordismFamily := isBordismFamily_restrictPart h
  disjoint _ _ hne :=
    disjoint_left.2 fun _ hp hq ↦ disjoint_left.1 (σ.disjoint hne) hp.2 hq.2

/-- Restricting twice is restricting along the composite. -/
theorem restrict_restrict {d : C(TopologicalSimplex l'', TopologicalSimplex l')}
    {K : IntervalGrid k'' l''} (h : J.Refines σ.intervals c) (h' : K.Refines J d) :
    (σ.restrict c J h).restrict d K h' = σ.restrict (c.comp d) K (h'.trans h) :=
  BordismFamily.ext rfl (funext fun _ ↦ Set.ext fun p ↦
    ⟨fun hp ↦ ⟨hp.1, hp.2.2⟩, fun hp ↦ ⟨hp.1, h'.mapsTo_box (q := timeParam p) hp.1, hp.2⟩⟩)

/-- Reindexing the intervals and the parameter is a restriction. -/
theorem reindex_eq_restrict (σ : BordismFamily n m k b.len)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    σ.reindex some g f = σ.restrict (TopologicalSimplex.map f) (σ.intervals.reindex g f)
      (σ.intervals.refines_reindex g f) :=
  BordismFamily.ext rfl (funext fun _ ↦ Set.ext fun _ ↦ σ.mem_reindex_part g f)

end BordismFamily

/-- A family of bordisms of dimension `D` pulled back along a continuous map of parameters and cut
to a finer grid. -/
noncomputable def BordismFamilyOfDim.restrict {D : ℕ} (σ : BordismFamilyOfDim D n m k l)
    (c : C(TopologicalSimplex l', TopologicalSimplex l)) (J : IntervalGrid k' l')
    (h : J.Refines σ.intervals c) : BordismFamilyOfDim D n m k' l' where
  intervals := J
  part β := {p | timeParam p ∈ J.box ∧ (p.1, c p.2) ∈ σ.part β}
  isBordismFamily β := (σ.isBordismFamily β).restrict h
  disjoint _ _ hne :=
    disjoint_left.2 fun _ hp hq ↦ disjoint_left.1 (σ.disjoint hne) hp.2 hq.2

end Canon.Bordism
