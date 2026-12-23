import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.ExactClasses

/-!
# Steps along linked rests

A step replaces one curve and keeps a rest. If the rest runs through linked systems, each of which
completes both curves of the step, the steps so obtained agree up to classes which keep the one
curve and the other: an isotopy commutes with a step and changes in different places make squares.

## Main results

* `CutVertex.le_of_isSystemIn`: no rest has more curves than there are places for it;
* `CutVertex.exists_stepSquare`: the squares along linked rests.
-/

noncomputable section

open Set Function Relation CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n m : ℕ} {x y : CutVertex n F} {i : Fin n} {K : Set (Set F)}

/-- A step keeps the curves of the other places. -/
theorem IsStepAt.range_eq_of_ne (h : IsStepAt i x y) {j : Fin n} (hj : j ≠ i) :
    (x.curve j).range = (y.curve j).range :=
  h.elim (fun h => h.2 j hj) fun h => h.2 j hj

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Whether two systems are a step apart at a place depends only on the points of their curves. -/
theorem IsStepAt.of_range_eq {x' y' : CutVertex n F} (h : IsStepAt i x y)
    (hxi : (x'.curve i).range = (x.curve i).range) (hyi : (y'.curve i).range = (y.curve i).range)
    (hk : ∀ j, j ≠ i → (x'.curve j).range = (y'.curve j).range) : IsStepAt i x' y' :=
  h.imp (fun h => ⟨by rw [hxi, hyi]; exact h.1, hk⟩) fun h =>
    ⟨⟨h.1.1.of_range_eq hxi hyi, by rw [hxi, hyi]; exact h.1.2⟩, hk⟩

/-- A system off the curves in given places has no more curves than there are other places. -/
theorem le_of_isSystemIn (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (s : Set (Fin n))
    (e : Fin m ≃ {j : Fin n // j ∉ s}) {k : ℕ} {w : Fin k → SimpleClosedCurve (𝓡 2) F}
    (hw : IsSystemIn (⋃ j ∈ s, (x.curve j).range)ᶜ w) : k ≤ m := by
  by_contra! hlt
  set U := (⋃ j ∈ s, (x.curve j).range)ᶜ with hUdef
  have hU : IsOpen U := isOpen_compl_iff.2 ((toFinite s).isClosed_biUnion fun i _ =>
    (x.curve i).isCompact_range.isClosed)
  let v : Fin m → SimpleClosedCurve (𝓡 2) F := fun l => w ⟨l, l.2.trans hlt⟩
  have hv : IsSystemIn U v := by
    refine ⟨fun l => hw.subset _, fun l l' hll => hw.disjoint fun h => hll (Fin.ext (by
      simpa using congrArg Fin.val h)), ?_⟩
    exact isPreconnected_diff_of_subset_curves hU w hw.isPreconnected
      (iUnion_subset fun l => subset_iUnion (fun l => (w l).range) _)
  obtain ⟨z, hzs, hze⟩ := exists_eq_of_isSystemIn o x s e hv
  have hsplit : ∀ j, j ∈ s ∨ ∃ l, j = e l := fun j =>
    (em (j ∈ s)).imp_right fun hj => ⟨e.symm ⟨j, hj⟩, by simp⟩
  refine z.maximal (w ⟨m, hlt⟩) (fun j => ?_) (?_ : IsPreconnected _)
  · rcases hsplit j with hj | ⟨l, rfl⟩
    · rw [hzs j hj]
      exact (subset_compl_iff_disjoint_left.1 (hw.subset ⟨m, hlt⟩)).mono_left
        (subset_biUnion_of_mem (u := fun j => (x.curve j).range) hj)
    · rw [hze]
      exact hw.disjoint fun h => l.2.ne (congrArg Fin.val h)
  · have hT : (⋃ l, (v l).range) ∪ (w ⟨m, hlt⟩).range ⊆ ⋃ l, (w l).range :=
      union_subset (iUnion_subset fun l => subset_iUnion (fun l => (w l).range) _)
        (subset_iUnion (fun l => (w l).range) _)
    convert isPreconnected_diff_of_subset_curves hU w hw.isPreconnected hT using 1
    rw [← Set.sdiff_sdiff, hUdef]
    congr 1
    ext p
    simp only [mem_compl_iff, mem_iUnion, mem_sdiff, not_exists, exists_prop, not_and]
    refine ⟨fun h => ⟨fun j hj => hzs j hj ▸ h j, fun l => hze l ▸ h (e l)⟩, fun h j => ?_⟩
    rcases hsplit j with hj | ⟨l, rfl⟩
    · exact hzs j hj ▸ h.1 j hj
    · exact hze l ▸ h.2 l

/-- The steps along linked rests agree up to classes exact in the curves kept and the one or the
other curve of the step. -/
theorem exists_stepSquare (o : ManifoldOrientation (𝓡 2) F) (h : IsStepAt i x y) (hx : K ⊆ x.ranges)
    (hy : K ⊆ y.ranges) {s : Set (Fin n)} (hi : i ∈ s)
    (hs : ∀ j, (x.curve j).range ∈ K → j ∈ s) (e : Fin m ≃ {j : Fin n // j ∉ s}) {V : Set F}
    (hVx : V ⊆ (⋃ j ∈ s, (x.curve j).range)ᶜ) (hVy : V ⊆ (⋃ j ∈ s, (y.curve j).range)ᶜ)
    (hcx : ∀ w : Fin m → SimpleClosedCurve (𝓡 2) F, IsSystemIn V w →
      IsSystemIn (⋃ j ∈ s, (x.curve j).range)ᶜ w)
    (hcy : ∀ w : Fin m → SimpleClosedCurve (𝓡 2) F, IsSystemIn V w →
      IsSystemIn (⋃ j ∈ s, (y.curve j).range)ᶜ w)
    {w : Fin m → SimpleClosedCurve (𝓡 2) F}
    (hlinks : ReflTransGen (IsSystemLink V) (fun k => x.curve (e k)) w) :
    ∃ (z z' : CutVertex n F) (h' : IsStepAt i z z') (α : x ⟶ z) (β : y ⟶ z'),
      IsExactIn (insert (x.curve i).range K) α ∧ IsExactIn (insert (y.curve i).range K) β ∧
        α ≫ ofStep h'.isStep = ofStep h.isStep ≫ β ∧
        (∀ j ∈ s, (z.curve j).range = (x.curve j).range) ∧
        (z'.curve i).range = (y.curve i).range ∧ ∀ k, (z.curve (e k)).range = (w k).range := by
  have hne : ∀ k, ((e k : Fin n)) ≠ i := fun k hk => (e k).2 (hk ▸ hi)
  have hsy : ∀ j, (y.curve j).range ∈ K → j ∈ s := fun j hj => by
    rcases eq_or_ne j i with rfl | hji
    exacts [hi, hs j (h.range_eq_of_ne hji ▸ hj)]
  have hsub : ∀ {u v : CutVertex n F} {S : Set (Set F)}, S ⊆ u.ranges →
      (∀ j, (u.curve j).range ∈ S → j ∈ s) →
      (∀ j ∈ s, (v.curve j).range = (u.curve j).range) →
      insert (u.curve i).range S ⊆ v.ranges := fun {u v S} hu hS huv => by
    rintro T (rfl | hT)
    · exact ⟨i, huv i hi⟩
    · obtain ⟨j, rfl⟩ := hu hT
      exact ⟨j, huv j (hS j hT)⟩
  have hdis : ∀ {u : CutVertex n F} {S : Set (Set F)}, S ⊆ u.ranges →
      (∀ j, (u.curve j).range ∈ S → j ∈ s) → V ⊆ (⋃ j ∈ s, (u.curve j).range)ᶜ →
      ∀ T ∈ insert (u.curve i).range S, Disjoint T V := fun {u S} hu hS hV T hT => by
    refine (subset_compl_iff_disjoint_left.1 hV).mono_left ?_
    rcases hT with rfl | hT
    · exact subset_biUnion_of_mem (u := fun j => (u.curve j).range) hi
    · obtain ⟨j, rfl⟩ := hu hT
      exact subset_biUnion_of_mem (u := fun j => (u.curve j).range) (hS j hT)
  -- the other end of the step for a rest
  have hend : ∀ z : CutVertex n F, (∀ j ∈ s, (z.curve j).range = (x.curve j).range) →
      IsSystemIn V (fun k => z.curve (e k)) → ∃ z' : CutVertex n F, IsStepAt i z z' ∧
        (∀ j ∈ s, (z'.curve j).range = (y.curve j).range) ∧
        ∀ k, (z'.curve (e k)).range = (z.curve (e k)).range := fun z hzs hz => by
    obtain ⟨z', hz's, hz'e⟩ := exists_eq_of_isSystemIn o y s e (hcy _ hz)
    refine ⟨z', h.of_range_eq (hzs i hi) (by rw [hz's i hi]) fun j hj => ?_,
      fun j hj => by rw [hz's j hj], fun k => by rw [hz'e]⟩
    by_cases hjs : j ∈ s
    · rw [hzs j hjs, hz's j hjs, h.range_eq_of_ne hj]
    · rw [show j = e (e.symm ⟨j, hjs⟩) by simp, hz'e]
  let P : CutVertex n F → Prop := fun z =>
    (∀ j ∈ s, (z.curve j).range = (x.curve j).range) ∧
    ∃ (z' : CutVertex n F) (h' : IsStepAt i z z') (α : x ⟶ z) (β : y ⟶ z'),
      (∀ j ∈ s, (z'.curve j).range = (y.curve j).range) ∧
      IsExactIn (insert (x.curve i).range K) α ∧ IsExactIn (insert (y.curve i).range K) β ∧
        α ≫ ofStep h'.isStep = ofStep h.isStep ≫ β
  obtain ⟨z, ⟨hzs, z', h', α, β, hz's, hα, hβ, heq⟩, -, hze⟩ :=
    exists_of_reflTransGen_isSystemLink o x s e hVx hcx (fun _ => rfl) hlinks (P := P)
      ⟨fun _ _ => rfl, y, h, 𝟙 x, 𝟙 y, fun _ _ => rfl, .one x (hsub hx hs fun _ _ => rfl),
        .one y (hsub hy hsy fun _ _ => rfl), by rw [Category.id_comp, Category.comp_id]⟩
      (by
        rintro z v g ⟨hzs, z', h', α, β, hz's, hα, hβ, heq⟩ hg him hvs hv
        obtain ⟨v', hv', hv's, hv'e⟩ := hend v hvs hv
        have him' : ∀ j, g '' (z'.curve j).range = (v'.curve j).range := fun j => by
          by_cases hj : j ∈ s
          · rw [hz's j hj, hv's j hj]
            exact (image_congr fun p hp => hg.apply_of_notMem fun hpV =>
              hVy hpV (mem_biUnion hj hp)).trans (image_id _)
          · obtain ⟨k, rfl⟩ : ∃ k, j = e k := ⟨e.symm ⟨j, hj⟩, by simp⟩
            rw [← h'.range_eq_of_ne (hne k), hv'e, him]
        have s₁ : z.IsStep v := .inl (.inl ⟨g, Equiv.refl _, hg.isCompactlyIsotopicToId, him⟩)
        have s₂ : z'.IsStep v' := .inl (.inl ⟨g, Equiv.refl _, hg.isCompactlyIsotopicToId, him'⟩)
        refine ⟨hvs, v', hv', α ≫ ofStep s₁, β ≫ ofStep s₂, hv's,
          hα.comp (isExactIn_of_isotopy o hg (Equiv.refl _) him
            (hdis hx hs hVx) hα.subset_ranges.2 s₁),
          hβ.comp (isExactIn_of_isotopy o hg (Equiv.refl _) him'
            (hdis hy hsy hVy) hβ.subset_ranges.2 s₂), ?_⟩
        rw [Category.assoc,
          ofStep_comp_isotopy o (Equiv.refl _) hg.isCompactlyIsotopicToId him him' h' hv' s₁ s₂,
          ← Category.assoc, heq, Category.assoc])
      (by
        rintro z v k ⟨hzs, z', h', α, β, hz's, hα, hβ, heq⟩ hk hvs hv
        obtain ⟨v', hv', hv's, hv'e⟩ := hend v hvs hv
        have hk' : IsStepAt (e k) z' v' := by
          refine (show IsStepAt (e k) z v from .inr hk).of_range_eq
            (h'.range_eq_of_ne (hne k)).symm (hv'e k) fun j hj => ?_
          by_cases hjs : j ∈ s
          · rw [hz's j hjs, hv's j hjs]
          · obtain ⟨l, rfl⟩ : ∃ l, j = e l := ⟨e.symm ⟨j, hjs⟩, by simp⟩
            rw [← h'.range_eq_of_ne (hne l), hv'e, hk.2 _ hj]
        refine ⟨hvs, v', hv', α ≫ ofStep hk.isStep, β ≫ ofStep hk'.isStep, hv's,
          hα.comp (.stepAt (.inr hk) hα.subset_ranges.2 (hsub hx hs hvs)),
          hβ.comp (.stepAt hk' hβ.subset_ranges.2 (hsub hy hsy hv's)), ?_⟩
        rw [Category.assoc, ofStep_comp_square (hne k) (.inr hk) hv' h' hk', ← Category.assoc,
          heq, Category.assoc])
  exact ⟨z, z', h', α, β, hα, hβ, heq, hzs, hz's i hi, hze⟩

end Canon.CutVertex
