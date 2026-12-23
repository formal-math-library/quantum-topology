import Canon.Lemmas.StatementNotions.PLCollar.Proofs.EveryPart
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Strict
import Canon.Lemmas.StatementNotions.PLFields.LabelledCells
import Canon.Lemmas.StatementNotions.PLFields.Maps
import Canon.Lemmas.StatementNotions.PLFields.Points
import Canon.Lemmas.StatementNotions.PLFields.TransversePoints

/-!
# Examples of functors of fields

The following fields are functors that satisfy the laws of the source.

## Main results

* `PLBlob.exists_fieldFunctors_localMaps`, `PLBlob.exists_fieldFunctors_continuousMaps`: the maps
  with a local property, for instance the continuous maps to a fixed space.
* `PLBlob.exists_fieldFunctors_points`: finitely many labelled points.
* `PLBlob.exists_fieldFunctors_cells`: the labelled cell decompositions in dimension one.
-/

open Function Set Topology

noncomputable section

namespace PLBlob

variable {n k : ℕ}

namespace SystemOfFields

variable {S : SystemOfFields n}

/-- The closure of the rest of a boundary is a manifold, so a system of fields is strict if the
fields that restrict to a part restrict to this closure. -/
theorem isStrict_of_exists_restricts_rest
    (h : ∀ {k : ℕ} {X : Manifold (k + 1)} {Y R : Manifold k} {f : Y → X.boundary}
      {r : R → X.boundary}, IsPL f → Injective f → IsPL r → Injective r →
        range r = closure (range f)ᶜ → ∀ {b : S.Field X.boundary} {y : S.Field Y},
          S.Restricts f b y → ∃ c, S.Restricts r b c) : S.IsStrict := by
  intro k X Y f hf hf' b y hy
  obtain ⟨p, rfl, -⟩ := BoundaryPart.existsUnique_incl_eq hf hf'
  exact ⟨p.rest, p.restIncl, p.isPL_restIncl, p.restIncl_injective, p.range_restIncl,
    h hf hf' p.isPL_restIncl p.restIncl_injective p.range_restIncl hy⟩

/-- **Fields that restrict to everything**, such as the maps to a fixed space, are given by functors
that satisfy the laws of the source. -/
theorem exists_fieldFunctors_of_forall_exists_restricts
    (h : ∀ {k : ℕ} {X Y : Manifold k} {f : Y → X}, IsPL f → ∀ x : S.Field X,
      ∃ y, S.Restricts f x y) : ∃ F : FieldFunctors n, F.toFieldMaps = S.fieldMaps :=
  IsStrict.exists_toFieldMaps_eq
    (isStrict_of_exists_restricts_rest fun _ _ hr _ _ b _ _ => h hr b)
    fun w => ⟨⊥, finite_empty, Geometry.SimplicialComplex.space_bot.trans_subset (empty_subset _),
      fun g _ => h g.isPL_proj w⟩

end SystemOfFields

/-- Maps with a local property, as functors of fields. -/
theorem exists_fieldFunctors_localMaps (n : ℕ) {T : Type}
    {P : ∀ {k : ℕ} {X : Manifold k}, (X → T) → Prop} (hP : IsLocal P) :
    ∃ F : FieldFunctors n, F.toFieldMaps = (localMaps n hP).fieldMaps :=
  SystemOfFields.exists_fieldFunctors_of_forall_exists_restricts fun hf x =>
    ⟨⟨_, hP.comp x.2.1 hf, x.2.2⟩, rfl⟩

/-- **Continuous maps to a space**, as functors of fields. -/
theorem exists_fieldFunctors_continuousMaps (n : ℕ) (T : Type) [TopologicalSpace T] :
    ∃ F : FieldFunctors n, F.toFieldMaps = (continuousMaps n T).fieldMaps :=
  exists_fieldFunctors_localMaps n _

/-- **Labelled points**, as functors of fields. -/
theorem exists_fieldFunctors_points (n : ℕ) (A : Type) [One A] :
    ∃ F : FieldFunctors n, F.toFieldMaps = (points n A).fieldMaps := by
  refine SystemOfFields.IsStrict.exists_toFieldMaps_eq
    (SystemOfFields.isStrict_of_exists_restricts_rest ?_) fun w => ?_
  · intro k X Y R f r hf hf' hr hr' h b y hy
    refine ⟨pullPoints b r hr'.injOn fun q hq => ?_, rfl⟩
    by_contra hbq
    have hq' : r q ∉ range f := by
      rintro ⟨p, hp⟩
      refine hbq (hp ▸ (congrFun hy p).symm.trans (notMem_mulSupport.1 fun hpy => ?_))
      exact Set.disjoint_left.1 y.2.2.1 hpy
        ((apply_mem_range_rest_iff hf hf' h).1 ⟨q, hp.symm⟩)
    refine (Manifold.range_mem_nhds_iff hr hr').1 (Filter.mem_of_superset
      ((isCompact_range hf.continuous).isClosed.isOpen_compl.mem_nhds hq') ?_) hq
    exact h ▸ subset_closure
  · obtain ⟨K, hK, hKW, h⟩ := exists_complex_disjoint w.2.1 w.2.2.1
    exact ⟨K, hK, hKW, fun g hg => exists_eq_comp_proj g (e := .refl _) fun p hp =>
      Set.disjoint_left.1 (h g hg) hp⟩

/-- **Labelled cell decompositions**, as functors of fields. -/
theorem exists_fieldFunctors_cells (O : Type) [Quiver.{0} O] [Quiver.HasInvolutiveReverse O] :
    ∃ F : FieldFunctors 1, F.toFieldMaps = (cells O).fieldMaps := by
  refine SystemOfFields.IsStrict.exists_toFieldMaps_eq
    (SystemOfFields.isStrict_of_exists_restricts_rest ?_) fun w => ?_
  · intro k X Y R f r hf hf' hr hr' h b y hy
    refine b.exists_restricts b.dim_le hr.continuous ((hr.continuous.isLocalHomeomorphOn_preimage
      (isCompact_range hf.continuous).isClosed.isOpen_compl (h ▸ subset_closure)
      hr'.injOn).mono ?_)
    rintro q hq ⟨p, hp⟩
    have hp' : f p ∈ b.points := hp ▸ hq
    exact Set.disjoint_left.1 y.disjoint_rim (hy.mem_points_iff.2 hp')
      ((apply_mem_range_rest_iff hf hf' h).1 ⟨q, hp.symm⟩)
  · obtain ⟨K, hK, hKW, h⟩ := exists_complex_disjoint w.finite_points w.disjoint_rim
    exact ⟨K, hK, hKW, fun g hg => w.exists_restricts_proj g (e := .refl _) fun p hp =>
      Set.disjoint_left.1 (h g hg) hp⟩

end PLBlob

end
