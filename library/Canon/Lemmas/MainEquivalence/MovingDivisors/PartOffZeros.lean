import Canon.Lemmas.MainEquivalence.Push.OffZeros
import Canon.MainEquivalence.PartialBundles

/-!
# The part where a section of a line has no zeros

## Main result

* `MainEquivalence.SectionOfLine.HasZeros.exists_iso_part`: this part is the complement of the
  graphs of the zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open scoped MonObj

namespace MainEquivalence.SectionOfLine

variable {k : Type u} [CommRing k] {X S : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L}

/-- The value of the section is one on the part. -/
theorem comp_part_toFun {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ s.part) :
    (a ≫ Limits.pullback.fst _ _) ≫ s.toFun = 1 := by
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ η) (toUnit_unique _ _)

/-- The inclusion of the multiplicative group respects the unit. -/
theorem one_comp_lineUnitsInclusion (T : Over (Spec (CommRingCat.of k))) :
    (1 : T ⟶ lineUnits k) ≫ lineUnitsInclusion k = 1 :=
  eq_of_mul_lineUnitsInclusion 1 (by rw [← mul_comp_lineUnitsInclusion, one_mul, one_mul])

variable (s) in
/-- The part without zeros is a part of the product. -/
theorem mono_lift_part : Mono (lift s.partToCurve s.partToBase) := by
  refine ⟨fun {T} a b h => ?_⟩
  have h' : (a ≫ Limits.pullback.fst _ _) ≫ L.proj = (b ≫ Limits.pullback.fst _ _) ≫ L.proj := by
    ext1
    · simpa using congrArg (· ≫ fst _ _) h
    · simpa using congrArg (· ≫ snd _ _) h
  obtain ⟨u, hu, -⟩ := L.existsUnique_translation _ _ h'
  have hu' := s.lift_act_mul (a ≫ Limits.pullback.fst _ _) u
  rw [← Category.assoc, hu, comp_part_toFun, comp_part_toFun, one_mul,
    ← one_comp_lineUnitsInclusion] at hu'
  rw [eq_of_comp_lineUnitsInclusion hu', L.action.act_one_point] at hu
  exact Limits.pullback.hom_ext hu (toUnit_unique _ _)

/-- **The part where a section has no zeros** is the complement of the graphs of its zeros. -/
theorem HasZeros.exists_iso_part [IsSeparated X.hom] {I : Type*} [Fintype I] {x : I → (S ⟶ X)}
    (h : s.HasZeros x) : ∃ e : graphsComplement x ≅ s.part,
      e.hom ≫ lift s.partToCurve s.partToBase = graphsComplementι x := by
  obtain ⟨u, hu⟩ := h.exists_units
  let P := L.pullback (graphsComplementι x)
  let q : P.tot ⟶ L.tot := lift (L.pullbackFst _) u ≫ L.act
  have hq : q ≫ s.toFun = toUnit _ ≫ η := by
    have h₁ := s.lift_act_mul (L.pullbackFst (graphsComplementι x)) u
    rw [hu] at h₁
    exact eq_of_mul_lineUnitsInclusion u (by rw [Category.assoc, h₁]; exact (one_mul _).symm)
  have hp : q ≫ L.proj = P.proj ≫ graphsComplementι x := by
    rw [Category.assoc, L.lift_act_proj, L.pullbackFst_proj]
  have hi : P.act ≫ q = fst _ _ ≫ q := by
    have h₁ : snd _ _ * (P.act ≫ u) = fst _ _ ≫ u := eq_of_comp_lineUnitsInclusion (by
      rw [mul_comm, mul_comp_lineUnitsInclusion, Category.assoc, Category.assoc, ← hu]
      exact (s.pullback (graphsComplementι x)).act_mul)
    rw [comp_lift_assoc, L.act_pullbackFst, comp_lift_assoc, ← h₁]
    exact (L.action.act_mul _ _ _).symm
  have := P.flat
  have := P.surjective
  have := P.locallyOfFinitePresentation
  have : Epi P.proj := Over.epi_of_epi_left _
  obtain ⟨c, hc, -⟩ := P.existsUnique_desc (Limits.pullback.lift q (toUnit _) hq : _ ⟶ s.part) (by
    refine Limits.pullback.hom_ext ?_ (toUnit_unique _ _)
    rw [Category.assoc, Limits.pullback.lift_fst, hi, Category.assoc, Limits.pullback.lift_fst])
  have hw : Limits.pullback.fst _ _ ≫ L.proj = lift s.partToCurve s.partToBase := by
    ext1 <;> simp
  have hc' : c ≫ lift s.partToCurve s.partToBase = graphsComplementι x := by
    rw [← cancel_epi P.proj, reassoc_of% hc, ← hw, Limits.pullback.lift_fst_assoc, hp]
  have := mono_lift_part s
  have hd : Set.range (lift s.partToCurve s.partToBase).left ⊆
      Set.range (graphsComplementι x).left := by
    have h₁ : (graphsIdeal x).comap (lift s.partToCurve s.partToBase).left = ⊤ := by
      rw [← hw, Over.comp_left, Scheme.IdealSheafData.comap_comp, h,
        ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, Limits.pullback.condition,
        show Limits.pullback.snd _ _ ≫ η = 1 from congrArg (· ≫ η) (toUnit_unique _ _),
        ← one_comp_lineUnitsInclusion]
      refine Scheme.IdealSheafData.ext (funext fun U => ?_)
      rw [ideal_comap_lineZero, coordinateOfMap_lineUnitsInclusion,
        MultiplicativePoint.coordinate_one, map_one, Ideal.span_singleton_one]
      rfl
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap] at h₁
    rintro _ ⟨y, rfl⟩
    refine ⟨⟨(lift s.partToCurve s.partToBase).left y, fun hy => ?_⟩, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.1 (congrArg SetLike.coe h₁) y hy
  let d : s.part ⟶ graphsComplement x := Over.homMk (IsOpenImmersion.lift _ _ hd) (by
    rw [← Over.w (graphsComplementι x), IsOpenImmersion.lift_fac_assoc, Over.w])
  have hd' : d ≫ graphsComplementι x = lift s.partToCurve s.partToBase :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hd)
  exact ⟨⟨c, d, by rw [← cancel_mono (graphsComplementι x), Category.assoc, hd', hc',
    Category.id_comp], by rw [← cancel_mono (lift s.partToCurve s.partToBase), Category.assoc, hc',
      hd', Category.id_comp]⟩, hc'⟩

end MainEquivalence.SectionOfLine

end
