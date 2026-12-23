import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TupleCharts

/-!
# Smooth charts of the tuples of points of a curve

A power of a smooth projective curve is covered by a smooth affine scheme, smooth over the power. It
reaches all tuples of points smooth locally, and its fibre products with them are smooth and affine.

## Main results

* `SatakeTheory.MainEquivalence.exists_tupleCharts`: the charts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement
open AlgebraicGeometry.BeilinsonDrinfeld

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- A cartesian square of spectra is cocartesian for the algebras. -/
theorem existsUnique_of_isPullback_testHom {Z : Over (Spec (CommRingCat.of k))}
    {A B E S : CommAlgCat.{u} k} {x : testScheme A ⟶ Z} {y : testScheme B ⟶ Z} {a : A ⟶ E}
    {b : B ⟶ E} (hp : IsPullback (testHom a) (testHom b) x y) {f : A ⟶ S} {g : B ⟶ S}
    (h : testHom f ≫ x = testHom g ≫ y) : ∃! t : E ⟶ S, a ≫ t = f ∧ b ≫ t = g := by
  let hf := algSpec.fullyFaithful (R := CommRingCat.of k)
  have hext {A B : CommAlgCat.{u} k} {f g : A ⟶ B} (h : testHom f = testHom g) : f = g :=
    Quiver.Hom.op_inj (hf.map_injective h)
  let t := (hf.preimage (hp.lift _ _ h)).unop
  have ht : testHom t = hp.lift _ _ h := hf.map_preimage _
  refine ⟨t, ⟨hext ?_, hext ?_⟩, fun t' h' ↦ hext (hp.hom_ext ?_ ?_)⟩
  · rw [PuncturedDiscData.testHom_comp, ht, hp.lift_fst]
  · rw [PuncturedDiscData.testHom_comp, ht, hp.lift_snd]
  · rw [ht, hp.lift_fst, ← PuncturedDiscData.testHom_comp, h'.1]
  · rw [ht, hp.lift_snd, ← PuncturedDiscData.testHom_comp, h'.2]

/-- **Smooth charts of the tuples of points of a curve**, smooth over the power of the curve. -/
theorem MainEquivalence.exists_tupleCharts {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (ι : Type u) [Fintype ι] :
    ∃ (M : Type (u + 1)) (b : M → (pointsStack X ι).obj),
      (∀ j, Algebra.Smooth k ((pointsStack X ι).p.obj (b j)) ∧ Smooth (tuple (b j).2).left) ∧
      (∀ x : (pointsStack X ι).obj, IsReduced ((pointsStack X ι).p.obj x) →
        ∀ p : PrimeSpectrum ((pointsStack X ι).p.obj x),
          ∃ (j : M) (x' : (pointsStack X ι).obj) (m : x ⟶ x'), Nonempty (b j ⟶ x') ∧
            ((pointsStack X ι).p.map m).hom.toRingHom.Smooth ∧
              p ∈ Set.range (PrimeSpectrum.comap ((pointsStack X ι).p.map m).hom.toRingHom)) ∧
      ∀ (j : M) (x : (pointsStack X ι).obj), Algebra.Smooth k ((pointsStack X ι).p.obj x) →
        ∃ (c : (pointsStack X ι).obj) (m : x ⟶ c) (n : b j ⟶ c),
          ((pointsStack X ι).p.map m).hom.toRingHom.Smooth ∧
            ∀ {y : (pointsStack X ι).obj} (f : x ⟶ y) (g : b j ⟶ y), ∃! t : c ⟶ y,
              m ≫ t = f ∧ n ≫ t = g := by
  have : CompactSpace (power X ι).left := QuasiCompact.compactSpace_of_compactSpace (power X ι).hom
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ ↦ inferInstance }
  have hX : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : Smooth (power X ι).hom := property_power_hom @Smooth hX _
  have : IsSeparated (power X ι).hom := property_power_hom @IsSeparated inferInstance _
  obtain ⟨A, _, _, _, u, hu, hu'⟩ := IsTupleChart.exists_openChart (Y := power X ι) (U := ⊤)
    isCompact_univ
  have := IsTupleChart.smooth_of_isLocalIso u.left
  let q (R : CommAlgCat.{u} k) (x : ι → (testScheme R ⟶ X)) : (pointsStack X ι).obj := ⟨R, x⟩
  let b := q (.of k A) fun i ↦ coord u i
  have key (R : CommAlgCat.{u} k) (x : ι → (testScheme R ⟶ X)) : ∃ (c : (pointsStack X ι).obj)
      (m : q R x ⟶ c) (n : b ⟶ c), ((pointsStack X ι).p.map m).hom.toRingHom.Smooth ∧
        Function.Surjective (PrimeSpectrum.comap ((pointsStack X ι).p.map m).hom.toRingHom) ∧
        ∀ {y : (pointsStack X ι).obj} (f : q R x ⟶ y) (g : b ⟶ y),
          ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
    obtain ⟨E, a, m, hp⟩ := exists_isPullback_testHom u (tuple x)
    have hp' := hp.map (Over.forget _)
    have : Surjective u.left := ⟨Set.range_eq_univ.1 hu⟩
    have : Smooth (testHom m).left := MorphismProperty.of_isPullback (P := @Smooth) hp' ‹_›
    have : Surjective (testHom m).left := MorphismProperty.of_isPullback (P := @Surjective) hp' ‹_›
    have hx (i) : testHom a ≫ coord u i = testHom m ≫ x i := by
      rw [← coord_comp, hp.w, coord_comp, coord_tuple]
    refine ⟨q E fun i ↦ testHom m ≫ x i, CategoryOfElements.homMk _ _ m rfl,
      CategoryOfElements.homMk _ _ a (funext hx), smooth_of_testHom m,
      (testHom m).left.surjective, fun {y} f g ↦ ?_⟩
    have h : testHom g.1 ≫ u = testHom f.1 ≫ tuple x := power_hom_ext fun i ↦ by
      rw [coord_comp, coord_comp, coord_tuple]
      exact congrFun (g.2.trans f.2.symm) i
    obtain ⟨t, ⟨ht, ht'⟩, h'⟩ := existsUnique_of_isPullback_testHom hp h
    refine ⟨CategoryOfElements.homMk _ _ t (funext fun i ↦ Eq.trans ?_ (congrFun f.2 i)),
      ⟨CategoryOfElements.ext _ _ _ ht', CategoryOfElements.ext _ _ _ ht⟩,
      fun s hs ↦ CategoryOfElements.ext _ _ _
        (h' s.1 ⟨congrArg Subtype.val hs.2, congrArg Subtype.val hs.1⟩)⟩
    change testHom t ≫ testHom m ≫ x i = testHom f.1 ≫ x i
    rw [← ht', PuncturedDiscData.testHom_comp, Category.assoc]
  have hb : tuple b.2 = u := power_hom_ext fun i ↦ coord_tuple _ i
  refine ⟨PUnit, fun _ ↦ b, fun _ ↦ ⟨‹_›, ?_⟩, fun x _ p ↦ ?_, fun _ x _ ↦ ?_⟩
  · rw [hb]
    infer_instance
  · obtain ⟨c, m, n, hm, hm', -⟩ := key x.1 x.2
    exact ⟨⟨⟩, c, m, ⟨n⟩, hm, hm' p⟩
  · obtain ⟨c, m, n, hm, -, h⟩ := key x.1 x.2
    exact ⟨c, m, n, hm, h⟩

end SatakeTheory

end
