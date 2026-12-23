import Canon.Lemmas.MainEquivalence.StackBundles.ProductCharts
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.UnitDegree
import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees

/-!
# Maps between crystals that are seen on charts

Let the degrees for a t-structure be read on homological functors.  Then a map from an object of
degrees at most zero to one of degrees at least zero is zero if these functors kill it.  Crystals on
a prestack with smooth charts have such a t-structure: the functors are the modules on the charts.

## Main results

* `SatakeTheory.MainEquivalence.IsReadOn.eq_zero`: maps that are seen by the functors.
* `SatakeTheory.MainEquivalence.exists_isReadOn_charts`: the t-structure of crystals.
* `SatakeTheory.MainEquivalence.eq_zero_of_chartModule_map`: maps of crystals are seen on charts.
* `SatakeTheory.MainEquivalence.eq_zero_of_charts`: there are no maps to crystals in positive degrees.
* `SatakeTheory.MainEquivalence.eq_zero_of_productCharts`: products with a prestack with given charts.
-/

noncomputable section

universe v' v u

open CategoryTheory Limits Pretriangulated Triangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

/-- **Maps from degrees at most zero to degrees at least zero** are zero if the functors that read
the degrees kill them. -/
theorem IsReadOn.eq_zero {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {t : TStructure C}
    {ι : Type*} {H : ι → C ⥤ AddCommGrpCat.{v'}} [∀ i, (H i).IsHomological] (h : IsReadOn t H)
    {M N : C} (hM : t.le 0 M) (hN : t.ge 0 N) {f : M ⟶ N} (hf : ∀ i, (H i).map f = 0) : f = 0 := by
  have h₀ (i : ι) : (H i).map (f⟦(0 : ℤ)⟧' ) = 0 := by
    rw [shiftZero', Functor.map_comp, Functor.map_comp, hf, zero_comp, comp_zero]
  obtain ⟨K, g, δ, hT⟩ := distinguished_cocone_triangle₁ f
  have hg : IsIso ((t.truncLEι 0).app K ≫ g) := h.isIso fun i m => by
    obtain hm | hm := lt_or_ge 0 m
    · exact ⟨0, ((h.le_iff 0 _).1 (t.isLE_truncLE_obj K 0 0).le i m hm).eq_of_src _ _,
        ((h.le_iff 0 _).1 hM i m hm).eq_of_src _ _⟩
    · have := h.isIso_map_truncLEι K hm i
      let _ := Functor.ShiftSequence.tautological (H i) ℤ
      have : Mono (((H i).shift m).map g) :=
        ((H i).homologySequence_mono_shift_map_mor₁_iff _ hT (m - 1) m (by lia)).2
          (((h.ge_iff 0 _).1 hN i (m - 1) (by lia)).eq_of_src _ _)
      have : Epi (((H i).shift m).map g) :=
        ((H i).homologySequence_epi_shift_map_mor₁_iff _ hT m).2 (by
          obtain rfl | hm := hm.eq_or_lt
          · exact h₀ i
          · exact ((h.ge_iff 0 _).1 hN i m hm).eq_of_tgt _ _)
      have : IsIso ((H i).map (g⟦m⟧' )) := isIso_of_mono_of_epi (((H i).shift m).map g)
      rw [Functor.map_comp, Functor.map_comp]
      infer_instance
  rw [← cancel_epi ((t.truncLEι 0).app K ≫ g), comp_zero, Category.assoc]
  exact (congrArg _ (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero

section Charts

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {Λ : Type (u + 1)} (a : Λ → X.obj)
  [∀ i, Algebra.Smooth k (X.p.obj (a i))]
  (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  (hc : ∀ (i : Λ) (x : X.obj), Algebra.Smooth k (X.p.obj x) →
    ∃ (c : X.obj) (m : x ⟶ c) (n : a i ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : X.obj} (f : x ⟶ y) (g : a i ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  {M N : StableHomotopy (isStableCategory_qcoh X.deRham)}

include ha hc

/-- **The degrees of crystals** on a prestack with smooth charts are read on the charts. -/
theorem exists_isReadOn_charts :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)),
      IsReadOn t fun i => chartModule (a i) ⋙ forget₂ _ AddCommGrpCat.{u} := by
  obtain ⟨t, ht⟩ := exists_tStructure_chartModule a ha fun i b hb => by
    obtain ⟨c, m, n, hm, hc⟩ := hc i b hb
    let _ := (X.p.map m).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj b) (X.p.obj c) :=
      .of_algebraMap_eq fun r => ((X.p.map m).hom.commutes r).symm
    have : Algebra.Smooth (X.p.obj b) (X.p.obj c) := hm
    exact ⟨c, n, m, .comp k (X.p.obj b) _, hm, fun f g => by simpa [and_comm] using hc g f⟩
  have h (i F) : IsZero ((chartModule (a i) ⋙ forget₂ _ AddCommGrpCat.{u}).obj F) ↔
      IsZero ((chartModule (a i)).obj F) :=
    ⟨fun h => ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.subsingleton_of_isZero h),
      fun h => (forget₂ _ AddCommGrpCat).map_isZero h⟩
  exact ⟨t, fun n F => by simpa only [h] using (ht n F).1, fun n F => by
    simpa only [h] using (ht n F).2⟩

/-- **Maps from degrees at most zero to degrees at least zero** are seen on smooth charts. -/
theorem eq_zero_of_chartModule_map
    (hM : ∀ (i : Λ) (d : ℤ), 0 < d → IsZero ((chartModule (a i)).obj (M⟦d⟧)))
    (hN : ∀ (i : Λ) (d : ℤ), d < 0 → IsZero ((chartModule (a i)).obj (N⟦d⟧))) {f : M ⟶ N}
    (hf : ∀ i, (chartModule (a i)).map f = 0) : f = 0 := by
  obtain ⟨t, ht⟩ := exists_isReadOn_charts a ha hc
  let U (i : Λ) := forget₂ (ModuleCat (differentialOperators k (X.p.obj (a i)))) AddCommGrpCat.{u}
  have (i : Λ) : (chartModule (a i) ⋙ U i).IsHomological :=
    ⟨fun T hT => ((chartModule (a i)).map_distinguished_exact T hT).map (U i)⟩
  exact ht.eq_zero ((ht.le_iff 0 M).2 fun i d hd => (U i).map_isZero (hM i d hd))
    ((ht.ge_iff 0 N).2 fun i d hd => (U i).map_isZero (hN i d hd)) fun i =>
      (congrArg (U i).map (hf i)).trans ((U i).map_zero _ _)

/-- **Crystals in degrees at most zero have no maps to crystals in positive degrees**, seen on
smooth charts. -/
theorem eq_zero_of_charts
    (hM : ∀ (i : Λ) (d : ℤ), 0 < d → IsZero ((chartModule (a i)).obj (M⟦d⟧)))
    (hN : ∀ (i : Λ) (d : ℤ), d ≤ 0 → IsZero ((chartModule (a i)).obj (N⟦d⟧))) (f : M ⟶ N) : f = 0 :=
  eq_zero_of_chartModule_map a ha hc hM (fun i d hd => hN i d hd.le) fun i =>
    ((hN i 0 le_rfl).of_iso ((chartModule (a i)).mapIso (shiftZero ℤ N).symm)).eq_of_tgt _ _

end Charts

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k}

/-- **Crystals in degrees at most zero on a product have no maps to crystals in positive degrees**,
seen at the smooth points over given smooth charts of the second factor. -/
theorem eq_zero_of_productCharts (hX : X.HasSmoothCharts) {Λ : Type (u + 1)} (b : Λ → Y.obj)
    [∀ j, Algebra.Smooth k (Y.p.obj (b j))]
    (hb : ∀ y : Y.obj, IsReduced (Y.p.obj y) → ∀ p : PrimeSpectrum (Y.p.obj y),
      ∃ (j : Λ) (c : Y.obj) (m : y ⟶ c), Nonempty (b j ⟶ c) ∧ (Y.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Y.p.map m).hom.toRingHom))
    (hb' : ∀ (j : Λ) (y : Y.obj), Algebra.Smooth k (Y.p.obj y) →
      ∃ (c : Y.obj) (m : y ⟶ c) (n : b j ⟶ c), (Y.p.map m).hom.toRingHom.Smooth ∧
        ∀ {z : Y.obj} (f : y ⟶ z) (g : b j ⟶ z), ∃! t : c ⟶ z, m ≫ t = f ∧ n ≫ t = g)
    {M N : StableHomotopy (isStableCategory_qcoh (X.prod Y).deRham)}
    (hM : ∀ (w : (X.prod Y).obj) (_ : Algebra.Smooth k ((X.prod Y).p.obj w)) (j : Λ)
      (m : b j ⟶ w.snd), (Y.p.map m).hom.toRingHom.Smooth → ∀ d : ℤ, 0 < d →
        IsZero ((chartModule w).obj (M⟦d⟧)))
    (hN : ∀ (w : (X.prod Y).obj) (_ : Algebra.Smooth k ((X.prod Y).p.obj w)) (j : Λ)
      (m : b j ⟶ w.snd), (Y.p.map m).hom.toRingHom.Smooth → ∀ d : ℤ, d ≤ 0 →
        IsZero ((chartModule w).obj (N⟦d⟧)))
    (f : M ⟶ N) : f = 0 := by
  obtain ⟨Λ', a, ha, ha', ha''⟩ := hX
  obtain ⟨c, hc, hc', hc''⟩ := exists_productCharts a b ha' hb ha'' hb'
  have := fun i => (hc i).1
  choose m hm using fun i => (hc i).2
  exact eq_zero_of_charts c hc' hc'' (fun i => hM (c i) (hc i).1 i.2 (m i) (hm i))
    (fun i => hN (c i) (hc i).1 i.2 (m i) (hm i)) f

end SatakeTheory.MainEquivalence

end
