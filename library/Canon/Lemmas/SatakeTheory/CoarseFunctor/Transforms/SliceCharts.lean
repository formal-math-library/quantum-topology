import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ChartMaps
import Canon.Lemmas.LanglandsStatement.Whittaker.CoproductPushout
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Slices

/-!
# The charts of slices

The maps out of a point of a prestack in groupoids form its chart.  If the point has smooth
coproducts with all points, then the chart is smooth and affine over the prestack; the map of charts
of a map of points has the properties of the map of algebras.

## Main results

* `SatakeTheory.Transforms.hasUniversalPoints_chart`: charts over the prestack.
* `SatakeTheory.Transforms.hasUniversalPoints_chartMap`: maps of charts.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite

namespace SatakeTheory.Transforms

variable {k : Type u} [CommRing k]

instance : (smoothMaps k).IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} sq hf := by
    let := f.hom.toRingHom.toAlgebra
    let := g.hom.toRingHom.toAlgebra
    let := f'.hom.toRingHom.toAlgebra
    let := g'.hom.toRingHom.toAlgebra
    let := (f'.hom.toRingHom.comp g.hom.toRingHom).toAlgebra
    have : IsScalarTower A B B' := .of_algebraMap_eq' rfl
    have : IsScalarTower A A' B' := .of_algebraMap_eq' (congrArg (·.hom.toRingHom) sq.w)
    have := CommAlgCat.algebraIsPushout_of_isPushout sq.flip rfl rfl rfl rfl
    exact RingHom.Smooth.isStableUnderBaseChange A A' B B' hf

instance : (polynomialMaps k).IsStableUnderCobaseChange where
  of_isPushout {A A' B B' f g f' g'} sq := by
    rintro ⟨n, x, h⟩
    refine ⟨n, g' ∘ x, fun C i y => ?_⟩
    obtain ⟨φ, ⟨h₁, h₂⟩, hu⟩ := h C (g ≫ i) y
    refine ⟨sq.desc i φ h₁.symm, ⟨sq.inl_desc _ _ _, fun t => ?_⟩, fun ψ ⟨h₃, h₄⟩ => ?_⟩
    · exact congr($(sq.inr_desc i φ h₁.symm) (x t)).trans (h₂ t)
    · refine sq.hom_ext (h₃.trans (sq.inl_desc _ _ _).symm) ((hu _ ⟨?_, h₄⟩).trans
        (sq.inr_desc _ _ _).symm)
      rw [← sq.w_assoc, h₃]

omit [CommRing k] in
/-- Maps of functors of sets give left fibrations of elements. -/
theorem leftFibrations_nerveMap_elementsMap {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u}
    (α : F ⟶ G) : SSet.leftFibrations (nerveMap (CategoryOfElements.map α)) := by
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique (CategoryOfElements.map α) ?_ ?_
  · rintro ⟨R, x⟩ ⟨S, s⟩ (f : {f : R ⟶ S // G.map f (α.app R x) = s})
    obtain ⟨f, hf⟩ := f
    obtain rfl : α.app S (F.map f x) = s := (NatTrans.naturality_apply α f x).trans hf
    exact ⟨⟨S, F.map f x⟩, ⟨f, rfl⟩, IsHomLift.map (CategoryOfElements.map α)
      (CategoryOfElements.homMk ⟨R, x⟩ ⟨S, F.map f x⟩ f rfl)⟩
  · intro a b φ c g w h
    have h' : φ.1 ≫ w.1 = g.1 := congrArg Subtype.val h
    refine ⟨CategoryOfElements.homMk b c w.1 ?_, ⟨rfl, CategoryOfElements.ext F _ _ h'⟩,
      fun χ hχ => CategoryOfElements.ext F _ _ (congrArg Subtype.val hχ.1 :)⟩
    rw [← φ.2, ← g.2, ← h']
    exact (Functor.map_comp_apply F φ.1 w.1 a.2).symm

variable {P : ClassicalPrestack k} {Q : MorphismProperty (CommAlgCat.{u} k)}

/-- **The chart of a point** with coproducts. -/
theorem hasUniversalPoints_chart {s : P.obj} (h : ∀ z, HasCoproductAt Q z s) :
    HasUniversalPoints Q (elementsProj P (coyoneda.obj (op s))) :=
  hasUniversalPoints_elementsProj h

/-- **Maps of charts.** -/
theorem hasUniversalPoints_chartMap [Q.IsStableUnderCobaseChange] {z c : P.obj} {m : z ⟶ c}
    (hm : Q (P.p.map m)) : HasUniversalPoints Q (chartMap m) where
  leftFibrations := leftFibrations_nerveMap_elementsMap (coyoneda.map m.op)
  exists_universal := by
    rintro ⟨y, (f : z ⟶ y)⟩
    have hp := IsPushout.of_hasPushout (P.p.map m) (P.p.map f)
    obtain ⟨c', ν, e, hν⟩ := P.exists_lift_iso y (Limits.pushout.inr (P.p.map m) (P.p.map f))
    obtain ⟨ψ, hψ, hψ'⟩ := P.exists_factor m (f ≫ ν) (Limits.pushout.inl _ _ ≫ e.hom) (by
      rw [P.p.map_comp, hν, hp.w_assoc])
    have sq : IsPushout (P.p.map m) (P.p.map f) (P.p.map ψ) (P.p.map ν) := by
      rw [hψ, hν]
      exact hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp) (by simp)
        (by simp)
    refine ⟨⟨c', ψ⟩, CategoryOfElements.homMk _ _ ν hψ'.symm, ?_, ?_⟩
    · change Q (P.p.map ν ≫ 𝟙 _)
      rw [Category.comp_id]
      exact Q.of_isPushout sq.flip hm
    · rintro ⟨w, (g : c ⟶ w)⟩
      refine ⟨fun φ φ' h => CategoryOfElements.ext _ _ _ ?_, fun φ => ?_⟩
      · have h₁ : ν ≫ φ.1 = ν ≫ φ'.1 := congrArg Subtype.val h
        have h₂ : ψ ≫ φ.1 = ψ ≫ φ'.1 := φ.2.trans φ'.2.symm
        exact P.hom_ext_of_factor ν (sq.hom_ext (by rw [← P.p.map_comp, h₂, P.p.map_comp])
          (by rw [← P.p.map_comp, h₁, P.p.map_comp])) h₁
      · have h₁ : f ≫ φ.1 = m ≫ g := φ.2
        have h₂ : P.p.map m ≫ P.p.map g = P.p.map f ≫ P.p.map φ.1 :=
          (P.p.map_comp _ _).symm.trans ((congrArg P.p.map h₁.symm).trans (P.p.map_comp _ _))
        obtain ⟨t, ht, ht'⟩ := P.exists_factor ν φ.1 (sq.desc _ _ h₂) (sq.inr_desc _ _ h₂).symm
        have h₃ : ψ ≫ t = g := P.hom_ext_of_factor m
          ((P.p.map_comp _ _).trans ((congrArg _ ht).trans (sq.inl_desc _ _ h₂)))
          (((reassoc_of% hψ') t).trans ((congrArg (f ≫ ·) ht').trans h₁))
        exact ⟨CategoryOfElements.homMk _ _ t h₃, CategoryOfElements.ext _ _ _ ht'⟩

end SatakeTheory.Transforms
