import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.LanglandsTheory.PuncturedDiscSeries
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassWindow
import Canon.Lemmas.SatakeTheory.OpenWindow.LandedClasses
import Canon.Lemmas.SatakeTheory.PointWindow.LiftedPoints

/-!
# Families of loops over a scheme in the lattice ambient

Let the points of a prestack be pairs of a point of a scheme `Z` and the class of a loop: smooth
locally every pair occurs, and the maps of points are the maps of algebras that take one pair to the
other.  Then the points whose loop has level `N` cover a closed part of the product of the lattice
ambient of this level and `Z`, and have the maps of their images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsLoopFamily`: pairs of a point and a class.
* `SatakeTheory.MainEquivalence.loopWindow`: the map to the product.
* `SatakeTheory.MainEquivalence.cutOut_loopClosed`: the closed part.
* `SatakeTheory.MainEquivalence.IsLoopFamily.coversLocus`, with `IsLoopFamily.bijective_map`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement HopfAlgebra
  DerivedGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.ClassicalPrestack (valueAt valueAt_naturality toFunctor)
open SatakeTheory.OneLabel SatakeTheory.OpenWindow

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {Z : Over (Spec (CommRingCat.of k))}

section Pairs

variable {ρ : MatrixRealisation k H} {N : ℕ} {R S : CommAlgCat.{u} k} (u : testScheme R ⟶ Z)
  (v : testScheme S ⟶ Z) {c : (torsorGrassmannian (hopfGroup k H)).obj R} (hc : IsLoopClass ρ N c)
  {d : (torsorGrassmannian (hopfGroup k H)).obj S} (hd : IsLoopClass ρ N d)

/-- The point of the product of a point of the scheme and a class of loops of level `N`. -/
def pairPoint : testScheme R ⟶ ρ.latticeAmbient N k ⊗ Z :=
  lift (classWindow hc) u

/-- **Maps of points of the product** are maps of algebras that take points and classes to each
other. -/
theorem map_pairPoint_eq_iff (g : R ⟶ S) : testHom g ≫ pairPoint u hc = pairPoint v hd ↔
    testHom g ≫ u = v ∧ (torsorGrassmannian (hopfGroup k H)).map g c = d := by
  have h : testHom g ≫ classWindow hc = classWindow hd ↔
      (torsorGrassmannian (hopfGroup k H)).map g c = d :=
    (Eq.congr_left (map_classWindow hc g)).trans (classWindow_eq_iff _ hd)
  rw [pairPoint, pairPoint, comp_lift, ← h, CartesianMonoidalCategory.hom_ext_iff]
  simp [and_comm]

end Pairs

variable {W : ClassicalPrestack k}
  (π : W.toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj Z)).toBasedCategory)
  (c : NaturalClass H W)

/-- **The points are pairs of a point of a scheme and the class of a loop**: maps of points are maps
of algebras that take one pair to the other, and smooth locally every pair occurs. -/
structure IsLoopFamily : Prop where
  /-- The class of a point is that of a loop. -/
  exists_loop (a : W.obj) : ∃ g, loopTorsorClass k H (W.p.obj a) g = c.cls a
  /-- Maps of points are maps of pairs. -/
  existsUnique_hom {a b : W.obj} (g : W.p.obj a ⟶ W.p.obj b) : IsReduced (W.p.obj b) →
    testHom g ≫ valueAt π a = valueAt π b →
    (torsorGrassmannian (hopfGroup k H)).map g (c.cls a) = c.cls b → ∃! f : a ⟶ b, W.p.map f = g
  /-- Every pair occurs smooth locally. -/
  exists_smooth {R : CommAlgCat.{u} k} (z : testScheme R ⟶ Z) (g : LoopGroup k H R)
    (p : PrimeSpectrum R) : IsReduced R → ∃ (b : W.obj) (φ : R ⟶ W.p.obj b),
      φ.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ∧ testHom φ ≫ z = valueAt π b ∧
      (torsorGrassmannian (hopfGroup k H)).map φ (loopTorsorClass k H R g) = c.cls b

variable (ρ : MatrixRealisation k H) (N : ℕ)

variable {ρ N} in
/-- The pairs of points of level `N` are natural. -/
theorem map_pairPoint {a b : (c.levelPart ρ N).obj} (f : a ⟶ b) :
    testHom (W.p.map f.hom) ≫ pairPoint (valueAt π a.obj) a.property =
      pairPoint (valueAt π b.obj) b.property :=
  (map_pairPoint_eq_iff _ _ _ _ _).2 ⟨valueAt_naturality π f.hom, c.map_cls f.hom⟩

/-- **The map from the points of level `N`** to the product of the lattice ambient and the
scheme. -/
def loopWindow : (c.levelPart ρ N).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k ⊗ Z))).toBasedCategory :=
  toFunctor (W := c.levelPart ρ N) (fun a => pairPoint (valueAt π a.obj) a.property)
    (map_pairPoint π c)

variable {π c}

/-- **Maps of points are maps of pairs.** -/
theorem IsLoopFamily.bijective_map (h : IsLoopFamily π c) (a b : (c.levelPart ρ N).obj)
    (hb : IsReduced (W.p.obj b.obj)) :
    Function.Bijective ((loopWindow π c ρ N).map : (a ⟶ b) → _) := by
  refine Function.bijective_iff_existsUnique _ |>.2 fun y => ?_
  obtain ⟨h₁, h₂⟩ := (map_pairPoint_eq_iff _ _ _ _ y.1).1 y.2
  obtain ⟨f, hf, hu⟩ := h.existsUnique_hom y.1 hb h₁ h₂
  exact ⟨ObjectProperty.homMk f, CategoryOfElements.ext _ _ _ hf, fun f' hf' =>
    ObjectProperty.hom_ext _ (hu _ (congrArg (·.1) hf'))⟩

variable (Z) in
/-- The points of the product whose lattice is a limit of those of loops of level `N`. -/
def loopClosed : Set (ρ.latticeAmbient N k ⊗ Z).left :=
  (fst (ρ.latticeAmbient N k) Z).left ⁻¹' closure (ρ.levelPoints N Set.univ)

omit [Algebra.FinitePresentation k H] in
variable (Z) in
/-- **The closed part is cut out** by finitely many equations at each point. -/
theorem cutOut_loopClosed : LanglandsTheory.Kashiwara.CutOut (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k ⊗ Z)))
    {a | Set.range a.2.left ⊆ loopClosed Z ρ N}
    {a | Set.range a.2.left ⊆ (loopClosed Z ρ N)ᶜ} := by
  let Φ := ClassicalPrestack.ofFunctorMap
    ((Scheme.schemePoints (.of k)).map (fst (ρ.latticeAmbient N k) Z))
  have h := (LanglandsTheory.Kashiwara.cutOut_pointRange (X₀ := ρ.latticeAmbient N k)
    (ρ.latticeAmbient N k).hom (U := (closure (ρ.levelPoints N Set.univ))ᶜ)
      isClosed_closure.isOpen_compl).preimage Φ
  have e (C : Set (ρ.latticeAmbient N k).left) :
      {a | Set.range a.2.left ⊆ (fst _ Z).left ⁻¹' C} =
        Φ.obj ⁻¹' {a | Set.range a.2.left ⊆ C} :=
    Set.ext fun a => ⟨fun h => by rintro _ ⟨y, rfl⟩; exact h ⟨y, rfl⟩,
      fun h => by rintro _ ⟨y, rfl⟩; exact h ⟨y, rfl⟩⟩
  rw [compl_compl] at h
  exact (congrArg₂ (LanglandsTheory.Kashiwara.CutOut _) (e _) (e _)).mpr h

variable {ρ N} [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)

include hH P in
/-- **Points of the closed part come from pairs smooth locally.** -/
theorem IsLoopFamily.exists_eq_pairPoint (h : IsLoopFamily π c) {R : CommAlgCat.{u} k}
    (hR : _root_.IsReduced R) (w : testScheme R ⟶ ρ.latticeAmbient N k ⊗ Z)
    (hw : Set.range w.left ⊆ loopClosed Z ρ N) (p : PrimeSpectrum R) :
    ∃ (b : (c.levelPart ρ N).obj) (m : R ⟶ W.p.obj b.obj),
      testHom m ≫ w = pairPoint (valueAt π b.obj) b.property ∧ m.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap m.hom.toRingHom) := by
  let z : testScheme R ⟶ ρ.latticeAmbient N k := w ≫ fst _ _
  have hz : Set.range z.left ⊆ closure (ρ.levelPoints N Set.univ) := by
    rintro _ ⟨q, rfl⟩
    exact hw ⟨q, rfl⟩
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_point hH P (Over.w z) hz p
  let S := CommAlgCat.of k (Localization.Away f)
  let i : R ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    exact hf
  have hc₀ : IsLoopClass ρ N (loopTorsorClass k H S g) := ⟨g, hg, rfl⟩
  obtain ⟨b, φ, hφ, ⟨r, rfl⟩, hb, hb'⟩ := h.exists_smooth (R := S) (testHom i ≫ w ≫ snd _ _) g q
    (inferInstanceAs (_root_.IsReduced (Localization.Away f)))
  have hc : c.level ρ N b := (congrArg (IsLoopClass ρ N) hb').mp (hc₀.map φ)
  have hw : testHom i ≫ w = pairPoint (testHom i ≫ w ≫ snd _ _) hc₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine Eq.trans ?_ (lift_fst _ _).symm
      rw [Category.assoc]
      exact Over.OverMorphism.ext (e.symm.trans (classWindow_left hc₀ hg rfl).symm)
    · refine Eq.trans ?_ (lift_snd _ _).symm
      rw [Category.assoc]
  refine ⟨⟨b, hc⟩, i ≫ φ, ?_, (RingHom.smooth_algebraMap.2
    (inferInstanceAs (Algebra.Smooth R (Localization.Away f)))).comp hφ, r, rfl⟩
  rw [PuncturedDiscData.testHom_comp, Category.assoc, hw]
  exact (map_pairPoint_eq_iff _ _ _ _ φ).2 ⟨hb, hb'⟩

include hH P in
/-- **The points of level `N` cover the closed part of the product.** -/
theorem IsLoopFamily.coversLocus (h : IsLoopFamily π c) (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] :
    CoversLocus (loopWindow π c ρ N) {a | Set.range a.2.left ⊆ loopClosed Z ρ N} where
  mem b _ := by
    obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
    obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer (PointFibre.ratPoint x)
    rintro _ ⟨q, rfl⟩
    refine OpenWindow.range_classWindow_subset hH ht b.property ⟨q, ?_⟩
    exact (congrArg (fun f => f.left q) (lift_fst (classWindow b.property)
      (valueAt π b.obj))).symm
  exists_smooth a ha hR p := by
    obtain ⟨b, m, hm, hs, hp⟩ := h.exists_eq_pairPoint hH P hR a.2 ha p
    exact ⟨b, ⟨m, hm⟩, hs, hp⟩

end SatakeTheory.MainEquivalence

end
