import Canon.Lemmas.DerivedGeometry.IndProper.ProjectiveLineCover
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# Families of completed lines

The points of a prestack with an element of a functor form a family over it.  A completed line is a
functor with two affine lines that cover it and meet in the pairs of inverse elements.  In a family
of completed lines the sections with a coordinate in one of the affine lines are cut out, and each
affine line is the complement of the point at infinity.

## Main definitions

* `SatakeTheory.MainEquivalence.timesFunctor`: points with an element of a functor.
* `SatakeTheory.MainEquivalence.CompletedLine`, `SatakeTheory.MainEquivalence.unionLine`: completed
  lines.

## Main results

* `SatakeTheory.MainEquivalence.CompletedLine.cutOut_atSection`,
  `SatakeTheory.MainEquivalence.CompletedLine.coversLocus_lineSection`: sections.
* `SatakeTheory.MainEquivalence.CompletedLine.coversLocus_chart`: the complement of infinity.
-/

universe u

open CategoryTheory LanglandsTheory.Kashiwara DerivedGeometry.ClassicalPrestack
open DerivedGeometry (ClassicalPrestack LineCover.chartImage)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- The points of a prestack with an element of a functor at their algebra. -/
abbrev timesFunctor (X : ClassicalPrestack k) (Φ : CommAlgCat.{u} k ⥤ Type u) :
    ClassicalPrestack k :=
  elementsPrestack X (X.p ⋙ Φ)

variable {X Y : ClassicalPrestack k} {Φ Ψ : CommAlgCat.{u} k ⥤ Type u}

variable (X Φ) in
/-- The projection to the points. -/
abbrev timesFunctorProj : (timesFunctor X Φ).toBasedCategory ⥤ᵇ X.toBasedCategory :=
  elementsProj X (X.p ⋙ Φ)

variable (X) in
/-- A map of functors, over the same points. -/
def timesFunctorIncl (j : Φ ⟶ Ψ) :
    (timesFunctor X Φ).toBasedCategory ⥤ᵇ (timesFunctor X Ψ).toBasedCategory where
  toFunctor := CategoryOfElements.map (Functor.whiskerLeft X.p j)
  w := rfl

variable (Φ) in
/-- A map of points, with the same elements. -/
def timesFunctorMap (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    (timesFunctor X Φ).toBasedCategory ⥤ᵇ (timesFunctor Y Φ).toBasedCategory where
  toFunctor := CategoryOfElements.map (Functor.isoWhiskerRight (eqToIso f.w) Φ).inv ⋙
    InfinityCat.elementsBaseMap f.toFunctor (Y.p ⋙ Φ)
  w := congrArg (CategoryOfElements.π (X.p ⋙ Φ) ⋙ ·) f.w

/-- Lines over a base change. -/
theorem isPullback_timesFunctorMap (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (Φ) :
    IsPullback (pointsMap (timesFunctorMap Φ f)) (pointsMap (timesFunctorProj X Φ))
      (pointsMap (timesFunctorProj Y Φ)) (pointsMap f) :=
  isPullback_nerveMap_elementsMap (T := f.toFunctor) (F := Y.p ⋙ Φ)
    (Functor.isoWhiskerRight (eqToIso f.w) Φ).symm

/-- Functors to elements are equal when they are so on objects and after projection. -/
theorem elements_functor_ext {C D : Type*} [Category* C] [Category* D] {P : D ⥤ Type*}
    {F G : C ⥤ P.Elements} (h : F ⋙ CategoryOfElements.π P = G ⋙ CategoryOfElements.π P)
    (hobj : ∀ y, F.obj y = G.obj y) : F = G :=
  CategoryTheory.Functor.ext hobj fun a b f => (CategoryOfElements.π P).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom h f)

/-- Maps of functors commute with maps of points. -/
theorem timesFunctorIncl_comp_map (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (j : Φ ⟶ Ψ) :
    (timesFunctorIncl X j).toFunctor ⋙ (timesFunctorMap Ψ f).toFunctor =
      (timesFunctorMap Φ f).toFunctor ⋙ (timesFunctorIncl Y j).toFunctor :=
  elements_functor_ext rfl fun z => by
    have h := NatTrans.naturality_apply j ((eqToIso f.w).inv.app z.1) z.2
    exact congrArg (Sigma.mk (f.obj z.1)) h.symm

/-- Families of lines and their completions over a base change. -/
theorem isPullback_timesFunctorIncl (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (j : Φ ⟶ Ψ) :
    IsPullback (pointsMap (timesFunctorMap Φ f)) (pointsMap (timesFunctorIncl X j))
      (pointsMap (timesFunctorIncl Y j)) (pointsMap (timesFunctorMap Ψ f)) :=
  IsPullback.of_bot (h₃₁ := pointsMap f) (isPullback_timesFunctorMap f Φ)
    (congrArg nerveMap (timesFunctorIncl_comp_map f j)).symm (isPullback_timesFunctorMap f Ψ)

variable (k) in
/-- A projective line, as a functor with two affine lines that meet in the pairs of inverse
elements. -/
structure CompletedLine where
  /-- The functor of points. -/
  points : CommAlgCat.{u} k ⥤ Type u
  /-- The two affine lines. -/
  chart (i : Fin 2) : forget (CommAlgCat.{u} k) ⟶ points
  injective_chart (i : Fin 2) (R : CommAlgCat.{u} k) : Function.Injective ((chart i).app R)
  exists_chart (R : CommAlgCat.{u} k) (x : points.obj R) : ∃ i s, (chart i).app R s = x
  chart_eq_iff {R : CommAlgCat.{u} k} {s t : R} :
    (chart 0).app R s = (chart 1).app R t ↔ s * t = 1

/-- Commuting squares of functors at an element. -/
theorem square_apply {C : Type*} [Category* C] {F G H K : C ⥤ Type u} {a : F ⟶ G} {b : F ⟶ H}
    {c : G ⟶ K} {d : H ⟶ K} (h : a ≫ c = b ≫ d) {R : C} (x : F.obj R) :
    c.app R (a.app R x) = d.app R (b.app R x) := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app h R) x
  simpa using this

variable (k) in
/-- The union of the two affine lines in the projective line. -/
def unionLine : CompletedLine k where
  points := (⨆ j, LineCover.chartImage k j).toFunctor
  chart := DerivedGeometry.LineCover.toUnion k
  injective_chart := DerivedGeometry.LineCover.injective_toUnion k
  exists_chart R x := by
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1
      ((congrArg (fun S => x.1 ∈ S) (Subfunctor.iSup_obj _ R)).mp x.2)
    exact ⟨i, t, Subtype.ext ht⟩
  chart_eq_iff {R s t} := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨⟨p, hp⟩, rfl, rfl⟩ := DerivedGeometry.LineCover.exists_unitPoints k h
      exact Ring.mul_inverse_cancel _ hp
    · have hs : IsUnit s := IsUnit.of_mul_eq_one _ h
      have ht : Ring.inverse s = t := by
        rw [← hs.mul_right_inj, Ring.mul_inverse_cancel _ hs, h]
      subst ht
      exact square_apply (DerivedGeometry.LineCover.toUnion_square k) (R := R)
        (⟨s, hs⟩ : (DerivedGeometry.LineCover.unitPoints k).toFunctor.obj R)

namespace CompletedLine

variable (L : CompletedLine k)

variable {L} in
/-- The two affine lines meet in the pairs of inverse elements. -/
theorem chart_eq_chart_iff {i j : Fin 2} (h : i ≠ j) {R : CommAlgCat.{u} k} {s t : R} :
    (L.chart i).app R s = (L.chart j).app R t ↔ s * t = 1 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · exact L.chart_eq_iff
  · exact eq_comm.trans (L.chart_eq_iff.trans (mul_comm s t ▸ Iff.rfl))
  · exact absurd rfl h

/-- The section of the family of completed lines with a function as coordinate in one of the two
affine lines. -/
def lineSection (i : Fin 2) (t : (X.p ⋙ forget (CommAlgCat.{u} k)).sections) :
    X.toBasedCategory ⥤ᵇ (timesFunctor X L.points).toBasedCategory where
  obj x := ⟨x, (L.chart i).app _ (t.1 x)⟩
  map {x y} f := ⟨f, (NatTrans.naturality_apply (L.chart i) (X.p.map f) (t.1 x)).symm.trans
    (congrArg ((L.chart i).app _) (t.2 f))⟩
  w := rfl

/-- The points of such a section. -/
def atSection (i : Fin 2) (t : (X.p ⋙ forget (CommAlgCat.{u} k)).sections) :
    Set (timesFunctor X L.points).obj :=
  {z | z.2 = (L.chart i).app _ (t.1 z.1)}

/-- **Sections are cut out.** -/
theorem cutOut_atSection (i : Fin 2) (t : (X.p ⋙ forget (CommAlgCat.{u} k)).sections) :
    CutOut (timesFunctor X L.points) (L.atSection i t) (avoiding _ (L.atSection i t)) := by
  refine cutOut_avoiding fun z => ?_
  obtain ⟨j, s, hs⟩ := L.exists_chart _ z.2
  have h₁ (b : (timesFunctor X L.points).obj) (φ : z ⟶ b) : b ∈ L.atSection i t ↔
      (L.chart j).app _ ((X.p.map φ.1).hom s) =
        (L.chart i).app _ ((X.p.map φ.1).hom (t.1 z.1)) :=
    Eq.congr (φ.2.symm.trans ((congrArg _ hs.symm).trans
      (NatTrans.naturality_apply (L.chart j) (X.p.map φ.1) s).symm))
        (congrArg ((L.chart i).app _) (t.2 φ.1).symm)
  have key {a : X.p.obj z.1} (h : ∀ (b : (timesFunctor X L.points).obj) (φ : z ⟶ b),
      b ∈ L.atSection i t ↔ (X.p.map φ.1).hom a = 0) : ∃ u : Finset (X.p.obj z.1),
        ∀ (b : (timesFunctor X L.points).obj) (φ : z ⟶ b),
          b ∈ L.atSection i t ↔ ∀ x ∈ u, (X.p.map φ.1).hom x = 0 :=
    ⟨{a}, fun b φ => (h b φ).trans
      ⟨fun h x hx => Finset.mem_singleton.1 hx ▸ h, fun h => h a (Finset.mem_singleton_self a)⟩⟩
  by_cases h : i = j
  · subst h
    refine key (a := s - t.1 z.1) fun b φ => ?_
    rw [h₁, (L.injective_chart i _).eq_iff, map_sub, sub_eq_zero]
  · refine key (a := s * t.1 z.1 - 1) fun b φ => ?_
    rw [h₁, chart_eq_chart_iff (Ne.symm h), map_sub, map_mul, map_one, sub_eq_zero]

omit L in
/-- Maps over the identity of an algebra are smooth and reach all primes. -/
theorem exists_smooth_of_elements {P : X.obj ⥤ Type u} {Φ : Y.toBasedCategory ⥤ᵇ
    (elementsPrestack X P).toBasedCategory} {a : (elementsPrestack X P).obj} {b : Y.obj}
    (h : Φ.obj b = a) (p : PrimeSpectrum ((elementsPrestack X P).p.obj a)) :
    ∃ (b : Y.obj) (m : a ⟶ Φ.obj b), ((elementsPrestack X P).p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((elementsPrestack X P).p.map m).hom.toRingHom) := by
  subst h
  have h : (elementsPrestack X P).p.map (𝟙 (Φ.obj b)) = 𝟙 _ := (elementsPrestack X P).p.map_id _
  exact ⟨b, 𝟙 _, h.symm ▸ ⟨RingHom.Smooth.id _, p, rfl⟩⟩

/-- A section covers its points. -/
theorem coversLocus_lineSection (i : Fin 2) (t : (X.p ⋙ forget (CommAlgCat.{u} k)).sections) :
    CoversLocus (L.lineSection i t) (L.atSection i t) where
  mem _ _ := rfl
  exists_smooth a ha _ p :=
    exists_smooth_of_elements (b := a.1) (congrArg (Sigma.mk a.1) (Eq.symm ha)) p

/-- Maps between the points of a section are those of the base. -/
theorem bijective_lineSection_map (i : Fin 2) (t : (X.p ⋙ forget (CommAlgCat.{u} k)).sections)
    (x y : X.obj) : Function.Bijective ((L.lineSection i t).map : (x ⟶ y) → _) :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun f => ⟨f.1, rfl⟩⟩

/-- The zero function. -/
def zeroSection (X : ClassicalPrestack k) : (X.p ⋙ forget (CommAlgCat.{u} k)).sections :=
  ⟨fun x => (0 : X.p.obj x), fun f => map_zero (X.p.map f).hom⟩

omit L in
/-- A function that is not invertible vanishes at a point over a non-zero algebra. -/
theorem exists_hom_map_eq_zero (x : X.obj) {s : X.p.obj x} (hs : ¬ IsUnit s) :
    ∃ (y : X.obj) (f : x ⟶ y), Nontrivial (X.p.obj y) ∧ (X.p.map f).hom s = 0 := by
  obtain ⟨m, hm, hsm⟩ := exists_max_ideal_of_mem_nonunits hs
  let π : X.p.obj x ⟶ CommAlgCat.of k ((X.p.obj x : Type u) ⧸ m) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  obtain ⟨y, f, hf⟩ := X.exists_lift x π
  have hy : X.p.obj y = _ := IsHomLift.codomain_eq X.p π f
  have : Nontrivial ((X.p.obj x : Type u) ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  refine ⟨y, f, by rw [hy]; infer_instance, ?_⟩
  rw [IsHomLift.fac' X.p π f, eqToHom_refl, Category.id_comp]
  exact (congrArg (eqToHom hy.symm).hom (Ideal.Quotient.eq_zero_iff_mem.2 hsm)).trans (map_zero _)

/-- The coordinate of the image of a point of an affine line. -/
theorem snd_eq_of_hom {i : Fin 2} {z w : (timesFunctor X L.points).obj} (f : z ⟶ w)
    {s : X.p.obj z.1} (hs : z.2 = (L.chart i).app _ s) :
    w.2 = (L.chart i).app _ ((X.p.map f.1).hom s) :=
  f.2.symm.trans ((congrArg _ hs).trans
    (NatTrans.naturality_apply (L.chart i) (X.p.map f.1) s).symm)

/-- The points that avoid infinity are those of an affine line. -/
theorem exists_chart_obj_eq {i j : Fin 2} (h : i ≠ j) {z : (timesFunctor X L.points).obj}
    (hz : z ∈ avoiding _ (L.atSection (X := X) j (zeroSection X))) :
    ∃ b, (timesFunctorIncl X (L.chart i)).obj b = z := by
  obtain ⟨l, s, hs⟩ := L.exists_chart _ z.2
  by_cases hl : l = i
  · subst hl
    exact ⟨⟨z.1, s⟩, congrArg (Sigma.mk z.1) hs⟩
  obtain rfl : l = j := by omega
  have hu : IsUnit s := by
    by_contra hu
    obtain ⟨w, f, hw, h0⟩ := exists_hom_map_eq_zero (X := timesFunctor X L.points) z hu
    exact hz w f hw ((L.snd_eq_of_hom f hs.symm).trans (congrArg _ h0))
  obtain ⟨t, ht⟩ := hu.exists_left_inv
  exact ⟨⟨z.1, t⟩, congrArg (Sigma.mk z.1) (((chart_eq_chart_iff h).2 ht).trans hs)⟩

/-- **An affine line is the complement of the point at infinity.** -/
theorem coversLocus_chart {i j : Fin 2} (h : i ≠ j) :
    CoversLocus (timesFunctorIncl X (L.chart i))
      (avoiding _ (L.atSection (X := X) j (zeroSection X))) where
  mem z _ w f hn hw := by
    have : Nontrivial (X.p.obj w.1) := hn
    have e := (chart_eq_chart_iff h).1 ((L.snd_eq_of_hom f rfl).symm.trans hw)
    exact zero_ne_one ((mul_zero _).symm.trans e)
  exists_smooth _ hz _ p := exists_smooth_of_elements (L.exists_chart_obj_eq h hz).choose_spec p

/-- Maps between the points of an affine line are those of the completed line. -/
theorem bijective_chart_map (i : Fin 2) (z w : (timesFunctor X (forget (CommAlgCat.{u} k))).obj) :
    Function.Bijective ((timesFunctorIncl X (L.chart i)).map : (z ⟶ w) → _) :=
  ⟨fun _ _ h => Subtype.ext (congrArg (fun φ => φ.1) h), fun f => ⟨⟨f.1, L.injective_chart i _
    ((L.snd_eq_of_hom f rfl).symm)⟩, rfl⟩⟩

end CompletedLine

end SatakeTheory.MainEquivalence
