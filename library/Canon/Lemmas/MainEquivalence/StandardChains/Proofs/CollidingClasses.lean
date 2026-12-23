import Canon.Lemmas.MainEquivalence.Hecke.ChainClasses
import Canon.Lemmas.MainEquivalence.Push.SectionOrders
import Canon.Lemmas.MainEquivalence.Separated.CocharacterPosition
import Canon.Lemmas.MainEquivalence.StandardChains.GluedMaps
import Canon.Lemmas.MainEquivalence.StandardChains.StepClasses

/-!
# The class of a glued modification where its points meet

Let a modification be glued by a cocharacter `κ` at its points.  Some of the points may be equal to
`z`, while the others do not meet `z`.  In a coordinate the equations of the first ones are the
variable times units on the disc at `z`, and those of the others are units.  So the modification has
at `z` the class of the loop `t^(nκ)`, where `n` is the number of the points equal to `z`.

## Main results

* `MainEquivalence.exists_openLaurent_map_eq`: the product of the equations in a coordinate.
* `MainEquivalence.hasCurveClass_of_frames`: the class of a modification from frames.
* `MainEquivalence.IsGluedBy.exists_hasCurveClass`: the class of a glued modification.
-/

noncomputable section

universe u

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open LanglandsStatement ClassicalLanglands LanglandsSpectral
open LanglandsTheory (cocharacterUnitPoint loopTranslation variableUnit)
open LanglandsTheory.ChainMoves
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)
open SatakeTheory SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open scoped MonObj PowerSeries LaurentSeries

namespace MainEquivalence

/-- Products of series that generate the ideal of the variable or everything. -/
theorem exists_prod_eq_X_pow_mul {R I : Type*} [CommRing R] [Fintype I] {P : I → Prop}
    {g : I → R⟦X⟧} (h : ∀ i, P i → Ideal.span {g i} = Ideal.span {PowerSeries.X})
    (h' : ∀ i, ¬ P i → Ideal.span {g i} = ⊤) :
    ∃ c : R⟦X⟧ˣ, ∏ i, g i = (PowerSeries.X : R⟦X⟧) ^ Nat.card {i // P i} * c := by
  classical
  have e : Ideal.span {∏ i, g i} = Ideal.span {PowerSeries.X ^ Nat.card {i // P i}} := by
    rw [← Ideal.prod_span_singleton, ← Ideal.span_singleton_pow, Nat.card_eq_fintype_card,
      Fintype.card_subtype, ← Finset.prod_const, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by
      split_ifs with hi
      exacts [h i hi, (h' i hi).trans Ideal.one_eq_top.symm]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (e.le (Ideal.mem_span_singleton_self _))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (e.ge (Ideal.mem_span_singleton_self _))
  have hcd : c * d = 1 := PowerSeries.X_pow_mul_cancel <| by rw [← mul_assoc, ← hc, ← hd, mul_one]
  exact ⟨⟨c, d, hcd, (mul_comm _ _).trans hcd⟩, hc⟩

/-- Let two torsors with a common part have sections on a disc. If a point `c` of the group on the
open part moves the one to the other, then they have the class of `c⁻¹`. -/
theorem hasRelativeClass_ofSection_inv {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {U W Y Z V : Over S} {P : SchemeTorsor G Y}
    {M : SchemeTorsor G V} {Q : SchemeTorsor G Z} {p : M.tot ⟶ P.tot} {q : M.tot ⟶ Q.tot}
    {y : W ⟶ Y} {v : U ⟶ V} {z : W ⟶ Z} {i : U ⟶ W} {f : W ⟶ P.tot} {t : U ⟶ M.tot}
    {r : W ⟶ Q.tot} {c : U ⟶ G} (hf : f ≫ P.proj = y) (ht : t ≫ M.proj = v) (hp : t ≫ p = i ≫ f)
    (hr : r ≫ Q.proj = z) (hq : lift (t ≫ q) c ≫ Q.act = i ≫ r) :
    HasRelativeClass p q y v z (TrivialisedTorsor.ofSection i c⁻¹).toClass := by
  refine ⟨f, t, .ofSection i c⁻¹, Q.ofPoint r hr, hf, ht, hp, ?_, rfl⟩
  have h : lift i c⁻¹ ≫ lift (fst W G ≫ r) (snd W G) ≫ Q.act = t ≫ q := by
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd, ← hq, ← Q.action.act_mul, mul_inv_cancel,
      Q.action.act_one_point]
  exact h.symm

section Discs

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type} [Fintype I] {R : CommAlgCat.{u} k}
  {x : ULift.{u} I → (testScheme R ⟶ X)} {z : testScheme R ⟶ X} {P : I → Prop}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The disc at one of several points is a part of the disc around them, also off the points if the
others do not meet it. -/
theorem exists_tupleDisc_pointDisc (hz : ∃ i, P i) (hP : ∀ i, P i → x ⟨i⟩ = z)
    (hP' : ∀ i, ¬ P i → LiesOffGraphs (fun _ : PUnit.{1} => z.left) (𝟙 _) (x ⟨i⟩).left) :
    ∃ (d : tupleDisc (x ∘ ULift.up) ∅ ⟶ pointDisc z)
      (d' : tupleDisc (x ∘ ULift.up) Set.univ ⟶ allPunctured (pointDisc z)),
      d.map = 𝟙 R ∧ d'.map = 𝟙 R := by
  have hid (p : testScheme R ⟶ X) : testHom (𝟙 R) ≫ p = p := by
    rw [PuncturedDiscData.testHom_id]
    exact Category.id_comp p
  have h (q) (hq : q ∈ (pointDisc z).points) : ∃ p ∈ (tupleDisc (x ∘ ULift.up) ∅).points,
      testHom (𝟙 R) ≫ p = q := by
    obtain ⟨i, hi⟩ := hz
    exact ⟨x ⟨i⟩, by simp, (hid _).trans ((hP i hi).trans (Finset.mem_singleton.1 hq).symm)⟩
  refine ⟨⟨𝟙 R, h, fun p hp => ?_⟩, ⟨𝟙 R, h, fun p hp => ?_⟩, rfl, rfl⟩
  · simp at hp
  · obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    rw [hid]
    by_cases hi : P i
    · exact .inl (Finset.mem_singleton.2 (hP i hi))
    · refine .inr fun t ⟨q, hq⟩ => ?_
      obtain rfl := (Finset.mem_singleton.1 hq).symm
      exact hP' i hi t PUnit.unit

omit [IsAlgClosed k] in
/-- These parts of the disc are compatible. -/
theorem functionsTestHom_tuplePuncture {d : tupleDisc (x ∘ ULift.up) ∅ ⟶ pointDisc z}
    {d' : tupleDisc (x ∘ ULift.up) Set.univ ⟶ allPunctured (pointDisc z)} (hd : d.map = 𝟙 R)
    (hd' : d'.map = 𝟙 R) : functionsTestHom X d' ≫ tuplePuncture (x ∘ ULift.up) =
      functionsTestHom X (puncture (pointDisc z)) ≫ functionsTestHom X d := by
  have h : (d ≫ puncture (pointDisc z)).map = 𝟙 R := (Category.comp_id d.map).trans hd
  have h₁ : functionsTestHom X d' ≫ tuplePuncture (x ∘ ULift.up) =
      functionsTestHom X (d ≫ puncture (pointDisc z)) :=
    ChainPoint.functionsTestHom_comp _ d' _ ((Category.id_comp _).trans (hd'.trans h.symm))
  have h₂ : functionsTestHom X (puncture (pointDisc z)) ≫ functionsTestHom X d =
      functionsTestHom X (d ≫ puncture (pointDisc z)) := ChainPoint.functionsTestHom_comp d _ _ rfl
  exact h₁.trans h₂.symm

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hD : IsDiscIn V (pointDisc z)) {f : I → functionsFunctor.obj (tupleDisc (x ∘ ULift.up) ∅)}
  (hf : IsDiscEquation x f) {d : tupleDisc (x ∘ ULift.up) ∅ ⟶ pointDisc z} (hd : d.map = 𝟙 R)

include hf hd in
/-- The ideal of a point in series at one of the points. -/
theorem comap_graphsIdeal_series (i : I) :
    (graphsIdeal fun _ : PUnit.{u + 1} => x ⟨i⟩).comap (seriesOn hV hs hD ≫ pointDiscι z).left =
      .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso (.of R⟦X⟧)).inv
        (openSeries hD hV hs ((functionsFunctor.map d).hom (f i)))}) := by
  have h₁ := (isDiscToCurve_tupleDiscToCurve x).functionsTestHom_comp d
  rw [Category.id_comp, hd] at h₁
  rw [← discToCurve_eq h₁ (isDiscToCurve_pointDiscι z), Over.comp_left, Over.comp_left,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hf i]
  exact (congrArg (Scheme.IdealSheafData.comap · _) (comap_ofIdealTop_span
    (CommRingCat.ofHom (functionsFunctor.map d).hom.toRingHom) (f i))).trans
      (comap_ofIdealTop_span (CommRingCat.ofHom (openSeries hD hV hs).toAlgHom.toRingHom) _)

include hf hd in
/-- **Equations of points as series at one of them**: those of this point generate the ideal of the
variable, and those of points apart from it are invertible. -/
theorem span_openSeries_map (i : I) :
    (x ⟨i⟩ = z → Ideal.span {openSeries hD hV hs ((functionsFunctor.map d).hom (f i))} =
      Ideal.span {PowerSeries.X}) ∧
    (LiesOffGraphs (fun _ : PUnit.{1} => z.left) (𝟙 _) (x ⟨i⟩).left →
      Ideal.span {openSeries hD hV hs ((functionsFunctor.map d).hom (f i))} = ⊤) := by
  have e (r : R⟦X⟧) : (Ideal.span {(Scheme.ΓSpecIso (.of R⟦X⟧)).inv r}).map
      (Scheme.ΓSpecIso (.of R⟦X⟧)).hom.hom = Ideal.span {r} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have : IsAffine (discOver k R).left := inferInstanceAs (IsAffine (Spec _))
  have h := congrArg (Ideal.map (Scheme.ΓSpecIso (.of R⟦X⟧)).hom.hom)
    ((congrArg (fun J => J.ideal ⟨⊤, isAffineOpen_top (Spec (.of R⟦X⟧))⟩)
      (comap_graphsIdeal_series hV hs hD hf hd i)).trans
        (Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _))
  rw [e] at h
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have h₁ := ideal_comap_seriesOn hV hs hD 1
    rw [pow_one, pow_one] at h₁
    rw [← h, hi, h₁, e]
  · rw [← h, Over.comp_left, Scheme.IdealSheafData.comap_comp,
      comap_graphsIdeal_eq_top fun _ => hi, Scheme.IdealSheafData.comap_top]
    exact Ideal.map_top _

include hf hd in
/-- **The product of equations of points** is the power of the coordinate at one of them with their
multiplicity there times a unit. -/
theorem exists_openLaurent_map_eq (hP : ∀ i, P i → x ⟨i⟩ = z)
    (hP' : ∀ i, ¬ P i → LiesOffGraphs (fun _ : PUnit.{1} => z.left) (𝟙 _) (x ⟨i⟩).left)
    {d' : tupleDisc (x ∘ ULift.up) Set.univ ⟶ allPunctured (pointDisc z)} (hd' : d'.map = 𝟙 R)
    {v : (functionsFunctor.obj (tupleDisc (x ∘ ULift.up) Set.univ) : Type u)ˣ}
    (hv : (offPoints (x ∘ ULift.up)).hom (∏ i, f i) = v) :
    ∃ c : R⟦X⟧ˣ, Units.map (openLaurent hD hV hs : _ →* R⸨X⸩)
        (Units.map (functionsFunctor.map d').hom.toRingHom.toMonoidHom v) =
      variableUnit R ^ Nat.card {i // P i} *
        Units.map (LaurentSeries.ofPowerSeriesAlgHom k R : _ →* R⸨X⸩) c := by
  obtain ⟨c, hc⟩ := exists_prod_eq_X_pow_mul
    (fun i hi => (span_openSeries_map hV hs hD hf hd i).1 (hP i hi))
    (fun i hi => (span_openSeries_map hV hs hD hf hd i).2 (hP' i hi))
  refine ⟨c, Units.ext ?_⟩
  have h₁ : (functionsFunctor.map d').hom v = (functionsFunctor.map (puncture (pointDisc z))).hom
      ((functionsFunctor.map d).hom (∏ i, f i)) :=
    (congrArg _ hv.symm).trans (map_map_functions ((Category.id_comp _).trans
      (hd'.trans ((Category.comp_id _).trans hd).symm)) _)
  refine (congrArg (openLaurent hD hV hs) h₁).trans ((openLaurent_puncture hD hV hs _).trans ?_)
  rw [map_prod, map_prod, hc, map_mul, map_pow]
  exact congrArg (· ^ _ * _) HahnSeries.ofPowerSeries_X

end Discs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ}

/-- The values of a cocharacter at powers. -/
theorem cocharacterUnitPoint_pow {R : Type u} [CommRing R] [Algebra k R] (u : Rˣ) (n : ℕ) :
    cocharacterUnitPoint T κ (u ^ n) = cocharacterUnitPoint T (n • κ) u := by
  rw [cocharacterUnitPoint_eq, cocharacterUnitPoint_eq]
  exact congrArg _ (MonoidHom.ext fun x => by simp [HopfAlgebra.cocharacterPoint, zpow_mul])

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {n r : ℕ}

/-- The trivial torsor with a point of the group on the punctured disc has the class of its loop. -/
theorem seriesClass_ofSection_inv {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {D : PuncturedDiscData X} (hD : IsDiscIn V D)
    (b : testScheme (functionsFunctor.obj (allPunctured D)) ⟶ hopfGroup k H) :
    seriesClass hV hs hD
      (TrivialisedTorsor.ofSection (functionsTestHom X (puncture D)) b⁻¹).toClass =
        loopTorsorClass k H D.algebra (pointMap (openLaurent hD hV hs).toAlgHom b) := by
  have h : loopSection k H D.algebra (pointMap (openLaurent hD hV hs).toAlgHom b)⁻¹ =
      seriesOff hV hs hD ≫ b⁻¹ := by
    rw [← map_inv]
    exact PointFibre.loopSection_pointMap _ _
  exact (TrivialisedTorsor.pullback_toClass_ofSection _ _ _ _).trans
    (congrArg (fun c => (TrivialisedTorsor.ofSection _ c).toClass) h.symm)

/-- **The class of a modification at one of its points**: frames of its bundles on the disc around
the points that a point `c` of the group moves to each other off the points give the class of
`c⁻¹`. -/
theorem hasCurveClass_of_frames {J : Type} [Fintype J]
    {C : HeckePoint X (hopfGroup k H) (ULift.{u} J)}
    {a : tupleDiscScheme (C.points ∘ ULift.up) ∅ ⟶ C.source.tot}
    {b : tupleDiscScheme (C.points ∘ ULift.up) ∅ ⟶ C.target.tot}
    {w : tupleDiscScheme (C.points ∘ ULift.up) Set.univ ⟶
      (C.source.pullback (graphsComplementι C.points)).tot}
    {c : tupleDiscScheme (C.points ∘ ULift.up) Set.univ ⟶ hopfGroup k H}
    (ha : a ≫ C.source.proj = tupleDiscToCurve C.points)
    (hb : b ≫ C.target.proj = tupleDiscToCurve C.points)
    (hw : w ≫ C.source.pullbackFst _ = tuplePuncture (C.points ∘ ULift.up) ≫ a)
    (h : (lift w c ≫ (C.source.pullback _).act) ≫ C.modification.hom.hom ≫
      C.target.pullbackFst _ = tuplePuncture (C.points ∘ ULift.up) ≫ b)
    {z : testScheme C.algebra ⟶ X} {d : tupleDisc (C.points ∘ ULift.up) ∅ ⟶ pointDisc z}
    {d' : tupleDisc (C.points ∘ ULift.up) Set.univ ⟶ allPunctured (pointDisc z)} (hd : d.map = 𝟙 _)
    (hd' : d'.map = 𝟙 _) : HasCurveClass C (x := z) (𝟙 _)
      (TrivialisedTorsor.ofSection _ (functionsTestHom X d' ≫ c)⁻¹).toClass := by
  have e := functionsTestHom_tuplePuncture hd hd'
  have h₁ : w ≫ (C.source.pullback _).proj = tuplePuncturedToCurve C.points := by
    refine graphsComplement.hom_ext ?_
    rw [Category.assoc, ← (C.source.isPullback_pullbackFst _).w, reassoc_of% hw, ha,
      tuplePuncturedToCurve_ι]
  have h₂ := (isDiscToCurve_tupleDiscToCurve C.points).functionsTestHom_comp d
  rw [Category.id_comp, hd] at h₂
  refine ⟨functionsTestHom X d ≫ tupleDiscToCurve C.points,
    functionsTestHom X d' ≫ tuplePuncturedToCurve C.points, h₂, ?_,
    hasRelativeClass_ofSection_inv (f := functionsTestHom X d ≫ a) (t := functionsTestHom X d' ≫ w)
      (r := functionsTestHom X d ≫ b) ?_ ?_ ?_ ?_ ?_⟩
  · rw [Category.assoc, tuplePuncturedToCurve_ι, reassoc_of% e]
  · rw [Category.assoc, ha]
  · rw [Category.assoc, h₁]
  · rw [Category.assoc, hw, reassoc_of% e]
  · rw [Category.assoc, hb]
  · let m := (SchemeTorsor.MapOver.ofIso C.modification).comp (.ofPullback C.target _)
    have h₃ := SatakeTheory.Tori.lift_act_mapOver m (functionsTestHom X d' ≫ w)
      (functionsTestHom X d' ≫ c)
    refine h₃.trans ?_
    rw [← comp_lift, Category.assoc, Category.assoc]
    refine (congrArg (functionsTestHom X d' ≫ ·) ((Category.assoc _ _ _).symm.trans h)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) e).trans (Category.assoc _ _ _))

/-- **The class of a glued modification** at a point where `n` of its points meet is that of the
loop `t^(nκ)`. -/
theorem IsGluedBy.exists_hasCurveClass {C : HeckePoint X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))}
    (h : IsGluedBy T κ C) {q : Fin (n + 1) → Fin (r + 1)}
    {p : ULift.{u} (Fin (r + 1)) → (testScheme C.algebra ⟶ X)} (hp : AreApart p)
    (hl : ∀ i, C.points ⟨i⟩ = p ⟨q i⟩) {j : Fin (r + 1)} (hq : j ∈ Set.range q) {V : X.left.Opens}
    {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    (hj : ⊤ ≤ (p ⟨j⟩).left ⁻¹ᵁ V) :
    ∃ c : PointClass (hopfGroup k H) (p ⟨j⟩), HasCurveClass C (𝟙 _) c ∧
      seriesClass hV hs (isDiscIn_pointDisc hj) c =
        loopTorsorClass k H _ (loopTranslation T (Nat.card {i // q i = j} • κ) _) := by
  obtain ⟨f, v, a, b, w, hf, hv, ha, hb, hw, h⟩ := h
  have hD := isDiscIn_pointDisc hj
  have h₁ (i) (hi : q i = j) : C.points ⟨i⟩ = p ⟨j⟩ := (hl i).trans (congrArg (fun j => p ⟨j⟩) hi)
  have h₂ (i) (hi : ¬ q i = j) :
      LiesOffGraphs (fun _ : PUnit.{1} => (p ⟨j⟩).left) (𝟙 _) (C.points ⟨i⟩).left :=
    hl i ▸ hp fun e => hi (congrArg ULift.down e).symm
  obtain ⟨d, d', hd, hd'⟩ := exists_tupleDisc_pointDisc (x := C.points) hq h₁ h₂
  obtain ⟨c, hc⟩ := exists_openLaurent_map_eq hV hs hD hf hd h₁ h₂ hd' hv
  have e := (congrArg (pointMap (openLaurent hD hV hs).toAlgHom)
    (LanglandsTheory.cocharacterPoint_comp κ v (functionsFunctor.map d'))).trans
      ((pointMap_toAlgHom _ _).trans
        ((LanglandsTheory.testPointsEquiv_cocharacterPoint T (openLaurent hD hV hs) κ _).trans
          ((congrArg (cocharacterUnitPoint T κ) hc).trans ((cocharacterUnitPoint_mul T κ _ _).trans
            (congrArg₂ (· * ·) (cocharacterUnitPoint_pow _ _)
              (LanglandsTheory.pointsMap_cocharacterUnitPoint T κ _ c).symm)))))
  exact ⟨_, hasCurveClass_of_frames ha hb hw h hd hd', (seriesClass_ofSection_inv hV hs hD _).trans
    ((congrArg (loopTorsorClass k H C.algebra) e).trans (loopTorsorClass_mul k H _ _ _))⟩

end MainEquivalence

end
