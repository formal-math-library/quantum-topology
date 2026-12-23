import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedSlice

/-!
# Sections of bundles on discs of series

The disc of a moving point of a curve is that of series in a coordinate.  So a frame of a bundle
there gives sections of all bundles on discs at this point that map to it.

## Main results

* `SatakeTheory.HeckeSlices.openSeries_comp_discToCurve`: the disc of series in the curve.
* `SatakeTheory.HeckeSlices.exists_section_of_series`: the sections.
* `SatakeTheory.HeckeSlices.exists_section_of_loopTorsorClass`: the section of a bundle with the class
  of a loop.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
  LanglandsStatement.PuncturedDiscData SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow
open scoped PowerSeries

namespace SatakeTheory.HeckeSlices

section Series

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {D : PuncturedDiscData X} (hD : IsDiscIn V D) {q : testScheme D.algebra ⟶ X}
  (hq : ⊤ ≤ q.left ⁻¹ᵁ V) (h : hD.point = q)

include h in
/-- The disc of series as a point of the curve. -/
theorem openSeries_discCurvePoint :
    algHomEquivSpec (openSeries hD hV hs).toAlgHom ≫ discCurvePoint D =
      CoarseFunctor.discPoint hq hV hs := by
  subst h
  have hp : ⊤ ≤ (algHomEquivSpec (openSeries hD hV hs).toAlgHom ≫ discCurvePoint D).left ⁻¹ᵁ V :=
    fun p _ => le_preimage_discCurvePoint hD.le_preimage
      (trivial : (algHomEquivSpec (openSeries hD hV hs).toAlgHom).left p ∈
        (⊤ : (testScheme (functionsFunctor.obj D)).left.Opens))
  have hval (a) : openSeries hD hV hs (curveValue (discCurvePoint D)
      (le_preimage_discCurvePoint hD.le_preimage) a) =
        curveValue (R := CommAlgCat.of k (D.algebra : Type u)⟦X⟧) _ hp a :=
    map_curveValue (φ := CommAlgCat.ofHom (openSeries hD hV hs).toAlgHom) rfl _ hp a
  have hs' := openSeries_openCoordinate hD hV hs
  rw [openCoordinate, map_sub, openSeries_baseHom, hval, sub_eq_iff_eq_add'] at hs'
  have := isHausdorff_comap_constantCoeff (A := D.algebra) (J := ⊥) ⟨1, by simp⟩
  refine eq_of_isCoordinate (T := CommAlgCat.of k (D.algebra : Type u)⟦X⟧) hV hs hp
    (le_preimage_discPoint hq hV hs) (hs'.trans (curveValue_discPoint_coordinate hq hV hs).symm)
      ((⊥ : Ideal D.algebra).comap PowerSeries.constantCoeff) fun a => ?_
  have h := curveValue_sub_mem hD.card_points hD.point_mem hV hD.le_preimage_point
    (le_preimage_discCurvePoint hD.le_preimage) a
  rw [span_openCoordinate hD hV hs, Ideal.mem_span_singleton] at h
  have h1 := map_dvd (openSeries hD hV hs) h
  rw [openSeries_openCoordinate, map_sub, openSeries_baseHom, hval, PowerSeries.X_dvd_iff, map_sub,
    PowerSeries.constantCoeff_C] at h1
  rw [Ideal.mem_comap, Ideal.mem_bot, map_sub, constantCoeff_curveValue_discPoint]
  exact h1

/-- A map from a disc to the curve through the whole disc. -/
theorem discToCurve_eq_restrictFunctions {D : PuncturedDiscData X} {R : CommAlgCat.{u} k}
    {φ : R ⟶ D.algebra} {b : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme R}
    (hb : IsDiscToCurve D φ b) :
    b = (algHomEquivSpec (PointFibre.restrictFunctions D) ≫
      discι (PointFibre.pointTuple D)) ≫ X ◁ testHom φ := by
  obtain ⟨i, hi, rfl⟩ := LanglandsSpectral.exists_eq_toDisc_comp hb
  obtain rfl := hi.unique (isDiscInclusion_discInclusion (PointFibre.pointTuple D))
  exact congrArg (· ≫ _) (PointFibre.algHomEquivSpec_restrictFunctions_comp D).symm

include h in
/-- The inclusion of the disc of series. -/
theorem openSeries_discι :
    algHomEquivSpec (openSeries hD hV hs).toAlgHom ≫
        algHomEquivSpec (PointFibre.restrictFunctions D) ≫ discι (PointFibre.pointTuple D) =
      seriesDisc hV hs hq := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ ((openSeries_discCurvePoint hV hs hD hq h).trans
      (pointCover_discι_fst hq hV hs).symm)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    have hb := discToCurve_eq_restrictFunctions (exists_isDiscToCurve D).choose_spec
    refine Eq.trans ?_ (congrArg (· ≫ fst X (testScheme D.algebra)) hb).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (whiskerLeft_fst _ _).symm
  · refine Eq.trans ?_ (pointCover_discι_snd hq hV hs).symm
    have h₁ : discι (PointFibre.pointTuple D) ≫ snd X (testScheme D.algebra) =
        algHomEquivSpec (IsScalarTower.toAlgHom k D.algebra
          (discRing (PointFibre.pointTuple D))) :=
      Over.OverMorphism.ext (SpecMap_discParamMap
        (discInclusion (PointFibre.pointTuple D))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) h₁))).trans ((congrArg (_ ≫ ·) (algHomEquivSpec_comp _ _).symm).trans
        ((algHomEquivSpec_comp _ _).symm.trans
          (congrArg algHomEquivSpec (AlgHom.ext fun c => ?_)))))
    refine Eq.trans (congrArg (openSeries hD hV hs) ?_) (openSeries_baseHom hD hV hs c)
    refine (PointFibre.restrictFunctions_apply D _).trans ?_
    exact (RingHom.congr_fun (LanglandsSpectral.baseHom_eq
      (isDiscInclusion_discInclusion (PointFibre.pointTuple D))) c).symm

include h in
/-- **The disc of series in the curve.** -/
theorem openSeries_comp_discToCurve {R : CommAlgCat.{u} k} {φ : R ⟶ D.algebra}
    {b : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme R} (hb : IsDiscToCurve D φ b) :
    algHomEquivSpec (openSeries hD hV hs).toAlgHom ≫ b =
      seriesDisc hV hs hq ≫ X ◁ testHom φ := by
  rw [discToCurve_eq_restrictFunctions hb]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (openSeries_discι hV hs hD hq h))

omit hq h in
/-- **A section of a bundle on the disc at a moving point** gives one of each bundle on a disc at
this point that maps to it. -/
theorem exists_section_of_series {R : CommAlgCat.{u} k} {φ : R ⟶ D.algebra} {q : specOver R ⟶ X}
    (hq : ⊤ ≤ q.left ⁻¹ᵁ V) (h : testHom φ ≫ q = hD.point) {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] {N : SchemeTorsor G (testScheme (functionsFunctor.obj D))}
    {P : SchemeTorsor G (X ⊗ specOver R)}
    {b : testScheme (functionsFunctor.obj D) ⟶ X ⊗ specOver R} (T : MapOver b N P)
    (hb : IsDiscToCurve D φ b) {s' : discOver k R ⟶ P.tot}
    (hs' : s' ≫ P.proj = seriesDisc hV hs hq) :
    ∃ t : testScheme (functionsFunctor.obj D) ⟶ N.tot, t ≫ N.proj = 𝟙 _ ∧
      algHomEquivSpec (openSeries hD hV hs).toAlgHom ≫ t ≫ T.hom = discOverMap φ ≫ s' := by
  let i : discOver k D.algebra ⟶ testScheme (functionsFunctor.obj D) :=
    algHomEquivSpec (openSeries hD hV hs).toAlgHom
  have : IsIso i := PointFibre.isIso_algHomEquivSpec (openSeries hD hV hs)
  have hi : i ≫ b = discOverMap φ ≫ seriesDisc hV hs hq :=
    (openSeries_comp_discToCurve hV hs hD hD.le_preimage_point rfl hb).trans
      (seriesDisc_comp hV hs hq hD.le_preimage_point φ h)
  refine ⟨T.isPullback.lift (inv i ≫ discOverMap φ ≫ s') (𝟙 _) ?_, IsPullback.lift_snd _ _ _ _,
    (congrArg (i ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans (IsIso.hom_inv_id_assoc _ _)⟩
  rw [Category.assoc, Category.assoc, hs', ← hi, IsIso.inv_hom_id_assoc, Category.id_comp]

end Series

section Classes

open scoped MonObj

/-- A trivialised torsor with the class of a point of the group has a section that the point moves
to the trivialisation. -/
theorem exists_section_of_toClass {B : Scheme.{u}} {G U Y : Over B} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {j : U ⟶ Y} {a : TrivialisedTorsor G j} {c : U ⟶ G}
    (h : (TrivialisedTorsor.ofSection j c).toClass = a.toClass) :
    ∃ s : Y ⟶ a.torsor.tot, s ≫ a.torsor.proj = 𝟙 Y ∧
      lift (j ≫ s) c ≫ a.torsor.act = a.triv := by
  obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 h
  let u : Y ⟶ (SchemeTorsor.trivial G Y).tot := lift (𝟙 Y) 1
  have hu : lift (j ≫ u) c ≫ (SchemeTorsor.trivial G Y).act = lift j c := by
    have h : lift (j ≫ lift (𝟙 Y) 1) c ≫
        lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) =
          lift j c := by
      rw [comp_lift, MonObj.comp_mul]
      simp
    exact h
  refine ⟨u ≫ e.hom.hom, (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) e.hom.hom_proj).trans
    (lift_fst _ _)), ?_⟩
  refine Eq.trans ?_ ((congrArg (· ≫ e.hom.hom) hu).trans he)
  refine Eq.trans ?_ (act_lift_mapOver (MapOver.ofIso e) (j ≫ u) c).symm
  exact congrArg (fun z => lift z c ≫ a.torsor.act) (Category.assoc _ _ _).symm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {A : CommAlgCat.{u} k}

/-- **A torsor with the class of a loop** has a section on the disc that the inverse loop moves to
the trivialisation. -/
theorem exists_section_of_loopTorsorClass {Y : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor (hopfGroup k H) Y} {d : discOver k A ⟶ Y} {t : puncturedDiscOver k A ⟶ Q.tot}
    {ht : t ≫ Q.proj = puncturedDiscInclusion k A ≫ d} {g : LoopGroup k H A}
    (h : loopTorsorClass k H A g = (onDisc Q d t ht).toClass) :
    ∃ s : discOver k A ⟶ Q.tot, s ≫ Q.proj = d ∧
      lift (puncturedDiscInclusion k A ≫ s) (loopSection k H A g⁻¹) ≫ Q.act = t := by
  obtain ⟨s, hs, hst⟩ := exists_section_of_toClass h
  refine ⟨s ≫ Q.pullbackFst d, ?_, ?_⟩
  · rw [Category.assoc, (Q.isPullback_pullbackFst d).w, ← Category.assoc, hs, Category.id_comp]
  · refine Eq.trans ?_ ((congrArg (· ≫ Q.pullbackFst d) hst).trans (IsPullback.lift_fst _ _ _ _))
    refine Eq.trans ?_ (act_lift_mapOver (MapOver.ofPullback Q d) _ _).symm
    exact congrArg (fun z => lift z _ ≫ Q.act) (Category.assoc _ _ _).symm

end Classes

end SatakeTheory.HeckeSlices

end
