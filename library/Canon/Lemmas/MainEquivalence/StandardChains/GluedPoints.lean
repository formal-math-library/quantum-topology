import Canon.Lemmas.LanglandsTheory.CartanPosition.Position
import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint
import Canon.Lemmas.LanglandsTheory.UnitLocus.Position
import Canon.Lemmas.MainEquivalence.LeviDatum.InnerMaps
import Canon.Lemmas.MainEquivalence.StandardChains.GluedSteps

/-!
# Gluing by a cocharacter at points of the bundles

The inverse image of a modification is glued by a cocharacter at its points if, on the disc around
them, points of the two bundles go to each other up to the value of the cocharacter.  Another point
of the group that normalises the torus changes the cocharacter to a conjugate one.

## Main results

* `MainEquivalence.isGluedBy_of_points`: modifications that take points to points.
* `MainEquivalence.isGluedBy_of_moved_points`: conjugate cocharacters.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement HopfAlgebra
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)

namespace MainEquivalence

section Conjugates

open LanglandsTheory DerivedGeometry LanglandsStatement PositiveGradedBialgebra
open scoped MonObj

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}

/-- **A point that normalises the torus** moves the values of its cocharacters. -/
theorem exists_mul_cocharacterPoint_eq {g : H →ₐ[k] k} {w : Λ →+ Λ}
    (hg : T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k w).comp T.torus) (κ : Λ →+ ℤ) (R : CommAlgCat.{u} k) :
    ∃ a : testScheme R ⟶ hopfGroup k H, ∀ {R' : CommAlgCat.{u} k} (φ : R ⟶ R')
      (v : (R' : Type u)ˣ), (testHom φ ≫ a) * cocharacterPoint T (κ.comp w) v =
        cocharacterPoint T κ v * (testHom φ ≫ a) := by
  let e (S : CommAlgCat.{u} k) : (testScheme S ⟶ hopfGroup k H) ≃* Points k H S :=
    testPointsEquiv AlgEquiv.refl
  refine ⟨(e R).symm (constantPoint R g)⁻¹, fun {R'} φ v => (e R').injective ?_⟩
  have h₁ : e R' (testHom φ ≫ (e R).symm (constantPoint R g)⁻¹) = (constantPoint R' g)⁻¹ := by
    refine (testPointsEquiv_comp (φ := AlgEquiv.refl) (ψ := AlgEquiv.refl) (g := φ.hom)
      (fun _ => rfl) _).trans ?_
    refine (congrArg (pointsMap k H φ.hom) ((e R).apply_symm_apply _)).trans ?_
    rw [map_inv]
    exact congrArg _ (Units.ext (WithConv.ext (AlgHom.ext fun _ => φ.hom.commutes _)))
  have h₂ : e R' (cocharacterPoint T (κ.comp w) v) =
      pointsPrecomp (pointConjugationHom g) R' (e R' (cocharacterPoint T κ v)) := by
    rw [cocharacterPoint_eq, cocharacterPoint_eq]
    refine (testPointsEquiv_algHomEquivSpec _ _).trans ((Units.ext (WithConv.ext
      (AlgHom.ext fun a => ?_))).trans (congrArg (pointsPrecomp (pointConjugationHom g) R')
        (testPointsEquiv_algHomEquivSpec _ _).symm))
    have h₃ : cocharacterValue (κ.comp w) v = (cocharacterValue κ v).comp
        (AddMonoidAlgebra.mapDomainBialgHom k w : AddMonoidAlgebra k Λ →ₐ[k] _) := by
      refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (by ext)
      simp [cocharacterValue_single]
    exact (DFunLike.congr_fun h₃ (T.torus a)).trans
      (congrArg (cocharacterValue κ v) (DFunLike.congr_fun hg a)).symm
  rw [map_mul, map_mul, h₁, h₂, pointsPrecomp_pointConjugationHom]
  group

/-- Points of a torsor, moved by a cocharacter and by a point that normalises the torus. -/
theorem exists_lift_act_eq {g : H →ₐ[k] k} {w : Λ →+ Λ}
    (hg : T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k w).comp T.torus) (ν : Λ →+ ℤ) (R : CommAlgCat.{u} k) :
    ∃ a : testScheme R ⟶ hopfGroup k H, ∀ {R' : CommAlgCat.{u} k} (φ : R ⟶ R')
      (v : (R' : Type u)ˣ) {Y : Over (Spec (CommRingCat.of k))} (Q : SchemeTorsor (hopfGroup k H) Y)
      (x : testScheme R' ⟶ Q.tot),
        lift (lift (lift x (cocharacterPoint T ν v) ≫ Q.act) (testHom φ ≫ a) ≫ Q.act)
          (cocharacterPoint T ((-ν).comp w) v) ≫ Q.act = lift x (testHom φ ≫ a) ≫ Q.act := by
  obtain ⟨a, ha⟩ := exists_mul_cocharacterPoint_eq hg (-ν) R
  refine ⟨a, fun {R'} φ v Y Q x => ?_⟩
  have h : cocharacterPoint T ν v * cocharacterPoint T (-ν) v = 1 := by
    rw [← LanglandsTheory.cocharacterPoint_add, add_neg_cancel, UnitLocus.cocharacterPoint_zero]
  have e (y : testScheme R' ⟶ Q.tot) (b c : testScheme R' ⟶ hopfGroup k H) :
      lift (lift y b ≫ Q.act) c ≫ Q.act = lift y (b * c) ≫ Q.act := (Q.action.act_mul y b c).symm
  rw [e, e, ha, ← mul_assoc, h, one_mul]

end Conjugates

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Type} [Fintype ι]
  {T : BorelTorus k H Λ} {κ : Λ →+ ℤ} {C C' : HeckePoint X (hopfGroup k H) (ULift.{u} ι)}

/-- A composite through two squares. -/
private theorem comp_eq_of_square {𝒞 : Type*} [Category* 𝒞] {A B B' D D' E E' F : 𝒞}
    {a : A ⟶ B'} {b : A ⟶ B} {r : B' ⟶ B} {m' : B' ⟶ D'} {p' : D' ⟶ E'} {m : B ⟶ D}
    {p : D ⟶ E} {q : E' ⟶ E} {t' : F ⟶ E'} {t : F ⟶ E} {u : A ⟶ F} (h : a ≫ r = b)
    (h' : m' ≫ p' ≫ q = r ≫ m ≫ p) (h'' : b ≫ m ≫ p = u ≫ t) (ht : t' ≫ q = t) :
    (a ≫ m' ≫ p') ≫ q = (u ≫ t') ≫ q := by
  subst h ht
  simpa [h'] using h''

/-- **Images of modifications are glued by a cocharacter** if points of the bundles are, on the disc
of the image. -/
theorem isGluedBy_of_points (m : HeckePoint.Hom C C')
    {f : ι → functionsFunctor.obj (tupleDisc (C'.points ∘ ULift.up) ∅)}
    (hf : IsDiscEquation C'.points f)
    {v : (functionsFunctor.obj (tupleDisc (C'.points ∘ ULift.up) Set.univ) : Type u)ˣ}
    (hv : (offPoints (C'.points ∘ ULift.up)).hom (∏ i, f i) = v)
    {s : tupleDiscScheme (C'.points ∘ ULift.up) ∅ ⟶ C.source.tot}
    (hs : s ≫ C.source.proj = tupleDiscToCurve C'.points ≫ X ◁ testHom m.map)
    {t : tupleDiscScheme (C'.points ∘ ULift.up) ∅ ⟶ C.target.tot}
    (ht : t ≫ C.target.proj = tupleDiscToCurve C'.points ≫ X ◁ testHom m.map)
    {w : tupleDiscScheme (C'.points ∘ ULift.up) Set.univ ⟶
      (C.source.pullback (graphsComplementι C.points)).tot}
    (hw : w ≫ C.source.pullbackFst _ = tuplePuncture (C'.points ∘ ULift.up) ≫ s)
    (h : (lift w (cocharacterPoint T κ v) ≫ (C.source.pullback _).act) ≫
        C.modification.hom.hom ≫ C.target.pullbackFst _ =
      tuplePuncture (C'.points ∘ ULift.up) ≫ t) : IsGluedBy T κ C' := by
  obtain ⟨s', hs', hp⟩ : ∃ s', s' ≫ m.source.hom = s ∧
      s' ≫ C'.source.proj = tupleDiscToCurve C'.points :=
    ⟨m.source.isPullback.lift s _ hs, IsPullback.lift_fst .., IsPullback.lift_snd ..⟩
  obtain ⟨t', ht', hq⟩ : ∃ t', t' ≫ m.target.hom = t ∧
      t' ≫ C'.target.proj = tupleDiscToCurve C'.points :=
    ⟨m.target.isPullback.lift t _ ht, IsPullback.lift_fst .., IsPullback.lift_snd ..⟩
  obtain ⟨w', hw', hw''⟩ : ∃ w', w' ≫ C'.source.pullbackFst (graphsComplementι C'.points) =
        tuplePuncture (C'.points ∘ ULift.up) ≫ s' ∧
      w' ≫ (C'.source.pullback (graphsComplementι C'.points)).proj =
        tuplePuncturedToCurve C'.points := by
    have e : (tuplePuncture (C'.points ∘ ULift.up) ≫ s') ≫ C'.source.proj =
        tuplePuncturedToCurve C'.points ≫ graphsComplementι C'.points := by
      rw [Category.assoc, hp, tuplePuncturedToCurve_ι]
    exact ⟨(C'.source.isPullback_pullbackFst _).lift _ _ e, IsPullback.lift_fst ..,
      IsPullback.lift_snd ..⟩
  obtain ⟨r, hr, hr'⟩ : ∃ r : SchemeTorsor.MapOver
        (graphsComplementMap _ C.points C'.points m.points_eq)
        (C'.source.pullback (graphsComplementι C'.points))
        (C.source.pullback (graphsComplementι C.points)),
      r.hom ≫ C.source.pullbackFst _ = C'.source.pullbackFst _ ≫ m.source.hom ∧
      C'.modification.hom.hom ≫ C'.target.pullbackFst (graphsComplementι C'.points) ≫ m.target.hom =
        r.hom ≫ C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points) :=
    ⟨m.source.restrict _ (graphsComplementMap_ι _ C.points C'.points m.points_eq),
      SchemeTorsor.MapOver.restrict_hom_fst _ _ _, m.modification_comm⟩
  have hr₀ : (w' ≫ r.hom) ≫ C.source.pullbackFst _ = w ≫ C.source.pullbackFst _ := by
    rw [Category.assoc, hr, reassoc_of% hw', hs', hw]
  have hr₁ : w' ≫ r.hom = w := (C.source.isPullback_pullbackFst _).hom_ext hr₀
    (graphsComplement.hom_ext (by
      rw [Category.assoc, Category.assoc, Category.assoc, ← C.source.pullbackFst_proj,
        ← Category.assoc, ← Category.assoc, hr₀, Category.assoc]))
  have h₁ : (lift w' (cocharacterPoint T κ v) ≫ (C'.source.pullback _).act) ≫ r.hom =
      lift w (cocharacterPoint T κ v) ≫ (C.source.pullback _).act := by
    rw [Category.assoc, r.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, hr₁]
  have key : (lift w' (cocharacterPoint T κ v) ≫ (C'.source.pullback _).act) ≫
      C'.modification.hom.hom ≫ C'.target.pullbackFst _ =
        tuplePuncture (C'.points ∘ ULift.up) ≫ t' := by
    refine m.target.isPullback.hom_ext (comp_eq_of_square h₁ hr' h ht') ?_
    have h₂ := (C'.source.pullback (graphsComplementι C'.points)).act_proj
    rw [Category.assoc, Category.assoc (C'.modification.hom.hom), C'.target.pullbackFst_proj,
      C'.modification.hom.hom_proj_assoc, Category.assoc, reassoc_of% h₂,
      lift_fst_assoc, reassoc_of% hw'', Category.assoc, hq, tuplePuncturedToCurve_ι]
  exact ⟨f, v, s', t', w', hf, hv, hp, hq, hw', key⟩

/-- **Images of modifications are glued by a cocharacter** if they move points of the bundles by the
values of a conjugate one. -/
theorem isGluedBy_of_moved_points (m : HeckePoint.Hom C C') {ν : Λ →+ ℤ}
    {f : ι → functionsFunctor.obj (tupleDisc (C'.points ∘ ULift.up) ∅)}
    (hf : IsDiscEquation C'.points f)
    {v : (functionsFunctor.obj (tupleDisc (C'.points ∘ ULift.up) Set.univ) : Type u)ˣ}
    (hv : (offPoints (C'.points ∘ ULift.up)).hom (∏ i, f i) = v)
    {s : tupleDiscScheme (C'.points ∘ ULift.up) ∅ ⟶ C.source.tot}
    (hs : s ≫ C.source.proj = tupleDiscToCurve C'.points ≫ X ◁ testHom m.map)
    {t : tupleDiscScheme (C'.points ∘ ULift.up) ∅ ⟶ C.target.tot}
    (ht : t ≫ C.target.proj = tupleDiscToCurve C'.points ≫ X ◁ testHom m.map)
    {w : tupleDiscScheme (C'.points ∘ ULift.up) Set.univ ⟶
      (C.source.pullback (graphsComplementι C.points)).tot}
    (hw : w ≫ C.source.pullbackFst _ = tuplePuncture (C'.points ∘ ULift.up) ≫ s)
    (h : w ≫ C.modification.hom.hom ≫ C.target.pullbackFst _ =
      lift (tuplePuncture (C'.points ∘ ULift.up) ≫ t) (cocharacterPoint T ν v) ≫ C.target.act)
    {g : H →ₐ[k] k} {θ : Λ →+ Λ} (hg : T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k θ).comp T.torus) :
    IsGluedBy T ((-ν).comp θ) C' := by
  obtain ⟨a, ha⟩ := exists_lift_act_eq hg ν
    (functionsFunctor.obj (tupleDisc (C'.points ∘ ULift.up) ∅))
  have hM : (C.source.pullback (graphsComplementι C.points)).act ≫ C.modification.hom.hom ≫
      C.target.pullbackFst _ = lift (fst _ _ ≫ C.modification.hom.hom ≫ C.target.pullbackFst _)
        (snd _ _) ≫ C.target.act := by
    rw [reassoc_of% C.modification.hom.act_hom, SchemeTorsor.act_pullbackFst, comp_lift_assoc,
      lift_fst_assoc, lift_snd, Category.assoc]
  refine isGluedBy_of_points m hf hv (s := lift s a ≫ C.source.act) (t := lift t a ≫ C.target.act)
    (w := lift w (tuplePuncture (C'.points ∘ ULift.up) ≫ a) ≫ (C.source.pullback _).act)
    ?_ ?_ ?_ ?_
  · rw [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc, hs]
  · rw [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc, ht]
  · rw [Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd, hw,
      comp_lift_assoc]
  · rw [Category.assoc, hM, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, hM,
      comp_lift_assoc, lift_fst_assoc, lift_snd, h]
    exact (ha (offPoints _) v C.target _).trans (comp_lift_assoc _ _ _ _).symm

end MainEquivalence

end
