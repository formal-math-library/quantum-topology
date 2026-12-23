import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.FramedCharts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitComparison
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TupleDimension
import Canon.Lemmas.SatakeTheory.Values.Proofs.ModuleCrystals
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# Bounds for crystals on charts of the tuples

A crystal on the tuples of points of a colour with a bound at all smooth charts has the same bound
on an affine chart that covers the tuples smooth locally: this chart is smooth with one dimension
for each label, and only finitely many of its points go to a given tuple.

## Main results

* `SatakeTheory.IsTupleChart.hasFiniteRationalFibres`: the points over a tuple;
* `SatakeTheory.IsTupleChart.chartsVanish`: the bound.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet
  DerivedGeometry LanglandsTheory
open AlgebraicGeometry.BeilinsonDrinfeld (power coord tuple)
open DerivedGeometry.ClassicalPrestack (ofFunctor dmodPullback)
open LanglandsSpectral (coyonedaIsoSchemePoints)
open LanglandsTheory.CrystalPoint
open scoped Simplicial

namespace SatakeTheory

section Points

variable {k : Type u} [Field k]

/-- A point of the spectrum of an algebra is the map of spectra of the map that it is. -/
theorem testHom_coyonedaIso_inv {A R : CommAlgCat.{u} k}
    (y : ((Scheme.schemePoints (CommRingCat.of k)).obj (specOver A)).obj R) :
    (algSpec (CommRingCat.of k)).map ((coyonedaIsoSchemePoints A).inv.app R y : A ⟶ R).op = y := by
  have h : (coyonedaIsoSchemePoints A).hom.app R ((coyonedaIsoSchemePoints A).inv.app R y) = y := by
    rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]
    rfl
  exact h

/-- It is an epimorphism when the point is a monomorphism. -/
theorem epi_coyonedaIso_inv {A R : CommAlgCat.{u} k} (y : specOver R ⟶ specOver A)
    (hy : Mono y) :
    Epi ((coyonedaIsoSchemePoints A).inv.app R y : A ⟶ R) := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  let f : op R ⟶ op A := ((coyonedaIsoSchemePoints A).inv.app R y : A ⟶ R).op
  have h : (algSpec (CommRingCat.of k)).map f = y := testHom_coyonedaIso_inv y
  have : Mono f := (algSpec (CommRingCat.of k)).mono_of_mono_map (h ▸ hy)
  exact inferInstanceAs (Epi f.unop)

end Points

namespace IsTupleChart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {c : FactorisationColour.{u + 1}} {A : Type u} [CommRing A] [Algebra k A]
  {x : (colourTuples X c).obj (CommAlgCat.of k A)} (hx : IsTupleChart c x)

include hx

/-- **A tuple of rational points** comes from finitely many points of a chart. -/
theorem hasFiniteRationalFibres :
    HasFiniteRationalFibres (ofFunctor (colourTuples X c)) ⟨CommAlgCat.of k A, x⟩ := by
  let t := tuple fun i : ULift.{u} c.Label => x.1 i.down
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  have hinj : ∀ {R R' : CommAlgCat.{u} k} {f f' : R ⟶ R'}, testHom f = testHom f' → f = f' :=
    fun h => congrArg Quiver.Hom.unop (F.map_injective h :)
  let loc (s : A) : CommAlgCat.of k A ⟶ CommAlgCat.of k (Localization.Away s) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away s))
  let P : Set A := {s | IsOpenImmersion (testHom (loc s) ≫ t).left}
  have hP : Ideal.span P = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨s, hs, hs'⟩ := hx.exists_isOpenImmersion ⟨m, hm.isPrime⟩
    exact hs (hle (Ideal.subset_span hs'))
  obtain ⟨S, hSP, hS⟩ := (Ideal.span_eq_top_iff_finite _).1 hP
  rintro ⟨R, y⟩ ⟨e⟩
  have hR : IsField R := (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField k)
  let _ := hR.toField
  have key (g : CommAlgCat.of k A ⟶ R) : ∃ s : S, g.hom s ≠ 0 := by
    by_contra! h
    have hle : Ideal.span S ≤ RingHom.ker g.hom := Ideal.span_le.2 fun s hs => h ⟨s, hs⟩
    exact one_ne_zero ((map_one g.hom).symm.trans (hle (hS ▸ Submodule.mem_top)))
  have htup {g : CommAlgCat.of k A ⟶ R} (hg : (colourTuples X c).map g x = y) :
      testHom g ≫ t = tuple fun i : ULift.{u} c.Label => y.1 i.down := by
    subst hg
    refine BeilinsonDrinfeld.power_hom_ext fun i => ?_
    rw [BeilinsonDrinfeld.coord_comp, BeilinsonDrinfeld.coord_tuple,
      BeilinsonDrinfeld.coord_tuple]
    rfl
  choose s hs using fun f : {f : CommAlgCat.of k A ⟶ R // (colourTuples X c).map f x = y} =>
    key f.1
  have : Finite {f : CommAlgCat.of k A ⟶ R // (colourTuples X c).map f x = y} := by
    refine Finite.of_injective (β := S) s fun f f' h => Subtype.ext ?_
    have (g : CommAlgCat.of k A ⟶ R) (hg : g.hom (s f) ≠ 0) : ∃ l, loc (s f) ≫ l = g :=
      ⟨CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom (S := Localization.Away (s f : A))
        (s f : A) (f := g.hom) hg.isUnit), CommAlgCat.hom_ext (AlgHom.ext fun a => by simp [loc])⟩
    obtain ⟨l, hl⟩ := this f.1 (hs f)
    obtain ⟨l', hl'⟩ := this f'.1 (h ▸ hs f')
    have : IsOpenImmersion (testHom (loc (s f)) ≫ t).left := hSP (s f).2
    have : Mono (testHom (loc (s f)) ≫ t) := Over.mono_of_mono_left _
    have e : testHom l ≫ testHom (loc (s f)) ≫ t = testHom l' ≫ testHom (loc (s f)) ≫ t := by
      rw [← Category.assoc, ← Category.assoc, ← PuncturedDiscData.testHom_comp,
        ← PuncturedDiscData.testHom_comp, hl, hl', htup f.2, htup f'.2]
    rw [← hl, ← hl', hinj ((cancel_mono _).1 e)]
  exact Finite.of_injective (β := {f : CommAlgCat.of k A ⟶ R // (colourTuples X c).map f x = y})
    (fun f => ⟨f.1, let ⟨φ, hφ⟩ := f.2; hφ ▸ φ.2⟩) fun f f' h => Subtype.ext (congrArg (·.1) h)

variable [IsAlgClosed k] [CharZero k] [SmoothOfRelativeDimension 1 X.hom] [Algebra.Smooth k A]

/-- **Crystals on the tuples with a bound** have it on a chart: where they live in cohomological
degrees at least `d - s` for the dimension `d`, so do their pullbacks. -/
theorem chartsVanish {s : ℤ}
    {F : (Prestack.QCoh (ofFunctor (colourTuples X c)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : HasChartBound (ofFunctor (colourTuples X c)) s F) {n : ℤ}
    (hn : s - (c.size + 1 : ℕ) < n) : ChartsVanish (X := specOver (CommAlgCat.of k A))
      ((dmodPullback (specToFunctor x)).app _ F) n := by
  let φ : CommRingCat.of k ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap k A)
  let P : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨specOver (CommAlgCat.of k A), HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map φ)), inferInstanceAs (QuasiCompact (Spec.map φ))⟩
  let := HasDerivedCategory.standard (DModule P.obj)
  obtain ⟨E, hE, -⟩ := exists_isCrystalComparison_unit P
  have := hE.isEquivalence
  let G := (dmodPullback (specToFunctor x)).app _ F
  let j := E.objObjPreimageIso (hoObj G)
  refine (hE.chartsVanish_iff j n).2 (hE.isZero_homology j fun a hs hd hc => ?_)
  refine homologyVanishes_pullback_deRhamMap _ ?_
  let z := (mapPoints (specToFunctor x)).obj ((ofReductionPoint P.obj).obj a)
  have : Algebra.Smooth k z.alg := hs
  have : IsDomain z.alg := hd
  have hdim : ringKrullDim z.alg = (c.size + 1 : ℕ) := by
    have : SmoothOfRelativeDimension (c.size + 1) P.obj.hom := hx.smoothOfRelativeDimension
    exact ringKrullDim_eq_of_isOpenImmersion a
  have hfin : HasFiniteRationalFibres (ofFunctor (colourTuples X c)) z.pt := by
    let w := ((ofReductionPoint P.obj).obj a).pt
    let g : CommAlgCat.of k A ⟶ w.1 :=
      (coyonedaIsoSchemePoints (CommAlgCat.of k A)).inv.app w.1 w.2
    let a₀ : (ofFunctor (colourTuples X c)).obj := ⟨CommAlgCat.of k A, x⟩
    let m : a₀ ⟶ z.pt := CategoryOfElements.homMk a₀ z.pt g rfl
    let i : specOver w.1 ⟶ specOver ((CommAlgCat.nilradicalReduction k).obj a.1.obj) :=
      (algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app a.1.obj).op
    have : IsIso i := inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
      ((resolvedReductionIso k).inv.app a.1.obj).op))
    let y : specOver ((CommAlgCat.nilradicalReduction k).obj a.1.obj) ⟶ P.obj := a.2
    have : Mono y.left := inferInstanceAs (Mono a.2.left)
    have : Mono y := Over.mono_of_mono_left y
    have hw : w.2 = i ≫ y := rfl
    have : Epi ((ofFunctor (colourTuples X c)).p.map m) :=
      epi_coyonedaIso_inv w.2 (hw ▸ mono_comp i y)
    exact hasFiniteRationalFibres_of_epi (X := ofFunctor (colourTuples X c)) m
      hx.hasFiniteRationalFibres
  have h := hF _ _ (isSmoothQuasiFiniteChart_dgPoint hfin hdim) n hn
  unfold ValueVanishes at h
  rwa [tupleOf_sectionValue] at h

end IsTupleChart

end SatakeTheory

end
