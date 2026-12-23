import Canon.ClassicalLanglands.Curve
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.LanglandsSpectral.SL.CurveCharts
import Mathlib.Algebra.DualNumber

/-!
# Charts of the power of a curve along a diagonal

An open part of the power `X^I` of a smooth projective curve is covered by one smooth affine scheme
with a function `τ` that has derivative one along a vector field and is invertible only where two
given coordinates are disjoint.  Near a point of the diagonal `τ` is the difference of the values of
a coordinate of the curve at the two points, elsewhere its value at the first.

## Main results

* `SatakeTheory.DiagonalChart.exists_derivation_coord`: the vector field of one coordinate;
* `SatakeTheory.exists_diagonalChart`: the chart.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
  Opposite KaehlerDifferential
open AlgebraicGeometry.BeilinsonDrinfeld (power coord tuple)
open scoped TensorProduct

namespace SatakeTheory

namespace DiagonalChart

/-- An étale coordinate has a derivation with value one. -/
theorem exists_derivation_of_etale {k O : Type u} [CommRing k] [CommRing O] [Algebra k O]
    {g : MvPolynomial (Fin 1) k →+* O} (hg : g.comp MvPolynomial.C = algebraMap k O)
    (hge : g.Etale) : ∃ D : Derivation k O O, D (g (MvPolynomial.X 0)) = 1 := by
  let _ : Algebra (MvPolynomial (Fin 1) k) O := g.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin 1) k) O :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun hg a).symm
  have : Algebra.Etale (MvPolynomial (Fin 1) k) O := hge
  let e := tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin 1) k) O
  let φ : Ω[O⁄k] →ₗ[O] O := (((Algebra.linearMap (MvPolynomial (Fin 1) k) O).comp
    (MvPolynomial.pderiv 0).liftKaehlerDifferential).liftBaseChange O).comp e.symm.toLinearMap
  refine ⟨φ.compDer (D k O), ?_⟩
  show φ (D k O (algebraMap (MvPolynomial (Fin 1) k) O (MvPolynomial.X 0))) = 1
  simp [φ, e, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A point of a smooth curve has an affine neighbourhood with a coordinate and a vector field along
which the coordinate has derivative one. -/
theorem exists_coordinateChart [SmoothOfRelativeDimension 1 X.hom] (q : X.left) :
    ∃ (O : CommAlgCat.{u} k) (i : testScheme O ⟶ X) (t : O) (D : Derivation k O O),
      IsOpenImmersion i.left ∧ q ∈ Set.range i.left ∧ D t = 1 := by
  obtain ⟨V, hV, hq, g, hg, hge⟩ := LanglandsSpectral.exists_etaleCoordinate (X := X) q
  let _ : Algebra k Γ(X.left, V) := (LanglandsSpectral.constantsMap V).toAlgebra
  obtain ⟨D, hD⟩ := exists_derivation_of_etale hg hge
  have h : (hV.isoSpec.inv ≫ V.ι) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (LanglandsSpectral.constantsMap V)) := by
    rw [hV.isoSpec_inv_ι,
      ← IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hV
        (le_top.trans X.hom.preimage_top.ge), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp]
    rfl
  refine ⟨CommAlgCat.of k Γ(X.left, V), Over.homMk (hV.isoSpec.inv ≫ V.ι) h,
    g (MvPolynomial.X 0), D, ?_, ?_, hD⟩
  · change IsOpenImmersion (hV.isoSpec.inv ≫ V.ι)
    infer_instance
  · change q ∈ Set.range (hV.isoSpec.inv ≫ V.ι)
    rw [hV.isoSpec_inv_ι, hV.range_fromSpec]
    exact hq

/-- A derivation gives a map to the dual numbers. -/
def dualHom {O A : Type u} [CommRing O] [CommRing A] [Algebra k O] [Algebra k A] (α : O →ₐ[k] A)
    (D : Derivation k O O) : O →ₐ[k] DualNumber A :=
  AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k A A).toLinearMap ∘ₗ α.toLinearMap +
      (TrivSqZeroExt.inrHom A A).restrictScalars k ∘ₗ α.toLinearMap ∘ₗ D.toLinearMap)
    (by simp) fun f g => by
      ext <;> simp [mul_comm]

/-- The first entry of the map to the dual numbers. -/
theorem fst_dualHom {O A : Type u} [CommRing O] [CommRing A] [Algebra k O] [Algebra k A]
    (α : O →ₐ[k] A) (D : Derivation k O O) (s : O) : (dualHom α D s).fst = α s := by
  simp [dualHom]

/-- The second entry of the map to the dual numbers. -/
theorem snd_dualHom {O A : Type u} [CommRing O] [CommRing A] [Algebra k O] [Algebra k A]
    (α : O →ₐ[k] A) (D : Derivation k O O) (s : O) : (dualHom α D s).snd = α (D s) := by
  simp [dualHom]

/-- Every point of the spectrum of the dual numbers is one of the spectrum of the base. -/
theorem range_testHom_fst {A : CommAlgCat.{u} k} :
    Set.range (testHom (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k A A))).left = Set.univ := by
  let f : DualNumber A →+* A := (TrivSqZeroExt.fstHom k A A).toRingHom
  have hf : Function.Surjective f := fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  refine (range_comap_of_surjective A f hf).trans
    ((PrimeSpectrum.zeroLocus_eq_univ_iff _).2 fun x hx => ⟨2, ?_⟩)
  have hx' : x.fst = 0 := hx
  simp [TrivSqZeroExt.ext_iff, pow_two, hx']

/-- **The vector field of one coordinate** on an open part of the power of a scheme. -/
theorem exists_derivation_coord {I : Type u} [Finite I] {A O : CommAlgCat.{u} k}
    (x : testScheme A ⟶ power X I) [IsOpenImmersion x.left] (a : I) (i : testScheme O ⟶ X)
    [IsOpenImmersion i.left] (α : O ⟶ A) (hα : testHom α ≫ i = coord x a) (D₀ : Derivation k O O) :
    ∃ D : Derivation k A A, (∀ s, D (α.hom s) = α.hom (D₀ s)) ∧
      ∀ b, b ≠ a → ∀ (B : CommAlgCat.{u} k) (j : testScheme B ⟶ X) [IsOpenImmersion j.left]
        (β : B ⟶ A), testHom β ≫ j = coord x b → ∀ s, D (β.hom s) = 0 := by
  classical
  let E : CommAlgCat.{u} k := CommAlgCat.of k (DualNumber A)
  let π : E ⟶ A := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k A A)
  let ι : A ⟶ E := CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k A A)
  let γ : O ⟶ E := CommAlgCat.ofHom (dualHom α.hom D₀)
  have hι : testHom π ≫ testHom ι = 𝟙 _ := by
    rw [← PuncturedDiscData.testHom_comp]
    exact (algSpec _).map_id _
  have hγ : testHom π ≫ testHom γ = testHom α := by
    rw [← PuncturedDiscData.testHom_comp]
    exact congrArg testHom (CommAlgCat.hom_ext (AlgHom.ext (fst_dualHom α.hom D₀)))
  let y : testScheme E ⟶ power X I :=
    tuple fun b => if b = a then testHom γ ≫ i else testHom ι ≫ coord x b
  have hy : testHom π ≫ y = x := BeilinsonDrinfeld.power_hom_ext fun b => by
    rw [BeilinsonDrinfeld.coord_comp, BeilinsonDrinfeld.coord_tuple]
    split_ifs with h
    · rw [← Category.assoc, hγ, hα, h]
    · rw [← Category.assoc, hι, Category.id_comp]
  have hr : Set.range y.left ⊆ Set.range x.left := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨q', rfl⟩ : q ∈ Set.range (testHom π).left := range_testHom_fst (A := A) ▸ trivial
    exact ⟨q', congrArg (fun f => f.left q') hy.symm⟩
  obtain ⟨δ, hδ, -⟩ := Scheme.existsUnique_algSpec_lift x y hr
  have hmono {B C : CommAlgCat.{u} k} {Y : Over (Spec (CommRingCat.of k))} (j : testScheme B ⟶ Y)
      [IsOpenImmersion j.left] {f g : B ⟶ C} (h : testHom f ≫ j = testHom g ≫ j) : f = g :=
    (Scheme.existsUnique_algSpec_lift j (testHom g ≫ j) (by
      rintro _ ⟨q, rfl⟩
      exact ⟨(testHom g).left q, rfl⟩)).unique h rfl
  have hπ : δ ≫ π = 𝟙 A := hmono x (by
    rw [PuncturedDiscData.testHom_comp, Category.assoc]
    exact (congrArg (testHom π ≫ ·) hδ).trans (hy.trans
      ((congrArg (· ≫ x) ((algSpec _).map_id _)).trans (Category.id_comp x)).symm))
  have hfst (s : A) : (δ.hom s).fst = s := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hπ) s
  have hcoord (b : I) : testHom δ ≫ coord x b = coord y b :=
    (BeilinsonDrinfeld.coord_comp _ _ _).symm.trans (congrArg (coord · b) hδ)
  let D : Derivation k A A := Derivation.mk'
    ((TrivSqZeroExt.sndHom A A).restrictScalars k ∘ₗ δ.hom.toLinearMap) fun f g => by
      have h := congrArg TrivSqZeroExt.snd (map_mul δ.hom f g)
      rw [TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul] at h
      exact h
  refine ⟨D, fun s => ?_, fun b hb B j _ β hβ s => ?_⟩
  · have h : α ≫ δ = γ := hmono i (by
      rw [PuncturedDiscData.testHom_comp, Category.assoc, hα, hcoord]
      exact (BeilinsonDrinfeld.coord_tuple _ _).trans (if_pos rfl))
    exact (congrArg (fun f => TrivSqZeroExt.snd (f.hom s)) h).trans (snd_dualHom α.hom D₀ s)
  · have h : β ≫ δ = β ≫ ι := hmono j (by
      rw [PuncturedDiscData.testHom_comp, PuncturedDiscData.testHom_comp, Category.assoc,
        Category.assoc, hβ, hcoord]
      exact (BeilinsonDrinfeld.coord_tuple _ _).trans (if_neg hb))
    exact congrArg (fun f => TrivSqZeroExt.snd (f.hom s)) h

/-- Points of an open part of the power of a scheme that lie in a chart of one coordinate. -/
theorem exists_openPart {I : Type u} [Finite I] {p : (power X I).left} {W : (power X I).left.Opens}
    (hp : p ∈ W) :
    ∃ (A : CommAlgCat.{u} k) (x : testScheme A ⟶ power X I), IsOpenImmersion x.left ∧
      p ∈ Set.range x.left ∧ Set.range x.left ⊆ W := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, hVW⟩ :=
    (power X I).left.isBasis_affineOpens.exists_subset_of_mem_open hp W.2
  obtain ⟨A, x, hx, hr⟩ := Scheme.exists_algSpec_range_eq (S := power X I) hV
  exact ⟨A, x, hx, hr ▸ hpV, hr ▸ hVW⟩

/-- **Near a point of the power of a curve** there is a function with derivative one along a vector
field that is not invertible where two given coordinates agree. -/
theorem exists_localChart [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] {I : Type u}
    [Finite I] {a b : I} (hab : a ≠ b) {U : (power X I).left.Opens} {p : (power X I).left}
    (hp : p ∈ U) :
    ∃ (A : CommAlgCat.{u} k) (x : testScheme A ⟶ power X I) (D : Derivation k A A) (τ : A),
      IsOpenImmersion x.left ∧ p ∈ Set.range x.left ∧ Set.range x.left ⊆ U ∧ D τ = 1 ∧
      ∀ {K : CommRingCat.{u}} [Nontrivial K] (χ : CommRingCat.of A ⟶ K), IsUnit (χ.hom τ) →
        Spec.map χ ≫ (coord x a).left ≠ Spec.map χ ≫ (coord x b).left := by
  let π (c : I) : power X I ⟶ X := coord (𝟙 _) c
  have hπ {A : CommAlgCat.{u} k} (x : testScheme A ⟶ power X I) (c : I) : x ≫ π c = coord x c :=
    (BeilinsonDrinfeld.coord_comp x (𝟙 _) c).symm.trans (by rw [Category.comp_id])
  obtain ⟨O, i, t, D₀, hi, hq, ht⟩ := exists_coordinateChart (X := X) ((π a).left p)
  let V : X.left.Opens := ⟨Set.range i.left, i.left.isOpenEmbedding.isOpen_range⟩
  have hlift {A : CommAlgCat.{u} k} (x : testScheme A ⟶ power X I) (c : I)
      (h : Set.range x.left ⊆ (π c).left ⁻¹' V) : ∃ α : O ⟶ A, testHom α ≫ i = coord x c :=
    (Scheme.existsUnique_algSpec_lift i (coord x c) (by
      rintro _ ⟨q, rfl⟩
      rw [← hπ x c]
      exact h ⟨q, rfl⟩)).exists
  have hpa : p ∈ (π a).left ⁻¹ᵁ V := hq
  by_cases hd : p ∈ Set.range (equalizer.ι (π a) (π b)).left
  · have hpb : p ∈ (π b).left ⁻¹ᵁ V := by
      obtain ⟨e, rfl⟩ := hd
      have h := congrArg (fun f => f.left e) (equalizer.condition (π a) (π b))
      exact (congrArg (· ∈ V) h).mp hq
    obtain ⟨A, x, hx, hxp, hxW⟩ := exists_openPart (W := U ⊓ ((π a).left ⁻¹ᵁ V ⊓ (π b).left ⁻¹ᵁ V))
      ⟨hp, hpa, hpb⟩
    obtain ⟨α, hα⟩ := hlift x a fun q hq => (hxW hq).2.1
    obtain ⟨β, hβ⟩ := hlift x b fun q hq => (hxW hq).2.2
    obtain ⟨D, hD, hD'⟩ := exists_derivation_coord x a i α hα D₀
    refine ⟨A, x, D, α.hom t - β.hom t, hx, hxp, fun q hq => (hxW hq).1, ?_, fun χ hu h => ?_⟩
    · rw [map_sub, hD, ht, map_one, hD' b hab.symm O i β hβ, sub_zero]
    · rw [← hα, ← hβ] at h
      have h' : Spec.map (CommRingCat.ofHom α.hom.toRingHom ≫ χ) =
          Spec.map (CommRingCat.ofHom β.hom.toRingHom ≫ χ) := by
        rw [Spec.map_comp, Spec.map_comp]
        exact (cancel_mono i.left).1 ((Category.assoc _ _ _).trans
          (h.trans (Category.assoc _ _ _).symm))
      have h'' : χ.hom (α.hom t) = χ.hom (β.hom t) :=
        congrArg (fun f => CommRingCat.Hom.hom f t) (Spec.map_injective h')
      rw [map_sub, h'', sub_self] at hu
      exact not_isUnit_zero hu
  · let F : (power X I).left.Opens := ⟨(Set.range (equalizer.ι (π a) (π b)).left)ᶜ,
      (equalizer.ι (π a) (π b)).left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨A, x, hx, hxp, hxW⟩ := exists_openPart (W := U ⊓ ((π a).left ⁻¹ᵁ V ⊓ F)) ⟨hp, hpa, hd⟩
    obtain ⟨α, hα⟩ := hlift x a fun q hq => (hxW hq).2.1
    obtain ⟨D, hD, -⟩ := exists_derivation_coord x a i α hα D₀
    refine ⟨A, x, D, α.hom t, hx, hxp, fun q hq => (hxW hq).1, ?_, fun {K} _ χ hu h => ?_⟩
    · rw [hD, ht, map_one]
    · let z : Over.mk (Spec.map χ ≫ (testScheme A).hom) ⟶ power X I :=
        Over.homMk (Spec.map χ ≫ x.left) ((Category.assoc _ _ _).trans
          (congrArg (Spec.map χ ≫ ·) (Over.w x)))
      have hz : z ≫ π a = z ≫ π b := Over.OverMorphism.ext (by
        rw [← hπ x a, ← hπ x b] at h
        exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))
      obtain ⟨s⟩ : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
      refine (hxW ⟨Spec.map χ s, rfl⟩).2.2 ⟨(equalizer.lift z hz).left s, ?_⟩
      exact congrArg (fun f => f.left s) (equalizer.lift_ι z hz)

section Union

variable {J : Type u} [Finite J]

/-- Maps out of the spectrum of a finite product are families of maps. -/
theorem existsUnique_sigmaSpec {R : J → CommRingCat.{u}} {Z : Scheme.{u}}
    (f : ∀ j, Spec (R j) ⟶ Z) :
    ∃! y : Spec (.of (∀ j, R j)) ⟶ Z,
      ∀ j, Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ j)) ≫ y = f j := by
  refine ⟨inv (sigmaSpec R) ≫ Sigma.desc f, fun j => ?_, fun y hy => ?_⟩
  · rw [← ι_sigmaSpec, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc]
  · rw [← cancel_epi (sigmaSpec R), IsIso.hom_inv_id_assoc]
    refine Sigma.hom_ext _ _ fun j => ?_
    rw [Sigma.ι_desc, ← hy j, ← Category.assoc, ι_sigmaSpec]

variable (A : J → CommAlgCat.{u} k)

/-- The projection of a product of algebras. -/
abbrev evalHom (j : J) : CommAlgCat.of k (∀ j, A j) ⟶ A j :=
  CommAlgCat.ofHom (Pi.evalAlgHom k (fun j => A j) j)

/-- The spectrum of a factor is open in that of a finite product. -/
instance isOpenImmersion_evalHom (j : J) : IsOpenImmersion (testHom (evalHom A j)).left := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (Pi.evalRingHom (fun j => CommRingCat.of (A j)) j)))
  rw [← ι_sigmaSpec]
  infer_instance

/-- The spectra of the factors cover that of a finite product. -/
theorem exists_mem_range_evalHom (q : (testScheme (CommAlgCat.of k (∀ j, A j))).left) :
    ∃ j, q ∈ Set.range (testHom (evalHom A j)).left := by
  obtain ⟨j, q', h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq (R := fun j => A j) q
  exact ⟨j, q', h⟩

variable {A} in
/-- Finitely many points over algebras are one point over their product. -/
theorem exists_unionPoint {Y : Over (Spec (CommRingCat.of k))} (x : ∀ j, testScheme (A j) ⟶ Y) :
    ∃ x' : testScheme (CommAlgCat.of k (∀ j, A j)) ⟶ Y, ∀ j, testHom (evalHom A j) ≫ x' = x j := by
  obtain ⟨y, hy, -⟩ := existsUnique_sigmaSpec (R := fun j => CommRingCat.of (A j))
    fun j => (x j).left
  refine ⟨Over.homMk y ((existsUnique_sigmaSpec (R := fun j => CommRingCat.of (A j))
    fun j => (testScheme (A j)).hom).unique (fun j => ?_) fun j => Over.w (testHom (evalHom A j))),
    fun j => Over.OverMorphism.ext (hy j)⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) (hy j)).trans (Over.w (x j)))

end Union

end DiagonalChart

open DiagonalChart

/-- **A chart of an open part of the power of a curve along a diagonal.**  There are a smooth affine
scheme with a surjective local isomorphism to the open part and a function `τ` on it with derivative
`1` along a vector field, such that the points `a` and `b` are disjoint where `τ` is invertible. -/
theorem exists_diagonalChart {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] {I : Type u} [Finite I] {a b : I} (hab : a ≠ b)
    (U : (power X I).left.Opens) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.Smooth k A)
      (x : testScheme (CommAlgCat.of k A) ⟶ power X I) (D : Derivation k A A) (τ : A),
      Set.range x.left = U ∧
      (∀ p, ∃ f : A, p ∈ PrimeSpectrum.basicOpen f ∧ IsOpenImmersion
        (testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away f))) ≫ x).left) ∧
      D τ = 1 ∧
      ∀ {R : CommAlgCat.{u} k} (f : CommAlgCat.of k A ⟶ R), IsUnit (f.hom τ) →
        LiesOffGraphs (fun _ : PUnit.{1} => (testHom f ≫ coord x a).left) (𝟙 _)
          (testHom f ≫ coord x b).left := by
  classical
  have : CompactSpace (power X I).left :=
    QuasiCompact.compactSpace_of_compactSpace (power X I).hom
  have : AlgebraicGeometry.IsNoetherian (power X I).left :=
    { LocallyOfFiniteType.isLocallyNoetherian (power X I).hom with }
  have hcomp : IsCompact (U : Set (power X I).left) :=
    TopologicalSpace.NoetherianSpace.isCompact _
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have : Smooth (power X I).hom :=
    BeilinsonDrinfeld.property_power_hom @Smooth (SmoothOfRelativeDimension.smooth (n := 1) X.hom) I
  choose A₀ x₀ D₀ τ₀ hx₀ hp₀ hU₀ hD₀ hτ₀ using fun p : U => exists_localChart (X := X) hab p.2
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun p : U => Set.range (x₀ p).left)
    (fun p => (x₀ p).left.isOpenEmbedding.isOpen_range)
    fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, hp₀ ⟨p, hp⟩⟩
  let A : {p // p ∈ t} → CommAlgCat.{u} k := fun j => A₀ j.1
  obtain ⟨x, hx⟩ := exists_unionPoint (A := A) fun j => x₀ j.1
  have hsmooth (j) : Algebra.Smooth k (A j) := by
    have : Smooth (testScheme (A j)).hom := by
      have := hx₀ j.1
      rw [← Over.w (x₀ j.1)]
      infer_instance
    have h : (algebraMap k (A j)).Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 this
    exact RingHom.smooth_algebraMap.1 h
  let D : Derivation k (∀ j, A j) (∀ j, A j) := Derivation.mk'
    (LinearMap.pi fun j => (D₀ j.1).toLinearMap ∘ₗ LinearMap.proj j)
    fun f g => funext fun j => (D₀ j.1).leibniz (f j) (g j)
  let τ : ∀ j, A j := fun j => τ₀ j.1
  refine ⟨∀ j, A j, inferInstance, inferInstance,
    ⟨(Algebra.FormallySmooth.pi_iff fun j => A j).2 fun j => inferInstance, inferInstance⟩,
    x, D, τ,
    Set.Subset.antisymm ?_ fun p hp => ?_, fun p => ?_, funext fun j => hD₀ j.1, fun {R} f hf => ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨j, q', rfl⟩ := exists_mem_range_evalHom A q
    exact hU₀ j.1 ⟨q', congrArg (fun f => f.left q') (hx j).symm⟩
  · obtain ⟨j, hj, q, rfl⟩ := Set.mem_iUnion₂.1 (ht hp)
    exact ⟨(testHom (evalHom A ⟨j, hj⟩)).left q, congrArg (fun f => f.left q) (hx ⟨j, hj⟩)⟩
  · obtain ⟨j, q, rfl⟩ := exists_mem_range_evalHom A p
    let f : ∀ j, A j := Pi.single j 1
    let L : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away f)
    let l : CommAlgCat.of k (∀ j, A j) ⟶ L :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k (∀ j, A j) (Localization.Away f))
    have hl : IsOpenImmersion (testHom l).left :=
      IsOpenImmersion.of_isLocalization (R := ∀ j, A j) (S := Localization.Away f) f
    have hu : IsUnit (l.hom f) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f
    refine ⟨f, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_), ?_⟩
    · have h' : (Pi.single j 1 : ∀ j, A j) j ∈ q.asIdeal := h
      rwa [Pi.single_eq_same] at h'
    · obtain ⟨g, hg, -⟩ := Scheme.existsUnique_algSpec_lift (testHom (evalHom A j)) (testHom l) (by
        rintro _ ⟨r, rfl⟩
        obtain ⟨i, q', hq'⟩ := exists_mem_range_evalHom A ((testHom l).left r)
        by_cases hij : i = j
        · exact hij ▸ ⟨q', hq'⟩
        · have h : f ∈ PrimeSpectrum.asIdeal (R := ∀ j, A j) ((testHom (evalHom A i)).left q') := by
            change Pi.single (M := fun j => A j) j 1 i ∈ PrimeSpectrum.asIdeal (R := A i) q'
            rw [Pi.single_eq_of_ne hij]
            exact Ideal.zero_mem _
          rw [hq'] at h
          exact (r.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)).elim)
      have hc : (testHom g).left ≫ (testHom (evalHom A j)).left = (testHom l).left :=
        congrArg CommaMorphism.left hg
      have : IsOpenImmersion ((testHom g).left ≫ (testHom (evalHom A j)).left) := hc ▸ hl
      have := IsOpenImmersion.of_comp (testHom g).left (testHom (evalHom A j)).left
      have := hx₀ j.1
      have hcx : testHom l ≫ x = testHom g ≫ x₀ j.1 := by
        rw [← hx j, ← Category.assoc]
        exact congrArg (· ≫ x) hg.symm
      exact (congrArg (fun f => IsOpenImmersion f.left) hcx).mpr
        (inferInstanceAs (IsOpenImmersion ((testHom g).left ≫ (x₀ j.1).left)))
  · intro s _ h
    let K := (testScheme R).left.residueField s
    let ψ : CommRingCat.of R ⟶ K := Spec.preimage ((testScheme R).left.fromSpecResidueField s)
    have hψ : Spec.map ψ = (testScheme R).left.fromSpecResidueField s := Spec.map_preimage _
    let χ' : CommRingCat.of (∀ j, A j) ⟶ K := CommRingCat.ofHom f.hom.toRingHom ≫ ψ
    let o : Spec K := ⟨⊥, Ideal.isPrime_bot⟩
    obtain ⟨j, q, hq⟩ := exists_mem_range_evalHom A (Spec.map χ' o)
    let e : Spec (.of (A j)) ⟶ Spec (.of (∀ j, A j)) := (testHom (evalHom A j)).left
    have : IsOpenImmersion e := isOpenImmersion_evalHom A j
    have hr : Set.range (Spec.map χ') ⊆ Set.range e := by
      rintro _ ⟨r, rfl⟩
      exact (Subsingleton.elim (α := PrimeSpectrum K) o r) ▸ ⟨q, hq⟩
    let χ : CommRingCat.of (A j) ⟶ K := Spec.preimage (IsOpenImmersion.lift e (Spec.map χ') hr)
    have hχ : Spec.map χ ≫ e = Spec.map χ' :=
      (congrArg (· ≫ _) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)
    have hχ' : CommRingCat.ofHom (evalHom A j).hom.toRingHom ≫ χ = χ' :=
      Spec.map_injective ((Spec.map_comp _ _).trans hχ)
    have key (c : I) : Spec.map χ ≫ (coord (x₀ j.1) c).left =
        (testScheme R).left.fromSpecResidueField s ≫ (testHom f ≫ coord x c).left := by
      rw [← hx j, BeilinsonDrinfeld.coord_comp, ← hψ]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (coord x c).left) ?_).trans
        (Category.assoc _ _ _))
      exact hχ.trans (Spec.map_comp _ _)
    refine hτ₀ j.1 χ ?_ ((key a).trans (Eq.trans ?_ (key b).symm))
    · have h' : χ.hom (τ j) = ψ.hom (f.hom τ) := congrArg (fun g => CommRingCat.Hom.hom g τ) hχ'
      exact h' ▸ hf.map ψ.hom
    · exact ((h.trans (congrArg (_ ≫ ·) (Category.id_comp _))).symm)

end SatakeTheory

end
