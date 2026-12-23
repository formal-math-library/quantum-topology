import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineLoci
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ConstantAway
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedPullback
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres

/-!
# Crystals on an algebra with a scaling

A scaling of an algebra `A` is a homomorphism `h : A ⟶ A[X]` that is the identity at `X = 1` and
retracts `A` to an algebra `R` at `X = 0`, as the grading of an algebra of polynomials does. A
crystal `K` on the spectrum of `A` that does not change under the scaling by invertible numbers has
the same morphisms to crystals pulled back from `R` as its fibre at the zero section. So the fibre
is the homology of `K` along the projection. There may be parameters in any prestack.

## Main definitions

* `SatakeTheory.MainEquivalence.paramPullback`: pullback with parameters.
* `SatakeTheory.MainEquivalence.constantsHom`, `SatakeTheory.MainEquivalence.evalHom`,
  `SatakeTheory.MainEquivalence.laurentHom`: the homomorphisms of the line over an algebra.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_evalHom_zero`: crystals on a line that are constant
  where the coordinate is invertible.
* `SatakeTheory.MainEquivalence.bijective_paramPullback_of_scaling`: algebras with a scaling.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open scoped Polynomial LaurentPolynomial

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A factor of a product is a factor with parameters. -/
theorem isIso_lift_prodMap {k : Type u} [CommRing k] (W : Prestack k) {E E' L : Prestack k}
    (c : E' ⟶ prod E L) [IsIso c] :
    IsIso (prod.lift (prod.map (𝟙 W) (c ≫ prod.fst E L)) (prod.snd W E' ≫ c ≫ prod.snd E L)) := by
  let a := prod.lift (prod.map (𝟙 W) (c ≫ prod.fst E L)) (prod.snd W E' ≫ c ≫ prod.snd E L)
  let b : prod (prod W E) L ⟶ prod W E' := prod.lift (prod.fst _ _ ≫ prod.fst _ _)
    (prod.lift (prod.fst _ _ ≫ prod.snd _ _) (prod.snd _ _) ≫ inv c)
  have ha₁ : a ≫ prod.fst _ _ = prod.map (𝟙 W) (c ≫ prod.fst E L) := prod.lift_fst _ _
  have ha₂ : a ≫ prod.snd _ _ = prod.snd _ _ ≫ c ≫ prod.snd _ _ := prod.lift_snd _ _
  have hb₁ : b ≫ prod.fst _ _ = prod.fst _ _ ≫ prod.fst _ _ := prod.lift_fst _ _
  have hb₂ : b ≫ prod.snd _ _ ≫ c = prod.lift (prod.fst _ _ ≫ prod.snd _ _) (prod.snd _ _) := by
    rw [← Category.assoc, prod.lift_snd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨b, prod.hom_ext ?_ ((cancel_mono c).1 (prod.hom_ext ?_ ?_)),
    prod.hom_ext (prod.hom_ext ?_ ?_) ?_⟩
  · rw [Category.assoc, hb₁, reassoc_of% ha₁, prod.map_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hb₂, prod.lift_fst,
      reassoc_of% ha₁, prod.map_snd, Category.id_comp, Category.assoc]
  · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hb₂, prod.lift_snd, ha₂,
      Category.id_comp, Category.assoc]
  · rw [Category.assoc, Category.assoc, reassoc_of% ha₁, prod.map_fst, Category.comp_id, hb₁,
      Category.id_comp]
  · rw [Category.assoc, Category.assoc, reassoc_of% ha₁, prod.map_snd, reassoc_of% hb₂,
      prod.lift_fst, Category.id_comp]
  · rw [Category.assoc, ha₂, reassoc_of% hb₂, prod.lift_snd, Category.id_comp]

variable {k : Type u} [Field k] (W : Prestack k) {A B C : CommAlgCat.{u} k}

section Homomorphisms

theorem prodMap_affineDeRham_comp (f : A ⟶ B) (g : B ⟶ C) :
    prod.map (𝟙 W) ((affineDeRham k).map g.op) ≫ prod.map (𝟙 W) ((affineDeRham k).map f.op) =
      prod.map (𝟙 W) ((affineDeRham k).map (f ≫ g).op) :=
  (prod.map_id_comp _ _).trans
    (congrArg (prod.map (𝟙 W)) ((affineDeRham k).map_comp g.op f.op).symm)

variable (A) in
theorem prodMap_affineDeRham_id : prod.map (𝟙 W) ((affineDeRham k).map (𝟙 A).op) = 𝟙 _ :=
  (congrArg (prod.map (𝟙 W)) ((affineDeRham k).map_id (op A))).trans (prod.map_id_id _ _)

variable (A) in
/-- The constants among the polynomials. -/
abbrev constantsHom : A ⟶ CommAlgCat.of k A[X] :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A A[X])

/-- The value of polynomials at an element. -/
abbrev evalHom (a : A) : CommAlgCat.of k A[X] ⟶ A :=
  CommAlgCat.ofHom ((Polynomial.aeval a).restrictScalars k)

variable (A) in
/-- The polynomials among the Laurent polynomials. -/
abbrev laurentHom : CommAlgCat.of k A[X] ⟶ CommAlgCat.of k A[T;T⁻¹] :=
  CommAlgCat.ofHom (Polynomial.toLaurentAlg.restrictScalars k)

/-- The homomorphism of polynomials. -/
abbrev polynomialHom (f : A ⟶ B) : CommAlgCat.of k A[X] ⟶ CommAlgCat.of k B[X] :=
  CommAlgCat.ofHom (Polynomial.mapAlgHom f.hom)

theorem constantsHom_comp_evalHom (a : A) : constantsHom A ≫ evalHom a = 𝟙 A :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => Polynomial.aeval_C a x)

theorem evalHom_comp (f : A ⟶ B) (a : A) :
    evalHom a ≫ f = polynomialHom f ≫ evalHom (f.hom a) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    exact (Polynomial.hom_eval₂ x (RingHom.id A) f.hom.toRingHom a).trans
      (Polynomial.eval₂_map f.hom.toRingHom (RingHom.id B) (f.hom a)).symm)

theorem surjective_evalHom (a : A) : Function.Surjective (evalHom a).hom := fun x =>
  ⟨Polynomial.C x, Polynomial.aeval_C a x⟩

theorem ker_evalHom_zero : RingHom.ker (evalHom (0 : A)).hom = Ideal.span {Polynomial.X} := by
  ext f
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, RingHom.mem_ker,
    Polynomial.coeff_zero_eq_aeval_zero]
  rfl

/-- A part of the spectrum, with parameters. -/
theorem exists_iso_prod_specDeRham (l : A ⟶ B) [Epi l] {S : Set (spectrumPoints A).obj}
    (hS : ∀ a b, SSet.Edge a b → a ∈ LanglandsTheory.Kashiwara.deRhamSet (spectrumPoints A) S →
      b ∈ LanglandsTheory.Kashiwara.deRhamSet (spectrumPoints A) S)
    (h : ∀ z, z ∈ S ↔ ∃ g, l ≫ g = pointHom z) :
    ∃ e : prod W ((affineDeRham k).obj (op B)) ≅ subprestack _ (subprestack.preimage_closed hS
        (prod.snd W ((affineDeRham k).obj (op A)))),
      e.hom ≫ subprestackMap _ _ = prod.map (𝟙 W) ((affineDeRham k).map l.op) := by
  obtain ⟨e, he⟩ := exists_iso_specDeRham l hS h
  exact exists_iso_of_isPullback hS e he (Tori.isPullback_prodMap_id W _)

end Homomorphisms

variable [CharZero k]

/-- Pullback of crystals along a homomorphism of algebras, with parameters. -/
abbrev paramPullback (f : A ⟶ B) := sheafPullback (prod.map (𝟙 W) ((affineDeRham k).map f.op))

theorem paramPullback_comp (f : A ⟶ B) (g : B ⟶ C) :
    paramPullback W f ⋙ paramPullback W g = paramPullback W (f ≫ g) := by
  rw [← sheafPullback_comp, prodMap_affineDeRham_comp]

variable (A) in
theorem paramPullback_id : paramPullback W (𝟙 A) = 𝟭 _ := by
  rw [paramPullback, prodMap_affineDeRham_id, sheafPullback_id]

variable (A) in
/-- Crystals do not see an affine line, with parameters. -/
theorem full_and_faithful_paramPullback_constantsHom :
    (paramPullback W (constantsHom A)).Full ∧ (paramPullback W (constantsHom A)).Faithful := by
  let D := affineDeRham k
  let L := D.obj (op (CommAlgCat.of k (MvPolynomial (Fin 1) k)))
  obtain ⟨c, _, hc⟩ : ∃ c : D.obj (op (CommAlgCat.of k A[X])) ⟶ prod (D.obj (op A)) L,
      IsIso c ∧ c ≫ prod.fst _ _ = D.map (constantsHom A).op := by
    have hα := isIso_lift_schemePoints A
    set α := FunctorToTypes.prod.lift ((Scheme.schemePoints (CommRingCat.of k)).map _) _
    obtain ⟨c, _, hc, -⟩ := LanglandsSpectral.exists_iso_functorDeRham_prod
      ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op A)))
      ((Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of k (MvPolynomial (Fin 1) k)))))
    exact ⟨(functorDeRham k).map α ≫ c, inferInstance, (Category.assoc _ _ _).trans
      ((congrArg ((functorDeRham k).map α ≫ ·) hc).trans ((functorDeRham k).map_comp α _).symm)⟩
  have : (sheafPullback (toPoint L)).Full :=
    (full_and_faithful_sheafPullback_toPoint_line (k := k)).1
  have : (sheafPullback (toPoint L)).Faithful :=
    (full_and_faithful_sheafPullback_toPoint_line (k := k)).2
  have := isIso_lift_prodMap W c
  have h := full_and_faithful_sheafPullback_comp
    (prod.lift (prod.map (𝟙 W) (c ≫ prod.fst _ L)) (prod.snd W _ ≫ c ≫ prod.snd _ L))
    (LanglandsSpectral.full_and_faithful_sheafPullback_prodFst (prod W (D.obj (op A))) L)
  rwa [prod.lift_fst, hc] at h

/-- **A crystal on a line that is constant where the coordinate is invertible** has the same
morphisms to constant crystals as its fibre at zero. -/
theorem bijective_map_evalHom_zero
    {P : qcohHo.obj (op (prod W ((affineDeRham k).obj (op (CommAlgCat.of k A[X])))))}
    {K : qcohHo.obj (op (prod W ((affineDeRham k).obj (op A))))}
    (e : Nonempty ((paramPullback W (laurentHom A)).obj P ≅
      (paramPullback W (laurentHom A)).obj ((paramPullback W (constantsHom A)).obj K)))
    (N : qcohHo.obj (op (prod W ((affineDeRham k).obj (op A))))) :
    Function.Bijective ((paramPullback W (evalHom (0 : A))).map :
      (P ⟶ (paramPullback W (constantsHom A)).obj N) → _) := by
  let T : CommAlgCat.of k A[X] := Polynomial.X
  let t := prod.snd W ((affineDeRham k).obj (op (CommAlgCat.of k A[X])))
  have h := cutOut_zeros T
  have := epi_of_surjective (surjective_evalHom (0 : A))
  have := epi_of_isLocalization (f := T) (l := laurentHom A) LaurentPolynomial.isLocalization
  obtain ⟨c, hc⟩ := exists_iso_prod_specDeRham W (evalHom (0 : A)) h.deRhamSet_closed
    (mem_zeros_iff_exists (f := T) (surjective_evalHom 0) ker_evalHom_zero)
  obtain ⟨d, hd⟩ := exists_iso_prod_specDeRham W (laurentHom A) h.deRhamSet_open_closed
    (mem_units_iff_exists (f := T) LaurentPolynomial.isLocalization)
  obtain ⟨_, _⟩ := full_and_faithful_paramPullback_constantsHom W A
  refine bijective_map_of_constant_open (K := K) h (isAffineMorphism_dgPointsMap_units T t) ?_ c hc
    ?_ N
  · rw [prodMap_affineDeRham_comp, constantsHom_comp_evalHom, prodMap_affineDeRham_id]
  · have := isEquivalence_sheafPullback_of_isIso d.hom
    have hd' : paramPullback W (laurentHom A) = restrictOver t h.deRhamSet_open_closed ⋙
      sheafPullback d.hom := by rw [paramPullback, ← hd, sheafPullback_comp]
    rw [hd'] at e
    exact ⟨(sheafPullback d.hom).preimageIso e.some⟩

/-- **The homology of a crystal along a scaling is its fibre at zero.** -/
theorem bijective_paramPullback_of_scaling {R : CommAlgCat.{u} k} {p : R ⟶ A} {i : A ⟶ R}
    {h : A ⟶ CommAlgCat.of k A[X]} (hpi : p ≫ i = 𝟙 R) (h₁ : h ≫ evalHom 1 = 𝟙 A)
    (h₀ : h ≫ evalHom 0 = i ≫ p) (hp : p ≫ h = p ≫ constantsHom A)
    (hi : h ≫ polynomialHom i = i ≫ constantsHom R)
    {K : qcohHo.obj (op (prod W ((affineDeRham k).obj (op A))))}
    (e : Nonempty ((paramPullback W (h ≫ laurentHom A)).obj K ≅
      (paramPullback W (constantsHom A ≫ laurentHom A)).obj K))
    (N : qcohHo.obj (op (prod W ((affineDeRham k).obj (op R))))) :
    Function.Bijective ((paramPullback W i).map : (K ⟶ (paramPullback W p).obj N) → _) := by
  have hcomp {B C D : CommAlgCat.{u} k} (f : B ⟶ C) (g : C ⟶ D) := paramPullback_comp W f g
  have hK := bijective_map_evalHom_zero W (P := (paramPullback W h).obj K) (K := K)
    (by rwa [← paramPullback_comp, ← paramPullback_comp] at e) ((paramPullback W p).obj N)
  have hN : (paramPullback W (constantsHom A)).obj ((paramPullback W p).obj N) =
      (paramPullback W h).obj ((paramPullback W p).obj N) :=
    congrArg (·.obj N) ((hcomp _ _).trans ((congrArg (paramPullback W) hp.symm).trans
      (hcomp _ _).symm))
  rw [hN] at hK
  obtain ⟨_, -⟩ := full_and_faithful_paramPullback_constantsHom W R
  refine bijective_map_of_ends (P := paramPullback W p) (e₁ := paramPullback W (evalHom 1))
    (F' := paramPullback W (polynomialHom i)) (c := paramPullback W (constantsHom R))
    (e₀' := paramPullback W (evalHom 0)) (e₁' := paramPullback W (evalHom 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hK
  · rw [hcomp, h₁, paramPullback_id]
  · rw [hcomp, hcomp, h₀]
  · rw [hcomp, hpi, paramPullback_id]
  · rw [hcomp, hcomp, evalHom_comp, map_zero]
  · rw [hcomp, hcomp, evalHom_comp, map_one]
  · rw [hcomp, hcomp, hi]
  · rw [hcomp, constantsHom_comp_evalHom, paramPullback_id]
  · rw [hcomp, constantsHom_comp_evalHom, paramPullback_id]

end SatakeTheory.MainEquivalence

end
