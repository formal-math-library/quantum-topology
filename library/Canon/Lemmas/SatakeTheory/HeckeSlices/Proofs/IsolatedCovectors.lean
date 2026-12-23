import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointLocalisation
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ChainSlice
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.EqualPoints

/-!
# Covectors of isolated modifications

A covector of the parameters of a versal bundle may be that of a modification by a general loop
which is singled out by its Higgs field.  Then it satisfies the criterion for the characteristic
covectors of the values of functors that are given by modifications.

## Main results

* `SatakeTheory.HeckeSlices.HasExtendedValues.prop_of_forall`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.HeckeSlices

/-- Points with values in a field extend to algebraically closed fields. -/
theorem exists_hom_isAlgClosed {k : Type u} [Field k] {E : ClassicalPrestack k} {e : E.obj}
    (he : IsField (E.p.obj e)) : ∃ (v : E.obj) (_ : e ⟶ v) (hv : IsField (E.p.obj v)),
      letI := hv.toField; IsAlgClosed (E.p.obj v) := by
  have := he.isDomain
  let q : PrimeSpectrum (E.p.obj e) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨v, g, -, hv, hv', -⟩ :=
    exists_field_extension (.id E.toBasedCategory) he (𝟙 e) (𝟙 e) q (by rfl)
  exact ⟨v, g, hv, hv'⟩

/-- A point of a product over a constant one has a constant component. -/
theorem comp_eq_ofId {k : Type u} [Field k] {A B : CommAlgCat.{u} k}
    {Y Z Γ : Over (Spec (CommRingCat.of k))} {e : testScheme A ⟶ Y ⨯ Z} {j : Z ⟶ Γ}
    {y₀ : testScheme (.of k k) ⟶ Γ}
    (he : e ≫ prod.snd ≫ j = testHom (CommAlgCat.ofHom (Algebra.ofId k A)) ≫ y₀) (n : A ⟶ B)
    {a : testScheme B ⟶ Y} {p : testScheme B ⟶ Z} (h : testHom n ≫ e = prod.lift a p) :
    p ≫ j = testHom (CommAlgCat.ofHom (Algebra.ofId k B)) ≫ y₀ := by
  have h₁ : CommAlgCat.ofHom (Algebra.ofId k A) ≫ n = CommAlgCat.ofHom (Algebra.ofId k B) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  rw [← prod.lift_snd a p, ← h, Category.assoc, Category.assoc, he, ← h₁, testHom_comp,
    Category.assoc]

/-- A point of the parameters with a constant lattice. -/
theorem exists_constant_point {k : Type u} [Field k] {R K : CommAlgCat.{u} k}
    {Γ : Over (Spec (CommRingCat.of k))} {U : Γ.left.Opens} (φ : (R : Type u) →ₐ[k] K)
    {y₀ : testScheme (.of k k) ⟶ Γ} (h : Set.range y₀.left ⊆ U) :
    ∃ t : testScheme K ⟶ testScheme R ⨯ openPart U,
      t ≫ prod.snd ≫ openPartι U = testHom (CommAlgCat.ofHom (Algebra.ofId k K)) ≫ y₀ ∧
        t ≫ prod.fst = testHom (CommAlgCat.ofHom φ) := by
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : testScheme (.of k k) ⟶ openPart U, y₁ ≫ openPartι U = y₀ := by
    have h₁ : Set.range y₀.left ⊆ Set.range U.ι := by rwa [U.range_ι]
    exact ⟨Over.homMk (IsOpenImmersion.lift U.ι y₀.left h₁) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Γ.hom) (IsOpenImmersion.lift_fac _ _ h₁)).trans (Over.w y₀))),
        Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h₁)⟩
  refine ⟨prod.lift (testHom (CommAlgCat.ofHom φ))
    (testHom (CommAlgCat.ofHom (Algebra.ofId k K)) ≫ y₁), ?_, prod.lift_fst _ _⟩
  rw [prod.lift_snd_assoc, Category.assoc, hy₁]

/-- The parameters do not change under a map of the second component. -/
theorem testHom_id_comp {k : Type u} [Field k] {K : CommAlgCat.{u} k}
    {Y Z Γ : Over (Spec (CommRingCat.of k))} {t : testScheme K ⟶ Y ⨯ Z} {p : testScheme K ⟶ Y}
    (h : t ≫ prod.fst = p) (j : Z ⟶ Γ) :
    testHom (𝟙 K) ≫ p = (t ≫ prod.map (𝟙 Y) j) ≫ prod.fst := by
  rw [testHom_id, Category.id_comp, Category.assoc, prod.map_fst, Category.comp_id, h]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : DiscFrame hV hs hx b.torsor} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} [IsClosedImmersion i.left]
  {U : Γ.left.Opens} {L : StackLine (bunStack X (hopfGroup k H))}

omit [CharZero k] in
/-- The lattice of a modification over a constant one. -/
theorem latticePoint_eq_of_hom {e : (schemePoints (testScheme b.algebra ⨯ openPart U)).obj}
    {y₀ : testScheme (.of k k) ⟶ Γ} (he : e.2 ≫ prod.snd ≫ openPartι U =
      testHom (CommAlgCat.ofHom (Algebra.ofId k e.1)) ≫ y₀) {v : (typedRoots σ i U L).obj}
    (n : e ⟶ (typedRootForget σ i U L).obj v) :
    latticePoint σ i U v.point ≫ openPartι U =
      testHom (CommAlgCat.ofHom (Algebra.ofId k (Hecke.heckePt v.point.obj).algebra)) ≫ y₀ :=
  comp_eq_ofId he n.1 n.2

variable [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {T : BorelTorus k H Λ}
  {l m : Λ →+ ℤ} {A : Type u} [CommRing A] [Algebra k A]
  {F : Transforms.Crystals (squareRootGerbe L)} {α : A →ₐ[k] End F}
  {c : FramedPoint hV hs (squareRootGerbeProj L)}

/-- **Isolated covectors** satisfy the criterion for the covectors of a value. -/
theorem HasExtendedValues.prop_of_forall (hH : IsReductive k H) (hc : c.IsVersal (2 * N))
    (hc' : Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj c.point)))
    {z : (squareRootGerbe L).obj} (hz : IsField (BunPoint.algebra z.point))
    (hz' : letI := hz.toField; IsAlgClosed (BunPoint.algebra z.point))
    {φ : ((bundleAt c.point).algebra : Type u) →ₐ[k] BunPoint.algebra z.point}
    {off : MapOver (graphsComplementι (paramTuple (oneTuple c.position) φ))
      ((bundleAt c.point).torsor.pullback (offToBase (oneTuple c.position) φ))
        (BunPoint.torsor z.point)}
    {ξ : Covector (specPoint (CommAlgCat.ofHom φ))}
    {η : Covector (X := bunStack X (hopfGroup k H)) z.point}
    (hξ : HasExtendedValues c.frame ξ (M := ⟨φ, BunPoint.torsor z.point, off⟩) η) {ζ : Covector z}
    (hη : ∀ ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ z)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
        η.toFun g.point D = ζ.toFun g D)
    {χ : A →ₐ[k] BunPoint.algebra z.point} [IsDomain ((squareRootGerbe L).p.obj z)]
    (hζ : Transforms.Crystals.IsCharacteristic (x := z) α χ ζ) {g₀ : LoopGroup k H k}
    (hg₀ : OneLabel.HasLevel ρ N g₀)
    {τ : discOver k (BunPoint.algebra z.point) ⟶ (BunPoint.torsor z.point).tot}
    (hτ : IsLoopFrame c.frame ⟨φ, BunPoint.torsor z.point, off⟩
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k _)) g₀) τ)
    (hθ : T.SinglesOut l (pointForm hV hs (le_preimage_paramTuple c.le_preimage φ) hτ.comp_proj η)
      (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k _)) g₀))
    (hl : T.IsDominant l) (hm : T.grassmannianPoint m ∈ T.arcOrbit l)
    (hi : Set.range i.left ⊆ ρ.schubertVariety T N m)
    {h₀ : IsLoopClass ρ N (loopTorsorClass k H (.of k k) g₀)} {y₀ : testScheme (.of k k) ⟶ Γ}
    (hy₀ : y₀ ≫ i = classWindow h₀)
    (hT : ∀ (K : CommAlgCat.{u} k) (_ : IsField K) (y : testScheme (dual K) ⟶ Γ),
      testHom (dualπ K) ≫ y = testHom (CommAlgCat.ofHom (Algebra.ofId k K)) ≫ y₀ →
      ∃ (a : ArcGroup k H (dual K)) (_ : pointsMap k H (PowerSeries.mapAlgHom (dualπ K).hom) a = 1)
        (h₁ : IsLoopClass ρ N (loopTorsorClass k H (dual K) (ArcGroup.toLoopGroup k H _ a *
          pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k (dual K))) g₀))),
        y ≫ i = classWindow h₁)
    {O : Γ.left.Opens} (hO : O ≤ U) (hyO : Set.range y₀.left ⊆ O) {Q : Prop}
    (hQ : ∀ S : Set Γ.left, S.Finite → S ⊆ O →
      (∀ U, HasLoop i U → ∀ w : (typedRoots c.frame i U L).obj,
        IsCompatiblePoint (x := specPoint (CommAlgCat.ofHom φ)) (typedBase c.frame i U L)
          (typedKind c.frame i U L) (typedResult c.frame i U L) α χ ξ w →
            U.ι '' support ((typedKind c.frame i U L).obj w) ⊆ S) →
      ∀ {e : (schemePoints (testScheme (bundleAt c.point).algebra ⨯ openPart U)).obj}
        (m : specPoint (CommAlgCat.ofHom φ) ⟶ ((typedInclusion (bundleAt c.point).algebra U).comp
          (schemeMap prod.fst)).obj e), IsField ((schemePoints _).p.obj e) →
        (∀ (w : (typedRoots c.frame i U L).obj) (n : e ⟶ (typedRootForget c.frame i U L).obj w),
          IsField ((typedRoots c.frame i U L).p.obj w) → ∃ v, ∃ f : w ⟶ v,
            IsEqualPoint (x := specPoint (CommAlgCat.ofHom φ)) (typedBase c.frame i U L)
              (typedResult c.frame i U L) α χ ξ
                (m ≫ ((typedInclusion (bundleAt c.point).algebra U).comp
                  (schemeMap prod.fst)).map (n ≫ (typedRootForget c.frame i U L).map f))) → Q) :
    Q := by
  have h₁ : (Set.range y₀.left).Finite := by
    have : Subsingleton (testScheme (CommAlgCat.of k k)).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    exact Set.finite_range _
  obtain ⟨t, ht, ht'⟩ := exists_constant_point (R := (bundleAt c.point).algebra)
    (K := BunPoint.algebra z.point) (U := U) φ (hyO.trans hO)
  let e : (schemePoints (testScheme (bundleAt c.point).algebra ⨯ openPart U)).obj :=
    ⟨BunPoint.algebra z.point, t⟩
  let n₀ : specPoint (CommAlgCat.ofHom φ) ⟶ ((typedInclusion (bundleAt c.point).algebra U).comp
      (schemeMap prod.fst)).obj e := ⟨𝟙 _, testHom_id_comp ht' (openPartι U)⟩
  refine hQ _ h₁ hyO (fun U' _ w hw ↦ ?_) n₀ ?_ fun w n hw ↦ ?_
  · exact hξ.image_support_subset hH hc hz hz' rfl hg₀ hτ hθ hl hm hi hy₀ hw
  · exact hz
  · obtain ⟨v, f, hv, hv'⟩ := exists_hom_isAlgClosed hw
    exact ⟨v, f, hξ.isEqualPoint hH hz hz' hη hζ hτ hθ hy₀ hT hv hv' _
      (latticePoint_eq_of_hom (e := e) ht (n ≫ (typedRootForget c.frame i U L).map f))⟩

end SatakeTheory.HeckeSlices

end
