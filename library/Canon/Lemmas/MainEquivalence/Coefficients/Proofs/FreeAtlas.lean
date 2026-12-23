import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.MainEquivalence.Coefficients.PolynomialOperators
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.OfType
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback
import Canon.Lemmas.MainEquivalence.Punctured.FreeVariables
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.Homotopy

/-!
# Coefficients do not depend on the atlas

Along a map of points of a prestack that is an affine space on algebras a coefficient does not
change. So the coefficient of a half-twisted crystal for bundles of a given type is the same on all
free atlases of these bundles.

## Main results

* `BunUnipotent.IsFreeExtension.full_faithful_derivedPullback`: inverse images along affine spaces.
* `BunUnipotent.IsFreeExtension.nonempty_coefficient_iso`: maps of points.
* `MainEquivalence.CoefficientDatum.nonempty_coefficient_iso`: atlases.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (derivedPullback directImage directImageAdjunction)

namespace BunUnipotent.IsFreeExtension

variable {k : Type u} [Field k]

/-- A free extension is smooth. -/
theorem smooth {A B : CommAlgCat.{u} k} {j : A ⟶ B} {n : ℕ} {x : Fin n → B}
    (h : IsFreeExtension j x) : j.hom.toRingHom.Smooth := by
  obtain ⟨e, rfl⟩ := h.exists_iso_mvPolynomial
  have := (isMonomialBasis_mvPolynomial (Fin n) A).smooth
  exact RingHom.Smooth.comp (f := algebraMap A (MvPolynomial (Fin n) A))
    (RingHom.smooth_algebraMap.2 this)
    (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective)

/-- A free extension of a smooth algebra is smooth. -/
theorem smooth_of_smooth {A B : CommAlgCat.{u} k} [Algebra.Smooth k A] {j : A ⟶ B} {n : ℕ}
    {x : Fin n → B} (h : IsFreeExtension j x) : Algebra.Smooth k B := by
  obtain ⟨e, -⟩ := h.exists_iso_mvPolynomial
  have := (isMonomialBasis_mvPolynomial (Fin n) A).smooth
  have : Algebra.Smooth k (MvPolynomial (Fin n) A) := .comp k A _
  exact .of_equiv (CommAlgCat.algEquivOfIso e)

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Inverse images along affine spaces** are fully faithful. -/
theorem full_faithful_derivedPullback {A B : CommAlgCat.{u} k} [Algebra.Smooth k A]
    [Algebra.Smooth k B] {j : A ⟶ B} {n : ℕ} {x : Fin n → B} (h : IsFreeExtension j x) :
    (derivedPullback j.hom).Full ∧ (derivedPullback j.hom).Faithful := by
  let P := CommAlgCat.of k (Polynomial B)
  let c : B ⟶ P := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Polynomial B))
  have hext {C : CommAlgCat.{u} k} {f g : B ⟶ C} (h₁ : j ≫ f = j ≫ g)
      (h₂ : ∀ t, f (x t) = g (x t)) : f = g :=
    (h C (j ≫ g) fun t => g (x t)).unique ⟨h₁, h₂⟩ ⟨rfl, fun _ => rfl⟩
  obtain ⟨s, ⟨hs, hx⟩, -⟩ := h A (𝟙 A) 0
  obtain ⟨m, ⟨hm, hy⟩, -⟩ := h P (j ≫ c) fun t => Polynomial.C (x t) * Polynomial.X
  let v (b : B) : P ⟶ B := CommAlgCat.ofHom ((Polynomial.aeval b).restrictScalars k)
  have hv (b) : c ≫ v b = 𝟙 B := CommAlgCat.hom_ext (AlgHom.ext fun a => Polynomial.aeval_C b a)
  have hmv (b : B) (t) : (m ≫ v b) (x t) = x t * b :=
    (congrArg (v b) (hy t)).trans ((map_mul (v b).hom _ _).trans
      (congrArg₂ (· * ·) (Polynomial.aeval_C b (x t)) (Polynomial.aeval_X b)))
  refine full_and_faithful_derivedPullback_of_contraction (g := j.hom) (s := s.hom) (h := m.hom)
    (congrArg CommAlgCat.Hom.hom hs) (congrArg CommAlgCat.Hom.hom hm)
    (congrArg CommAlgCat.Hom.hom (hext (f := m ≫ v 1) (g := 𝟙 B) ?_ fun t => ?_))
    (congrArg CommAlgCat.Hom.hom (hext (f := m ≫ v 0) (g := s ≫ j) ?_ fun t => ?_))
  · rw [reassoc_of% hm, hv]
  · exact (hmv 1 t).trans (mul_one _)
  · rw [reassoc_of% hm, hv, reassoc_of% hs, Category.comp_id]
  · exact (hmv 0 t).trans ((mul_zero _).trans
      ((congrArg j (hx t)).trans (map_zero j.hom)).symm)

/-- **A coefficient does not change** along affine spaces. -/
theorem nonempty_coefficient_iso {Y : ClassicalPrestack k} {w c : Y.obj}
    [Algebra.Smooth k (Y.p.obj w)] [Algebra.Smooth k (Y.p.obj c)] {S : Type u} [CommRing S]
    [Algebra k S] [Algebra.Smooth k S] (m : w ⟶ c) {n : ℕ} {x : Fin n → Y.p.obj c}
    (h : IsFreeExtension (Y.p.map m) x) (f : S →ₐ[k] Y.p.obj w) (ψ : Y.p.obj w) :
    Nonempty (Joint.coefficient w f ψ ≅
      Joint.coefficient c ((Y.p.map m).hom.comp f) (Y.p.map m ψ)) := by
  let g : Y.p.obj w →ₐ[k] Y.p.obj c := (Y.p.map m).hom
  obtain ⟨_, _⟩ := h.full_faithful_derivedPullback
  have : IsIso (directImageAdjunction g).unit := inferInstance
  obtain ⟨i⟩ := Joint.nonempty_chartComplex_iso m
  obtain ⟨t⟩ := Joint.nonempty_exponentialTwist_comp_derivedPullback g ψ
  let e : Joint.chartComplex w ⋙ Joint.exponentialTwist ψ ⋙ derivedPullback g ≅
      Joint.chartComplex c ⋙ Joint.exponentialTwist (g ψ) :=
    Functor.isoWhiskerLeft (Joint.chartComplex w) t ≪≫
      Functor.isoWhiskerRight i (Joint.exponentialTwist (g ψ))
  exact ⟨Functor.isoWhiskerLeft (Joint.chartComplex w ⋙ Joint.exponentialTwist ψ)
      (Functor.isoWhiskerRight (asIso (directImageAdjunction g).unit) (directImage f)) ≪≫
    Functor.isoWhiskerRight e (directImage g ⋙ directImage f) ≪≫
    Functor.isoWhiskerLeft (Joint.chartComplex c ⋙ Joint.exponentialTwist (g ψ))
      (Joint.directImageComp f g).symm⟩

end BunUnipotent.IsFreeExtension

namespace MainEquivalence.CoefficientDatum

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {D : CoefficientDatum π j L} [Algebra.Smooth k D.type.algebra]

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k D.type.algebra] in
/-- The maps of algebras of bundles and of their points. -/
theorem toPoint_comp_map {E E' : BundlesOfType X π D.type} (m : E ⟶ E') :
    D.toPoint E ≫ (squareRootGerbe L).p.map (D.point.map m) = m.right.map ≫ D.toPoint E' :=
  (congrArg BunPoint.Hom.map (D.iso.inv.naturality m)).symm

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k D.type.algebra] in
/-- An affine space over the algebra of a bundle is one over the algebra of its point. -/
theorem isFreeExtension_point {E E' : BundlesOfType X π D.type} {m : E ⟶ E'} {n : ℕ}
    {x : Fin n → E'.right.algebra}
    (h : BunUnipotent.IsFreeExtension ((BundlesOfType.toAlgebra X π D.type).map m) x) :
    BunUnipotent.IsFreeExtension ((squareRootGerbe L).p.map (D.point.map m))
      fun t => D.toPoint E' (x t) :=
  h.of_iso ((bunStack X G).p.mapIso (D.iso.app E).symm)
    ((bunStack X G).p.mapIso (D.iso.app E').symm) (toPoint_comp_map m)

/-- The coefficients on two bundles of the same type, if the algebra of one is an affine space over
that of the other one. -/
theorem nonempty_coefficient_iso_of_isFreeExtension {E E' : BundlesOfType X π D.type} (m : E ⟶ E')
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj E))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj E'))] {n : ℕ}
    {x : Fin n → E'.right.algebra}
    (h : BunUnipotent.IsFreeExtension ((BundlesOfType.toAlgebra X π D.type).map m) x) :
    Nonempty (D.coefficient E ≅ D.coefficient E') := by
  obtain ⟨i⟩ := (isFreeExtension_point h).nonempty_coefficient_iso (Y := squareRootGerbe L)
    (D.point.map m) (E.hom.map ≫ D.toPoint E).hom (D.toPoint E (D.function E))
  have h₁ : ((squareRootGerbe L).p.map (D.point.map m)).hom.comp (E.hom.map ≫ D.toPoint E).hom =
      (E'.hom.map ≫ D.toPoint E').hom :=
    congrArg CommAlgCat.Hom.hom ((Category.assoc E.hom.map (D.toPoint E) _).trans
      ((congrArg (E.hom.map ≫ ·) (toPoint_comp_map m)).trans
        ((Category.assoc E.hom.map m.right.map (D.toPoint E')).symm.trans
          (congrArg (· ≫ D.toPoint E') (congrArg BunPoint.Hom.map (StructuredArrow.w m))))))
  have h₂ : (squareRootGerbe L).p.map (D.point.map m) (D.toPoint E (D.function E)) =
      D.toPoint E' (D.function E') :=
    (ConcreteCategory.congr_hom (toPoint_comp_map m) _).trans
      (congrArg (D.toPoint E') (D.map_function m))
  rw [h₁, h₂] at i
  exact ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) i⟩

/-- **The coefficient does not depend on the free atlas.** -/
theorem nonempty_coefficient_iso {b b' : BundlesOfType X π D.type}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b'))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π D.type) b)
    (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X π D.type) b') :
    Nonempty (D.coefficient b ≅ D.coefficient b') := by
  obtain ⟨c, hc, n, x, hx⟩ := hb b'
  obtain ⟨c', hc', n', x', hx'⟩ := hb' b
  let e : c'.pt ≅ c.pt := hc'.coconePointUniqueUpToIso (Limits.BinaryCofan.isColimitFlip hc)
  have he : c'.inl ≫ e.hom = c.inr :=
    hc'.comp_coconePointUniqueUpToIso_hom (Limits.BinaryCofan.isColimitFlip hc) ⟨.left⟩
  have hx'' := hx'.of_iso (.refl _) ((BundlesOfType.toAlgebra X π D.type).mapIso e)
    (j' := (BundlesOfType.toAlgebra X π D.type).map c.inr) (by
      rw [← he, Functor.map_comp]
      exact Category.id_comp _)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj c.pt)) :=
    (isFreeExtension_point (E := b') (E' := c.pt) (m := c.inl) hx).smooth_of_smooth
  obtain ⟨i⟩ := nonempty_coefficient_iso_of_isFreeExtension (E := b) (E' := c.pt) c.inr hx''
  obtain ⟨i'⟩ := nonempty_coefficient_iso_of_isFreeExtension (E := b') (E' := c.pt) c.inl hx
  exact ⟨i ≪≫ i'.symm⟩

end MainEquivalence.CoefficientDatum

end
