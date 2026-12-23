import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.BaseChange
import Canon.Lemmas.MainEquivalence.Hecke.NearbySections
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPointMaps
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.SmoothCovers
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Coefficients of crystals on bundles with a further point of the curve

Let the loops of a Whittaker orbit at a rational point change a bundle with a section on the disc
there.  A crystal on bundles with a square root and a point `y` of the curve has coefficients at the
changed bundles, for a point `y` off the first one that may move with the bundle.  Whether they
vanish can be seen after smooth changes of the base.  So the bundle may have a section on the disc
at `y`, too.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasNoCoefficientAt`: the coefficients vanish.
* `SatakeTheory.MainEquivalence.hasNoCoefficientAt_of_sections`: it is enough that they do for bundles
  with sections on the disc at `y`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor LanglandsSpectral Opposite
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- The points of a scheme after two changes of the base. -/
theorem testHom_comp_comp {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) (y : testScheme R ⟶ X) :
    testHom (f ≫ g) ≫ y = testHom g ≫ testHom f ≫ y :=
  (congrArg (· ≫ y) ((algSpec (CommRingCat.of k)).map_comp g.op f.op)).trans (Category.assoc _ _ _)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

/-- After a smooth change of the base a bundle has a section on the disc at a moving point, and the
point lies in an affine open part of the curve with a coordinate. -/
theorem exists_pointSection_push [Algebra.FiniteType k H]
    (P : OffPoint (hopfGroup k H) (pointCover ht))
    [Algebra.Smooth k P.algebra] (y : testScheme P.algebra ⟶ X) (p : PrimeSpectrum P.algebra) :
    ∃ (B : CommAlgCat.{u} k) (f : P.algebra ⟶ B) (_ : Algebra.Smooth k B),
      f.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) ∧
      ∃ (E : Glueing (P.push f)) (_ : PointSection E.toBun (testHom f ≫ y)) (V : X.left.Opens)
        (s : Γ(X.left, V)), IsAffineOpen V ∧ IsCoordinate X.hom s ∧
          ⊤ ≤ (testHom f ≫ y).left ⁻¹ᵁ V := by
  obtain ⟨E₀⟩ := Glueing.nonempty P
  obtain ⟨Q, n, hn, hp, ⟨σ⟩, V, s, hV, hs, hy⟩ := PointSection.exists_near E₀.toBun y p
  have hQ : Algebra.Smooth k Q.algebra := RingHom.smooth_algebraMap.1
    (n.map.hom.comp_algebraMap ▸ (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k P.algebra›).comp hn)
  obtain ⟨E⟩ := Glueing.nonempty (P.push n.map)
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := (bunStack X (hopfGroup k H)).existsUnique_factor n
    (E₀.hom E (P.toPush n.map)) (𝟙 Q.algebra) (Category.comp_id _).symm
  exact ⟨Q.algebra, n.map, hQ, hn, hp, E, σ.map χ ((Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (((algSpec (CommRingCat.of k)).map_id _).symm.trans
      (congrArg testHom hχ.symm)))), V, s, hV, hs, hy⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine (bunStack X (hopfGroup k H))} {ι : Type u} {Λ Λ' : Type*} [AddCommGroup Λ]
  [AddCommGroup Λ']

variable (ht) (D : CellDatum k H ι Λ Λ') (b : D.P.Base) (m : ι → ℤ)
  (M : StableHomotopy (Prestack.isStableCategory_qcoh
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)) in
/-- Crystals on bundles with a square root and a point of the curve, without coefficients at the
bundles that the loops of the orbit of `1` make of a given one, with a point `y`. -/
def HasNoCoefficientAt (P : OffPoint (hopfGroup k H) (pointCover ht)) [Algebra.Smooth k P.algebra]
    (y : testScheme P.algebra ⟶ X) : Prop :=
  ∀ {z : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj}
    [Algebra.Smooth k (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj z)]
    (Q : Glueing ((P.push (toOrbit D b m 0 P.algebra)).move
      (loopSection k H _ (D.orbitLoop b m 0 P.algebra))))
    (h : Q.toBun ⟶ (squareRootGerbeProj L).obj z.fst), IsIso h.map →
    (z.snd.2 = fun _ =>
      testHom (toOrbit D b m 0 P.algebra ≫ h.map ≫ eqToHom z.base_eq.symm) ≫ y) →
    IsZero ((Joint.coefficient z (toOrbit D b m 0 P.algebra ≫ h.map).hom
      (h.map.hom (D.orbitCharacter b m 0 P.algebra))).obj M)

variable [Algebra.FiniteType k H] [Finite ι] {D : CellDatum k H ι Λ Λ'} {b : D.P.Base} {m : ι → ℤ}
  {M : StableHomotopy (Prestack.isStableCategory_qcoh
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)}

/-- Coefficients vanish if they do after smooth changes of the base that reach all points. -/
theorem HasNoCoefficientAt.of_push {P : OffPoint (hopfGroup k H) (pointCover ht)}
    [Algebra.Smooth k P.algebra] {y : testScheme P.algebra ⟶ X}
    (hP : ∀ p : PrimeSpectrum P.algebra, ∃ (B : CommAlgCat.{u} k) (f : P.algebra ⟶ B)
      (_ : Algebra.Smooth k B), f.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) ∧
          HasNoCoefficientAt ht D b m M (P.push f) (testHom f ≫ y)) :
    HasNoCoefficientAt ht D b m M P y := by
  intro z _ Q h hh hz
  refine isZero_of_forall_derivedPullback fun p => ?_
  obtain ⟨B, f, _, hf, hp, hB⟩ := hP p
  refine ⟨B, inferInstance, f, hf, hp, ?_⟩
  let W := (squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))
  let Z := bunStack X (hopfGroup k H)
  let V (R : CommAlgCat.{u} k) := CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m 0) R)
  let φ : V P.algebra ⟶ V B := CommAlgCat.ofHom (MvPolynomial.mapAlgHom f.hom)
  have hφ : toOrbit D b m 0 P.algebra ≫ φ = f ≫ toOrbit D b m 0 B :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => MvPolynomial.map_C _ _)
  have hX (i) : φ.hom (MvPolynomial.X i) = MvPolynomial.X i := MvPolynomial.map_X _ _
  let g (R : CommAlgCat.{u} k) : (pointCover ht).meet.obj (op (V R)) ⟶ hopfGroup k H :=
    loopSection k H (V R) (D.orbitLoop b m 0 R)
  have hg : (pointCover ht).meet.map φ.op ≫ g P.algebra = g B :=
    (puncturedDiscOverMap_loopSection k H φ _).trans
      (congrArg (loopSection k H (V B)) (D.map_orbitLoop_eq b m 0 hX))
  obtain ⟨Q'⟩ := Glueing.nonempty (((P.push f).push (toOrbit D b m 0 B)).move (g B))
  let μ : P.push (toOrbit D b m 0 P.algebra) ⟶ (P.push f).push (toOrbit D b m 0 B) :=
    OffPoint.factor (P.toPush _) (P.toPush f ≫ (P.push f).toPush (toOrbit D b m 0 B)) φ hφ.symm
  let q : Q.toBun ⟶ Q'.toBun := Q.hom Q' (OffPoint.moveHom μ hg)
  let a : V P.algebra ⟶ W.p.obj z := h.map
  have ha : IsIso a := hh
  obtain ⟨z', n, hn⟩ := W.exists_lift z (inv a ≫ φ)
  have ez : W.p.obj z' = V B := @IsHomLift.codomain_eq _ _ _ _ W.p _ _ _ _ (inv a ≫ φ) n hn
  have en : a ≫ W.p.map n = φ ≫ eqToHom ez.symm := by
    refine (congrArg (a ≫ ·) (@IsHomLift.fac' _ _ _ _ W.p _ _ _ _ (inv a ≫ φ) n hn)).trans ?_
    simp
  let ν : Q.toBun ⟶ (squareRootGerbeProj L).obj z'.fst := h ≫ (squareRootGerbeProj L).map n.fst
  obtain ⟨e', ⟨he', hq⟩, -⟩ := Z.existsUnique_factor q ν (eqToHom ez.symm) en.symm
  let a' : V B ⟶ W.p.obj z' := e'.map
  have ha' : a' = eqToHom ez.symm := he'
  have he : IsIso a' := ha' ▸ inferInstance
  have key : a ≫ W.p.map n = φ ≫ a' := en.trans (congrArg (φ ≫ ·) ha'.symm)
  have h₀ (R : CommAlgCat.{u} k) : Algebra.Smooth R (V R) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have hB' : Algebra.Smooth k (V B) := .comp k B _
  have hz' : Algebra.Smooth k (W.p.obj z') := ez.symm ▸ hB'
  have hs : (toOrbit D b m 0 P.algebra ≫ a).hom.toRingHom.Smooth :=
    (RingHom.smooth_algebraMap.2 (h₀ P.algebra)).comp (.of_bijective (f := a.hom.toRingHom)
      (ConcreteCategory.bijective_of_isIso a))
  have hp' : IsPushout (toOrbit D b m 0 P.algebra ≫ a) f (W.p.map n)
      (toOrbit D b m 0 B ≫ a') :=
    (CommAlgCat.isPushout_mvPolynomial f.hom (D.OrbitIndex b m 0)).of_iso (Iso.refl _)
      (asIso a) (Iso.refl _) (asIso a') (Category.id_comp _).symm
      ((Category.comp_id f).trans (Category.id_comp f).symm) key.symm (Category.id_comp _).symm
  obtain ⟨i⟩ := Joint.nonempty_coefficient_comp_derivedPullback (X := W) n
    (f := (toOrbit D b m 0 P.algebra ≫ a).hom) hs hp'
    (a.hom (D.orbitCharacter b m 0 P.algebra))
  have hψ : (W.p.map n).hom (a.hom (D.orbitCharacter b m 0 P.algebra)) =
      a'.hom (D.orbitCharacter b m 0 B) :=
    (congrArg (fun φ => φ.hom (D.orbitCharacter b m 0 P.algebra)) key).trans
      (congrArg a'.hom (D.map_orbitCharacter_eq b m 0 hX))
  rw [hψ] at i
  refine (hB Q' e' he ?_).of_iso (i.app M)
  have hn' : n.snd.val = eqToHom z.base_eq ≫ W.p.map n ≫ eqToHom z'.base_eq.symm :=
    @IsHomLift.fac' _ _ _ _ (pointsStack X (Labels.{u} 0)).p _ _ _ _ _ n.snd
      (ClassicalPrestack.FiberProductPoint.isHomLift_snd n)
  refine n.snd.2.symm.trans (funext fun i => ?_)
  have hy : z.snd.2 i = _ := congrFun hz i
  refine (congrArg (testHom n.snd.val ≫ ·) hy).trans ?_
  have hc {R S T : CommAlgCat.{u} k} (e : S = R) (g : R ⟶ T) :
      eqToHom e.symm ≫ eqToHom e ≫ g = g := by simp
  have key' := reassoc_of% key
  have hφ' := reassoc_of% hφ
  have e₁ : (toOrbit D b m 0 P.algebra ≫ a ≫ eqToHom z.base_eq.symm) ≫ n.snd.val =
      f ≫ toOrbit D b m 0 B ≫ a' ≫ eqToHom z'.base_eq.symm := by
    refine (congrArg (_ ≫ ·) hn').trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (toOrbit D b m 0 P.algebra ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (hc z.base_eq _)).trans (key' _)))).trans (hφ' _)
  exact (testHom_comp_comp _ _ y).symm.trans
    ((congrArg (testHom · ≫ y) e₁).trans (testHom_comp_comp _ _ y))

variable (D b m M) in
/-- **Coefficients vanish if they do for bundles with a section on the disc at the moving point**,
where the point lies in an affine open part of the curve with a coordinate. -/
theorem hasNoCoefficientAt_of_sections
    (h : ∀ (P : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k P.algebra)
      (y : testScheme P.algebra ⟶ X), ratPointImage x ∉ Set.range y.left → ∀ E : Glueing P,
        PointSection E.toBun y → ∀ {V : X.left.Opens} {s : Γ(X.left, V)}, IsAffineOpen V →
          IsCoordinate X.hom s → ⊤ ≤ y.left ⁻¹ᵁ V → HasNoCoefficientAt ht D b m M P y)
    (P : OffPoint (hopfGroup k H) (pointCover ht)) [Algebra.Smooth k P.algebra]
    (y : testScheme P.algebra ⟶ X) (hy : ratPointImage x ∉ Set.range y.left) :
    HasNoCoefficientAt ht D b m M P y :=
  HasNoCoefficientAt.of_push fun p => by
    obtain ⟨B, f, hB, hf, hp, E, σ, V, s, hV, hs, hy'⟩ := exists_pointSection_push P y p
    exact ⟨B, f, hB, hf, hp, h (P.push f) hB _ (fun ⟨a, ha⟩ => hy ⟨_, ha⟩) E σ hV hs hy'⟩

end SatakeTheory.MainEquivalence

end
