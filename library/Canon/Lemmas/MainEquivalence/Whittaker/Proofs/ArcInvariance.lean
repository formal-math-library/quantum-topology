import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.BaseChange
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPointMaps
import Canon.Lemmas.MainEquivalence.Kernels.LocalRoots
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.SmoothCovers
import Canon.Lemmas.MainEquivalence.Uniformisation.ArcGlueing
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopForm
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepFamilies

/-!
# Coefficients of families of bundles that differ by an arc

Let two families of bundles with sections on the disc be the same over a smooth cover of one of
them, up to the sections, which differ by an arc that is trivial to high order. The loops of a
Whittaker orbit carry the arc to an arc, so they make the same bundles of both. Hence the
coefficients of a crystal over the first family vanish if those over the second one do, for any
square roots.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.nonempty_coefficient_comp_derivedPullback`: coefficients
  after a change of the base.
* `SatakeTheory.MainEquivalence.isZero_coefficient_of_arc`: coefficients after a change by an arc.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor LanglandsSpectral Opposite
open scoped PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Changes of the coefficients keep arcs that are `1` to some order. -/
theorem pointsMap_map_eq_one {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {N : ℕ} {a : ArcGroup k H A}
    (ha : pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : A⟦X⟧) ^ N})) a = 1)
    (f : A →ₐ[k] B) : pointsMap k H (Ideal.Quotient.mkₐ k
      (Ideal.span {(PowerSeries.X : B⟦X⟧) ^ N})) (ArcGroup.map k H f a) = 1 := by
  let q := Ideal.quotientMapₐ (Ideal.span {(PowerSeries.X : B⟦X⟧) ^ N}) (PowerSeries.mapAlgHom f)
    (I := Ideal.span {(PowerSeries.X : A⟦X⟧) ^ N}) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow,
        show PowerSeries.mapAlgHom f (PowerSeries.X : A⟦X⟧) = .X from PowerSeries.map_X _]
      exact Ideal.mem_span_singleton_self _)
  exact (congrArg (pointsMap k H q) ha).trans (map_one _)

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {ι : Type u} [Finite ι] {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  {D : CellDatum k H ι Λ Λ'} {b : D.P.Base} {m : ι → ℤ}

/-- The coefficients on an orbit after a change of the base. -/
theorem RegluedRoot.nonempty_coefficient_comp_derivedPullback {C : DiscCover X} {ν : Λ'}
    {P : OffPoint (hopfGroup k H) C} [Algebra.Smooth k P.algebra]
    {g : C.meet.obj (op (.of k (MvPolynomial (D.OrbitIndex b m ν) P.algebra))) ⟶ hopfGroup k H}
    (c : RegluedRoot L P (toOrbit D b m ν P.algebra) g)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] {B : CommAlgCat.{u} k}
    [Algebra.Smooth k B] (f : P.algebra ⟶ B) {R : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj R)] (n : c.point ⟶ R)
    (d : .of k (MvPolynomial (D.OrbitIndex b m ν) B) ≅ (squareRootGerbe L).p.obj R)
    (h : c.hom.map ≫ (squareRootGerbe L).p.map n =
      CommAlgCat.ofHom (MvPolynomial.mapAlgHom f.hom) ≫ d.hom) :
    Nonempty (c.coefficient (D.orbitCharacter b m ν P.algebra) ⋙ Joint.derivedPullback f.hom ≅
      ofHalfTwisted L ⋙ Joint.coefficient R (toOrbit D b m ν B ≫ d.hom).hom
        (d.hom.hom (D.orbitCharacter b m ν B))) := by
  have := c.isIso
  let f₀ := toOrbit D b m ν P.algebra
  have h₀ : Algebra.Smooth P.algebra (MvPolynomial (D.OrbitIndex b m ν) P.algebra) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have hf : (f₀ ≫ c.hom.map).hom.toRingHom.Smooth :=
    (RingHom.smooth_algebraMap.2 h₀).comp (.of_bijective (f := c.hom.map.hom.toRingHom)
      (ConcreteCategory.bijective_of_isIso c.hom.map))
  have hp : IsPushout (f₀ ≫ c.hom.map) f ((squareRootGerbe L).p.map n)
      (toOrbit D b m ν B ≫ d.hom) :=
    (CommAlgCat.isPushout_mvPolynomial f.hom (D.OrbitIndex b m ν)).of_iso (Iso.refl _)
      (asIso c.hom.map) (Iso.refl _) d (Category.id_comp _).symm
      ((Category.comp_id f).trans (Category.id_comp f).symm) h.symm (Category.id_comp _).symm
  obtain ⟨i⟩ := Joint.nonempty_coefficient_comp_derivedPullback n hf hp
    (c.hom.map.hom (D.orbitCharacter b m ν P.algebra))
  have hψ : ((squareRootGerbe L).p.map n).hom (c.hom.map.hom (D.orbitCharacter b m ν P.algebra)) =
      d.hom.hom (D.orbitCharacter b m ν B) :=
    (congrArg (fun φ => φ.hom (D.orbitCharacter b m ν P.algebra)) h).trans
      (congrArg d.hom.hom (D.map_orbitCharacter_eq b m ν (f := MvPolynomial.mapAlgHom f.hom)
        (MvPolynomial.map_X _)))
  rw [hψ] at i
  exact ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) i⟩

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

open scoped MonObj in
/-- **Families of bundles that differ by an arc have the same coefficients**, if the loops of the
orbit carry the arc to an arc. -/
theorem isZero_coefficient_of_arc {ν : Λ'} {P Q : OffPoint (hopfGroup k H) (pointCover ht)}
    [Algebra.Smooth k P.algebra] [Algebra.Smooth k Q.algebra] {A : CommAlgCat.{u} k}
    {i : Q.algebra ⟶ A} (hi : i.hom.toRingHom.Smooth)
    (hi' : Function.Surjective (PrimeSpectrum.comap i.hom.toRingHom)) {j : P.algebra ⟶ A} {N : ℕ}
    (hN : KeepsArcs N (D.orbitPoint b m ν k)) {a : ArcGroup k H A}
    (ha : pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : A⟦X⟧) ^ N})) a = 1)
    {e : (Q.push i).move (loopSection k H _ (ArcGroup.toLoopGroup k H A a)) ⟶ P.push j}
    (he : e.map = 𝟙 A)
    (c : RegluedRoot L Q (toOrbit D b m ν Q.algebra)
      (loopSection k H _ (D.orbitPoint b m ν Q.algebra)))
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    (c' : RegluedRoot L P (toOrbit D b m ν P.algebra)
      (loopSection k H _ (D.orbitPoint b m ν P.algebra)))
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)]
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : IsZero ((c'.coefficient (D.orbitCharacter b m ν P.algebra)).obj T)) :
    IsZero ((c.coefficient (D.orbitCharacter b m ν Q.algebra)).obj T) := by
  let V (R : CommAlgCat.{u} k) := CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) R)
  let o (R : CommAlgCat.{u} k) : R ⟶ V R := toOrbit D b m ν R
  let M {R S : CommAlgCat.{u} k} (f : R ⟶ S) : V R ⟶ V S :=
    CommAlgCat.ofHom (MvPolynomial.mapAlgHom f.hom)
  have hM {R S : CommAlgCat.{u} k} (f : R ⟶ S) : o R ≫ M f = f ≫ o S :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => MvPolynomial.map_C _ _)
  let g (R : CommAlgCat.{u} k) : (pointCover ht).meet.obj (op (V R)) ⟶ hopfGroup k H :=
    loopSection k H (V R) (D.orbitPoint b m ν R)
  have hg {R S : CommAlgCat.{u} k} (f : R ⟶ S) : (pointCover ht).meet.map (M f).op ≫ g R = g S :=
    (puncturedDiscOverMap_loopSection k H (M f) _).trans
      (congrArg (loopSection k H (V S)) (D.map_orbitPoint b m ν f.hom))
  let a' : (pointCover ht).meet.obj (op A) ⟶ hopfGroup k H :=
    loopSection k H A (ArcGroup.toLoopGroup k H A a)
  obtain ⟨d, hd⟩ : ∃ d : (pointCover ht).disc.obj (op (V A)) ⟶ hopfGroup k H,
      (pointCover ht).toDisc.app (op (V A)) ≫ d =
        (g A)⁻¹ * ((pointCover ht).meet.map (o A).op ≫ a') * g A := by
    obtain ⟨d, hd⟩ := hN (V A) (MvPolynomial.mapAlgHom (Algebra.ofId k A))
      (ArcGroup.map k H (o A).hom a) (pointsMap_map_eq_one ha _)
    have h : LoopGroup.map k H (MvPolynomial.mapAlgHom (Algebra.ofId k A)) (D.orbitPoint b m ν k) =
      D.orbitPoint b m ν A := D.map_orbitPoint b m ν (Algebra.ofId k A)
    refine ⟨algHomEquivSpec d.val.ofConv, (loopSection_toLoopGroup k H (V A) d).symm.trans ?_⟩
    have h' : (pointCover ht).meet.map (o A).op ≫ a' = loopSection k H (V A)
        (ArcGroup.toLoopGroup k H (V A) (ArcGroup.map k H (o A).hom a)) :=
      (puncturedDiscOverMap_loopSection k H (o A) _).trans (congrArg (loopSection k H (V A))
        congr($((arcGroupToLoopGroup k H).naturality (o A)) a).symm)
    rw [hd, h, h']
    refine (loopSection_mul k H (V A) _ _).trans (congrArg (· * g A) ?_)
    exact (loopSection_mul k H (V A) _ _).trans (congrArg (· * _) (loopSection_inv _ _))
  obtain ⟨E, m₀, n₀, hm₀, hn₀⟩ := Glueing.exists_hom_of_arc (f := o _) (f' := o _) (a := o A)
    (s := M i) (t := M j) (hM i) (hM j) (hg i) (hg j) he hd c.glueing c'.glueing
  have hA : Algebra.Smooth k A := RingHom.smooth_algebraMap.1
    (i.hom.comp_algebraMap ▸ (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k Q.algebra›).comp hi)
  let Z := bunStack X (hopfGroup k H)
  have : IsIso (Z.p.map c.hom) := c.isIso
  have : IsIso (Z.p.map c'.hom) := c'.isIso
  obtain ⟨χ, -, hχ⟩ := Z.exists_factor c.hom m₀ (inv (Z.p.map c.hom) ≫ M i)
    (hm₀.trans (IsIso.hom_inv_id_assoc (Z.p.map c.hom) (M i)).symm)
  obtain ⟨χ', -, hχ'⟩ := Z.exists_factor c'.hom n₀ (inv (Z.p.map c'.hom) ≫ M j)
    (hn₀.trans (IsIso.hom_inv_id_assoc (Z.p.map c'.hom) (M j)).symm)
  obtain ⟨N₀, hN₀, s, hs, p₀, rfl⟩ := exists_squareRootPoint_push c.point χ
  refine isZero_of_forall_derivedPullback fun p => ?_
  obtain ⟨q, rfl⟩ := hi' p
  obtain ⟨B, _, f, R, d', m', n', hf, ⟨q', rfl⟩, hm', hn'⟩ := exists_hom_of_mvPolynomial
    (P := c'.point) (Q := ⟨E.toBun, N₀, hN₀, s, hs⟩) χ' (Iso.refl (V A)) q
  let f' : A ⟶ B := CommAlgCat.ofHom f
  have hB : Algebra.Smooth B (MvPolynomial (D.OrbitIndex b m ν) B) :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have : Algebra.Smooth k (MvPolynomial (D.OrbitIndex b m ν) B) := .comp k B _
  have hR : Algebra.Smooth k ((squareRootGerbe L).p.obj R) :=
    .of_equiv (CommAlgCat.algEquivOfIso d')
  have key {S : CommAlgCat.{u} k} {l : S ⟶ A} {u : V S ⟶ V A} (hu : u = M l) :
      u ≫ n'.point.map = M (l ≫ f') ≫ d'.hom := by
    have h₁ : n'.point.map = M f' ≫ d'.hom := (Category.id_comp _).symm.trans hn'
    have h₂ : M l ≫ M f' = M (l ≫ f') :=
      CommAlgCat.hom_ext (AlgHom.ext fun r => MvPolynomial.map_map _ _ r)
    exact (congrArg₂ (· ≫ ·) hu h₁).trans
      ((Category.assoc (M l) (M f') d'.hom).symm.trans (congrArg (· ≫ d'.hom) h₂))
  have h : c.hom.map ≫ (squareRootGerbe L).p.map (p₀ ≫ n') = M (i ≫ f') ≫ d'.hom :=
    (Category.assoc c.hom.map p₀.point.map n'.point.map).symm.trans
      (key ((congrArg BunPoint.Hom.map hχ).trans hm₀))
  have h' : c'.hom.map ≫ (squareRootGerbe L).p.map m' = M (j ≫ f') ≫ d'.hom :=
    (congrArg (fun u => c'.hom.map ≫ BunPoint.Hom.map u) hm').trans
      ((Category.assoc c'.hom.map χ'.map n'.point.map).symm.trans
        (key ((congrArg BunPoint.Hom.map hχ').trans hn₀)))
  obtain ⟨z⟩ := c.nonempty_coefficient_comp_derivedPullback (i ≫ f') (p₀ ≫ n') d' h
  obtain ⟨z'⟩ := c'.nonempty_coefficient_comp_derivedPullback (j ≫ f') m' d' h'
  refine ⟨B, ‹_›, i ≫ f', hi.comp hf, ⟨q', rfl⟩, ?_⟩
  exact (Functor.map_isZero (Joint.derivedPullback (j ≫ f').hom) hT).of_iso ((z ≪≫ z'.symm).app T)

end SatakeTheory.MainEquivalence
