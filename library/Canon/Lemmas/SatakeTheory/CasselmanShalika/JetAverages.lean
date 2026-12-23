import Canon.Lemmas.SatakeTheory.CasselmanShalika.Coefficients
import Canon.Lemmas.SatakeTheory.CasselmanShalika.JetOrbits
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers

/-!
# Averages over the jets

A complex on the base of a family of lattices gives one on the lattice ambient: its direct image
along the family, moved by all jets.  It is invariant under the jets, so for lattices of loops its
cohomology modules are objects of the Satake category at the level.  It is not zero if the family is
a monomorphism and the complex does not vanish at a point that the jets fix.

## Main definitions

* `SatakeTheory.jetAverage`: the average.

## Main results

* `SatakeTheory.isSatakeModule_jetAverage`: the cohomology modules.
* `SatakeTheory.not_isZero_jetAverage`: averages that are not zero.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake LanglandsStatement Limits
  Opposite
open SatakeTheory.OneLabel

namespace SatakeTheory

section Varieties

variable {k : Type u} [Field k]

theorem algebraVarietyMap_comp {A B C : CommAlgCat.{u} k} [Algebra.Smooth k A] [Algebra.Smooth k B]
    [Algebra.Smooth k C] (f : A ⟶ B) (g : B ⟶ C) :
    algebraVarietyMap g ≫ algebraVarietyMap f = algebraVarietyMap (f ≫ g) :=
  ObjectProperty.hom_ext _ ((algSpec (.of k)).map_comp g.op f.op).symm

variable [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k)

/-- Constant complexes have cohomology along smooth maps with a section. -/
theorem isZero_of_isZero_push_pull {L S : SmoothVariety k} (p : L ⟶ S) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom p)] {x : S ⟶ L} (hx : x ≫ p = 𝟙 S) {K : Hol.{w} S}
    (h : IsZero ((Q.holPush p).obj ((Q.holPull p).obj K))) : IsZero K := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨adj⟩ := nonempty_shift_pull_adjunction_push I p d
  let C := (Q.holPull p).obj K
  let e : (Q.holPush p).obj (C⟦(-(2 * d : ℤ))⟧) ≅ ((Q.holPush p).obj C)⟦(-(2 * d : ℤ))⟧ :=
    ((Q.holPush p).commShiftIso (-(2 * d : ℤ))).app C
  have h₁ : IsZero ((Q.holPush p).obj (C⟦(-(2 * d : ℤ))⟧)) :=
    ((shiftFunctor _ (-(2 * d : ℤ))).map_isZero h).of_iso e
  have h₂ : IsZero (C⟦(-(2 * d : ℤ))⟧) :=
    (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv _ _).injective (h₁.eq_of_tgt _ _))
  have h₃ : IsZero C :=
    (IsZero.iff_id_eq_zero _).2 ((shiftFunctor _ (-(2 * d : ℤ))).map_injective
      (h₂.eq_of_src _ _))
  obtain ⟨i⟩ := I.operations.nonempty_pullComp_eq x p (h := 𝟙 _) hx
  obtain ⟨j⟩ := I.operations.pull_id S
  exact ((Q.holPull x).map_isZero h₃).of_iso ((i ≪≫ j).app K).symm

end Varieties

section Loops

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}
  {A : CommAlgCat.{u} k}

instance smooth_jetProduct [Algebra.Smooth k H] [Algebra.Smooth k A] :
    Algebra.Smooth k (jetProduct k H N A) :=
  have := JetAlgebra.smooth k H (2 * N)
  .comp k (JetAlgebra k H (2 * N)) _

/-- The moved family of a family of loops is a family of loops. -/
theorem exists_jetOrbit_eq [Algebra.FormallySmooth k H] {x : LoopGroup k H A}
    (hx : HasLevel ρ N x) :
    ∃ (g : LoopGroup k H (jetProduct k H N A)) (hg : HasLevel ρ N g),
      jetOrbit (loopPointOver hx) = loopPointOver hg := by
  have h := map_jetOrbit (loopPointOver hx) (𝟙 (jetProduct k H N A))
  have e := (CategoryTheory.Functor.map_id (algSpec (.of k)) (op (jetProduct k H N A)))
  rw [op_id, e, Category.id_comp, Category.comp_id] at h
  have h₁ : (algSpec (.of k)).map (jetProductSnd k H N A).op ≫ loopPointOver hx =
      loopPointOver (hx.map (jetProductSnd k H N A).hom) :=
    Over.OverMorphism.ext (map_windowPoint hx _)
  rw [h₁] at h
  exact ⟨_, _, h.trans (act_jet_loopPointOver _ _)⟩

end Loops

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k) (y : (algSpec (.of k)).obj (op A) ⟶ ρ.latticeAmbient N k)

/-- **The average of a complex over the jets**: the direct image along all jets of a family of
lattices. -/
def jetAverage : Hol.{w} (algebraVariety A) ⥤ Hol.{w} (ambientVariety ρ N) :=
  Q.holPull (algebraVarietyMap (jetProductSnd k H N A)) ⋙
    Q.holPush (X := algebraVariety (jetProduct k H N A)) (ObjectProperty.homMk (jetOrbit y))

variable [IsAlgClosed k] [IsDomain H]

/-- **Averages do not vanish** if the family is a monomorphism and the complex does not vanish at a
point that the jets fix. -/
theorem not_isZero_jetAverage [Mono y] (ε : A ⟶ .of k k)
    (h : ∀ (R : CommAlgCat.{u} k) (φ : JetAlgebra k H (2 * N) →ₐ[k] R) (c : .of k k ⟶ R),
      (ρ.discJetPoints N).act R (pointJet φ) ((algSpec (.of k)).map (ε ≫ c).op ≫ y) =
        (algSpec (.of k)).map (ε ≫ c).op ≫ y) {G : Hol.{w} (algebraVariety A)}
    (hG : ¬ IsZero ((Q.holPull (algebraVarietyMap ε)).obj G)) :
    ¬ IsZero ((jetAverage Q y).obj G) := by
  have := JetAlgebra.smooth k H (2 * N)
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * N)
  obtain ⟨s, hs, sq⟩ := isPullback_jetOrbit_of_fixed y ε h
  obtain ⟨φ, -⟩ := exists_pointJet_eq (R := .of k k) (m := 2 * N) (1 : ArcGroup k H k)
  let J : CommAlgCat.{u} k := .of k (JetAlgebra k H (2 * N))
  have : Algebra.Smooth k J := ‹Algebra.Smooth k (JetAlgebra k H (2 * N))›
  let i : CommAlgCat.of k k ⟶ J := CommAlgCat.ofHom (Algebra.ofId k J)
  let x : J ⟶ CommAlgCat.of k k := CommAlgCat.ofHom φ
  have hx : algebraVarietyMap x ≫ algebraVarietyMap i = 𝟙 _ := by
    rw [algebraVarietyMap_comp, show i ≫ x = 𝟙 _ from CommAlgCat.hom_ext (Subsingleton.elim _ _)]
    exact ObjectProperty.hom_ext _ ((algSpec (.of k)).map_id _)
  have : SmoothOfRelativeDimension d (toSchemeHom (algebraVarietyMap i)) := hd
  let f : algebraVariety (jetProduct k H N A) ⟶ ambientVariety ρ N :=
    ObjectProperty.homMk (jetOrbit y)
  let c : algebraVariety (.of k k) ⟶ ambientVariety ρ N :=
    ObjectProperty.homMk ((algSpec (.of k)).map ε.op ≫ y)
  obtain ⟨b⟩ := I.operations.baseChange (algebraVarietyMap s) (algebraVarietyMap i) f c
    (sq.map (Over.forget _))
  obtain ⟨c₁⟩ := Q.nonempty_holPullComp (algebraVarietyMap s)
    (algebraVarietyMap (jetProductSnd k H N A))
  obtain ⟨c₂⟩ := Q.nonempty_holPullComp (algebraVarietyMap i) (algebraVarietyMap ε)
  rw [algebraVarietyMap_comp, hs, ← algebraVarietyMap_comp] at c₁
  refine fun h ↦ hG (isZero_of_isZero_push_pull Q (algebraVarietyMap i) d hx ?_)
  exact ((Q.holPull c).map_isZero h).of_iso
    ((Q.holPush (algebraVarietyMap i)).mapIso ((c₂ ≪≫ c₁.symm).app G) ≪≫
      b.symm.app ((Q.holPull (algebraVarietyMap (jetProductSnd k H N A))).obj G))

/-- **Averages over the jets are invariant.** -/
theorem isInvariantAlong_jetAverage (G : Hol.{w} (algebraVariety A)) (n : ℤ) :
    IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N)))
      ((homologyFunctor _ n).obj ((jetAverage Q y).obj G).obj) := by
  have := JetAlgebra.smooth k H (2 * N)
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨d, hd₁, hd₂⟩ := exists_smoothOfRelativeDimension_ambientAction (H := H) ρ N
  obtain ⟨μ, hμ, sq⟩ := exists_isPullback_jetOrbit y
  have : Algebra.Smooth k (jetProduct k H N (jetProduct k H N A)) :=
    smooth_jetProduct (A := jetProduct k H N A)
  let T := algebraVariety (jetProduct k H N A)
  let W := algebraVariety (jetProduct k H N (jetProduct k H N A))
  let J : SmoothVariety k := ⟨_, smoothSeparated_familySource ρ (JetAlgebra k H (2 * N)) N⟩
  let f : T ⟶ ambientVariety ρ N := ObjectProperty.homMk (jetOrbit y)
  let f' : W ⟶ J := ObjectProperty.homMk (jetOrbitFamily y)
  let a : J ⟶ ambientVariety ρ N := ObjectProperty.homMk (ρ.ambientAction N)
  let p : J ⟶ ambientVariety ρ N :=
    ObjectProperty.homMk (ρ.ambientProjection N (JetAlgebra k H (2 * N)))
  let a' : W ⟶ T := algebraVarietyMap μ
  let p' : W ⟶ T := algebraVarietyMap (jetProductSnd k H N (jetProduct k H N A))
  have : SmoothOfRelativeDimension d (toSchemeHom a) := hd₁
  have : SmoothOfRelativeDimension d (toSchemeHom p) := hd₂
  have ha : IsPullback (toSchemeHom a') (toSchemeHom f') (toSchemeHom f) (toSchemeHom a) :=
    sq.map (Over.forget _)
  have hp : IsPullback (toSchemeHom p') (toSchemeHom f') (toSchemeHom f) (toSchemeHom p) :=
    (isPullback_jetOrbit_projection y).map (Over.forget _)
  have : SmoothOfRelativeDimension d a'.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback ha.flip hd₁
  have : SmoothOfRelativeDimension d p'.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hp.flip hd₂
  let q : T ⟶ algebraVariety A := algebraVarietyMap (jetProductSnd k H N A)
  let K := (Q.holPull q).obj G
  have e : a' ≫ q = p' ≫ q := by
    rw [algebraVarietyMap_comp, hμ, ← algebraVarietyMap_comp]
  have := T.property.1
  have := W.property.1
  obtain ⟨c₁⟩ := Q.nonempty_holPullComp a' q
  obtain ⟨c₂⟩ := Q.nonempty_holPullComp p' q
  rw [e] at c₁
  let γ : (Q.holPull a').obj K ≅ (Q.holPull p').obj K := (c₁ ≪≫ c₂.symm).app G
  refine isInvariantAlong_homology_push I f f' a p a' p' d ha hp K ⟨?_⟩ n
  exact (shiftFunctor _ (d : ℤ)).preimageIso ((shriekPullbackSmoothIso a'.hom d).symm.app K.obj ≪≫
    (holonomicComplexes _).ι.mapIso γ ≪≫ (shriekPullbackSmoothIso p'.hom d).app K.obj)

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X) [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH in
/-- **Averages along lattices of loops are complexes of Satake modules.** -/
theorem isSatakeModule_jetAverage {x : LoopGroup k H A} (hx : HasLevel ρ N x)
    (G : Hol.{w} (algebraVariety A)) (n : ℤ) : ρ.IsSatakeModule P N
      ((homologyFunctor _ n).obj ((jetAverage Q (loopPointOver hx)).obj G).obj) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨S, -, hS⟩ := closure_boundedPoints_eq_biUnion hH P ρ (le_refl N)
  obtain ⟨g, hg, e⟩ := exists_jetOrbit_eq hx
  refine ⟨((jetAverage Q (loopPointOver hx)).obj G).property.2 n, ⟨S, fun V hV ↦ ?_⟩,
    isInvariantAlong_jetAverage Q _ G n⟩
  refine isZeroOn_homology_directImage I (X := algebraVariety (jetProduct k H N A))
    (Y := ambientVariety ρ N) (ObjectProperty.homMk (jetOrbit (loopPointOver hx)))
    ((Q.holPull (algebraVarietyMap (jetProductSnd k H N A))).obj G) ?_ n
  refine I.operations.vanishesOn_mono (U := ⊥) (fun p hp ↦ (Set.disjoint_left.1 hV hp ?_).elim)
    (I.operations.vanishesOn_bot _)
  refine hS.subset (range_loopPointOver_subset hH P hg le_rfl ⟨p, ?_⟩)
  rw [← e]
  rfl

end SatakeTheory

end
