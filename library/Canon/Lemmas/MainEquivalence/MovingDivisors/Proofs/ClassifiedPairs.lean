import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ClassifiedAdjointable
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationIndProjective
import Canon.Lemmas.MainEquivalence.MovingDivisors.PartClasses
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairSlices
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Isomorphisms

/-!
# Bundles that agree with a given one on a part of a curve are ind-proper

Let a part of the product of a curve with an affine scheme be the complement of the graphs of some
points. The bundles with an isomorphism to a given bundle on this part are classified by the
modifications of the given bundle at the points, so they form an ind-projective space.

## Main definition

* `MainEquivalence.pairClass`: the modification of a bundle that agrees with the given one.

## Main results

* `MainEquivalence.existsUnique_hom_of_pairClass`, `MainEquivalence.exists_pairClass_eq`: the
  classification.
* `MainEquivalence.isUniversallyLeftAdjointable_pairSlice`: these bundles are ind-proper.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Hecke

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence

section Base

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k} {B : ClassicalPrestack k}
  {P Q : (B.prod (affineBase S)).obj}

/-- Maps of points over an affine scheme respect the maps of algebras. -/
theorem toFinal_map_fst (n : P ⟶ Q) :
    (P.snd.2 ≫ P.iso.inv) ≫ B.toFinal.map n.fst = Q.snd.2 ≫ Q.iso.inv := by
  have h : P.snd.2 ≫ n.snd.1 = Q.snd.2 := n.snd.2
  have h' : P.iso.inv ≫ B.toFinal.map n.fst = n.snd.1 ≫ Q.iso.inv :=
    (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 n.w).trans (Category.assoc _ _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)))

/-- **Maps of points over an affine scheme** are the maps that respect the maps of algebras. -/
theorem existsUnique_prodHom (m : P.fst ⟶ Q.fst)
    (h : (P.snd.2 ≫ P.iso.inv) ≫ B.toFinal.map m = Q.snd.2 ≫ Q.iso.inv) :
    ∃! n : P ⟶ Q, n.fst = m := by
  have h' : P.snd.2 ≫ P.iso.inv ≫ B.toFinal.map m ≫ Q.iso.hom = Q.snd.2 :=
    (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((Iso.eq_comp_inv _).1 h))
  refine ⟨⟨m, ⟨_, h'⟩, (Iso.hom_inv_id_assoc _ _).symm⟩, rfl, fun n hn =>
    FiberProductPoint.Hom.ext hn (CategoryOfElements.ext _ _ _ ?_)⟩
  exact (Iso.eq_inv_comp P.iso).2
    (n.w.symm.trans (congrArg (fun m => B.toFinal.map m ≫ Q.iso.hom) hn))

end Base

section Restriction

variable {k : Type u} [Field k] {X U G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S : CommAlgCat.{u} k} {p : U ⟶ (algSpec (.of k)).obj (op S)} {w : U ⟶ X}

theorem restrictBundles_map_eq {P Q : ((bunStack X G).prod (affineBase S)).obj} {n : P ⟶ Q}
    {m : P.fst ⟶ Q.fst} (h : n.fst = m)
    (h' : (P.snd.2 ≫ P.iso.inv) ≫ BunPoint.Hom.map m = Q.snd.2 ≫ Q.iso.inv) :
    (restrictBundles p G w).map n = PartialBundle.restrictionMap w m h' := by
  subst h
  rfl

variable {I : Type u} [Fintype I] {V : ClassicalPrestack k}
  {b : V.toBasedCategory ⥤ᵇ (partialBundles p G).toBasedCategory} {z : V.obj} {E : BunPoint X G}
  {f : S ⟶ E.algebra} {x : I → ((algSpec (.of k)).obj (op E.algebra) ⟶ X)}
  (hx : IsOffPoints p w f x) (i : PartialBundle.restriction w E f ≅ b.obj z) [IsProper X.hom]

/-- **The modification of a bundle** that agrees with a given one on a part. -/
def pairClass (y : (sliceTotal (fiberProductSnd (restrictBundles p G w) b) z).obj) :
    (modificationClasses x E.torsor).obj y.1.fst.fst.algebra :=
  ⟦partModification hx (i.hom ≫ sliceArrow y)⟧

variable {i} {y y' : (sliceTotal (fiberProductSnd (restrictBundles p G w) b) z).obj}

/-- Maps of bundles that respect the isomorphisms on the part respect the modifications. -/
theorem map_pairClass (n : y ⟶ y') :
    (modificationClasses x E.torsor).map (BunPoint.Hom.map n.1.fst.fst) (pairClass hx i y) =
      pairClass hx i y' :=
  modificationClasses_map_mk_eq_iff.2 ((isPush_partModification_iff hx (toFinal_map_fst n.1.fst)).2
    ⟨BunPoint.Hom.torsor n.1.fst.fst,
      (Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) (sliceArrow_comp n))⟩)

variable (b) in
/-- **Each modification** is that of a bundle that agrees with the given one. -/
theorem exists_pairClass_eq (i : PartialBundle.restriction w E f ≅ b.obj z) (A : CommAlgCat.{u} k)
    (a : (modificationClasses x E.torsor).obj A) :
    ∃ (y : (sliceTotal (fiberProductSnd (restrictBundles p G w) b) z).obj)
      (e : y.1.fst.fst.algebra = A),
      (modificationClasses x E.torsor).map (eqToHom e) (pairClass hx i y) = a := by
  obtain ⟨M, rfl⟩ := Quotient.exists_rep a
  obtain ⟨α, hα⟩ := exists_partModification_eq hx M
  let E' : BunPoint X G := ⟨A, M.source⟩
  have key {h : S ⟶ E'.algebra} (e : h = f ≫ CommAlgCat.ofHom M.map) :
      ∃ α' : PartialBundle.restriction w E f ⟶ PartialBundle.restriction w E' h,
        partModification hx α' = M := by
    subst e
    exact ⟨α, hα⟩
  obtain ⟨α', hα'⟩ := key (Category.comp_id _)
  let q : ((bunStack X G).prod (affineBase S)).obj :=
    ⟨E', ⟨A, f ≫ CommAlgCat.ofHom M.map⟩, Iso.refl _, IsHomLift.id rfl⟩
  obtain ⟨x₁, j, hj, n, hn⟩ := exists_sliceArrow_eq (z := q) (restrictBundles p G w) b (i.inv ≫ α')
  refine ⟨⟨⟨q, x₁, j, hj⟩, n⟩, rfl, ?_⟩
  rw [eqToHom_refl, Functor.map_id_apply]
  exact congrArg (Quotient.mk _) ((congrArg (fun γ => partModification hx (i.hom ≫ γ)) hn).trans
    ((congrArg (partModification hx) (Iso.hom_inv_id_assoc _ _)).trans hα'))

end Restriction

/-- The points of an algebra and those of an isomorphic one. -/
theorem isPointwiseEquivalence_deRhamMap_ofFunctorMap {k : Type u} [CommRing k]
    {R R' : CommAlgCat.{u} k} (g : R ⟶ R') [IsIso g] :
    Prestack.IsPointwiseEquivalence (deRhamMap (ofFunctorMap (coyoneda.map g.op))) := by
  change Prestack.IsPointwiseEquivalence ((functorDeRham k).map (coyoneda.map g.op))
  exact Prestack.isPointwiseEquivalence_of_isIso _

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S : CommAlgCat.{u} k} {p : U ⟶ (algSpec (.of k)).obj (op S)} {w : U ⟶ X}
  {I : Type u} [Fintype I] {V : ClassicalPrestack k}
  {b : V.toBasedCategory ⥤ᵇ (partialBundles p (hopfGroup k H)).toBasedCategory} {z : V.obj}
  {E : BunPoint X (hopfGroup k H)} {f : S ⟶ E.algebra}
  {x : I → ((algSpec (.of k)).obj (op E.algebra) ⟶ X)} (hx : IsOffPoints p w f x)
  {i : PartialBundle.restriction w E f ≅ b.obj z}
  {y y' : (sliceTotal (fiberProductSnd (restrictBundles p (hopfGroup k H) w) b) z).obj}

/-- **Bundles over one algebra with the same modification** are uniquely isomorphic. -/
theorem existsUnique_hom_of_pairClass (e : y.1.fst.fst.algebra = y'.1.fst.fst.algebra)
    (h : (modificationClasses x E.torsor).map (eqToHom e) (pairClass hx i y) = pairClass hx i y') :
    ∃! n : y ⟶ y', BunPoint.Hom.map n.1.fst.fst = eqToHom e := by
  have hp := modificationClasses_map_mk_eq_iff.1 h
  have hγ := comp_eq_of_isPush hx hp
  obtain ⟨m, hm⟩ := (isPush_partModification_iff hx hγ).1 hp
  obtain ⟨ζ, hζ, hu'⟩ := existsUnique_prodHom (P := y.1.fst) (Q := y'.1.fst)
    (⟨eqToHom e, m⟩ : BunPoint.Hom _ _) hγ
  have hm' : sliceArrow y ≫ (restrictBundles p (hopfGroup k H) w).map ζ = sliceArrow y' :=
    (congrArg (sliceArrow y ≫ ·) (restrictBundles_map_eq hζ hγ)).trans
      ((cancel_epi i.hom).1 ((Category.assoc _ _ _).symm.trans hm))
  obtain ⟨n, hn, hu⟩ := existsUnique_sliceHom ζ hm'
  refine ⟨n, congrArg BunPoint.Hom.map ((congrArg FiberProductPoint.Hom.fst hn).trans hζ),
    fun n' hn' => hu n' (hu' _ ?_)⟩
  refine eq_of_comp_restrictionMap_eq hx hn' ((congrArg (_ ≫ ·) hn').trans hγ) hγ
    (α := i.hom ≫ sliceArrow y) (Eq.trans ?_ hm.symm)
  exact (Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) (sliceArrow_comp n'))

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

include hx in
/-- **The bundles that agree with a given bundle** on the complement of the graphs of points are
ind-proper. -/
theorem isUniversallyLeftAdjointable_pairSlice (hH : HopfAlgebra.IsReductive k H)
    (i : PartialBundle.restriction w E f ≅ b.obj z) (hE : Algebra.FiniteType k E.algebra)
    (hE' : IsReduced E.algebra) : IsUniversallyLeftAdjointable
      (deRhamMap (sliceMap (fiberProductSnd (restrictBundles p (hopfGroup k H) w) b) z)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨K⟩ := hH.nonempty_matrixModel
  let F := sliceMap (fiberProductSnd (restrictBundles p (hopfGroup k H) w) b) z
  have : IsIso i.hom.map :=
    inferInstanceAs (IsIso ((partialBundles p (hopfGroup k H)).p.map i.hom))
  let j : E.algebra ⟶ V.p.obj z := i.hom.map ≫ eqToHom (b.w_obj z)
  let G := (sliceToPoints z).comp (ofFunctorMap (coyoneda.map j.op))
  have hP : IsUniversallyLeftAdjointable (deRhamMap (F.comp G)) := by
    refine isUniversallyLeftAdjointable_deRhamMap_of_classified (F.comp G) hE hE'
      (isIndProjectiveOnAlgebras_modificationClassesProj x E.torsor K.isComatrix K.adjoin_eq_top
        K.isIntegral) (c := pairClass hx i) (fun n => map_pairClass hx n) (fun y => ?_)
      (fun e _ h => existsUnique_hom_of_pairClass hx e h)
      fun A _ a => exists_pairClass_eq b hx i A a
    let α : PartialBundle.Hom _ _ := i.hom ≫ sliceArrow y
    have h₀ : algHomEquivSpec α.map.hom = (coyonedaIsoSchemePoints E.algebra).hom.app _ α.map :=
      Over.OverMorphism.ext rfl
    have h₁ : valueAt (F.comp G) y = j ≫ valueAt (F.comp (sliceToPoints z)) y :=
      (NatTrans.naturality_apply (coyoneda.map j.op) _ _).symm
    have h₂ : PartialBundle.Hom.map (sliceArrow y) = _ := map_sliceArrow y
    refine (congrArg _ h₀).trans
      (((coyonedaIsoSchemePoints E.algebra).hom_inv_id_app_apply _ _).trans (Eq.trans ?_ h₁.symm))
    exact (congrArg (i.hom.map ≫ ·) (h₂.trans (congrArg (_ ≫ ·) (Category.comp_id _)))).trans
      (Category.assoc _ _ _).symm
  have hG : deRhamMap G =
      deRhamMap (sliceToPoints z) ≫ deRhamMap (ofFunctorMap (coyoneda.map j.op)) :=
    deRhamMap_comp' _ _
  rw [deRhamMap_comp', hG] at hP
  exact hP.of_square (Prestack.isPointwiseEquivalence_id _)
    ((isPointwiseEquivalence_deRhamMap_sliceToPoints z).comp
      (isPointwiseEquivalence_deRhamMap_ofFunctorMap j)) (Category.id_comp _).symm

end MainEquivalence

end
