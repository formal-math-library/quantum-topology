import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps
import Canon.Lemmas.MainEquivalence.TStructure.CollapseComplexes
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.CoefficientFunctor
import Canon.Lemmas.MainEquivalence.Vacuum.WeightedKoszul

/-!
# Coefficients as Koszul complexes

Let a point `a` of a prestack be the locus on a smooth chart with weighted coordinates where the
coordinates of weight at most zero vanish. The coefficient of a crystal at `a`, twisted by the
exponential of the character, is the Koszul complex of the operators of the weighted coordinates on
the modules of the crystal on the chart.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_homology_chart_equiv`: for complexes of modules.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_homology_directImage_equiv`: for one module.
* `SatakeTheory.CoarseFunctor.Joint.isZero_homology_coefficient_iff`: for crystals whose modules
  have Koszul complexes with cohomology in one degree.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals Limits
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Modules

variable {R A : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing A] [Algebra k A]
  [Algebra.Smooth k A] {n : ℕ} {c : CoordinateSystem k R (Fin n)}
  (W : c.differentialFrame.WeightedCoordinates k) {g : R →ₐ[k] A} (hg : Function.Surjective g)
  (hker : RingHom.ker g.toRingHom = Ideal.span (W.coord '' {i | W.weight i ≤ 0}))
include hg hker

/-- **The coefficient of a complex of modules** is the Koszul complex, in other degrees. -/
theorem nonempty_homology_chart_equiv
    (K : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) {i j : ℤ}
    (hij : i + (Finset.univ.filter fun j => 0 < W.weight j).card = j) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) j).obj
      ((restrictedCoefficient g (-∑ j, W.value j • g (W.coord j))).obj
        (DerivedCategory.Q.obj K)) ≃+
      ((ModuleCat.operatorConeFunctor k W.commute_operator).obj K).homology i) := by
  obtain ⟨l, s, ⟨e⟩⟩ := exists_restrictedCoefficient_iso W hg hker hij
  obtain ⟨e'⟩ := ModuleCat.nonempty_operatorConeFunctor_comp_equiv k W.commute_operator s K
  exact ⟨(e.app K).addCommGroupIsoToAddEquiv.trans
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso e'.symm).toLinearEquiv.toAddEquiv⟩

/-- **The coefficient of a module** is the Koszul complex, in other degrees. -/
theorem nonempty_homology_directImage_equiv (M : ModuleCat.{u} (differentialOperators k R))
    (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) i).obj
      ((restrictedCoefficient g (-∑ j, W.value j • g (W.coord j))).obj
        ((DerivedCategory.singleFunctor _ 0).obj M)) ≃+
      (weightedKoszul W M).homology (i - (Finset.univ.filter fun j => 0 < W.weight j).card)) := by
  obtain ⟨e⟩ := nonempty_homology_chart_equiv W hg hker (CochainComplex.inDegreeZero M)
    (sub_add_cancel i _)
  obtain ⟨e'⟩ := ModuleCat.nonempty_single_comp_operatorConeFunctor_iso k W.commute_operator
  exact ⟨((DerivedCategory.homologyFunctor _ i).mapIso ((restrictedCoefficient g _).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M))).toLinearEquiv.toAddEquiv.trans (e.trans
      ((HomologicalComplex.homologyFunctor _ _ _).mapIso (e'.app M)).toLinearEquiv.toAddEquiv)⟩

/-- Coefficients vanish on complexes far from degree zero. -/
theorem isZero_homology_restrictedCoefficient
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} {m : ℤ}
    (hm : m + (Finset.univ.filter fun j => 0 < W.weight j).card = 0)
    (hX : ∀ q, m ≤ q → q ≤ m + n → IsZero ((DerivedCategory.homologyFunctor _ q).obj X)) :
    IsZero ((DerivedCategory.homologyFunctor _ 0).obj
      ((restrictedCoefficient g (-∑ j, W.value j • g (W.coord j))).obj X)) := by
  let K := DerivedCategory.Q.objPreimage X
  let a : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  obtain ⟨e⟩ := nonempty_homology_chart_equiv W hg hker K hm
  have h := ModuleCat.isZero_homology_operatorConeFunctor k W.commute_operator (K := K)
    (i := m) fun q hq hq' => (hX q hq hq').of_iso
      (((DerivedCategory.homologyFunctorFactors _ q).app K).symm ≪≫
        (DerivedCategory.homologyFunctor _ q).mapIso a)
  have := ModuleCat.subsingleton_of_isZero h
  have := e.toEquiv.subsingleton
  exact (ModuleCat.isZero_of_subsingleton _).of_iso ((DerivedCategory.homologyFunctor _ 0).mapIso
    ((restrictedCoefficient g _).mapIso a.symm))

/-- **The coefficient of a complex** whose homology modules have Koszul complexes with cohomology in
one degree `e` only. -/
theorem nonempty_homology_restrictedCoefficient_equiv
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    {M : ℤ → ModuleCat.{u} (differentialOperators k R)}
    (hM : ∀ i, Nonempty (M i ≅ (DerivedCategory.homologyFunctor _ i).obj X)) {e : ℤ}
    (he : ∀ i m : ℤ, m ≠ e → (weightedKoszul W (M i)).ExactAt m) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) i).obj
      ((restrictedCoefficient g (-∑ j, W.value j • g (W.coord j))).obj X) ≃+
      (weightedKoszul W
        (M (i - (Finset.univ.filter fun j => 0 < W.weight j).card - e))).homology e) := by
  let m : ℤ := (Finset.univ.filter fun j => 0 < W.weight j).card
  let T := restrictedCoefficient g (-∑ j, W.value j • g (W.coord j))
  have : T.IsTriangulated := by
    have : (exponentialTwist (k := k) (-∑ j, W.value j • g (W.coord j))).IsTriangulated := by
      delta exponentialTwist
      infer_instance
    infer_instance
  have hs {j l p : ℤ} (hp : l - m = p) : Nonempty
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) l).obj
        (T.obj ((DerivedCategory.singleFunctor _ 0).obj
          ((DerivedCategory.homologyFunctor _ j).obj X))) ≃+
            (weightedKoszul W (M j)).homology p) := by
    subst hp
    obtain ⟨u⟩ := hM j
    obtain ⟨v⟩ := nonempty_homology_directImage_equiv W hg hker (M j) l
    exact ⟨((DerivedCategory.homologyFunctor _ l).mapIso (T.mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso u.symm))).toLinearEquiv.toAddEquiv.trans v⟩
  obtain ⟨v⟩ := hs (j := i - m - e) (l := e + m) (p := e) (by omega)
  have hN (a b : ℕ) : -(a : ℤ) + b < b + a + 1 := by omega
  obtain ⟨r⟩ := DerivedCategory.nonempty_homology_obj_iso_of_isZero T (N := n + m + 1)
    (fun Y _ => isZero_homology_restrictedCoefficient W hg hker (neg_add_cancel m) fun q hq _ =>
      Y.isZero_of_isLE (-(n + m + 1)) q (by omega))
    (fun Y _ => isZero_homology_restrictedCoefficient W hg hker (neg_add_cancel m) fun q _ hq =>
      Y.isZero_of_isGE (n + m + 1) q (hq.trans_lt (hN _ _)))
    (X := X) (e := e + m) (fun j l hl => by
      obtain ⟨v⟩ := hs (j := j) (l := l) rfl
      have := ModuleCat.subsingleton_of_isZero (he j (l - m) (by omega)).isZero_homology
      have := v.toEquiv.subsingleton
      exact ModuleCat.isZero_of_subsingleton _) (i := i) (j := i - m - e) (by omega)
  exact ⟨r.toLinearEquiv.toAddEquiv.trans v⟩

end Modules

variable {X : ClassicalPrestack k} {w a : X.obj} [Algebra.Smooth k (X.p.obj w)]
  [Algebra.Smooth k (X.p.obj a)] {n : ℕ} {c : CoordinateSystem k (X.p.obj w) (Fin n)}
  {W : c.differentialFrame.WeightedCoordinates k}

/-- **The coefficient of a crystal** whose modules on the chart have Koszul complexes with
cohomology in one degree `e` only. -/
theorem isZero_homology_coefficient_iff {g : w ⟶ a} (hg : Function.Surjective (X.p.map g).hom)
    (hker : RingHom.ker (X.p.map g).hom.toRingHom = Ideal.span (W.coord '' {i | W.weight i ≤ 0}))
    {χ : X.p.obj a} (hχ : -∑ j, W.value j • (X.p.map g).hom (W.coord j) = χ)
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {e : ℤ}
    (he : ∀ i m : ℤ, m ≠ e → (weightedKoszul W ((chartModule w).obj (F⟦i⟧))).ExactAt m) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _
      (i + (Finset.univ.filter fun j => 0 < W.weight j).card + e)).obj
        ((coefficient a (Algebra.ofId k _) χ).obj F)) ↔
    (weightedKoszul W ((chartModule w).obj (F⟦i⟧))).ExactAt e := by
  subst hχ
  let j := i + (Finset.univ.filter fun j => 0 < W.weight j).card + e
  obtain ⟨b⟩ := nonempty_chartComplex_iso g
  obtain ⟨r⟩ := nonempty_homology_restrictedCoefficient_equiv W hg hker
    (nonempty_chartModule_shift_iso w F) he j
  have φ := ((DerivedCategory.homologyFunctor _ j).mapIso ((exponentialTwist _ ⋙
    directImage (Algebra.ofId k _)).mapIso (b.symm.app F))).toLinearEquiv.toAddEquiv.trans r
  rw [show j - (Finset.univ.filter fun j => 0 < W.weight j).card - e = i by grind] at φ
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  exact φ.toEquiv.subsingleton_congr

end SatakeTheory.CoarseFunctor.Joint

end
