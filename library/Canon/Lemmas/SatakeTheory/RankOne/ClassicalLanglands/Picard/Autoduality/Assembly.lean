import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.CriterionClass
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.Dual
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.SumMapInput
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.Symmetry
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.Generation

/-!
# Autoduality of the Jacobian

Let `J` represent `Pic⁰` of a pointed curve `(X, x)` with the tensor product as law and let `f`
be the Abel-Jacobi map. The translates of the determinant of cohomology `Λ` of the universal class
by values of `f` are known, so by the theorem of the square the pairing
`Λ(a + b) - Λ(a) - Λ(b)` is biadditive and along `f` it is the universal class: its bundle makes
`J` its own dual.

## Main results

* `AlgebraicGeometry.Autoduality.exists_isDualAbelianVariety_jacobian`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Autoduality
open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.LineClass
  _root_.ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X J : Over (Spec (CommRingCat.of k))} [GrpObj J]
  [IsSmoothProjectiveCurve X.hom] [IsCommMonObj J] [IsAbelianVariety J] (C : TwoChartCover X.hom)
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (f : X ⟶ J)
  (r : (picardDegreeFunctor x 0).RepresentableBy J) {U : RigidifiedLineBundle x J}
  (hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U)

include hU in
/-- **Autoduality of the Jacobian.** If `J` represents `Pic⁰` with universal bundle `U`, its law
is the tensor product and `f` is the Abel-Jacobi map, then `J` with the pairing of the determinant
of cohomology is its own dual, and inverse image along `f` inverts the identification. -/
theorem exists_isDualAbelianVariety_jacobian [CharZero k]
    {j : ∀ i : C.toTwoChartCurve.ChartIndex 0, specOver k i.ring ⟶ J}
    (hj : ∀ i, IsOpenImmersion (j i).left) (hju : ∀ i, r.homEquiv (j i) = C.chartPoint x i)
    (hμ : ∀ (S : Over (Spec (CommRingCat.of k))) (a b : S ⟶ J),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj U.bundle.1 ≅
        Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj U.bundle.1)
          ((Scheme.Modules.pullback (X ◁ b).left).obj U.bundle.1)))
    (hf : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      Nonempty (Scheme.Modules.tensorObj
          ((Scheme.Modules.pullback (X ◁ (y ≫ f)).left).obj U.bundle.1)
          (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
        Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left)) :
    ∃ (D : Over (Spec (CommRingCat.of k))) (_ : GrpObj D) (Q : RigidifiedLineBundle η[J] D),
      IsDualAbelianVariety J D Q ∧ Q.IsTensorLaw ∧ IsAbelianVariety D ∧
        ∃ φ : D ≅ J, IsMonHom φ.hom ∧
          ∀ (S : Over (Spec (CommRingCat.of k))) (a : S ⟶ D),
            Nonempty ((Scheme.Modules.pullback (X ◁ (a ≫ φ.hom)).left).obj U.bundle.1 ≅
              (Scheme.Modules.pullback (f ▷ S).left).obj
                ((Scheme.Modules.pullback (J ◁ a).left).obj Q.bundle.1)) := by
  have hJ : AlgebraicGeometry.IsIntegral J.left := IsAbelianVariety.isIntegral J
  have hJs : Smooth J.hom := IsAbelianVariety.smooth J
  have hJc : ConnectedSpace J.left := IsAbelianVariety.connectedSpace (A := J)
  have hX := ClassicalLanglands.CurveBridge.isIntegral X.hom
  set u := LineClass.mk U.bundle.1 U.bundle.2 with hu
  have hmul := UniversalClass.along_mul_of_nonempty_iso (U := U) hμ
  have hadd : ∀ {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X) (a b : S ⟶ J),
      along (lift y (a * b)) u = along (lift y a) u * along (lift y b) u :=
    fun y a b ↦ UniversalClass.along_lift_mul hmul y a b
  have hux : ∀ {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ J),
      along (lift (toUnit S ≫ x) a) u = 1 := fun a ↦ UniversalClass.along_lift_eq_one U a
  have hfg : ∀ y : 𝟙_ _ ⟶ X,
      along (X ◁ (y ≫ f)) u * graphIdealClass y = graphIdealClass x :=
    fun y ↦ mk_eq_mk_iff.2 (hf y)
  have hfx : x ≫ f = η[J] := by
    refine UniversalClass.injective_along r hU (surjective_app_snd_left x) ?_
    change along (X ◁ (x ≫ f)) u = along (X ◁ η[J]) u
    rw [UniversalClass.along_unit_eq_one hmul]
    exact mul_eq_right.1 (hfg x)
  have hgen := C.exists_ofFn_prod_eq x f r (C.classAt_mul_eq_of_tensorLaw r hU hμ)
    (C.classAt_div_eq_of_abelJacobi r hU hf)
  let I : Type u := ULift (Fin (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1)
  have hI : Fintype.card I = (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 := by simp [I]
  obtain ⟨V, hV, htrans⟩ := C.exists_opens_htrans r hU hf hj hju hμ I hI
  have hcrit := Scheme.LineClass.eq_one_of_translate_of_forall_exists_prod_eq f hgen hI V hV
    htrans x
  have htriv : ∀ (S : Over (Spec (CommRingCat.of k))) [AlgebraicGeometry.IsReduced S.left]
      [LocallyOfFiniteType S.hom] (d : (X ⊗ S).left.LineClass),
      along (lift (toUnit S ≫ x) (𝟙 S)) d = 1 →
        (∀ s : 𝟙_ _ ⟶ S, along (X ◁ s) d = 1) → d = 1 :=
    fun S _ _ d hd hs ↦ eq_one_of_forall_rational_point x d hd hs
  let Λ := detClass X.hom J u
  have hΛ : ∀ {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ J) (y : 𝟙_ _ ⟶ X),
      along (a * (toUnit S ≫ y ≫ f)) Λ = along a Λ * along (lift (toUnit S ≫ y) a) u :=
    fun a y ↦ along_mul_detClass (fun c d ↦ hmul _ c d) (hux (𝟙 J)) y (hfg y) a
  have hlist : ∀ b : 𝟙_ _ ⟶ J,
      ∃ l : List (𝟙_ _ ⟶ X), (l.map (· ≫ f)).prod = b := fun b ↦ by
    obtain ⟨a, ha⟩ := hgen b
    exact ⟨List.ofFn a, by rw [List.map_ofFn]; exact ha⟩
  have : LocallyOfFiniteType (J ⊗ (J ⊗ J)).hom := by
    have : Smooth (J ⊗ J).hom := inferInstanceAs (Smooth (pullback.fst J.hom J.hom ≫ J.hom))
    exact inferInstanceAs (LocallyOfFiniteType (pullback.fst J.hom (J ⊗ J).hom ≫ J.hom))
  have : AlgebraicGeometry.IsReduced (J ⊗ (J ⊗ J)).left := by
    have : Smooth (J ⊗ J).hom := inferInstanceAs (Smooth (pullback.fst J.hom J.hom ≫ J.hom))
    have : ConnectedSpace (J ⊗ J).left := connectedSpace_pullback_of_isAlgClosed J.hom J.hom
    have : AlgebraicGeometry.IsIntegral (Limits.pullback J.hom (J ⊗ J).hom) :=
      isIntegral_pullback_of_smooth J.hom (J ⊗ J).hom
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (Limits.pullback J.hom (J ⊗ J).hom))
  have hΛadd : ∀ {S : Over (Spec (CommRingCat.of k))} (a b c : S ⟶ J),
      pairing Λ (a * b) c = pairing Λ a c * pairing Λ b c :=
    fun a b c ↦ pairing_mul_left hadd hlist hΛ hcrit x htriv hfx a b c
  have hcurve : ∀ {S : Over (Spec (CommRingCat.of k))} (y : S ⟶ X) (c : S ⟶ J),
      pairing Λ (y ≫ f) c = along (lift y c) u :=
    fun y c ↦ pairing_curve hadd hlist hΛ x htriv hfx hux (along_lift_symm hux hfg) y c
  have hP : IsProper (BeilinsonDrinfeld.power X I).hom := BeilinsonDrinfeld.isProper_power I
  have hdeg : ∀ {S : Over (Spec (CommRingCat.of k))} {L : (J ⊗ S).left.Modules},
      L.IsInvertible → HasPicZeroFibres L →
        HasFibreDegree ((Scheme.Modules.pullback (f ▷ S).left).obj L) 0 :=
    fun hL h ↦ hasFibreDegree_pullback_zero C x
      (fun i : I ↦ BeilinsonDrinfeld.coord (𝟙 (BeilinsonDrinfeld.power X I)) i)
      (surjective_powerSum f hgen I hI) hΛadd hcurve
      (exists_point_of_hasLineDegree_zero C x r U hU) hL h
  obtain ⟨Q, hQ, hQt, hQf⟩ := exists_isDualAbelianVariety (f := f) (U := U) (u := u) hu.symm
    (fun S L hL hx hd ↦ (UniversalClass.existsUnique_along_eq r hU (surjective_app_snd_left x) hL
      hx hd).exists)
    (fun S ↦ UniversalClass.injective_along r hU (surjective_app_snd_left x))
    (UniversalClass.hasFibreDegree r hU) (UniversalClass.along_unit_eq_one hmul) hcrit hfx
    (β := pairing Λ (fst J J) (snd J J))
    (fun a a' b ↦ by simp only [along_pairing, lift_fst, lift_snd, hΛadd])
    (fun a b b' ↦ by
      simp only [along_pairing, lift_fst, lift_snd]
      rw [pairing_comm, hΛadd, pairing_comm, pairing_comm Λ b'])
    (fun y c ↦ by rw [along_pairing, lift_fst, lift_snd, hcurve]) hdeg
  exact ⟨J, inferInstance, Q, hQ, hQt, inferInstance, Iso.refl J,
    inferInstanceAs (IsMonHom (𝟙 J)),
    fun S a ↦ by
      obtain ⟨e⟩ := hQf S a
      exact ⟨(Scheme.Modules.pullbackCongr
        (by rw [Iso.refl_hom, Category.comp_id])).app _ ≪≫ e⟩⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Autoduality
