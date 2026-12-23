import Canon.Lemmas.StatementNotions.WebsterWilliamson.ContractibleCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedPolynomials
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GysinSequence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulPolynomial
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TorusBundle

/-!
# The Koszul tower of a torus bundle

If the cohomology ring of the base of a torus bundle consists of the polynomials in two families of
classes, and that of the total space is the quotient in which the two families agree, then the
Koszul complex of the differences of the classes resolves the direct image of the constant sheaf.
-/

universe w

open CategoryTheory Limits TopCat.Sheaf.Microlocal MvPolynomial

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear endGRing endGAlgebra

variable {k : Type} [CommRing k] {X Y : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The inverse image of an element of the cohomology ring, in one degree. -/
theorem cohomologyMap_apply (f : X ⟶ Y) (z : CohomologyRing k Y) (n : ℤ) :
    cohomologyMap k f z n = pullClass f (z n) :=
  transportHom_apply _ _ z n

/-- **The Koszul tower of a torus bundle.** -/
theorem exists_koszulTower_of_torusBundle {P : TopCat.{0}} {n : ℕ} [T2Space P]
    [MulAction (Fin n → Circle) P] [ContinuousSMul (Fin n → Circle) P] {q : P ⟶ X}
    (hq : IsFreeQuotient (Fin n → Circle) q)
    (A : MvPolynomial (Fin n ⊕ Fin n) k ≃ₐ[k] CohomologyRing k X)
    {a b : Fin n → CohomologyClass k X 2} (ha : ∀ i, A (.X (.inl i)) = DirectSum.of _ 2 (a i))
    (hb : ∀ i, A (.X (.inr i)) = DirectSum.of _ 2 (b i))
    (A' : MvPolynomial (Fin n) k ≃ₐ[k] CohomologyRing k P)
    (ha' : ∀ i, A' (.X i) = DirectSum.of _ 2 (pullClass q (a i)))
    (hab : ∀ i, pullClass q (b i) = pullClass q (a i)) :
    ∃ T : TriangleTower (koszulD (a - b)),
      Nonempty (T.N 0 ≅ (directImagePlus k q).obj (constantPlus k P)) ∧
        ∀ j, n < j → IsZero (T.N j) := by
  have h1 (p : MvPolynomial (Fin n ⊕ Fin n) k) :
      A' (aeval (Sum.elim .X .X) p) = cohomologyMap k q (A p) := by
    refine DFunLike.congr_fun (algHom_ext (f := A'.toAlgHom.comp (aeval (Sum.elim .X .X)))
      (g := (cohomologyMap k q).comp A.toAlgHom) fun i => ?_) p
    rcases i with i | i
    · simp [ha, ha']
    · simp [hb, ha', hab]
  let u := (directImageAdjunction k q).unit.app (constantPlus k X)
  have hu (s : ℤ) (y : constantPlus k X ⟶ _) : ∃ x, x ≫ (shiftFunctor _ s).map u = y := by
    obtain ⟨c, rfl⟩ := (classEquiv q s).surjective y
    obtain ⟨p, hp⟩ := A'.surjective (DirectSum.of _ s c)
    refine ⟨A (rename .inl p) s, (classEquiv_pullClass q _).symm.trans (congrArg _ ?_)⟩
    rw [← cohomologyMap_apply, ← h1, aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply, hp,
      DirectSum.of_eq_same]
  have hz {s : ℤ} (x : CohomologyClass k X s) : x ≫ (shiftFunctor _ s).map u = 0 ↔
      pullClass q x = 0 := by
    rw [← (classEquiv q s).injective.eq_iff, classEquiv_pullClass, classEquiv_zero]
  let S := (summands (constantPlus k X)).rightOrthogonal.leftOrthogonal
  have hS : S ((directImagePlus k q).obj (constantPlus k P)) :=
    prop_directImage_torusBundle S hq (pointPlus k) fun Y f hY => hY f summands_self
  obtain ⟨T, e, -, hT⟩ := exists_koszulTower_of_polynomial A ha hb u hu
    (fun i => (hz _).2 ((map_sub (transportLinear k (inverseImagePlus k q) (pullConstantIso q) 2)
      (a i) (b i)).trans (sub_eq_zero.2 (hab i).symm)))
    (fun s x hx => A'.injective (by
      rw [h1, A.apply_symm_apply, cohomologyMap_of, (hz x).1 hx, map_zero, map_zero]))
    (S.prop_of_iso ((directImagePlus k q).mapIso (pullConstantIso q).symm) hS)
  exact ⟨T, ⟨e ≪≫ (directImagePlus k q).mapIso (pullConstantIso q)⟩, hT⟩

end StatementNotions.WebsterWilliamson
