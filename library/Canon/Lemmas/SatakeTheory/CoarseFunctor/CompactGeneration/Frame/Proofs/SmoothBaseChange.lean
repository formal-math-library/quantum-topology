import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekGerbe
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.PointwisePushforward

/-!
# Smooth changes of base keep universal arrows between crystals

Let `A → C` be a map of algebras and `M ⟶ N_C` an arrow of crystals universal to inverse image along
it.  A smooth change of base keeps it universal, whatever the crystal `M`:
along étale maps and projections pushforward is pointwise, so commutes with every change of base,
and a smooth map is a retract of a composite of the two.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.isKeptUniversal_deRhamSpec_of_smooth`: the statement;
* `SatakeTheory.CoarseFunctor.Frame.keepsUniversalArrows_pointMap`: the same for points of a
  prestack in groupoids.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet AlgebraicGeometry InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.CoarseFunctor.Frame

variable {k : Type u} [Field k] [CharZero k]

/-- **Smooth changes of base keep universal arrows between crystals.** -/
theorem isKeptUniversal_deRhamSpec_of_smooth {A A' C C' : CommAlgCat.{u} k} (f : A ⟶ A')
    (g : A ⟶ C) (i : A' ⟶ C') (j : C ⟶ C') (hP : IsPushout f g i j)
    (hf : f.hom.toRingHom.Smooth)
    (hsq : (deRhamSpec k).map j.op ≫ (deRhamSpec k).map g.op =
      (deRhamSpec k).map i.op ≫ (deRhamSpec k).map f.op)
    {M : qcohHo.obj (op ((deRhamSpec k).obj (op C)))}
    {N : qcohHo.obj (op ((deRhamSpec k).obj (op A)))}
    {η : M ⟶ (sheafPullback ((deRhamSpec k).map g.op)).obj N}
    (hη : (sheafPullback ((deRhamSpec k).map g.op)).IsUniversalArrowTo η) :
    IsKeptUniversal hsq η := by
  refine isKeptUniversal_of_etale_mvPolynomial (deRhamSpec k) hP hf hsq hη
    fun n W W' e i' j' he hW hsq' => ?_
  have h₁ := IsPushout.of_hasPushout (toPolynomials A n) g
  have h₂ := hW.of_left' h₁
  have w₁ : (deRhamSpec k).map (pushout.inr (toPolynomials A n) g).op ≫ (deRhamSpec k).map g.op =
      (deRhamSpec k).map (pushout.inl (toPolynomials A n) g).op ≫
        (deRhamSpec k).map (toPolynomials A n).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h₁.w]
  have w₂ := congrArg (fun m => (deRhamSpec k).map m.op) h₂.w.symm
  simp only [op_comp, Functor.map_comp] at w₂
  exact (Functor.IsUniversalArrowTo.map_horizontal_iff (sheafPullback_square w₁)
    (sheafPullback_square w₂) (sheafPullback_map_comp _ (h₁.inr_desc _ _ _))
    (sheafPullback_map_comp _ rfl) (sheafPullback_square hsq') η).2
      (isKeptUniversal_deRhamSpec_of_pointwise h₂ (hasPointwisePushforward_of_etale e he) w₂
        (isKeptUniversal_deRhamSpec_of_pointwise h₁ (hasPointwisePushforward_mvPolynomial A n) w₁
          hη))

open ClassicalPrestack in
/-- **Smooth changes of base keep universal arrows along maps of points** of a prestack in
groupoids. -/
theorem keepsUniversalArrows_pointMap {X : ClassicalPrestack k} {a₀ b c b' c' : X.obj}
    {m₀ : a₀ ⟶ c} {m₁ : b ⟶ c} {m₀' : a₀ ⟶ c'} {m₁' : b' ⟶ c'} (t : b ⟶ b') (t₀ : c ⟶ c')
    (huniv : ∀ {y : X.obj} (f : a₀ ⟶ y) (g : b ⟶ y), ∃! s : c ⟶ y, m₀ ≫ s = f ∧ m₁ ≫ s = g)
    (huniv' : ∀ {y : X.obj} (f : a₀ ⟶ y) (g : b' ⟶ y), ∃! s : c' ⟶ y, m₀' ≫ s = f ∧ m₁' ≫ s = g)
    (h₀ : m₀ ≫ t₀ = m₀') (h₁ : m₁ ≫ t₀ = t ≫ m₁') (ht : (X.p.map t).hom.toRingHom.Smooth)
    (x : (QCoh (LanglandsStatement.schemeDeRham (pointSpec c)) : SSet.{u + 1}) _⦋0⦌) :
    KeepsUniversalArrows (underlyingPullback (pointMap m₁)) (underlyingPullback (pointMap m₁'))
      (underlyingPullback (pointMap t₀)) (underlyingPullback (pointMap t)) x := by
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  intro d e e' he' he
  have hsq : pointMap t₀ ≫ pointMap m₁ = pointMap m₁' ≫ pointMap t := by
    rw [← pointMap_comp, ← pointMap_comp, h₁]
  have hk : IsKeptUniversal hsq (M := (SSet.hoObj x : qcohHo.obj (op _)))
      (N := SSet.hoObj d) (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) :=
    isKeptUniversal_deRhamSpec_of_smooth (X.p.map t) (X.p.map m₁) (X.p.map m₁') (X.p.map t₀)
      (isPushout_map_of_coproduct X huniv huniv' t t₀ h₀ h₁) ht hsq fun W => by
        obtain ⟨v, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective W
        exact IsUniversalArrow.bijective_homMk he v
  have happ := underlyingPullback_app_of_eq hsq d
  obtain rfl : e' = (e.map (underlyingPullback (pointMap t₀))).ofEq rfl happ := SSet.Edge.ext he'
  exact Prestack.isUniversalArrow_of_isUniversalArrowTo _ _
    (isUniversalArrowTo_homMk_map hsq e hk happ)

end SatakeTheory.CoarseFunctor.Frame

end
