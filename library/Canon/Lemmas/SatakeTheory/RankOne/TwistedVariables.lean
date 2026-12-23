import Canon.Lemmas.ClassicalLanglands.Koszul.Resolution
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Resolving a complex by natural endomorphisms of a functor

Let `F` be an additive endofunctor of an abelian category, with commuting natural endomorphisms and
a natural map to the identity which they annihilate. If an exact conservative functor makes `F M`
the polynomials over `M` in these variables, every triangulated property of the image of a complex
under `F` is one of the complex.

## Main results

* `SatakeTheory.RankOne.prop_Q_of_summands`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe w

open CategoryTheory Limits

namespace SatakeTheory.RankOne

variable {A D : Type*} [Category A] [Category D] [Abelian A] [Abelian D]
  [HasCountableCoproducts D] (G : A ⥤ D) [G.Additive] {F : A ⥤ A} [F.PreservesZeroMorphisms]
  {n : ℕ} (inj : (Fin n → ℕ) → (G ⟶ F ⋙ G))

/-- The inclusion of the summand of an exponent, on complexes. -/
def summandInjection (M : CochainComplex A ℤ) (a : Fin n → ℕ) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) where
  f p := (inj a).app (M.X p)
  comm' p q _ := ((inj a).naturality (M.d p q)).symm

/-- The image of a complex is the coproduct of the summands of the exponents. -/
def isColimitSummandInjection (h : ∀ M, IsColimit (Cofan.mk _ fun a => (inj a).app M))
    (M : CochainComplex A ℤ) : IsColimit (Cofan.mk _ (summandInjection G inj M)) :=
  HomologicalComplex.isColimitOfEval _ _ fun p =>
    (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ _ p) _ _).symm (h (M.X p))

attribute [local instance] CochainComplex.hasExponentCoproducts

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G] [G.ReflectsIsomorphisms]
  (v : Fin n → (F ⟶ F)) (d : F ⟶ 𝟭 A)

/-- A triangulated property that contains the image of a complex contains the complex. -/
theorem prop_Q_of_summands [HasDerivedCategory.{w} A]
    (h : ∀ M, IsColimit (Cofan.mk _ fun a => (inj a).app M))
    (hv : ∀ i j M, (v i).app M ≫ (v j).app M = (v j).app M ≫ (v i).app M)
    (hd : ∀ i M, (v i).app M ≫ d.app M = 0)
    (hinj : ∀ i a M, (inj a).app M ≫ G.map ((v i).app M) = (inj (a + Pi.single i 1)).app M)
    (h₀ : ∀ M, (inj 0).app M ≫ G.map (d.app M) = 𝟙 _)
    (Q : ObjectProperty (DerivedCategory A)) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (M : CochainComplex A ℤ)
    (hM : Q (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))) :
    Q (DerivedCategory.Q.obj M) := by
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M
  let vM (i : Fin n) : L ⟶ L := (NatTrans.mapHomologicalComplex (v i) _).app M
  let dM : L ⟶ M :=
    { f := fun p => d.app (M.X p)
      comm' := fun p q _ => (d.naturality (M.d p q)).symm }
  let e : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ≅
      polyObj ((G.mapHomologicalComplex _).obj M) n :=
    (isColimitSummandInjection G inj h M).coconePointUniqueUpToIso (coproductIsCoproduct _)
  have he : ∀ a, Sigma.ι (fun _ : Fin n → ℕ => (G.mapHomologicalComplex _).obj M) a ≫ e.inv =
      summandInjection G inj M a := fun a =>
    IsColimit.comp_coconePointUniqueUpToIso_inv (isColimitSummandInjection G inj h M)
      (coproductIsCoproduct _) ⟨a⟩
  refine CochainComplex.prop_Q_of_twisted G vM dM (fun _ => 0) e
    (fun i j => HomologicalComplex.hom_ext _ _ fun p => hv i j _)
    (fun i => HomologicalComplex.hom_ext _ _ fun p => hd i _) Q (fun _ _ => rfl) (fun i => ?_) ?_ hM
  · rw [← cancel_epi e.inv, e.inv_hom_id_assoc, ← cancel_mono e.inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [reassoc_of% he a]
    simp only [polyTwistVar, Preadditive.add_comp, Preadditive.comp_add,
      ι_polyVar_assoc, ι_polyCoeff_assoc, he, zero_comp, add_zero]
    exact HomologicalComplex.hom_ext _ _ fun p => hinj i a (M.X p)
  · rw [reassoc_of% he 0]
    exact HomologicalComplex.hom_ext _ _ fun p => h₀ (M.X p)

end SatakeTheory.RankOne
