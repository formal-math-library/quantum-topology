import Canon.Lemmas.StatementNotions.VectorProduct.Lift
import Canon.Lemmas.TensorCat.SquareProduct

/-!
# Inner Homs for a square of monoidal functors

Let monoidal functors `F : A ⥤ Vect`, `Γ : A ⥤ N`, `L : Vect ⥤ Q` and `R : N ⥤ Q` form a square with
a monoidal isomorphism `F ⋙ L ≅ Γ ⋙ R`. If `Γ` has a right adjoint `S` and the vectors of `F (S n)`
are the maps `L k ⟶ R n`, then every object `m` of `N` with a dual has inner Homs for the balanced
functor `(V, n) ↦ L V ⊗ R n`.
-/

noncomputable section

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace StatementNotions.VectorProduct

attribute [local instance] Functor.Monoidal.mapExactPairing

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {N : Type (u + 1)} [Category.{u} N] [MonoidalCategory N] [Preadditive N] [Linear k N]
  {Q : Type (u + 1)} [Category.{u} Q] [MonoidalCategory Q] [Preadditive Q] [Linear k Q]
  {F : A ⥤ ModuleCat.{u} k} [F.Monoidal] {Γ : A ⥤ N} [Γ.Monoidal]
  {L : ModuleCat.{u} k ⥤ Q} [L.Monoidal] {R : N ⥤ Q} [R.Monoidal]
  (θ : F ⋙ L ≅ Γ ⋙ R) [NatTrans.IsMonoidal θ.hom]

/-- An object with a dual has inner Homs. -/
theorem hasInnerHom_squareBalanced (h : IsRightExactBilinear k (squareFunctor L R)) {S : N ⥤ A}
    (adj : Γ ⊣ S)
    (hS : ∀ n, Function.Bijective fun φ : 𝟙_ (ModuleCat.{u} k) ⟶ F.obj (S.obj n) =>
      L.map φ ≫ θ.hom.app _ ≫ R.map (adj.counit.app n))
    {m m' : N} [ExactPairing m m'] (n : N) :
    letI := rightActionThrough F
    letI := leftActionThrough Γ
    HasInnerHom (squareBalanced θ h) m n := by
  let _ := rightActionThrough F
  let _ := leftActionThrough Γ
  refine ⟨S.obj (n ⊗ m'), (tensorRightHomEquiv _ _ _ _).symm (adj.counit.app (n ⊗ m')),
    fun b p => ⟨adj.homEquiv _ _ (tensorRightHomEquiv _ _ _ _ p), ?_⟩, ?_⟩
  · change Γ.map _ ▷ m ≫ _ = p
    rw [← tensorRightHomEquiv_symm_naturality, ← adj.homEquiv_counit, Equiv.symm_apply_apply]
    exact Equiv.symm_apply_apply _ _
  · let T := tensorLeftHomEquiv (𝟙_ (ModuleCat.{u} k)) (𝟙_ _) (𝟙_ _) (F.obj (S.obj (n ⊗ m')))
    let E := (((((Functor.Monoidal.μIso L _ _) ≪≫ L.mapIso (λ_ (𝟙_ _))).symm.homCongr
      (Functor.Monoidal.μIso R n m').symm).trans
        (tensorLeftHomEquiv _ (L.obj (𝟙_ _)) (L.obj (𝟙_ _)) _)).trans
          ((Iso.refl _).homCongr (α_ _ _ _).symm)).trans (tensorRightHomEquiv _ (R.obj m) _ _).symm
    have hE := (E.bijective.comp (hS (n ⊗ m'))).comp ((λ_ (𝟙_ _)).homCongr (Iso.refl _)).bijective
    refine (Function.Bijective.of_comp_iff _ T.bijective).1
      ((congrArg Function.Bijective (funext fun φ => ?_)).mp hE)
    refine Eq.trans ?_ ((squareBalancing_dual (c' := 𝟙_ _) (n := m) θ φ
      (adj.counit.app (n ⊗ m'))).symm.trans (Category.assoc _ _ _).symm)
    simp only [Iso.trans_symm, Equiv.coe_trans, Function.comp_apply, Iso.homCongr_apply,
      Iso.refl_hom, Category.comp_id, Functor.map_comp, Category.assoc, Iso.trans_inv, Iso.symm_inv,
      Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      Iso.map_hom_inv_id_assoc, Iso.refl_inv, Category.id_comp, E]
    rfl

end StatementNotions.VectorProduct
