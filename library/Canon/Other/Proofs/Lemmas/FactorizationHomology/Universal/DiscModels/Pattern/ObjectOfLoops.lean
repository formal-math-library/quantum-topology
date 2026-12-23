import Canon.Other.Proofs.Lemmas.Category.Coend.Existence
import Canon.Other.Proofs.Lemmas.Category.Pattern.LoopExtension
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.LoopOperation

/-!
# The module of a cocone of modules with loops round the handles

Let a cocone have free modules at one disc, with loops of two discs which jump the first factor
round the handles. A cocone of modules whose loops obey the relations of the handles is, at one
disc and compatibly with the loops, the cocone of the maps out into a module over the algebra of
the pattern.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.DiscCocone.exists_module_of_loops`
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.DiscCocone

universe w v u uM

open ModuleCocone (standard)

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {e₁ : DiscEmbeddings o 1}

variable {n : ℕ} {P : GluingPattern n} {F : CoendAlgebra A} {a : Mon A}
  {e : Fin n → (F.toMon ⟶ a)}
  (hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
  {σ : DiscCocone k A (actionMonad a A).Algebra o} (φ : σ.oneDisc e₁ ≅ freeModule a)
  (p : Fin n → (standard e₁ 2 ⟶ standard e₁ 2))

/-- Cocones of modules with the relations of the loops round the handles are, at one disc, the
maps out into a module, compatibly with the loops. -/
theorem exists_module_of_loops (ha : IsPatternAlgebra P F a e)
    (hJ : ∀ i x y, σ.loopMap (p i) x y ≫ φ.hom.app (x ⊗ y) = φ.hom.app (x ⊗ y) ≫
      freeJumpLoop a (fun x => freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x)) x y)
    {τ : DiscCocone k A (ModuleCat.{v} k)ᵒᵖ o} {N : A}
    (ψ : τ.oneDisc e₁ ≅ (linearYonedaOp k A).obj (op N))
    (hone : ∀ i y f, loopOperation ψ (p i) (𝟙_ A) y f = f)
    (hmul : ∀ i x y z f, loopOperation ψ (p i) (x ⊗ y) z f =
      loopBeneath (fun x y => loopOperation ψ (p i) x y) x y z
        (loopFront (fun x y => loopOperation ψ (p i) x y) x y z f))
    (hunlinked : ∀ i j, P.IsUnlinked i j → ∀ x y z f,
      loopFront (fun x y => loopOperation ψ (p i) x y) x y z
          (loopBeneath (fun x y => loopOperation ψ (p j) x y) x y z f) =
        loopBeneath (fun x y => loopOperation ψ (p j) x y) x y z
          (loopFront (fun x y => loopOperation ψ (p i) x y) x y z f))
    (hnested : ∀ i j, P.IsNested i j → ∀ x y z f,
      loopFront (fun x y => loopOperation ψ (p i) x y) x y z ((β_ x y).hom ▷ z ≫
          loopFront (fun x y => loopOperation ψ (p j) x y) y x z f) =
        loopBeneath (fun x y => loopOperation ψ (p j) x y) x y z
          (loopFront (fun x y => loopOperation ψ (p i) x y) x y z ((β_ x y).hom ▷ z ≫ f)))
    (hlinked : ∀ i j, P.IsLinked i j → ∀ x y z f,
      loopFront (fun x y => loopOperation ψ (p i) x y) x y z ((β_ x y).hom ▷ z ≫
          loopFront (fun x y => loopOperation ψ (p j) x y) y x z ((β_ y x).hom ▷ z ≫ f)) =
        loopBeneath (fun x y => loopOperation ψ (p j) x y) x y z
          (loopFront (fun x y => loopOperation ψ (p i) x y) x y z f)) :
    ∃ (m : (actionMonad a A).Algebra)
      (η : (σ.postcomp ((linearYonedaOp k _).obj (op m))).oneDisc e₁ ≅ τ.oneDisc e₁),
      ∀ i x y, η.hom.app (x ⊗ y) ≫ τ.loopMap (p i) x y =
        (σ.postcomp ((linearYonedaOp k _).obj (op m))).loopMap (p i) x y ≫ η.hom.app (x ⊗ y) := by
  have := fun X : A => isLeftAdjoint_tensorLeft X
  obtain ⟨act, ⟨h₁, h₂, h₃⟩, -⟩ :=
    ha.existsUnique_action_of_loops N (fun i x y => loopOperation ψ (p i) x y)
      (fun i {_ _} f y g => loopOperation_whiskerRight ψ (p i) f y g)
      (fun i x {_ _} h g => loopOperation_whiskerLeft ψ (p i) x h g)
      hone hmul hunlinked hnested hlinked
  let m : (actionMonad a A).Algebra := moduleOfAction act h₁ h₂
  let ψm : (σ.postcomp ((linearYonedaOp k _).obj (op m))).oneDisc e₁ ≅
      (linearYonedaOp k A).obj (op N) := homModelOneDiscIso φ m
  refine ⟨m, ψm ≪≫ ψ.symm, fun i x y => ?_⟩
  have h : ψ.inv.app (x ⊗ y) ≫ τ.loopMap (p i) x y ≫ ψ.hom.app (x ⊗ y) =
      ψm.inv.app (x ⊗ y) ≫
        (σ.postcomp ((linearYonedaOp k _).obj (op m))).loopMap (p i) x y ≫
          ψm.hom.app (x ⊗ y) := by
    refine Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun q => ?_))
    show loopOperation ψ (p i) x y q = loopOperation (homModelOneDiscIso φ m) (p i) x y q
    let q' : x ⊗ y ⟶ N := q
    exact (IsPatternAlgebra.loop_eq_jumpIso hd (θ := fun x y => loopOperation ψ (p i) x y) i act
      (fun {_ _} f y g => loopOperation_whiskerRight ψ (p i) f y g) (h₃ i) x y q').trans
        (loopOperation_homModel (p i) φ m _ x y (hJ i x y) q').symm
  rw [← cancel_mono (ψ.hom.app (x ⊗ y)), ← cancel_epi (ψm.inv.app (x ⊗ y))]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  rw [h]
  simp

end Canon.DiscCocone

end
