import Canon.Other.Proofs.Category.RigidCompactlyGenerated
import Canon.Other.Proofs.Lemmas.Category.Coend.Existence
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.ModPresentable
import Canon.Other.Proofs.Lemmas.Category.Pattern.AlgebraExistence
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpLaws
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.PatternJumps
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.Equivalence
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValueOneDisc
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Universal
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.OneDiscLoops

/-!
# The universal cocone of modules over the algebra of a gluing pattern

A cocone of modules over an algebra which is free at one disc is universal when its cocones of maps
out are all of them. So over the algebra of a gluing pattern the cocone whose handles jump by the
copies of the coend algebra is universal; its value at no disc is free on the unit.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Theorem 5.14.

## Main results

* `Canon.DiscCocone.isUniversal_of_free`
* `Canon.GluingPattern.noDiscValueIso`: the value at no disc.
* `Canon.GluingPattern.jumpCocone`: the cocone with the jumps of a pattern algebra.
* `Canon.GluingPattern.isUniversal_jumpCocone`: it is universal.
* `Canon.GluingPattern.exists_patternAlgebra_of_rigid`: over rigid coefficients the algebra of the
  pattern exists.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u uM

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A}

namespace DiscCocone

variable {k : Type w} [CommRing k] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [IsLocallyPresentable.{v} A] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  {σ : DiscCocone k A (modPresentable a k).carrier o}

/-- A cocone of modules which is free at one disc is universal when the cocones of maps out of it
are an equivalence. -/
theorem isUniversal_of_free [(homModel k σ).IsEquivalence] (e₁ : DiscEmbeddings o 1)
    (h : σ.oneDisc e₁ ≅ freeModule a) : σ.IsUniversal :=
  σ.isUniversal_of_homModel e₁ ((freeModuleAdjunction a).ofNatIsoLeft h.symm)

end DiscCocone

namespace GluingPattern

variable {n : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}

/-- The value at no disc is the free module on the unit. -/
def noDiscValueIso (hJ : P.JumpsExchange J) (e : DiscEmbeddings P.orientation 0) (X : Fin 0 → A) :
    (P.patternDiscValue hJ).obj e X ≅ (freeModule a).obj (𝟙_ A) :=
  eqToIso (congrArg (fun L => (ListedMove.value a L).obj X)
    (List.eq_nil_iff_forall_not_mem.2 fun i _ => i.elim0 : keyList (P.key (P.shadow 0 e)) = []))

section JumpCocone

open CoendAlgebra

variable (k : Type w) [CommRing k] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {F : CoendAlgebra A} {e : Fin n → (F.toMon ⟶ a)}
  (hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
  (ha : IsPatternAlgebra P F a e)

/-- The cocone of free modules over the algebra of a pattern in which a disc going round a handle
jumps by that copy of the coend algebra. -/
def jumpCocone : DiscCocone k A (actionMonad a A).Algebra P.orientation :=
  P.patternCocone k (jumpsExchange_jumpIso hd ha.exchange)
    (fun p => isMultiplicativeJump_jumpIso (e p) hd) fun p => jumpIso_unit (e p) hd

/-- The cocone is free at every disc. -/
def jumpCoconeOneDiscIso (e₁ : DiscEmbeddings P.orientation 1) :
    (jumpCocone k hd ha).oneDisc e₁ ≅ freeModule a :=
  DiscCocone.oneDiscIso (σ := jumpCocone k hd ha)
    (oneDiscValueIso (jumpsExchange_jumpIso hd ha.exchange) e₁)

/-- The distinguished object of the cocone is the free module on the unit. -/
def jumpCoconeDistinguishedIso :
    (jumpCocone k hd ha).distinguished ≅ (freeModule a).obj (𝟙_ A) :=
  noDiscValueIso (jumpsExchange_jumpIso hd ha.exchange) _ _

/-- The first disc of the standard pair jumps round the handles. -/
theorem loopMap_jumpCocone (i : Fin n) (x y : A) :
    (jumpCocone k hd ha).loopMap (P.discFrontLoop i) x y ≫
        (jumpCoconeOneDiscIso k hd ha P.frontDisc).hom.app (x ⊗ y) =
      (jumpCoconeOneDiscIso k hd ha P.frontDisc).hom.app (x ⊗ y) ≫ freeJumpLoop a
        (fun x => freeModuleValue a ((jumpIso (e i) hd).hom.app x)) x y :=
  DiscCocone.loopMap_comp_oneDiscIso _ _ x y _
    (discFrontLoop_freeJumpLoop (jumpsExchange_jumpIso hd ha.exchange) _ i ![x, y])

/-- The cocone of the algebra of a gluing pattern is universal. -/
theorem isUniversal_jumpCocone [IsLocallyPresentable.{v} A] :
    DiscCocone.IsUniversal (D := modPresentable a k) (jumpCocone k hd ha) :=
  have := isEquivalence_homModel (jumpCoconeOneDiscIso k hd ha P.frontDisc) hd ha
    (loopMap_jumpCocone k hd ha)
  DiscCocone.isUniversal_of_free P.frontDisc (jumpCoconeOneDiscIso k hd ha P.frontDisc)

end JumpCocone

omit [BalancedBraided A] in
/-- Over rigid compactly generated coefficients the coend algebra and the algebra of the pattern
exist. -/
theorem exists_patternAlgebra_of_rigid (k : Type w) [Field k] [Preadditive A] [Linear k A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [IsRigidCompactlyGenerated k A]
    (P : GluingPattern n) :
    ∃ (F : CoendAlgebra A) (b : Mon A) (e : Fin n → (F.toMon ⟶ b)), IsPatternAlgebra P F b e := by
  have := IsRigidCompactlyGenerated.isLocallyFinitelyPresentable (k := k) (C := A)
  have := IsRigidCompactlyGenerated.preservesColimits_tensorLeft (k := k) (C := A)
  obtain ⟨F⟩ := nonempty_coendAlgebra (C := A)
    (IsRigidCompactlyGenerated.isFinitelyPresentable_unit (k := k))
  have := fun X : A => isLeftAdjoint_tensorLeft X
  exact ⟨F, exists_isPatternAlgebra P F⟩

end GluingPattern

end Canon

end
