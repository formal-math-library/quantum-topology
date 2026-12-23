/-
The square of the associativity cell along the unit, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleEnds

/-!
# The middle square of the open triangle

At an object the square of `ω_{a,1,c}` along the unit reads as the square of the join of inverse
associativities.

* `FarTopology.Fusion.JoinSquares.reads_ωSquare`: the square of `ω`.
* `FarTopology.Fusion.JoinSquares.reads_unitMiddle`: the law.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u} [Bicategory.{w, v} Q] {a b : Q}

/-- The last stage of a reading moves into the value. -/
theorem core_readsUnwrap {f g f' f'' g' : a ⟶ b} {θ : f ⟶ g} {ef : f ≅ f'} {E : f' ≅ f''}
    {eg : g ≅ g'} {τ : f'' ⟶ g'} (h : Reads θ (ef ≪≫ E) eg τ) : Reads θ ef eg (E.hom ≫ τ) :=
  Eq.trans h (Category.assoc _ _ _)

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  {hlin : MB.IsLinear k}
  {χe : Bicategory.Equivalence
    (((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor)
    (MB.tensor.comp (alphaPseudo H k hlin))}
  (hχ : JoinSquares H k hlin χe.hom)
  {ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
    (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χe.hom x y z}
  (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
    (hχ.readSource x y z m) (hχ.readTarget x y z m) (joinCell (algModule MB μ η) x y z m).hom)
  {J : (endMonad MB.toTensorAssociator μ η).Alg}
  (hJ : ∀ (X Y : LinearModuleEnd k (algModule MB μ η)) (t t' : X ⟶ Y),
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _))
  (a c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg)

namespace JoinSquares

/-- The associativity cell as a square reads as the join. -/
theorem reads_ωSquare (x y z : B) :
    Reads (cellIso k (algModule MB μ η) ((hχ.unitData hω hJ).ωSquare x y z) m).hom
      (readComp
        (OppEnd.readAssoc k (algModule MB μ η) ((alphaPseudo H k hlin).obj x)
          ((alphaPseudo H k hlin).obj y) ((alphaPseudo H k hlin).obj z) m)
        (readComp
          (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj x)
              (χe.hom.app (y, z)) m ≪≫
            ((alphaPseudo H k hlin).obj x).1.map₂Iso (hχ.appIso y z m))
          (hχ.appIso x (MB.tensorObj y z) m)))
      (readComp
        (readComp
          (OppEnd.readRight k (algModule MB μ η) (χe.hom.app (x, y))
              ((alphaPseudo H k hlin).obj z) m ≪≫
            hχ.appIso x y ((algModule MB μ η).actObj z m))
          (hχ.appIso (MB.tensorObj x y) z m))
        (Iso.refl ((algModule MB μ η).actHom (MB.assocApp x y z) (𝟙 m))))
      (λ_ _ ≪≫ (joinCell (algModule MB μ η) x y z m).symm ≪≫ (α_ _ _ _).symm).hom :=
  ((core_readsUnwrap (Reads.inv (η := cellIso k (algModule MB μ η) (ω x y z) m)
      (hω x y z m))).comp Reads.associator_inv).of_eq rfl (Category.assoc _ _ _)

/-- **The square of `ω` along the unit reads as the square of the join.** -/
theorem reads_unitMiddle :
    Reads (cellIso k (algModule MB μ η) ((hχ.unitData hω hJ).unitMiddle a c) m).hom
      (readComp
        (OppEnd.readAssoc k (algModule MB μ η) ((alphaPseudo H k hlin).obj a)
          (OppEnd.tensorUnit k (algModule MB μ η)).unit ((alphaPseudo H k hlin).obj c) m)
        (hχ.readEndRight hω hJ a c m))
      (readComp (hχ.readEndLeft hω hJ a c m)
        (Iso.refl ((algModule MB μ η).actHom (MB.assocApp a MB.tensorUnit.unit c) (𝟙 m))))
      (unitJoinSquare (algModule MB μ η) a c m).hom := by
  let A := algModule MB μ η
  let X := (alphaPseudo (μ := μ) (η := η) H k hlin).obj a
  let Y := (alphaPseudo (μ := μ) (η := η) H k hlin).obj c
  have hn : Reads (cellIso k A
      ((OppEnd.tensorAssociator k A).assocNat (𝟙 X) hχ.unitHom (𝟙 Y)).symm m).hom _ _
      (λ_ (A.actHom (𝟙 a) (unitSection A (A.actObj c m))) ≪≫
        (ρ_ (A.actHom (𝟙 a) (unitSection A (A.actObj c m)))).symm).hom :=
    Reads.inv (η := cellIso k A ((OppEnd.tensorAssociator k A).assocNat (𝟙 X) hχ.unitHom (𝟙 Y)) m)
      (η' := ρ_ _ ≪≫ (λ_ _).symm) (OppEnd.reads_assocNat_middle k A X hχ.unitHom Y m)
  have h := hn.pasteNat (hχ.reads_ωSquare hω hJ m a MB.tensorUnit.unit c)
  refine (h.conjSquare (E := (α_ _ _ _).symm) (hχ.reads_splitLeft hω hJ a c m)
    (E' := (α_ _ _ _).symm) (hχ.reads_splitRight hω hJ a c m)).of_eq rfl ?_
  exact congrArg Iso.hom (core_readJoinSquare (joinCell A a MB.tensorUnit.unit c m))

end JoinSquares

end FarTopology.Fusion

end
