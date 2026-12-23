import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtBasisMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChernProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.SquareImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence

/-!
# Bases of classes and further maps of quotient stacks

Classes on the source of a smooth map of quotient stacks may be a basis of all classes, with those
on the target as coefficients. This does not change if the source is replaced by one with the same
classes. It can be checked after a base change that does not change the classes.

## Main definitions

* `WebsterWilliamson.QuotientStack.inverseImageClass`: classes on the inverse image of a constant
  sheaf.

## Main results

* `WebsterWilliamson.QuotientStack.twistMap_twistMap`: iterated inverse images of classes.
* `WebsterWilliamson.QuotientStack.isExtBasis_inverseImageClass_comp_iff`: composites.
* `WebsterWilliamson.QuotientStack.isExtBasis_inverseImageClass_of_square`: base change.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

section

variable {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {b b' : ℤ} {n : ℕ}

/-- A class on a constant sheaf, as a class on its inverse image. -/
def inverseImageClass (z : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ b) (constantSheaf F ℓ ∅ b') n) :
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      ((inverseImage hφ ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) (constantSheaf F ℓ ∅ b') n :=
  (Ext.mk₀ (constantIso F hφ ℓ b).hom).comp z (zero_add n)

theorem twistMap_apply (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ b) (constantSheaf F ℓ ∅ b') n) :
    twistMap hφ b b' n x = (Ext.mk₀ (constantIso F hφ ℓ b).inv).comp
      ((x.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp (Ext.mk₀ (constantIso F hφ ℓ b').hom)
        (add_zero n)) (zero_add n) :=
  Ext.comp_assoc_of_third_deg_zero ..

theorem inverseImageClass_twistMap (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ b) (constantSheaf F ℓ ∅ b') n) :
    inverseImageClass hφ (twistMap hφ b b' n x) =
      (x.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp (Ext.mk₀ (constantIso F hφ ℓ b').hom)
        (add_zero n) := by
  refine (congrArg (inverseImageClass hφ) (twistMap_apply hφ x)).trans ?_
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  rw [Iso.hom_inv_id, Ext.mk₀_id_comp]

theorem Map.IsLocalEquivalence.bijective_twistMap [IsAlgClosed F] (hφ : φ.IsLocalEquivalence) :
    Function.Bijective (twistMap (F := F) (ℓ := ℓ) hφ.isSmooth b b' n) :=
  ⟨(injective_extMap_iff _ _).2 (hφ.bijective_mapExtAddHom _ _ n).1,
    (surjective_extMap_iff _ _).2 (hφ.bijective_mapExtAddHom _ _ n).2⟩

end

variable {κ : Type*} [Fintype κ] {β : κ → ℤ} {b : ℤ} {d : κ → ℕ} {n : ℕ}

section Composite

variable {S T U : QuotientStack k} {π : Map T U} (hπ : π.IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)

/-- The iterated inverse images of classes. -/
theorem twistMap_twistMap {b b' : ℤ} {n : ℕ}
    (x : Ext (C := Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b') n) :
    twistMap hφ b b' n (twistMap hπ b b' n x) = twistMap (hπ.comp hφ) b b' n x :=
  extMap_extMap ℤ_[ℓ] _ (inverseImageComp F ℓ hφ hπ) (map_constantIso hφ hπ b)
    (map_constantIso hφ hπ b') x

variable {X : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])}
  {z : ∀ i, Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ (β i)) (constantSheaf F ℓ ∅ b) (d i)}
  {z' : ∀ i, Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ (β i)) (constantSheaf F ℓ ∅ b) (d i)}

/-- If a map does not change classes, then those of its target are a basis if and only if those of
its source are. -/
theorem isExtBasis_inverseImageClass_comp_iff {ψ : Map S U} (hψ : ψ.IsSmooth) (h : π.comp φ = ψ)
    (hz : ∀ i, twistMap hφ (β i) b (d i) (z i) = z' i)
    (hX : Function.Bijective ((inverseImage hφ ℤ_[ℓ]).mapExtAddHom ((inverseImage hπ ℤ_[ℓ]).obj X)
      (constantSheaf F ℓ ∅ b) n)) :
    IsExtBasis (inverseImage hψ ℤ_[ℓ]) (fun i ↦ inverseImageClass hψ (z' i)) X n ↔
      IsExtBasis (inverseImage hπ ℤ_[ℓ]) (fun i ↦ inverseImageClass hπ (z i)) X n := by
  subst h
  refine isExtBasis_comp_iff (constantIso F hφ ℓ b) (inverseImageCompNatIso F ℓ hφ hπ).symm
    (fun i ↦ ?_) hX
  rw [← hz]
  exact mk₀_comp_extMap (constantIso F hφ ℓ b) ℤ_[ℓ] (z i) _ _
    (inverseImageCompNatIso_inv_comp_constantIso hφ hπ (β i))

end Composite

section Square

variable {S₀ S T₀ T : QuotientStack k} {φ : Map S₀ S} (hφ : φ.IsSmooth) {π₀ : Map T₀ S₀}
  (hπ₀ : π₀.IsSmooth) {π : Map T S} (hπ : π.IsSmooth) {a : Map T₀ T} (ha : a.IsSmooth)
  (t : (π.comp a).Translation (φ.comp π₀))
  {z : ∀ i, Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ (β i))
    (constantSheaf F ℓ ∅ b) (d i)}
  {z₀ : ∀ i, Ext (C := Sheaf (etaleTopology T₀ F) (ModuleCat.{0} ℤ_[ℓ]))
    (constantSheaf F ℓ ∅ (β i)) (constantSheaf F ℓ ∅ b) (d i)}
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {P₀ : Sheaf (etaleTopology S₀ F) (ModuleCat.{0} ℤ_[ℓ])} {j : P₀ ⟶ (inverseImage hφ ℤ_[ℓ]).obj P}

/-- In a square of quotient stacks that do not change classes, those on one side are a basis if
those on the other side are. -/
theorem isExtBasis_inverseImageClass_of_square (hz : ∀ i, twistMap ha (β i) b (d i) (z i) = z₀ i)
    (h₁ : ∀ b n, Function.Bijective (restrictExt (inverseImage hφ ℤ_[ℓ]) j
      (constantSheaf F ℓ ∅ b) n))
    (h₂ : Function.Bijective (restrictExt (inverseImage ha ℤ_[ℓ]) ((inverseImage hπ₀ ℤ_[ℓ]).map j ≫
      (squareIso F ℓ hφ hπ₀ hπ ha t).hom.app P) (constantSheaf F ℓ ∅ b) n))
    (h₃ : IsExtBasis (inverseImage hπ₀ ℤ_[ℓ]) (fun i ↦ inverseImageClass hπ₀ (z₀ i)) P₀ n) :
    IsExtBasis (inverseImage hπ ℤ_[ℓ]) (fun i ↦ inverseImageClass hπ (z i)) P n := by
  refine isExtBasis_of_square (constantIso F ha ℓ b) (squareIso F ℓ hφ hπ₀ hπ ha t)
    (fun i ↦ constantIso F hφ ℓ (β i)) (fun i ↦ ?_) (fun i ↦ h₁ _) h₂ h₃
  rw [← hz]
  refine (mk₀_comp_extMap (constantIso F ha ℓ b) ℤ_[ℓ] (z i) _ _
    (squareIso_comp_constantIso hφ hπ₀ hπ ha t (β i))).trans ?_
  exact (Ext.mk₀_comp_mk₀_assoc _ _ _).symm

end Square

end WebsterWilliamson.QuotientStack
