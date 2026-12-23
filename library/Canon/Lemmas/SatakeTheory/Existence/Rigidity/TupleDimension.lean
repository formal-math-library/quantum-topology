import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerInduction
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TupleCharts
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The dimension of the tuples of points of a curve

The power of a curve is smooth with one dimension for each label.  So is every chart of the tuples
of points with the labels of a colour.

## Main definitions and results

* `SatakeTheory.powerOption`: the power with one more label;
* `SatakeTheory.smoothOfRelativeDimension_power`: powers of a curve;
* `SatakeTheory.IsTupleChart.smoothOfRelativeDimension`: charts of the tuples.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.BeilinsonDrinfeld

namespace SatakeTheory

section

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- The power with one more label. -/
def powerOption (J : Type u) [Finite J] : X ⊗ power X J ≅ power X (Option J) where
  hom := tuple fun o => o.elim (fst _ _) fun a => coord (snd _ _) a
  inv := lift (coord (𝟙 _) none) (tuple fun a => coord (𝟙 _) (some a))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [← coord_comp]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      exact power_hom_ext fun a => by
        rw [coord_comp, coord_tuple, ← coord_comp, Category.comp_id, coord_tuple]
        rfl
  inv_hom_id := power_hom_ext fun o => by
    cases o
    · rw [coord_comp, coord_tuple, Option.elim_none, lift_fst]
    · rw [coord_comp, coord_tuple, Option.elim_some, ← coord_comp, lift_snd, coord_tuple]

/-- Maps of relative dimension zero keep the dimension. -/
theorem smoothOfRelativeDimension_comp {S T U : Scheme.{u}} (f : S ⟶ T) (g : T ⟶ U) {d : ℕ}
    [SmoothOfRelativeDimension 0 f] [SmoothOfRelativeDimension d g] :
    SmoothOfRelativeDimension d (f ≫ g) :=
  Nat.zero_add d ▸ (inferInstance : SmoothOfRelativeDimension (0 + d) (f ≫ g))

/-- Relative dimensions are those of isomorphic schemes. -/
theorem smoothOfRelativeDimension_of_iso {S T : Over (Spec k)} (e : S ≅ T) {d : ℕ}
    (h : SmoothOfRelativeDimension d S.hom) : SmoothOfRelativeDimension d T.hom := by
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  exact Over.w e.inv ▸ smoothOfRelativeDimension_comp e.inv.left S.hom

/-- **Powers of a curve** are smooth with one dimension for each label. -/
theorem smoothOfRelativeDimension_power [SmoothOfRelativeDimension 1 X.hom] (I : Type u)
    [Finite I] : SmoothOfRelativeDimension (Nat.card I) (power X I).hom := by
  refine Finite.induction_empty_option
    (P := fun J => ∀ [Finite J], SmoothOfRelativeDimension (Nat.card J) (power X J).hom)
    (fun {J J'} e ih => ?_) ?_ (fun {J} _ ih => ?_) I
  · intro
    have := Finite.of_equiv _ e.symm
    rw [← Nat.card_congr e]
    refine smoothOfRelativeDimension_of_iso ⟨powerMap X e.symm, powerMap X e, ?_, ?_⟩ ih <;>
      exact power_hom_ext fun i => by
        rw [coord_comp_powerMap, powerMap, coord_tuple]
        simp
  · intro
    let e : 𝟙_ (Over (Spec k)) ≅ power X PEmpty.{u + 1} :=
      ⟨tuple fun i => i.elim, toUnit _, toUnit_unique _ _, power_hom_ext fun i => i.elim⟩
    rw [Nat.card_of_isEmpty]
    exact smoothOfRelativeDimension_of_iso e (inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _)))
  · intro
    have : SmoothOfRelativeDimension (Nat.card J) (pullback.fst X.hom (power X J).hom) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := Nat.card J)).of_isPullback
        (IsPullback.of_hasPullback X.hom (power X J).hom).flip ih
    refine smoothOfRelativeDimension_of_iso (powerOption J) ?_
    rw [Finite.card_option]
    exact inferInstanceAs
      (SmoothOfRelativeDimension (Nat.card J + 1) (pullback.fst X.hom (power X J).hom ≫ X.hom))

end

namespace IsTupleChart

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {c : FactorisationColour.{u + 1}} {A : Type u} [CommRing A] [Algebra k A]
  {x : (colourTuples X c).obj (CommAlgCat.of k A)} (hx : IsTupleChart c x)

include hx

/-- **A chart of the tuples** is smooth with one dimension for each label. -/
theorem smoothOfRelativeDimension [SmoothOfRelativeDimension 1 X.hom] :
    SmoothOfRelativeDimension (c.size + 1) (testScheme (CommAlgCat.of k A)).hom := by
  let t := tuple fun i : ULift.{u} c.Label => x.1 i.down
  have : IsLocalIso t.left := (isLocalIso_iff t).2 hx.exists_isOpenImmersion
  have : MorphismProperty.ContainsIdentities (@SmoothOfRelativeDimension.{u} 0) :=
    ⟨fun _ => inferInstance⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 0) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : SmoothOfRelativeDimension 0 t.left :=
    IsLocalIso.le_of_isZariskiLocalAtSource (@SmoothOfRelativeDimension 0) _ _ t.left ‹_›
  have h := smoothOfRelativeDimension_power (X := X) (ULift.{u} c.Label)
  rw [show Nat.card (ULift.{u} c.Label) = c.size + 1 by simp] at h
  exact Over.w t ▸ smoothOfRelativeDimension_comp t.left _

end IsTupleChart

end SatakeTheory

end
