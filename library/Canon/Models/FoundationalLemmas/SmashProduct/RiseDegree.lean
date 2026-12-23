import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.Lemmas.InfinityCat.LocalizationNerve

/-!
# A transported tensor is more than its values on objects

The nerve of the monoid of natural numbers under addition has one vertex, so any two maps into it
agree on objects. Its only invertible morphism is zero, so naturally equivalent maps into it give
every edge the same number. The rise of the meet of two truth values is therefore no constant
map, although it has the same values on objects.

## Main results

* `FoundationalLemmas.SmashProduct.RiseDegree.subsingleton_vertices`: one vertex.
* `FoundationalLemmas.SmashProduct.RiseDegree.not_vertexIso_const_rise`: the rise of the meet is
  not naturally equivalent to the constant map.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative.BoolModel
open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative.BoolModel.Model

noncomputable section

namespace FoundationalLemmas.SmashProduct.RiseDegree

/-- The monoid of natural numbers as a category with one object. -/
abbrev NatOne : Type := SingleObj (Multiplicative ℕ)

/-- The vertex of its nerve. -/
def star : (nerve NatOne) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℕ))

/-- The nerve has one vertex. -/
theorem subsingleton_vertices (v w : (nerve NatOne) _⦋0⦌) : v = w :=
  ComposableArrows.ext₀ rfl

/-- The number of a morphism. -/
def number {a b : NatOne} (f : a ⟶ b) : ℕ := Multiplicative.toAdd (show Multiplicative ℕ from f)

/-- An invertible morphism has number zero. -/
theorem number_iso {a b : NatOne} (i : a ≅ b) : number i.hom = 0 := by
  have h : number i.inv + number i.hom = 0 := congrArg Multiplicative.toAdd i.hom_inv_id
  omega

/-- Numbers add along composition. -/
theorem number_comp {a b c : NatOne} (f : a ⟶ b) (g : b ⟶ c) :
    number (f ≫ g) = number g + number f :=
  rfl

/-- Naturally equivalent maps give an edge the same number. -/
theorem number_eq_of_vertexIso {K : SSet.{0}} {f g : K ⟶ nerve NatOne}
    (h : VertexIso ((ihom K).obj (nerve NatOne)) (diagramVertex f) (diagramVertex g))
    (z : K _⦋1⦌) : number (f.app _ z).hom = number (g.app _ z).hom := by
  obtain ⟨i⟩ := h
  let E := Edge.mk' z
  have hn : ∀ P : K ⟶ nerve NatOne, number ((InfinityCat.edgeNatTrans E).app
      (Truncated.HomotopyCategory.mk (diagramVertex P))) = number (P.app _ z).hom := fun P => by
    refine (congrArg (fun A : Arrow NatOne => number A.hom)
      (InfinityCat.arrowMk_edgeNatTrans_app P E)).trans ?_
    exact congrArg (fun s : ComposableArrows NatOne 1 => number s.hom)
      ((nerve.mk₁_homEquiv_apply (E.map P)).trans (ComposableArrows.mk₁_hom _))
  have n := congrArg number ((InfinityCat.edgeNatTrans E).naturality i.hom)
  rw [number_comp, number_comp] at n
  exact (hn f).symm.trans (Eq.trans (Eq.trans (Nat.zero_add _).symm
    ((congrArg (· + _) (number_iso ((InfinityCat.valueFunctor _).mapIso i)).symm).trans n.symm))
    ((congrArg (_ + ·) (number_iso ((InfinityCat.valueFunctor _).mapIso i))).trans
      ((Nat.add_zero _).trans (hn g))))

/-- The rise of a truth value along an inequality. -/
def rise : Bool ⥤ NatOne where
  obj _ := SingleObj.star _
  map {a b} _ := Multiplicative.ofAdd (b.toNat - a.toNat)
  map_id a := congrArg Multiplicative.ofAdd (Nat.sub_self a.toNat)
  map_comp {a b c} f g := congrArg Multiplicative.ofAdd (by
    have hab := leOfHom f
    have hbc := leOfHom g
    revert hab hbc
    cases a <;> cases b <;> cases c <;> decide)

/-- The rise of a singleton family. -/
def riseMap : underlyingCategory proj ⟶ nerve NatOne :=
  fibToTup ≫ nerveMap (evalFun ⋙ rise)

/-- The constant map. -/
def flat : nerve NatOne ⊗ nerve NatOne ⟶ nerve NatOne := const star

/-- The rise of the meet is not naturally equivalent to the constant map. -/
theorem not_vertexIso_const_rise :
    ¬ VertexIso ((ihom (underlyingCategory proj ⊗ underlyingCategory proj)).obj (nerve NatOne))
      (diagramVertex ((riseMap ⊗ₘ riseMap) ≫ flat))
      (diagramVertex (tensorFunctor.tensor ≫ riseMap)) := fun h => by
  let a : (nerve (Tup 1)) _⦋1⦌ := ComposableArrows.mk₁
    (homOfLE (show (fun _ => false : Tup 1) ≤ fun _ => true from fun _ => Bool.false_le _))
  let z : (underlyingCategory proj ⊗ underlyingCategory proj) _⦋1⦌ :=
    (tupToFib.app _ a, tupToFib.app _ a)
  have key := number_eq_of_vertexIso h z
  have hfib : fibToTup.app _ (tupToFib.app _ a) = a :=
    congrArg (fun k : nerve (Tup 1) ⟶ nerve (Tup 1) => k.app _ a) tupToFib_fibToTup
  let y : (nerve TT) _⦋1⦌ := ψ.app _ z
  have h₁ : ∀ i : Fin 2, (y.obj i).1 = a.obj i := fun i =>
    (congrArg (fun s : ComposableArrows (Tup 1) 1 => s.obj i)
      (congrArg (fun k : Fib 1 ⊗ Fib 1 ⟶ nerve (Tup 1) => k.app _ z) ψ_fst)).trans
      (congrArg (fun s : ComposableArrows (Tup 1) 1 => s.obj i) hfib)
  have h₂ : ∀ i : Fin 2, (y.obj i).2 = a.obj i := fun i =>
    (congrArg (fun s : ComposableArrows (Tup 1) 1 => s.obj i)
      (congrArg (fun k : Fib 1 ⊗ Fib 1 ⟶ nerve (Tup 1) => k.app _ z) ψ_snd)).trans
      (congrArg (fun s : ComposableArrows (Tup 1) 1 => s.obj i) hfib)
  have hR : (tensorFunctor.tensor ≫ riseMap).app _ z =
      (nerveMap (tensFun ⋙ evalFun ⋙ rise)).app _ y := by
    change (nerveMap (evalFun ⋙ rise)).app _ ((tupToFib ≫ fibToTup).app _
      ((nerveMap tensFun).app _ (ψ.app _ z))) = _
    rw [tupToFib_fibToTup]
    rfl
  rw [hR] at key
  change number (𝟙 (SingleObj.star (Multiplicative ℕ))) =
    ((y.obj 1).1 0 && (y.obj 1).2 0).toNat - ((y.obj 0).1 0 && (y.obj 0).2 0).toNat at key
  rw [h₁, h₁, h₂, h₂] at key
  exact absurd key (show (0 : ℕ) ≠ (true && true).toNat - (false && false).toNat by decide)

end FoundationalLemmas.SmashProduct.RiseDegree

end
