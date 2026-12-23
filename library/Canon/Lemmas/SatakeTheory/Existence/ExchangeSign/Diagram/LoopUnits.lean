import Canon.Lemmas.LanglandsTheory.Translations.Cocharacters
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.LabelUnits

/-!
# Chains at one label glued at powers of a function

Chains of trivial bundles that a cocharacter glues at powers of a function for the only label are
glued by loops: by the values of multiples of the cocharacter at this function.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `SatakeTheory.LabelFunctions.chain_units_eq`: the two chains are equal.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat LanglandsStatement FactorisationOperation LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)

open scoped MonObj

namespace SatakeTheory

/-- Chains of trivial bundles with the same transitions between comparable nodes are equal. -/
theorem Transitions.chain_congr {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}
    {t t' : Transitions hx G} (h : ∀ n n', n ≤ n' → t.elt n n' = t'.elt n n') :
    t.chain = t'.chain := by
  have e : @restrictMap _ _ _ _ _ _ _ _ _ _ _ _ t = @restrictMap _ _ _ _ _ _ _ _ _ _ _ _ t' := by
    funext n n' hn
    unfold restrictMap
    rw [h n n' hn]
  unfold chain
  congr!

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- The value of a multiple of a cocharacter is that at the power. -/
theorem cocharacterPoint_zsmul {R : CommAlgCat.{u} k} (m : ℤ) (v : (R : Type u)ˣ) :
    cocharacterPoint T (m • l) v = cocharacterPoint T l (v ^ m) := by
  let f : Multiplicative ℤ →* (testScheme R ⟶ hopfGroup k H) :=
    MonoidHom.mk' (fun m => cocharacterPoint T (m.toAdd • l) v) fun a b => by
      rw [toAdd_mul, add_smul, LanglandsTheory.cocharacterPoint_add]
  let g : Multiplicative ℤ →* (testScheme R ⟶ hopfGroup k H) :=
    MonoidHom.mk' (fun m => cocharacterPoint T l (v ^ m.toAdd)) fun a b => by
      rw [toAdd_mul, zpow_add, LanglandsTheory.cocharacterPoint_mul]
  have h : f = g := MonoidHom.ext_mint (by simp [f, g])
  exact DFunLike.congr_fun h (Multiplicative.ofAdd m)

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ρ : FactorisationOperation.{w}}
  [Subsingleton (Label ρ)] {hρ : (colour ρ).isHecke = true} {R : CommAlgCat.{u} k}
  {x : testScheme R ⟶ X} [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Subsingleton (Label ρ)] in
/-- The sum of multiples of one cocharacter over a set of steps. -/
theorem stepsSum_zsmul (e : Fin ρ.src.index.card → Label ρ → ℤ) (j : Label ρ)
    (U : Set (Fin ρ.src.index.card)) :
    Translations.stepsSum (fun a => e a j • l) U = setMultiplicity e U j • l := by
  classical
  rw [Translations.stepsSum, setMultiplicity,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite U), Finset.sum_smul, ← Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun a => by simp) fun _ _ => rfl

/-- **A chain at one label glued at powers of a function is glued by loops.** -/
theorem LabelFunctions.chain_units_eq
    (z : LabelFunctions (Translations.disjoint_point (ρ := ρ) x))
    (e : Fin ρ.src.index.card → Label ρ → ℤ) (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j) (j : Label ρ)
    {v : (functionsFunctor.obj ((Translations.offNode hρ).disc fun _ => x) : Type u)ˣ}
    (hv : v.val = z.fn j (Translations.offNode hρ)) :
    (z.units e he).chain T l = Translations.loopsChain hρ x
      (Translations.cocharacterLoops T (fun a => e a j • l) v) := by
  refine Transitions.chain_congr (t' := ⟨Translations.transition
    (Translations.cocharacterLoops T (fun a => e a j • l) v), fun n => inv_mul_cancel _,
      Translations.transition_mul _⟩) fun n n' h => ?_
  have e₁ : (z.units e he).unit n n' = unitOrOne (z.fn j n') ^
      (setMultiplicity e n'.inputs j - setMultiplicity e n.inputs j) :=
    Fintype.prod_subsingleton _ j
  by_cases hn : n'.support ⊆ n'.punctured
  · have hw : unitOrOne (z.fn j n') = mapUnit (ChainNode.discHom (Translations.disjoint_point x)
        (Translations.offNode_le hρ hn)) v := by
      refine Units.ext ((val_unitOrOne (z.isUnit_fn j n' fun ⟨i, hi, _⟩ =>
        Subsingleton.elim i j ▸ hn hi)).trans ?_)
      exact (z.map_fn j (Translations.offNode_le hρ hn)).symm.trans (congrArg _ hv.symm)
    have e₂ : Translations.transition (Translations.cocharacterLoops T (fun a => e a j • l) v) n n'
        = _ := congrArg₂ (fun a b => a⁻¹ * b) (Translations.frameAt_cocharacterLoops T _ hn)
          (Translations.frameAt_cocharacterLoops T _ hn)
    refine (congrArg (cocharacterPoint T l) (e₁.trans (congrArg (· ^ _) hw))).trans
      (Eq.trans ?_ e₂.symm)
    rw [Translations.inv_cocharacterPoint_mul, stepsSum_zsmul, stepsSum_zsmul, ← sub_smul,
      cocharacterPoint_zsmul]
  · have hi := Translations.inputs_eq_of_le h hn
    have e₂ : Translations.transition (Translations.cocharacterLoops T (fun a => e a j • l) v) n n'
        = 1 := by rw [Translations.transition, hi, inv_mul_cancel]
    rw [hi, sub_self, zpow_zero] at e₁
    exact (congrArg (cocharacterPoint T l) e₁).trans
      ((NodeUnits.cocharacterPoint_one T l).trans e₂.symm)

end SatakeTheory
