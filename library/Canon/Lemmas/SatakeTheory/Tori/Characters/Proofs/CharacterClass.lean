import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor

/-!
# Classes of families of characters

Classes of sheaves on `B` indexed by a group give classes on `B_{X^ι}` indexed by families: the
product of the pullbacks along the values at the entries.  Along a diagonal the characters at the
entries that come together are multiplied.

## Main definitions and results

* `SatakeTheory.Tori.characterClass X χ ι`: the class of a family of characters.
* `SatakeTheory.Tori.pullbackClass_spreadDiagonal`: its restriction to a diagonal.
* `SatakeTheory.Tori.characterFunctor X χ l`, `SatakeTheory.Tori.distinctCharacterFunctor X χ l`: the
  functors `N ↦ O(l) ⊗ p^* N`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {Λ : Type*} [AddCommGroup Λ] (χ : Multiplicative Λ →* (SheafClasses B)ˣ) {ι κ : Type u}
  [Fintype ι] [Fintype κ]

variable (ι) in
/-- The class on `B_{X^ι}` of a family of characters. -/
def characterClass : Multiplicative (ι → Λ) →* (SheafClasses (spreadPrestack X B ι))ˣ :=
  ∏ i, ((Units.map (pullbackClass (entryValue X B i))).comp χ).comp
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : ι => Λ) i))

theorem characterClass_apply (l : ι → Λ) :
    characterClass X χ ι (.ofAdd l) =
      ∏ i, Units.map (pullbackClass (entryValue X B i)) (χ (.ofAdd (l i))) :=
  MonoidHom.finsetProd_apply _ _ _

/-- **Restriction of the class of a family of characters to a diagonal.** -/
theorem pullbackClass_spreadDiagonal [DecidableEq κ] (φ : ι → κ) (l : ι → Λ) :
    Units.map (pullbackClass (spreadDiagonal X B φ)) (characterClass X χ ι (.ofAdd l)) =
      characterClass X χ κ (.ofAdd fun c => ∑ i with φ i = c, l i) := by
  simp only [characterClass_apply, map_prod]
  rw [← Finset.prod_fiberwise _ φ]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [ofAdd_sum, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i hi => Units.ext ?_
  obtain rfl := (Finset.mem_filter.1 hi).2
  exact (pullbackClass_pullbackClass _ _ _).trans
    (congrArg (pullbackClass · _) (spreadDiagonal_entryValue X B φ i))

/-- The functor `N ↦ O(l) ⊗ p^* N` from sheaves on the tuples of points, for `O(l)` the line of a
family of characters. -/
abbrev characterFunctor (l : ι → Λ) :
    qcohHo.obj (op (tuplesDeRham X ι)) ⥤ qcohHo.obj (op (spreadPrestack X B ι)) :=
  sheafPullback (spreadProj X B ι) ⋙
    tensorClass (characterClass X χ ι (.ofAdd l) : SheafClasses (spreadPrestack X B ι))

/-- The functor `N ↦ O(l) ⊗ p^* N` over the tuples of distinct points. -/
abbrev distinctCharacterFunctor (l : ι → Λ) :
    qcohHo.obj (op (distinctTuples X ι)) ⥤ qcohHo.obj (op (distinctSpread X B ι)) :=
  sheafPullback (distinctSpreadProj X B ι) ⋙ tensorClass
    (pullbackClass (distinctSpreadInclusion X B ι)
      (characterClass X χ ι (.ofAdd l) : SheafClasses (spreadPrestack X B ι)))

end SatakeTheory.Tori

end
