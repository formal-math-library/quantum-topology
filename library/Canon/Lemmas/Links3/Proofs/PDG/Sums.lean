/-
Direct sums of families of p-DG modules.
-/
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.PDG.Derived.Sums
import Canon.Published3.PDG.DirectSum

/-!
# Direct sums of families of p-DG modules

The proofs on p-DG modules construct the direct sum of a family.  It is one in the official sense,
and every other one is isomorphic to it.  The maps out of it and between two such sums are those of
the coproducts of Mathlib.

## Main results

* `Published3.Links.PDG.Sums.isDirectSum_sumι`: the direct sum of the proofs.
* `Published3.Links.PDG.Sums.desc_eq`: the maps out of a direct sum.
* `Published3.Links.PDG.Sums.map_comp_desc`: the maps between direct sums.
* `Published3.Links.PDG.Sums.eq_isColimitSumCofan`: the coproducts in the homotopy category.
-/

open CategoryTheory Limits DirectSum

namespace Published3.Links.PDG.Sums

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : _root_.PDG.Alg k p δ} {ι : Type u}
  (Y : ι → _root_.PDG.Mod A) {Z : _root_.PDG.Mod A}

/-- **The direct sum of the proofs is one.** -/
theorem isDirectSum_sumι [DecidableEq ι] :
    Published3.PDG.IsDirectSum (S := _root_.PDG.Mod.sum Y) (_root_.PDG.Mod.sumι Y) := by
  obtain rfl : ‹DecidableEq ι› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have h : toModule A.carrier ι (⨁ i, (Y i).carrier)
      (lof A.carrier ι fun i => (Y i).carrier) = LinearMap.id :=
    linearMap_ext A.carrier fun i => LinearMap.ext fun m =>
      toModule_lof A.carrier (φ := lof A.carrier ι fun i => (Y i).carrier) i m
  exact Function.bijective_iff_has_inverse.2 ⟨id, LinearMap.congr_fun h, LinearMap.congr_fun h⟩

variable {Y}

/-- Every direct sum is isomorphic to that of the proofs, by the map that its inclusions define. -/
theorem isIso_sumDesc [DecidableEq ι] {inj : ∀ i, Y i ⟶ Z} (h : Published3.PDG.IsDirectSum inj) :
    IsIso (_root_.PDG.Mod.sumDesc inj) := by
  obtain rfl : ‹DecidableEq ι› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact _root_.PDG.Mod.isIso_of_bijective _ h

/-- Two maps out of a direct sum with the same restrictions are equal. -/
theorem sum_hom_ext {f g : _root_.PDG.Mod.sum Y ⟶ Z}
    (h : ∀ i, _root_.PDG.Mod.sumι Y i ≫ f = _root_.PDG.Mod.sumι Y i ≫ g) : f = g := by
  classical
  exact _root_.PDG.Mod.Hom.ext (DirectSum.linearMap_ext A.carrier fun i =>
    congrArg _root_.PDG.Mod.Hom.toLinearMap (h i))

variable (Y) in
/-- The direct sum is a coproduct in the category of p-DG modules. -/
theorem nonempty_isColimit :
    Nonempty (IsColimit (Cofan.mk (_root_.PDG.Mod.sum Y) (_root_.PDG.Mod.sumι Y))) :=
  ⟨Cofan.IsColimit.mk _ (fun c => _root_.PDG.Mod.sumDesc c.inj)
    (fun _ _ => _root_.PDG.Mod.sumι_desc _ _)
    fun _ _ h => sum_hom_ext fun i => (h i).trans (_root_.PDG.Mod.sumι_desc _ i).symm⟩

/-- **The map out of a direct sum** is that of the coproduct. -/
theorem desc_eq (h : IsColimit (Cofan.mk (_root_.PDG.Mod.sum Y) (_root_.PDG.Mod.sumι Y)))
    (f : ∀ i, Y i ⟶ Z) : Cofan.IsColimit.desc h f = _root_.PDG.Mod.sumDesc f :=
  sum_hom_ext fun i => (Cofan.IsColimit.fac h f i).trans (_root_.PDG.Mod.sumι_desc f i).symm

instance : HasCoproduct Y :=
  ⟨⟨⟨_, (nonempty_isColimit Y).some⟩⟩⟩

/-- The coproduct of Mathlib is isomorphic to the direct sum. -/
instance : IsIso (Sigma.desc (_root_.PDG.Mod.sumι Y)) :=
  ((coproductIsCoproduct Y).coconePointUniqueUpToIso (nonempty_isColimit Y).some).isIso_hom

/-- **The map between direct sums** of a family of morphisms is that of the coproducts. -/
theorem map_comp_desc {Y' : ι → _root_.PDG.Mod A} (f : ∀ i, Y i ⟶ Y' i) :
    Limits.Sigma.map f ≫ Sigma.desc (_root_.PDG.Mod.sumι Y') =
      Sigma.desc (_root_.PDG.Mod.sumι Y) ≫ _root_.PDG.Mod.sumMap f := by
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc]
  exact (_root_.PDG.Mod.sumι_desc (fun i => f i ≫ _root_.PDG.Mod.sumι Y' i) i).symm

/-- The proof that a direct sum is a coproduct in the homotopy category is the only one. -/
theorem eq_isColimitSumCofan (h : IsColimit (_root_.PDG.sumCofan Y)) :
    h = _root_.PDG.isColimitSumCofan Y :=
  Subsingleton.elim _ _

end Published3.Links.PDG.Sums
