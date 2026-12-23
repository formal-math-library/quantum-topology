/-
Data made to have given morphisms at chosen edges.
-/
import Canon.Lemmas.PrOperad.CellMap.ReplaceEquivalent

/-!
# Gauges at chosen edges

A consistent set of prescriptions of isomorphic morphisms at edges gives a replacement of all
edges, trivial where nothing is prescribed.

* `CellMap.IsConsistent`: at most one prescription at an edge, trivial at identities.
* `CellMap.gauged`: the data with the prescribed morphisms.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.CellMap

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {K : SSet.{w + 2}} (D : CellMap k K)

/-- An edge with a replacement. -/
abbrev Prescription : Type (w + 2) :=
  Σ a b : K _⦋0⦌, Σ e : SSet.Edge a b, D.Replacement e

/-- At most one prescription at an edge, and only trivial ones at identities. -/
structure IsConsistent (Std : Set D.Prescription) : Prop where
  eq_of_edge : ∀ p ∈ Std, ∀ q ∈ Std, p.2.2.1.edge = q.2.2.1.edge → p = q
  isTrivial_id : ∀ (a : K _⦋0⦌) (r : D.Replacement (SSet.Edge.id a)),
    (⟨a, a, SSet.Edge.id a, r⟩ : D.Prescription) ∈ Std → r.IsTrivial

open Classical in
/-- The replacement of a set of prescriptions at an edge, none where nothing is prescribed. -/
def prescribed (Std : Set D.Prescription) {a b : K _⦋0⦌} (e : SSet.Edge a b) : D.Replacement e :=
  if h : ∃ r, (⟨a, b, e, r⟩ : D.Prescription) ∈ Std then h.choose else ⟨D.map e, eqToHom rfl⟩

variable {D} {Std : Set D.Prescription} (hStd : D.IsConsistent Std)
include hStd

theorem prescribed_eq {a b : K _⦋0⦌} {e : SSet.Edge a b} {r : D.Replacement e}
    (hr : (⟨a, b, e, r⟩ : D.Prescription) ∈ Std) : D.prescribed Std e = r := by
  have h : ∃ r, (⟨a, b, e, r⟩ : D.Prescription) ∈ Std := ⟨r, hr⟩
  unfold prescribed
  rw [dif_pos h]
  have he := hStd.eq_of_edge _ h.choose_spec _ hr rfl
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at he
  exact he

theorem isTrivial_prescribed_id (a : K _⦋0⦌) :
    (D.prescribed Std (SSet.Edge.id a)).IsTrivial := by
  unfold prescribed
  split_ifs with h
  · exact hStd.isTrivial_id a _ h.choose_spec
  · exact ⟨rfl, rfl⟩

variable (D) in
/-- The data with the prescribed morphisms. -/
def gauged : CellMap k K :=
  D.replace (fun e => (D.prescribed Std e).1) (fun e => (D.prescribed Std e).2)
    (fun a => (isTrivial_prescribed_id hStd a).choose.trans (D.map_id a))
    fun a => (isTrivial_prescribed_id hStd a).choose_spec

theorem areNaturallyEquivalentOver_gauged :
    AreNaturallyEquivalentOver (PrOp.proj.{w} k) D.toHom (D.gauged hStd).toHom :=
  D.areNaturallyEquivalentOver_replace _ _ _ _

omit hStd

/-! ### Replacements between given families of categories -/

/-- Morphisms read between equal families of categories. -/
def readHom {X Y X' Y' : PrOp.Fam.{w} k} (hX : X = X') (hY : Y = Y') : (X ⟶ Y) ⥤ (X' ⟶ Y') :=
  match hX, hY with
  | rfl, rfl => 𝟭 _

theorem readHom_comp {X Y Z X' Y' Z' : PrOp.Fam.{w} k} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (readHom hX hZ).obj (f ≫ g) = (readHom hX hY).obj f ≫ (readHom hY hZ).obj g := by
  subst hX hY hZ
  rfl

end FactorizationHomology.Bridge.CellMap

end
