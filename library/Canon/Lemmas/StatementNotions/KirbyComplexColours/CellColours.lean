/-
Small complexes of colours with circle-free terms.
-/
import Canon.FoamCategories.Kirby.BandSum.Complexes
import Canon.Lemmas.FoamCategories.Kirby.PolFunctor

/-!
# Complexes of empty configurations

Complexes of colours with one circle-free term for each element of a finite type, and differentials
that are identities between chosen elements.  They are the smallest complexes of colours with a
nonzero term or differential.

## Main definitions

* `FoamCat.CellColours.cellComplex`: the complex of such cells.
* `FoamCat.CellColours.single`, `FoamCat.CellColours.arrow`: one cell, and two joined by the
  identity.
-/

noncomputable section

namespace FoamCat.CellColours

open CategoryTheory CategoryTheory.Limits

variable (k : Type) [CommRing k]

/-- The configuration without circles. -/
abbrev unit : ShiftedDottedTL k := ShiftedDottedTL.obj k 0 0

/-- The complexes with one copy of `unit` for each element of `ι`, in the degree given by `deg`,
and the differential `1` from the elements in `S` to those one degree higher in `T`. -/
def cellComplex (ι : Type) [Fintype ι] [DecidableEq ι] (deg : ι → ℤ) (S T : ι → Prop)
    [DecidablePred S] [DecidablePred T] (hST : ∀ a, ¬ (S a ∧ T a)) :
    CochainComplex (AnnularBarNatan k) ℤ where
  X p := { ι := {a : ι // deg a = p}, X := fun _ => unit k }
  d p q a b := if p + 1 = q ∧ S a.1 ∧ T b.1 then 𝟙 (unit k) else 0
  shape p q h := funext fun a => funext fun b => if_neg fun e => h e.1
  d_comp_d' p q s _ _ := funext fun a => funext fun c => by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : T b.1 <;> dsimp only
    · rw [if_neg (c := q + 1 = s ∧ S b.1 ∧ T c.1) fun e => hST b.1 ⟨e.2.1, hb⟩, comp_zero]
    · rw [if_neg (c := p + 1 = q ∧ S a.1 ∧ T b.1) fun e => hb e.2.2, zero_comp]

/-- The identity of the empty configuration is not zero. -/
theorem id_unit_ne_zero [Nontrivial k] : 𝟙 (unit k) ≠ 0 := by
  intro h
  have h0 : 𝟙 (DottedTL.obj k 0) = 0 := congrArg Subtype.val h
  have h1 : (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 0 :=
    ((CategoryTheory.Functor.map_id (DottedTL.pol k) (DottedTL.obj k 0)).symm.trans
      (congrArg (DottedTL.pol k).map h0)).trans ((DottedTL.pol k).map_zero _ _)
  exact one_ne_zero
    (congrArg (fun g : ModuleCat.of k k ⟶ ModuleCat.of k k => g.hom (1 : k)) h1)

/-- A formal sum of at least one empty configuration is not zero. -/
theorem not_isZero_of_index [Nontrivial k] {M : AnnularBarNatan k} (a : M.ι)
    (h : M.X a = unit k) : ¬ IsZero M := by
  intro hM
  have h1 := congrFun (congrFun ((IsZero.iff_id_eq_zero M).1 hM) a) a
  rw [Mat_.id_apply_self] at h1
  apply id_unit_ne_zero k
  have h2 : eqToHom h.symm ≫ 𝟙 (M.X a) ≫ eqToHom h = 0 := by
    rw [show 𝟙 (M.X a) = 0 from h1]
    simp
  simpa using h2

/-- The complexes of cells are bounded. -/
theorem isBounded_cellComplex (ι : Type) [Fintype ι] [DecidableEq ι] (deg : ι → ℤ)
    (S T : ι → Prop) [DecidablePred S] [DecidablePred T] (hST : ∀ a, ¬ (S a ∧ T a)) :
    (cellComplex k ι deg S T hST).IsBounded := by
  refine (Finset.univ.image deg).finite_toSet.subset fun p hp => ?_
  by_contra h
  refine hp ((IsZero.iff_id_eq_zero _).2 (funext fun a => ?_))
  exact absurd (Finset.mem_coe.2 (Finset.mem_image.2 ⟨a.1, Finset.mem_univ _, a.2⟩)) h

/-- One empty configuration in the degree `p`. -/
def single (p : ℤ) : ComplexColour k :=
  ⟨⟨cellComplex k Unit (fun _ => p) (fun _ => False) (fun _ => False) fun _ h => h.1⟩,
    isBounded_cellComplex k Unit (fun _ => p) (fun _ => False) (fun _ => False) fun _ h => h.1⟩

/-- The identity of the empty configuration, a complex in the degrees `0` and `1`. -/
def arrow : ComplexColour k :=
  ⟨⟨cellComplex k (Fin 2) (fun a => (a : ℕ)) (fun a => a = 0) (fun a => a = 1)
    fun _ h => absurd (h.1.symm.trans h.2) (by decide)⟩,
    isBounded_cellComplex k (Fin 2) (fun a => (a : ℕ)) (fun a => a = 0) (fun a => a = 1)
      fun _ h => absurd (h.1.symm.trans h.2) (by decide)⟩

end FoamCat.CellColours

end
