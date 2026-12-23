/-
The support of a simple D-module is irreducible.
-/
import Canon.Lemmas.SatakeCategory.SelfExtension
import Mathlib.Topology.Irreducible

/-!
# The support of a simple D-module

On a quasi-separated scheme the points having no neighbourhood on which a simple quasi-coherent
D-module vanishes form an irreducible closed set. So a simple equivariant module supported on
finitely many orbits has the closure of one orbit as support, and is then determined by its
restriction to that orbit (`ClassicalLanglands.nonempty_iso_of_over_iso`).

## Main results

* `ClassicalLanglands.isIrreducible_support_of_isSimple`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A sheaf of modules vanishing near every point of an open subset vanishes on it. -/
theorem isZero_over_of_locally {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {V : X.left.Opens} (h : ∀ x ∈ V, ∃ U : X.left.Opens, x ∈ U ∧ IsZero (M.over U)) :
    IsZero (M.over V) := by
  refine (SheafOfModules.isZero_over_iff M).2 fun V' hV' => subsingleton_of_forall_eq 0 fun s => ?_
  choose U hxU hU using fun x : V' => h x.1 (hV' x.2)
  refine (SheafOfModules.abSheaf M).eq_of_locally_eq' (fun x : V' => V' ⊓ U x) V'
    (fun x => homOfLE inf_le_left)
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hxU ⟨x, hx⟩⟩) s 0 fun x => ?_
  exact ((SheafOfModules.isZero_over_iff M).1 (hU x) _ inf_le_right).elim _ _

/-- The points near which a sheaf of modules does not vanish form a closed set. -/
theorem isClosed_support (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsClosed {x : X.left | ∀ U : X.left.Opens, x ∈ U → ¬ IsZero (M.over U)} := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not] at hx
  obtain ⟨U, hxU, hU⟩ := hx
  exact ⟨U, fun y hy hy' => hy' U hy hU, U.isOpen, hxU⟩

/-- A simple D-module that vanishes neither on `U` nor on an open meeting every affine open in a
quasi-compact set vanishes nowhere on their intersection. -/
theorem not_isZero_over_inf {A : DModule X} [Simple A] {U W : X.left.Opens}
    (hW : ∀ V : X.left.Opens, IsAffineOpen V → IsCompact ((V ⊓ W : X.left.Opens) : Set X.left))
    (hAW : ¬ IsZero (A.obj.over W)) (hAU : ¬ IsZero (A.obj.over U)) :
    ¬ IsZero (A.obj.over (U ⊓ W)) := fun h =>
  hAU <| (SheafOfModules.isZero_over_iff _).2 fun V hV => subsingleton_of_forall_eq 0 fun s =>
    injective_res_of_isSimple hW hAW V
      ((((SheafOfModules.isZero_over_iff _).1 h _ (inf_le_inf_right W hV)).elim _ _).trans
        (map_zero _).symm)

/-- The support of a simple D-module on a quasi-separated scheme is irreducible. -/
theorem isIrreducible_support_of_isSimple [QuasiSeparatedSpace X.left] (A : DModule X) [Simple A] :
    IsIrreducible {x : X.left | ∀ U : X.left.Opens, x ∈ U → ¬ IsZero (A.obj.over U)} := by
  refine ⟨?_, ?_⟩
  · by_contra h
    refine Simple.not_isZero A ((IsZero.iff_id_eq_zero A).2 (ObjectProperty.hom_ext _ ?_))
    have hz : IsZero (A.obj.over ⊤) := isZero_over_of_locally fun x _ => by
      by_contra! hx
      exact h ⟨x, hx⟩
    ext V s
    exact ((SheafOfModules.isZero_over_iff A.obj).1 hz V.unop le_top).elim _ _
  · rintro u v hu hv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
    obtain ⟨U, hU, hxU, hUu⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open hxu hu
    obtain ⟨W, hW, hyW, hWv⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open hyv hv
    obtain ⟨U, hU, rfl⟩ := hU
    obtain ⟨W, hW, rfl⟩ := hW
    have hne := not_isZero_over_inf
      (fun V hV => QuasiSeparatedSpace.inter_isCompact _ _ V.isOpen hV.isCompact W.isOpen
        hW.isCompact) (hy W hyW) (hx U hxU)
    by_contra h
    refine hne (isZero_over_of_locally fun z hz => ?_)
    by_contra! hz'
    exact h ⟨z, hz', hUu hz.1, hWv hz.2⟩

end ClassicalLanglands
