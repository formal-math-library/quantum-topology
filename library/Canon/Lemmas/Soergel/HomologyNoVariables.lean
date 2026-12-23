import Canon.Lemmas.Soergel.Hochschild

/-!
# Triply graded homology over the polynomial ring in no variables

Over the polynomial ring in no variables every element of a complex is central, so that the triply
graded homology in Hochschild degree zero is the homology of the complex: it does not vanish if
there is a homogeneous cycle that is no boundary, and it vanishes where the complex does.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {C : BimoduleComplex k 0} {a b : ℤ}

/-- A homogeneous cycle that is not the differential of a homogeneous element gives a nonzero class
in the triply graded homology over the polynomial ring in no variables. -/
theorem HHH.nontrivial_of_mem_piece {x : C.carrier} (hx : x ∈ C.piece a b) (hd : C.d x = 0)
    (h : ∀ y ∈ C.piece a (b - 1), C.d y ≠ x) : Nontrivial (HHH C a 0 b) :=
  ⟨HHH.ofCentral C a b ⟨x, (mem_center C).2 ⟨hx, fun i => i.elim0⟩, hd⟩, 0, fun h0 => by
    obtain ⟨y, hy, hyx⟩ := (HHH.ofCentral_eq_zero_iff C a b _).1 h0
    exact h y ((mem_center C).1 hy).1 hyx⟩

/-- The triply graded homology in Hochschild degree zero vanishes where the complex vanishes. -/
theorem HHH.subsingleton_of_piece_eq_bot (h : C.piece a b = ⊥) : Subsingleton (HHH C a 0 b) :=
  subsingleton_of_forall_eq 0 fun z => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := HHH.ofCentral_surjective C a b z
    have h0 : x = 0 := (Submodule.mem_bot k).1 (h ▸ ((mem_center C).1 hx.1).1)
    subst h0
    exact map_zero _

end Soergel
