/-
Calculations with diagrams of planar webs modulo relations.
-/
import Canon.Skein.Spider.PlanarWeb

/-!
# Diagrams that give the same web

* `Skein.PlanarWebCategory.DiagEq`: two combinations of diagrams between two words that give
  the same morphism, with congruence for stacking, sums, scalars and strands beside them.
-/

universe u

open PresentedBicategory Skein Skein.PlanarWebSignature

namespace Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} (rel : S.Relations K)

/-- The relations between combinations of diagrams from `x` to `y`. -/
abbrev relSpan (x y : List S.Colour) : Submodule K (S.Diagram K) :=
  ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod (allRelations rel) () x y

/-- Two combinations of diagrams from `x` to `y` that give the same web. -/
structure DiagEq (x y : List S.Colour) (m m' : S.Diagram K) : Prop where
  /-- the first is a combination of diagrams -/
  mem_left : m ∈ webSpan K x y
  /-- the second is a combination of diagrams -/
  mem_right : m' ∈ webSpan K x y
  /-- they differ by relations -/
  sub_mem : m - m' ∈ relSpan rel x y

variable {rel} {x y z : List S.Colour} {m m' m'' n n' : S.Diagram K}

/-- A combination of diagrams gives the same web as itself. -/
theorem DiagEq.refl (h : m ∈ webSpan K x y) : DiagEq rel x y m m :=
  ⟨h, h, by rw [sub_self]; exact zero_mem _⟩

/-- Equal combinations give the same web. -/
theorem DiagEq.of_eq (h : m ∈ webSpan K x y) (e : m = m') : DiagEq rel x y m m' :=
  e ▸ DiagEq.refl h

/-- Giving the same web is symmetric. -/
theorem DiagEq.symm (h : DiagEq rel x y m m') : DiagEq rel x y m' m :=
  ⟨h.mem_right, h.mem_left, by rw [← neg_sub]; exact neg_mem h.sub_mem⟩

/-- Giving the same web is transitive. -/
theorem DiagEq.trans (h : DiagEq rel x y m m') (h' : DiagEq rel x y m' m'') :
    DiagEq rel x y m m'' :=
  ⟨h.mem_left, h'.mem_right, by rw [← sub_add_sub_cancel m m' m'']; exact add_mem h.sub_mem h'.sub_mem⟩

/-- Equal boundary words. -/
theorem DiagEq.cast {x' y' : List S.Colour} (h : DiagEq rel x y m m') (hx : x = x') (hy : y = y') :
    DiagEq rel x' y' m m' := by
  subst hx hy; exact h

/-- Stacking. -/
theorem DiagEq.mul (h : DiagEq rel x y m m') (h' : DiagEq rel y z n n') :
    DiagEq rel x z (m * n) (m' * n') := by
  refine ⟨mul_mem_cells h.mem_left h'.mem_left, mul_mem_cells h.mem_right h'.mem_right, ?_⟩
  have e : m * n - m' * n' = (m - m') * n + m' * (n - n') := by noncomm_ring
  rw [e]
  exact add_mem (mul_mem_ideal_of_mem_cells h.sub_mem h'.mem_left)
    (mul_mem_ideal_of_mem_cells' h.mem_right h'.sub_mem)

/-- Sums. -/
theorem DiagEq.add (h : DiagEq rel x y m m') (h' : DiagEq rel x y n n') :
    DiagEq rel x y (m + n) (m' + n') :=
  ⟨add_mem h.mem_left h'.mem_left, add_mem h.mem_right h'.mem_right, by
    rw [add_sub_add_comm]; exact add_mem h.sub_mem h'.sub_mem⟩

/-- Differences. -/
theorem DiagEq.sub (h : DiagEq rel x y m m') (h' : DiagEq rel x y n n') :
    DiagEq rel x y (m - n) (m' - n') :=
  ⟨Submodule.sub_mem _ h.mem_left h'.mem_left, Submodule.sub_mem _ h.mem_right h'.mem_right, by
    rw [show m - n - (m' - n') = (m - m') - (n - n') by abel]
    exact Submodule.sub_mem _ h.sub_mem h'.sub_mem⟩

/-- Scalar multiples. -/
theorem DiagEq.smul (r : K) (h : DiagEq rel x y m m') : DiagEq rel x y (r • m) (r • m') :=
  ⟨Submodule.smul_mem _ r h.mem_left, Submodule.smul_mem _ r h.mem_right, by
    rw [← smul_sub]; exact Submodule.smul_mem _ r h.sub_mem⟩

/-- Strands beside. -/
theorem DiagEq.whisk (h : DiagEq rel x y m m') (u v : List S.Colour) :
    DiagEq rel (u ++ x ++ v) (u ++ y ++ v) (whisk K u v m) (whisk K u v m') :=
  ⟨whisk_mem_cells u v h.mem_left, whisk_mem_cells u v h.mem_right, by
    rw [← map_sub]; exact whisk_mem_ideal u v h.sub_mem⟩

/-- A member of the relations holds. -/
theorem diagEq_of_rel (h : m - m' ∈ rel x y) (hm : m ∈ webSpan K x y) (hm' : m' ∈ webSpan K x y) :
    DiagEq rel x y m m' :=
  ⟨hm, hm', mem_ideal_of_mem (Or.inr h) (Submodule.sub_mem _ hm hm')⟩

/-- Combinations of diagrams side by side exchange their heights. -/
theorem diagEq_exchange {p q : List S.Colour} (hm : m ∈ webSpan K x y) (hn : n ∈ webSpan K p q) :
    DiagEq rel (p ++ x) (q ++ y) (PresentedBicategory.whisk K [] x n * PresentedBicategory.whisk K q [] m)
      (PresentedBicategory.whisk K p [] m * PresentedBicategory.whisk K [] y n) := by
  refine ⟨mul_mem_cells (y := q ++ x) ?_ ?_, mul_mem_cells (y := p ++ y) ?_ ?_,
    exchange_mem_ideal hm hn⟩
  · simpa using whisk_mem_cells (a := ()) [] x hn
  · exact whisk_left_mem_cells q hm
  · exact whisk_left_mem_cells p hm
  · simpa using whisk_mem_cells (a := ()) [] y hn

/-- Combinations that give the same web give the same morphism. -/
theorem DiagEq.mk_eq (h : DiagEq rel x y m m') :
    Hom₂.mk (allRelations rel) m h.mem_left = Hom₂.mk (allRelations rel) m' h.mem_right :=
  Hom₂.mk_eq_mk_iff.2 h.sub_mem

end Skein.PlanarWebCategory
