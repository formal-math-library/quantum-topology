import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Fibres over a full simplicial subset

Restrict a map over `Z` to the parts over a set of vertices of `Z`.  Over the vertices in the set
the fibres stay the same, and over the others they are empty.  So a map that is a weak equivalence
on the fibre over a vertex stays one.

## Main results

* `SatakeTheory.isWeakEquivalence_fibre_fullSubcomplex`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet
open InfinityCat (vertex_mem_fullSubcomplex_iff range_le_fullSubcomplex)

namespace SatakeTheory

section

variable {A B T B' Z : SSet.{u}} {q : B ⟶ Z} {ι : B' ⟶ B} {c : T ⟶ Z}

/-- If the points over a map lie in a part, the fibre product of the part is that of the whole. -/
theorem isIso_fibre_of_factor [Mono ι] (l : pullback q c ⟶ B') (hl : l ≫ ι = pullback.fst _ _)
    {p : B' ⟶ Z} (hp : ι ≫ q = p) : IsIso (pullbackFibreMap ι hp c) := by
  subst hp
  have h : l ≫ ι ≫ q = pullback.snd _ _ ≫ c := by
    rw [← Category.assoc, hl, pullback.condition]
  refine ⟨pullback.lift l (pullback.snd _ _) h, pullback.hom_ext ((cancel_mono ι).1 ?_) ?_,
    pullback.hom_ext ?_ ?_⟩
  · simp only [Category.assoc, pullback.lift_fst_assoc, hl, pullbackFibreMap_fst,
      Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, pullbackFibreMap_snd, Category.id_comp]
  · rw [Category.assoc, pullbackFibreMap_fst, pullback.lift_fst_assoc, hl, Category.id_comp]
  · rw [Category.assoc, pullbackFibreMap_snd, pullback.lift_snd, Category.id_comp]

end

variable {A B A' B' Z : SSet.{u}} {q : B ⟶ Z} {p : A ⟶ Z} {f : A ⟶ B} (hf : f ≫ q = p)
  {S : Set (Z _⦋0⦌)} {s : Z _⦋0⦌}

/-- The points over a vertex. -/
theorem app_fst_pullback_const (y : (pullback q (SSet.const (X := Δ[0]) s)) _⦋0⦌) :
    q.app _ ((pullback.fst q (SSet.const (X := Δ[0]) s)).app _ y) = s := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := q) (g := SSet.const (X := Δ[0]) s)) (op ⦋0⦌)) y
  rw [SSet.comp_const] at h
  exact h.trans (SSet.const_app_vertex _ _)

/-- Maps of simplicial sets without vertices are isomorphisms. -/
theorem isIso_of_isEmpty_vertices (g : A ⟶ B) (hA : IsEmpty (A _⦋0⦌))
    (hB : IsEmpty (B _⦋0⦌)) : IsIso g := by
  have h (C : SSet.{u}) (hC : IsEmpty (C _⦋0⦌)) (n) : IsEmpty (C.obj n) :=
    ⟨fun x => hC.false (C.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩
  have (n : SimplexCategoryᵒᵖ) : IsIso (g.app n) := (isIso_iff_bijective _).2
    ⟨fun x => ((h A hA n).false x).elim, fun x => ((h B hB n).false x).elim⟩
  exact NatIso.isIso_of_isIso_app g

/-- Over a vertex that is not the image of one the fibres are empty. -/
theorem isIso_fibre_of_forall_ne (h : ∀ y, q.app _ y ≠ s) :
    IsIso (pullbackFibreMap f hf (SSet.const (X := Δ[0]) s)) := by
  have hB : IsEmpty ((pullback q (SSet.const (X := Δ[0]) s)) _⦋0⦌) :=
    ⟨fun y => h _ (app_fst_pullback_const y)⟩
  exact isIso_of_isEmpty_vertices _ ⟨fun y => hB.false ((pullbackFibreMap f hf _).app _ y)⟩ hB

/-- Over a vertex in the set the fibre of the part is the fibre. -/
theorem isIso_fibre_fullSubcomplex (hs : s ∈ S) :
    IsIso (pullbackFibreMap (InfinityCat.fullSubcomplex B (q.app _ ⁻¹' S)).ι
      (rfl : _ ≫ q = _) (SSet.const (X := Δ[0]) s)) :=
  isIso_fibre_of_factor (Subcomplex.lift _ (range_le_fullSubcomplex _ fun y =>
    (congrArg (· ∈ S) (app_fst_pullback_const y)).mpr hs)) (Subcomplex.lift_ι _ _) _

/-- Over the other vertices the fibre of the part is empty. -/
theorem isEmpty_fibre_fullSubcomplex (hs : s ∉ S) :
    IsEmpty ((pullback ((InfinityCat.fullSubcomplex B (q.app _ ⁻¹' S)).ι ≫ q)
      (SSet.const (X := Δ[0]) s)) _⦋0⦌) :=
  ⟨fun y => hs ((congrArg (· ∈ S) (app_fst_pullback_const y)).mp
    ((vertex_mem_fullSubcomplex_iff (P := q.app _ ⁻¹' S) _).1 ((pullback.fst
      ((InfinityCat.fullSubcomplex B (q.app _ ⁻¹' S)).ι ≫ q) (SSet.const (X := Δ[0]) s)).app _
        y).2))⟩

/-- **A weak equivalence on the fibre over a vertex** stays one on the parts over a set of
vertices. -/
theorem isWeakEquivalence_fibre_fullSubcomplex
    {f' : (InfinityCat.fullSubcomplex A (p.app _ ⁻¹' S) : SSet.{u}) ⟶
      InfinityCat.fullSubcomplex B (q.app _ ⁻¹' S)}
    (hf' : f' ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ f)
    (h : HigherCat.IsWeakEquivalence (pullbackFibreMap f hf (SSet.const (X := Δ[0]) s))) :
    HigherCat.IsWeakEquivalence (pullbackFibreMap f'
      (p := Subcomplex.ι _ ≫ p) (p' := Subcomplex.ι _ ≫ q)
      (by rw [← Category.assoc, hf', Category.assoc, hf]) (SSet.const (X := Δ[0]) s)) := by
  by_cases hs : s ∈ S
  · have hA := isIso_fibre_fullSubcomplex (q := p) hs
    have hB := isIso_fibre_fullSubcomplex (q := q) hs
    refine HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso
      (pullbackFibreMap (InfinityCat.fullSubcomplex B (q.app _ ⁻¹' S)).ι rfl _)) ?_
    refine (congrArg HigherCat.IsWeakEquivalence (pullback.hom_ext ?_ ?_)).mpr
      ((HigherCat.isWeakEquivalence_of_isIso (pullbackFibreMap (InfinityCat.fullSubcomplex A
        (p.app _ ⁻¹' S)).ι rfl _)).comp h)
    · simp only [Category.assoc, pullbackFibreMap_fst, pullbackFibreMap_fst_assoc, hf']
    · simp only [Category.assoc, pullbackFibreMap_snd]
  · exact @HigherCat.isWeakEquivalence_of_isIso _ _ _ (isIso_of_isEmpty_vertices _
      (isEmpty_fibre_fullSubcomplex (q := p) hs) (isEmpty_fibre_fullSubcomplex (q := q) hs))

end SatakeTheory
