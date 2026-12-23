import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.FibreFunctorLines
import Canon.Lemmas.LanglandsSatake.Semisimple.FiniteLength
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CentralCocharacter
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologySystemSimple

/-!
# Lines are invertible before semisimplicity is known

Let `ω` be an exact faithful functor on the Satake category, monoidal and graded by cocharacters,
such that `IC_c` for `c` orthogonal to the roots is a line of weight `c` and every other `IC_l`
has two weights. An object with one-dimensional image is simple, hence some `IC_c`, hence
invertible with inverse `IC_{-c}`. No decomposition into sums of intersection cohomology objects
is used.

## Main results

* `LanglandsSatake.exists_orthogonal_of_line`: lines are central `IC`.
* `LanglandsSatake.exists_tensor_inverse_of_faithful`: lines are invertible.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory LanglandsStatement SatakePackage.LanglandsStatement

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [Abelian (ρ.SatakeCategory P)] (ω : ρ.SatakeCategory P ⥤ ModuleCat.{u} k)
  (wt : ω.Grading (X →+ ℤ)) [∀ A, _root_.Module.Finite k (ω.obj A)]
  [PreservesFiniteLimits ω] [ω.Faithful]
  (hcentral : ∀ (c : X →+ ℤ) (A : ρ.SatakeCategory P), (∀ α ∈ P.positiveRoots, c α = 0) →
    ρ.IsIntersectionCohomologySystem P c A →
      Module.finrank k (ω.obj A) = 1 ∧ wt.part A c ≠ ⊥)
  (htwo : ∀ (l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant l →
    (∃ α ∈ P.positiveRoots, l α ≠ 0) → ρ.IsIntersectionCohomologySystem P l A →
      ∃ a b, a ≠ b ∧ wt.part A a ≠ ⊥ ∧ wt.part A b ≠ ⊥)

include hG hcentral htwo in
/-- **An object with one-dimensional image is `IC_a` for its weight `a`, which is orthogonal to
the roots.** -/
theorem exists_orthogonal_of_line {L : ρ.SatakeCategory P}
    (hL : Module.finrank k (ω.obj L) = 1) {a : X →+ ℤ} (ha : wt.part L a ≠ ⊥) :
    (∀ α ∈ P.positiveRoots, a α = 0) ∧ ρ.IsIntersectionCohomologySystem P a L := by
  have : Simple L := by
    convert simple_of_finrank_eq_one ω hL
    exact Subsingleton.elim _ _
  obtain ⟨l, hl, hA⟩ :=
    MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG P ρ L
  have horth : ∀ α ∈ P.positiveRoots, l α = 0 := fun α hα => by_contra fun hne => by
    obtain ⟨b, b', hbb, hb, hb'⟩ := htwo l L hl ⟨α, hα, hne⟩ hA
    exact hbb (degree_unique_of_finrank_eq_one wt hL hb hb')
  obtain rfl := degree_unique_of_finrank_eq_one wt hL ha (hcentral l L horth hA).2
  exact ⟨horth, hA⟩

variable [MonoidalCategory (ρ.SatakeCategory P)] [ω.Monoidal]

include hG hcentral htwo in
/-- **Objects with one-dimensional image are invertible**, the monoidal structure of `ω` adding
weights. -/
theorem exists_tensor_inverse_of_faithful (hwt : wt.IsMonoidal) (L : ρ.SatakeCategory P)
    (hL : Module.finrank k (ω.obj L) = 1) :
    ∃ L' : ρ.SatakeCategory P, Nonempty (L ⊗ L' ≅ 𝟙_ (ρ.SatakeCategory P)) := by
  refine exists_tensor_inverse_of_degrees wt hwt (fun L L' a hL hL' ha ha' => ?_)
    (fun L a hL ha => ?_) L hL
  · obtain ⟨hd, hA⟩ := exists_orthogonal_of_line hG P ρ ω wt hcentral htwo hL ha
    have hA' := (exists_orthogonal_of_line hG P ρ ω wt hcentral htwo hL' ha').2
    exact (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ
      (isDominant_neg_of_orthogonal P hd).1 (isDominant_neg_of_orthogonal P hd).1 hA hA').2 rfl
  · have hd := (exists_orthogonal_of_line hG P ρ ω wt hcentral htwo hL ha).1
    obtain ⟨B, hB⟩ := MatrixRealisation.exists_isIntersectionCohomologySystem hG P ρ
      (isDominant_neg_of_orthogonal P hd).2
    exact ⟨B, hcentral (-a) B (fun α hα => by rw [AddMonoidHom.neg_apply, hd α hα, neg_zero]) hB⟩

end SatakePackage.LanglandsSatake

end
