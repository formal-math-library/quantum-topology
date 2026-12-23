import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Stable subcategories on homotopy categories

Let a class of objects of a cocomplete stable infinity-category be closed under small colimits and
stable.  On the homotopy category it is a triangulated subcategory closed under small coproducts.

## Main results

* `SatakeTheory.StableHomotopy.isTriangulated_of_isClosedUnderSmallColimits`
* `SatakeTheory.StableHomotopy.prop_of_isColimit_cofan`
-/

universe w u

open CategoryTheory Limits Opposite Pretriangulated Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.StableHomotopy

variable {C : SSet.{u}} {hC : IsStableCategory C} (hc : SSet.IsCocomplete.{w} C)
  {P : Set (C _⦋0⦌)} (hP : InfinityCat.IsClosedUnderSmallColimits.{w} C P)
  {Q : ObjectProperty (StableHomotopy hC)}
  (hQ : ∀ A : StableHomotopy hC, Q A ↔ ∃ x ∈ P, Nonempty (SSet.hoObj x ≅ A))

include hP hc hQ

/-- **A stable class of objects** closed under small colimits is a triangulated subcategory. -/
theorem isTriangulated_of_isClosedUnderSmallColimits [UnivLE.{w, u}]
    (hV : IsStableCategory (InfinityCat.fullSubcomplex C P : SSet.{u})) : Q.IsTriangulated := by
  have := hC.quasicategory
  have := hV.quasicategory
  let F := map hV hC (InfinityCat.fullSubcomplex C P).ι
  obtain ⟨_, _⟩ := exists_isTriangulated_map (hC := hV) (hD := hC)
    (hP.preservesSmallColimits_ι hc)
  have : F.Full := ⟨fun {A B} φ => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective A
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective B
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    obtain ⟨e', rfl⟩ := exists_map_ι_eq e
    exact ⟨Truncated.HomotopyCategory.homMk e'.toTruncated, rfl⟩⟩
  have e : F.essImage = Q := by
    ext A
    refine (Iff.trans ⟨fun ⟨B, h⟩ => ?_, fun ⟨x, hx, h⟩ => ?_⟩ (hQ A).symm)
    · obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective B
      exact ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2, h⟩
    · exact ⟨SSet.hoObj ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, h⟩
  exact e ▸ inferInstanceAs F.essImage.IsTriangulated

/-- It is closed under small coproducts. -/
theorem prop_of_isColimit_cofan [UnivLE.{w, u}] {J : Type w} {X : J → StableHomotopy hC}
    {c : Cofan X} (h : IsColimit c) (hX : ∀ j, Q (X j)) : Q c.pt := by
  have := hC.quasicategory
  choose x hx e using fun j => (hQ (X j)).1 (hX j)
  have hJ : ∀ n, Small.{w} ((DiscreteDiagram.sset (Shrink.{u} J)).obj n) :=
    fun _ => small_map (equivShrink J).symm
  obtain ⟨c', hc'⟩ := hc _ hJ (DiscreteDiagram.hom fun k => x ((equivShrink J).symm k))
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan (isColimitCocone_of_sset hc')
  refine (hQ _).2 ⟨coconeApex c', hP _ hJ _ c' (fun k => ?_) hc',
    ⟨(h.coconePointsIsoOfEquivalence L (Discrete.equivalence (equivShrink J))
      (Discrete.natIso fun j => eqToIso ?_ ≪≫ (e j.as).some)).symm⟩⟩
  · rw [DiscreteDiagram.hom_app_zero]
    exact hx _
  · have h₀ := congrArg (fun φ => φ.app (op ⦋0⦌) (equivShrink J j.as)) (ι₀_coconeCylinder c')
    exact congrArg SSet.hoObj ((h₀.trans (DiscreteDiagram.hom_app_zero _ _)).trans
      (congrArg x (Equiv.symm_apply_apply _ j.as)))

end SatakeTheory.StableHomotopy
