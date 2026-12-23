/-
Webs modulo relations are free webs modulo the ideal that the relations generate.
-/
import Canon.Lemmas.WebCategory.MoreRelations

/-!
# The ideal of a set of relations between planar webs

An ideal in a linear category of planar webs consists of a subspace of the combinations of webs
between any two words, closed under stacking and juxtaposition with arbitrary webs.  Imposing
relations on webs is dividing by the least ideal that contains them.

## Main results

* `Skein.PlanarWebCategory.moreRelations_map_eq_zero_iff`: what vanishes modulo relations.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein.PlanarWebCategory

open PlanarWebSignature

/-- **A combination of webs vanishes modulo relations exactly when it lies in the ideal that they
generate**: in each family `I` of subspaces that contains them and is closed under stacking and
juxtaposition with arbitrary webs. -/
theorem moreRelations_map_eq_zero_iff {K : Type u} [CommRing K] {S : PlanarWebSignature}
    {rel₀ rel : S.Relations K} (h : rel₀ ≤ rel) {s t : PlanarWebCategory S rel₀} (f : s ⟶ t) :
    (moreRelations h).map f = 0 ↔ ∀ I : ∀ x y : PlanarWebCategory S rel₀, Submodule K (x ⟶ y),
      (∀ x y, ∀ m ∈ rel x y, ∀ hm : m ∈ webSpan K x y, homMk m hm ∈ I ⟨x⟩ ⟨y⟩) →
      (∀ x y z (g : x ⟶ y) (g' : y ⟶ z), g ∈ I x y ∨ g' ∈ I y z → g ≫ g' ∈ I x z) →
      (∀ x y z, ∀ g ∈ I x y, z ◁ g ∈ I (z ⊗ x) (z ⊗ y) ∧ g ▷ z ∈ I (x ⊗ z) (y ⊗ z)) →
      f ∈ I s t := by
  refine ⟨fun h0 I hI hc ht => ?_, fun hI => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    have h1 : m ∈ relSpan rel s.word t.word := Hom₂.mk_eq_zero_iff.1 h0
    have hz {x y : PlanarWebCategory S rel₀} {g g' : x ⟶ y} (e : g = g') (h : g' ∈ I x y) :
        g ∈ I x y := e ▸ h
    clear h0
    induction h1 using Submodule.span_induction with
    | mem m h =>
      obtain ⟨l, r, x, y, ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := h
      refine hz (homMk_mul_whisk_mul hρ hα hβ hm)
        (hc _ _ _ _ _ (.inl (hc _ _ _ _ _ (.inr (ht _ _ _ _ (ht _ _ _ _ ?_).1).2))))
      rcases hR with (hR | hR) | hR
      · exact hz (Hom₂.mk_eq_zero_iff.2 (mem_ideal_of_mem (.inl hR) hρ)) (zero_mem _)
      · exact hI x y ρ hR hρ
      · exact hz (Hom₂.mk_eq_zero_iff.2 (mem_ideal_of_mem_exch (a := ()) hR)) (zero_mem _)
    | zero => exact hz Hom₂.mk_zero (zero_mem _)
    | add m n hm' hn' ihm ihn =>
      exact hz (Hom₂.mk_add (ideal_le_cells _ _ _ hm') (ideal_le_cells _ _ _ hn'))
        (add_mem (ihm _) (ihn _))
    | smul c m hm' ih =>
      exact hz (Hom₂.mk_smul c (ideal_le_cells _ _ _ hm')) (Submodule.smul_mem _ c (ih _))
  · refine hI (fun x y => LinearMap.ker ((moreRelations h).mapLinearMap K)) (fun x y m hr hm => ?_)
      (fun x y z g g' hg => ?_) fun x y z g hg => ?_
    · exact Hom₂.mk_eq_zero_iff.2 (mem_ideal_of_mem (.inr hr) hm)
    · have h1 : (moreRelations h).map g = 0 ∨ (moreRelations h).map g' = 0 := hg
      have h2 : (moreRelations h).map (g ≫ g') = 0 := by
        rcases h1 with h1 | h1 <;> simp [h1]
      exact h2
    · have h1 : (moreRelations h).map g = 0 := hg
      have h2 : (moreRelations h).map (z ◁ g) = 0 := by
        simp [Functor.Monoidal.map_whiskerLeft, h1]
      have h3 : (moreRelations h).map (g ▷ z) = 0 := by
        simp [Functor.Monoidal.map_whiskerRight, h1]
      exact ⟨h2, h3⟩

end Skein.PlanarWebCategory
