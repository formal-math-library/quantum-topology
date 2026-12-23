import Canon.Other.Proofs.FiniteType.Goussarov.CkMove
import Canon.Other.Proofs.FiniteType.Goussarov.ProperVassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.BraidMove
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# `C_{k+1}`-equivalent links are `V_k`-equivalent
-/

open scoped Manifold ContDiff

namespace Canon

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
  [IsManifold J ∞ M] {c a : ℕ}

/-- The move of a tree with `k + 2` leaves stays within a class modulo the step `k + 1`. -/
theorem BraidWord.IsTreeWord.single_sub_single_mem {o : ManifoldOrientation J M} {k : ℕ}
    {w : BraidWord (k + 2)} (hw : BraidWord.IsTreeWord k w) {L L' : ProperLink J M c a}
    (hr : L.ReplacesBraid o w L') :
    Finsupp.single L.type (1 : ℤ) - Finsupp.single L'.type 1 ∈
      vassilievFiltration c a o (k + 1) :=
  BraidWord.single_sub_single_mem_of_isTrivialUpTo hw.isPure (fun A _ f hc hn => by
    simpa [BraidWord.Layer.widen] using (hw.isTrivialUpTo hc hn le_rfl).1) hr

/-- Links that are `C_{k+1}`-equivalent are `Vₖ`-equivalent, and so no invariant of type `k`
separates them. -/
theorem isVkEquivalent_of_isCkEquivalent_succ {o : ManifoldOrientation J M} {k : ℕ}
    {L L' : ProperLink J M c a} (h : L.IsCkEquivalent o (k + 1) L') :
    IsVkEquivalent o k L L' ∧ ∀ (A : Type*) [AddCommGroup A]
      (v : (ProperLinkType J M c a →₀ ℤ) →+ A), IsProperLinkTypeInvariant o k v →
        v (Finsupp.single (Quot.mk _ L) 1) = v (Finsupp.single (Quot.mk _ L') 1) := by
  have key : IsVkEquivalent o k L L' := by
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨g, g', hg, hg', w, hw, hr⟩ | hiso
      · have hm : IsVkEquivalent o k g g' := by
          rcases hr with hr | hr
          · exact hw.single_sub_single_mem hr
          · have := neg_mem (hw.single_sub_single_mem hr)
            rwa [neg_sub] at this
        simp only [IsVkEquivalent] at hm ⊢
        rwa [show x.type = g.type from Quot.eqvGen_sound (.rel _ _ hg),
          show y.type = g'.type from (Quot.eqvGen_sound (.rel _ _ hg')).symm]
      · simp only [IsVkEquivalent, show x.type = y.type from Quot.eqvGen_sound (.rel _ _ hiso),
          sub_self, zero_mem]
    | refl x => simp only [IsVkEquivalent, sub_self, zero_mem]
    | symm x y _ ih => simpa only [IsVkEquivalent, neg_sub] using neg_mem ih
    | trans x y z _ _ ih ih' =>
      simpa only [IsVkEquivalent, sub_add_sub_cancel] using add_mem ih ih'
  refine ⟨key, fun A _ v hv => ?_⟩
  have := hv key
  rwa [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this

end Canon
