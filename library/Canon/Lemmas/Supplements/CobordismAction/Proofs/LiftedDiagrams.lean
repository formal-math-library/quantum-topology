import Canon.CobordismLurie.AnyUniverse.Proofs.Lift
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalentDiagrams
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Lemmas.HigherCat.Strictification

/-!
# Diagrams of spaces that are equivalent in a larger universe

If levelwise weak equivalences join the lifts of two diagrams of small spaces to a third diagram in
a larger universe, the two diagrams are equivalent: coherent transformations between lifted
diagrams are the lifted ones.

## Main result

* `Supplements.AreEquivalent.of_lift`
-/

open CategoryTheory Simplicial Opposite HigherCat

universe u

namespace Supplements

variable {D : Type} [SmallCategory D]

/-- If levelwise weak equivalences join a diagram and a diagram of Kan complexes to a third one, a
coherent transformation with weak equivalences as components joins the first to the second. -/
theorem exists_isWeakEquivalence_component_of_cospan {F G M : D ⥤ SSet.{u}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (a : F ⟶ M) (b : G ⟶ M)
    (ha : ∀ d, IsWeakEquivalence (a.app d)) (hb : ∀ d, IsWeakEquivalence (b.app d)) :
    ∃ v : (coherentNat F G) _⦋0⦌, ∀ d, IsWeakEquivalence (coherentNat.component v d) := by
  let r : M ⟶ M ⋙ kanReplacement := Functor.whiskerLeft M kanReplacementUnit
  have hr (d) : IsWeakEquivalence (r.app d) := isWeakEquivalence_kanReplacementUnit_app _
  have hbr (d) : IsWeakEquivalence ((b ≫ r).app d) := (hb d).comp (hr d)
  obtain ⟨c, hc⟩ := (coherentNat.isWeakEquivalence_postcomp F (b ≫ r) hbr hG
    fun _ => kanComplex_kanReplacement_obj _).bijective_mapπ₀.2
      (SSet.π₀.mk (coherentNat.ofNatTrans (a ≫ r)))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨v, fun d => (hbr d).of_comp_right ?_⟩
  have h := coherentNat.homotopyClass_component_eq hc d
  rw [FusionFieldTheory.component_postcomp, coherentNat.component_ofNatTrans] at h
  exact ((ha d).comp (hr d)).of_homotopyClass_eq h.symm

/-- **Diagrams of small spaces that are equivalent in a larger universe are equivalent.** -/
theorem AreEquivalent.of_lift {F G : D ⥤ SSet.{0}} (hG : ∀ d, SSet.KanComplex (G.obj d))
    {M : D ⥤ SSet.{u}} (a : F ⋙ SSet.uliftFunctor.{u, 0} ⟶ M)
    (b : G ⋙ SSet.uliftFunctor.{u, 0} ⟶ M) (ha : ∀ d, IsWeakEquivalence (a.app d))
    (hb : ∀ d, IsWeakEquivalence (b.app d)) : AreEquivalent F G := by
  obtain ⟨v, hv⟩ := exists_isWeakEquivalence_component_of_cospan
    (fun d => (SSet.Ulift.kanComplex_iff.{u} _).2 (hG d)) a b ha hb
  refine .of_component hG
    ((CobordismLurie.AnyUniverse.coherentNatLiftIso F G).inv.app _ v).down fun d => ?_
  rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat, ← SSet.Ulift.isWeakEquivalence_map_iff.{u},
    SSet.Ulift.isWeakEquivalence_iff_higherCat]
  exact hv d

end Supplements
