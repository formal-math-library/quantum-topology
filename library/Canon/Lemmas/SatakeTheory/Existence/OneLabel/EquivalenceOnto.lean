import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointHom
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SpreadFunctor

/-!
# Equivalences of full subcategories on homotopy categories

A map of infinity-categories that restricts to an equivalence of full subcategories, or that has a
fully faithful left adjoint, restricts to an equivalence on homotopy categories.

## Main results

* `SatakeTheory.OneLabel.isEquivalenceOnto_of_isEquivalenceBetween`.
* `SatakeTheory.OneLabel.isEquivalenceOnto_of_isLeftAdjoint`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.OneLabel

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

omit [Quasicategory D] in
/-- The inclusion of a full subcategory on homotopy categories. -/
theorem full_faithful_fullSubcomplex_ι (S : Set (C _⦋0⦌)) :
    (hoFunctor.map (InfinityCat.fullSubcomplex C S).ι).toFunctor.Full ∧
      (hoFunctor.map (InfinityCat.fullSubcomplex C S).ι).toFunctor.Faithful := by
  refine ⟨⟨fun {a b} => ?_⟩, ⟨fun {a b} => ?_⟩⟩ <;>
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a <;>
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
  exacts [(InfinityCat.bijective_map_ι_fullSubcomplex a b).2,
    (InfinityCat.bijective_map_ι_fullSubcomplex a b).1]

/-- **Equivalences of full subcategories** on homotopy categories. -/
theorem isEquivalenceOnto_of_isEquivalenceBetween {F : C ⟶ D} {S : Set (C _⦋0⦌)}
    {T : Set (D _⦋0⦌)} (h : InfinityCat.IsEquivalenceBetween F S T) :
    IsEquivalenceOnto (hoFunctor.map F).toFunctor (fun M => M.as.as ∈ S) fun M => M.as.as ∈ T := by
  obtain ⟨G, hG, hG'⟩ := h
  have := InfinityCat.isEquivalence_hoFunctor_map hG'
  obtain ⟨hS, hS'⟩ := full_faithful_fullSubcomplex_ι S
  obtain ⟨hT, hT'⟩ := full_faithful_fullSubcomplex_ι T
  let ιS := (hoFunctor.map (InfinityCat.fullSubcomplex C S).ι).toFunctor
  let ιT := (hoFunctor.map (InfinityCat.fullSubcomplex D T).ι).toFunctor
  have e : (hoFunctor.map G).toFunctor ⋙ ιT = ιS ⋙ (hoFunctor.map F).toFunctor := by
    rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← hoFunctor.map_comp,
      ← hoFunctor.map_comp, hG]
  have hF : (ιS ⋙ (hoFunctor.map F).toFunctor).Full := e ▸ inferInstance
  have hF' : (ιS ⋙ (hoFunctor.map F).toFunctor).Faithful := e ▸ inferInstance
  constructor
  · intro a b ha hb
    let a' : hoFunctor.obj (InfinityCat.fullSubcomplex C S : SSet.{u}) :=
      SSet.hoObj ⟨a.as.as, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ha⟩
    let b' : hoFunctor.obj (InfinityCat.fullSubcomplex C S : SSet.{u}) :=
      SSet.hoObj ⟨b.as.as, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hb⟩
    refine ⟨fun f g h => ?_, fun f => ?_⟩
    · obtain ⟨f, rfl⟩ := ιS.map_surjective (X := a') (Y := b') f
      obtain ⟨g, rfl⟩ := ιS.map_surjective (X := a') (Y := b') g
      exact congrArg ιS.map (hF'.map_injective h)
    · obtain ⟨g, hg⟩ := hF.map_surjective (X := a') (Y := b') f
      exact ⟨ιS.map g, hg⟩
  · intro b hb
    let b' : hoFunctor.obj (InfinityCat.fullSubcomplex D T : SSet.{u}) :=
      SSet.hoObj ⟨b.as.as, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hb⟩
    let a := (hoFunctor.map G).toFunctor.objPreimage b'
    exact ⟨ιS.obj a, (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.as.as.2,
      ⟨eqToIso (Functor.congr_obj e a).symm ≪≫
        ιT.mapIso ((hoFunctor.map G).toFunctor.objObjPreimageIso b')⟩⟩

/-- **A right adjoint of a fully faithful functor** on homotopy categories. -/
theorem isEquivalenceOnto_of_isLeftAdjoint {L : C ⟶ D} {G : D ⟶ C}
    (hL : InfinityCat.IsLeftAdjoint L G) (hff : InfinityCat.IsFullyFaithful L) {Z : Set (D _⦋0⦌)}
    (hZ : ∀ N, N ∈ (InfinityCat.essentialImage L).obj (op ⦋0⦌) ↔ N ∈ Z) :
    IsEquivalenceOnto (hoFunctor.map G).toFunctor (fun M => M.as.as ∈ Z) ⊤ where
  bijective {a b} ha _ := hL.bijective_map_of_mem_essentialImage hff ((hZ a.as.as).2 ha) b
  exists_iso {b} _ := (hL.exists_app_iso hff b.as.as).elim fun d hd =>
    ⟨SSet.hoObj d, (hZ d).1 hd.1, hd.2⟩

end SatakeTheory.OneLabel
