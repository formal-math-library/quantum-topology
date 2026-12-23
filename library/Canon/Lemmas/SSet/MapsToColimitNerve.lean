import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Colimit-preserving maps between nerves of preorders

A map `F` between nerves of preorders carries a cocone `c` of a diagram `p` to a colimit cocone
of `p ≫ F` exactly when the image of the apex of `c` is a least upper bound of the image of the
diagram.  A monotone map out of a linear order that preserves the least element does so for
every diagram with finitely many vertices.

## Main results

* `SSet.mapsToColimit_nerve_iff_isLUB`: the criterion.
* `SSet.mapsToColimit_nerveMap_of_finite`: diagrams with finitely many vertices in a linear
  order.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

open InitialVertex

variable {P Q : Type u} [Preorder P] [Preorder Q] {K : SSet.{u}}

/-- A map of nerves of preorders carries a cocone to a colimit cocone exactly when the image of
its apex is a least upper bound of the image of the diagram. -/
theorem mapsToColimit_nerve_iff_isLUB (F : nerve P ⟶ nerve Q) (p : K ⟶ nerve P)
    (c : (coconeSpace p) _⦋0⦌) :
    MapsToColimit F c ↔
      IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv ((p ≫ F).app _ k))
        (nerveEquiv (F.app _ (coconeApex c))) := by
  constructor
  · rintro ⟨c', h1, -, h3⟩
    rw [← h1]
    exact (isColimitCocone_nerve_iff_isLUB (p ≫ F) c').1 h3
  · intro h
    obtain ⟨c', hc'⟩ := exists_coconeApex_eq_of_upperBound (p ≫ F)
      (nerveEquiv (F.app _ (coconeApex c))) fun k => h.1 ⟨k, rfl⟩
    have hc'' : coconeApex c' = F.app _ (coconeApex c) := nerveEquiv.injective hc'
    refine ⟨c', hc'', ?_, (isColimitCocone_nerve_iff_isLUB (p ≫ F) c').2 (by rw [hc']; exact h)⟩
    refine yonedaEquiv.symm.injective (uncurry_injective (uncurry_injective
      (nerve_hom_ext_of_vertices ?_)))
    rintro ⟨a, k, t⟩
    refine (uncurry_uncurry_app _ a k t).trans (Eq.trans ?_ (uncurry_uncurry_app _ a k t).symm)
    change ((ihom.ev Δ[1]).app (nerve Q)).app _ (a, ((ihom.ev K).app _).app _
        (k, (yonedaEquiv.symm (coconeLegs c')).app _ t)) =
      ((ihom.ev Δ[1]).app (nerve Q)).app _ (a, ((ihom.ev K).app _).app _
        (k, (yonedaEquiv.symm (((ihom K).map ((ihom Δ[1]).map F)).app _ (coconeLegs c))).app _ t))
    rw [InitialVertex.yonedaEquiv_symm_app, InitialVertex.yonedaEquiv_symm_app]
    have hr : ((ihom.ev Δ[1]).app (nerve Q)).app _ (a,
        ((ihom.ev K).app _).app _ (k, ((ihom K).map ((ihom Δ[1]).map F)).app _ (coconeLegs c))) =
          F.app _ (ev₂ (pullback.fst _ _ : coconeSpace p ⟶
            (ihom K).obj ((ihom Δ[1]).obj (nerve P))) a k c) :=
      (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (nerve Q)).app (op ⦋0⦌) (a, z))
        (ev_ihom_map K ((ihom Δ[1]).map F) k (coconeLegs c))).trans (ev_ihom_map Δ[1] F a _)
    refine Eq.trans ?_ hr.symm
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact (ChainColimit.ev₂_legs_zero (p ≫ F) c' k).trans
        (congrArg (fun z ↦ F.app (op ⦋0⦌) z) (ChainColimit.ev₂_legs_zero p c k)).symm
    · exact ((ChainColimit.ev₂_legs_one (p ≫ F) c' k).trans hc'').trans
        (congrArg (fun z ↦ F.app (op ⦋0⦌) z) (ChainColimit.ev₂_legs_one p c k)).symm

/-- A monotone map out of a linear order with a least element, which it preserves, carries the
colimit cocones of the diagrams with finitely many vertices to colimit cocones: a non-empty
finite set of a linear order contains its least upper bound. -/
theorem mapsToColimit_nerveMap_of_finite {P Q : Type u} [LinearOrder P] [OrderBot P]
    [PartialOrder Q] [OrderBot Q] {f : P → Q} (hf : Monotone f) (h0 : f ⊥ = ⊥) {K : SSet.{u}}
    [Finite (K _⦋0⦌)] {p : K ⟶ nerve P} {c : (coconeSpace p) _⦋0⦌} (hc : IsColimitCocone c) :
    MapsToColimit (nerveMap hf.functor) c := by
  rw [mapsToColimit_nerve_iff_isLUB]
  have hs := (isColimitCocone_nerve_iff_isLUB p c).1 hc
  change IsLUB (Set.range (f ∘ fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)))
    (f (nerveEquiv (coconeApex c)))
  rw [Set.range_comp]
  rcases (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)).eq_empty_or_nonempty with he | hne
  · rw [he] at hs ⊢
    rw [Set.image_empty, isLUB_empty_iff, isBot_iff_eq_bot,
      isBot_iff_eq_bot.1 (isLUB_empty_iff.1 hs), h0]
  · obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id (Set.finite_range _) hne
    have hg : IsGreatest (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) m := ⟨hm, hmax⟩
    rw [hs.unique hg.isLUB]
    exact (hf.map_isGreatest hg).isLUB

end SSet
