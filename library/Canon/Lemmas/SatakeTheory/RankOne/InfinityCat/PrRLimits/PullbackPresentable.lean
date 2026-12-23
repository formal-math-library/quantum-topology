import Canon.Lemmas.InfinityCat.InitialSectionAnodyne
import Canon.Lemmas.InfinityCat.LocalObjects.MappingSpace
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.PrRLimits.InitialHom
import Canon.Lemmas.InfinityCat.PrRLimits.TerminalSection
import Canon.Lemmas.InfinityCat.Presentable.Reflective
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits

/-!
# Pullbacks of right adjoints between presentable infinity-categories

Let `f : C ⟶ D` and `f' : C ⟶ D'` preserve small colimits, all three being presentable.  The
strict pullback over `C` of the isofibrant models of their right adjoints, the terminal arrows,
consists of the local objects of the pullback of the comma objects for a small set of edges, so it
is presentable; its projections are morphisms of `PrR`, and a map into it is one exactly when
its two composites are (Lurie, *Higher topos theory*, Theorem 5.5.3.18).
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- The pullback of two full parts is the full part of the pullback on the vertices that lie in
both, with the restricted projections. -/
theorem exists_isPullback_fullSubcomplex_ι {M A A' B : SSet.{u}} {a : M ⟶ A} {b : M ⟶ A'}
    {g : A ⟶ B}
    {g' : A' ⟶ B} (sq : IsPullback a b g g') (U : Set (A _⦋0⦌)) (U' : Set (A' _⦋0⦌)) :
    ∃ (a₀ : (InfinityCat.fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'} : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex A U : SSet.{u}))
      (b₀ : (InfinityCat.fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'} : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex A' U' : SSet.{u})),
      IsPullback a₀ b₀ ((InfinityCat.fullSubcomplex A U).ι ≫ g)
        ((InfinityCat.fullSubcomplex A' U').ι ≫ g') ∧
        a₀ ≫ (InfinityCat.fullSubcomplex A U).ι =
          (InfinityCat.fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'}).ι ≫ a ∧
        b₀ ≫ (InfinityCat.fullSubcomplex A' U').ι =
          (InfinityCat.fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'}).ι ≫ b := by
  let P := InfinityCat.fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'}
  have hz : ∀ z : (P : SSet.{u}) _⦋0⦌, a.app _ z.1 ∈ U ∧ b.app _ z.1 ∈ U' := fun z =>
    (vertex_mem_fullSubcomplex_iff (P := {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'}) _).1 z.2
  have ha : Subcomplex.range (P.ι ≫ a) ≤ InfinityCat.fullSubcomplex A U :=
    range_le_fullSubcomplex _ fun z => (hz z).1
  have hb : Subcomplex.range (P.ι ≫ b) ≤ InfinityCat.fullSubcomplex A' U' :=
    range_le_fullSubcomplex _ fun z => (hz z).2
  refine ⟨Subcomplex.lift _ ha, Subcomplex.lift _ hb, ?_, Subcomplex.lift_ι _ _,
    Subcomplex.lift_ι _ _⟩
  refine IsPullback.of_isLimit' ⟨by simp only [Subcomplex.lift_ι_assoc, Category.assoc, sq.w]⟩
      (PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift
        (sq.lift (s.fst ≫ (InfinityCat.fullSubcomplex A U).ι) (s.snd ≫
          (InfinityCat.fullSubcomplex A' U').ι)
          (by simpa only [Category.assoc] using s.condition))
        (range_le_fullSubcomplex _ fun y => ?_)) (fun s => ?_) (fun s => ?_)
        fun s m hm₁ hm₂ => ?_)
  · constructor
    · rw [← NatTrans.comp_app_apply, sq.lift_fst]
      exact (vertex_mem_fullSubcomplex_iff _).1 (s.fst.app _ y).2
    · rw [← NatTrans.comp_app_apply, sq.lift_snd]
      exact (vertex_mem_fullSubcomplex_iff _).1 (s.snd.app _ y).2
  · rw [← cancel_mono (InfinityCat.fullSubcomplex A U).ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, sq.lift_fst]
  · rw [← cancel_mono (InfinityCat.fullSubcomplex A' U').ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, sq.lift_snd]
  · rw [← cancel_mono P.ι, Subcomplex.lift_ι]
    refine sq.hom_ext ?_ ?_
    · rw [sq.lift_fst, ← hm₁]
      simp only [Category.assoc, Subcomplex.lift_ι]
    · rw [sq.lift_snd, ← hm₂]
      simp only [Category.assoc, Subcomplex.lift_ι]

end SatakeTheory.RankOne.InfinityCat
