import Canon.Lemmas.InfinityCat.Limits.DiscreteLimit
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits

/-!
# Products in the homotopy category

A limit cone on a discrete diagram is a product in the homotopy category, so the homotopy category
of an infinity-category with small limits, such as a presentable one, has small products.

See more: Lurie, *Higher topos theory*, Corollary 5.5.2.4.

## Main results

* `SatakeTheory.hasProducts_hoFunctor`
-/

universe w u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.DiscreteDiagram (sset hom edgeAt)

namespace SatakeTheory

variable {C : SSet.{u}} [Quasicategory C]

/-- In an infinity-category with small limits, small families of objects of the homotopy category
have products. -/
theorem hasLimit_discrete_hoFunctor (hC : HasSmallLimits.{w} C) {S : Type u} [Small.{w} S]
    (X : S → SSet.hoFunctor.obj C) : HasLimit (Discrete.functor X) := by
  choose a ha using fun s => HomotopyCategory.mk_surjective (X s)
  obtain rfl : (fun s => HomotopyCategory.mk (a s)) = X := funext ha
  obtain ⟨c, hc⟩ := hC (sset S) (fun _ => ‹Small.{w} S›) (hom a)
  let e : ∀ s, Edge (coneApex c) (a s) := fun s => edgeAt (coneCylinder c) s
    (by rw [ι₀_coneCylinder, SSet.const_app_vertex])
    (by rw [ι₁_coneCylinder]; exact DiscreteDiagram.hom_app_zero a s)
  have he : DiscreteDiagram.IsHomotopyProduct e :=
    DiscreteDiagram.isHomotopyProduct_of_isFinalCone (h₀ := ι₀_coneCylinder c)
      (h₁ := ι₁_coneCylinder c) (fun s => rfl) ((isLimitCone_iff_isFinalCone c).1 hc)
  have key : ∀ t : Fan fun s => (HomotopyCategory.mk (a s) : SSet.hoFunctor.obj C),
      ∃! m : t.pt ⟶ HomotopyCategory.mk (coneApex c),
        ∀ s, m ≫ HomotopyCategory.homMk (e s).toTruncated = t.proj s := fun t => by
    obtain ⟨z, hz⟩ := HomotopyCategory.mk_surjective t.pt
    obtain ⟨pt, g⟩ := t
    subst hz
    obtain ⟨m, hm, huniq⟩ := (he z).existsUnique fun s => g.app ⟨s⟩
    exact ⟨m, fun s => congrFun hm s, fun m' hm' => huniq m' (funext hm')⟩
  exact ⟨⟨⟨Fan.mk (HomotopyCategory.mk (coneApex c) : SSet.hoFunctor.obj C)
    fun s => HomotopyCategory.homMk (e s).toTruncated, Fan.IsLimit.mk _ (fun t => (key t).choose)
      (fun t s => (key t).choose_spec.1 s) fun t m hm => (key t).choose_spec.2 m hm⟩⟩⟩

/-- **The homotopy category of an infinity-category with small limits has small products.** -/
theorem hasProducts_hoFunctor [UnivLE.{w, u}] (hC : HasSmallLimits.{w} C) :
    HasProducts.{w} (SSet.hoFunctor.obj C) := fun J => ⟨fun F => by
  have : Small.{w} (Shrink.{u} J) := small_map (equivShrink J).symm
  let e := (Discrete.equivalence (equivShrink J)).symm
  have := hasLimit_discrete_hoFunctor hC ((e.functor ⋙ F).obj ∘ Discrete.mk)
  have : HasLimit (e.functor ⋙ F) := hasLimit_of_iso Discrete.natIsoFunctor.symm
  exact hasLimit_of_equivalence_comp e⟩

end SatakeTheory
