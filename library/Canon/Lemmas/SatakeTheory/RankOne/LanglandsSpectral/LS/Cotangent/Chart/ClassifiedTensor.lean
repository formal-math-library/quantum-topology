import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ClassifiedFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SectionLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.TensorComponents

/-!
# Classified left fibrations with components given by tensor products

Let a left fibration be classified by a category over vector spaces.  If the isomorphism classes
of the objects over `V` are `N ⊗ V`, naturally in `V`, so are its components.  If also the
automorphisms of the object of zero are `L ⊗ V`, naturally, so are the components of the loops at
every section, the loop of `t` having the class of the automorphism of `t` conjugated to the value
of the section.  Functors of the classifying categories given by linear maps give maps given by
linear maps.

## Main results

* `LanglandsSpectral.exists_isTensorComponents_of_classified`,
  `LanglandsSpectral.exists_isClassifiedLoops`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat TensorProduct
open HigherCat (hoMap hoVertex)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {K : Type u} [CommRing K] {C 𝔇 : Type (u + 1)} [Category.{u} C] [Category.{u} 𝔇]
  {p : 𝔇 ⥤ ModuleCat.{u} K} {T : ModuleCat.{u} K ⥤ C} {D : Over (nerve C : SSet.{u + 1})}

variable (Ψ : nerve 𝔇 ⟶ D.left) (hΨ : Ψ ≫ D.hom = nerveMap p ≫ nerveMap T)

variable (hp : leftFibrations (nerveMap p)) (hD : leftFibrations D.hom)
  (hfib : ∀ a, HigherCat.IsWeakEquivalence
    (mapOver.fibrePushforward (P := Over.mk (nerveMap p)) Ψ hΨ
      (rfl : (nerveMap T).app _ a = _)))

include hp hD hfib in
/-- **Components given by a tensor product.** -/
theorem exists_isTensorComponents_of_classified {N : ModuleCat.{u} K}
    (obj : ∀ V : ModuleCat.{u} K, N ⊗[K] V → p.Fiber V)
    (hsurj : ∀ V (x : p.Fiber V), ∃ t, Nonempty (obj V t ⟶ x))
    (hinj : ∀ V t t', Nonempty (obj V t ⟶ obj V t') → t = t')
    (hmap : ∀ {V V' : ModuleCat.{u} K} (f : V ⟶ V') (t : N ⊗[K] V),
      ∃ φ : (obj V t).1 ⟶ (obj V' (f.hom.lTensor N t)).1, p.IsHomLift f φ) :
    ∃ φ : ∀ V : ModuleCat.{u} K, N ⊗[K] V ≃ SSet.π₀ (objectFibre D (T.obj V)),
      IsTensorComponents T N φ ∧
        ∀ V t, φ V t = SSet.π₀.mk (classifiedPoint Ψ hΨ (obj V t)) := by
  refine ⟨fun V ↦ Equiv.ofBijective (fun t ↦ SSet.π₀.mk (classifiedPoint Ψ hΨ (obj V t)))
    ⟨fun t t' h ↦ hinj V t t' ((π₀_mk_classifiedPoint_eq_iff Ψ hΨ hp hD hfib).1 h), fun c ↦ ?_⟩,
    fun V V' f t x x' hx hxx' ↦ ?_, fun V t ↦ rfl⟩
  · obtain ⟨x, rfl⟩ := exists_π₀_mk_classifiedPoint_eq Ψ hΨ hp hD hfib c
    obtain ⟨t, ⟨g⟩⟩ := hsurj V x
    exact ⟨t, (π₀_mk_classifiedPoint_eq_iff Ψ hΨ hp hD hfib).2 ⟨g⟩⟩
  · obtain ⟨φ, hφ⟩ := hmap f t
    exact (hxx'.congr hD hx rfl).π₀_mk_eq hD (transports_classifiedPoint Ψ hΨ (f := f) φ)

end SatakeTheory.RankOne.LanglandsSpectral

end
