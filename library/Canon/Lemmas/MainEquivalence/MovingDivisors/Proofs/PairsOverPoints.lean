import Canon.Lemmas.MainEquivalence.Kernels.PairsAlong
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibrewiseEquivalences
import Canon.Lemmas.MainEquivalence.MovingDivisors.PastedSquares
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainsOverExtensions

/-!
# 2-fibre products over functors of points

Two transformations of maps to a functor of points are equal.  So 2-fibre products over a functor of
points are stable under equivalences and pasting whatever the transformations are.

## Main results

* `SatakeTheory.IsPointEquivalence.of_comp_left`: a map is an equivalence when its composite after one
  is.
* `SatakeTheory.IsPointEquivalence.pairLift_of_ofFunctor`: 2-fibre products along equivalences.
* `SatakeTheory.IsPointEquivalence.of_paste_ofFunctor`: pasting.
* `SatakeTheory.IsPointEquivalence.pairLift_of_section`: a map of 2-fibre products that has a section
  is a base change of every map isomorphic to the map below it.
-/

noncomputable section

universe u

open CategoryTheory
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel
open SatakeTheory.MainEquivalence (transformation_eq_of_ofFunctor nonempty_pairLift_hom
  isPointEquivalence_pairLift_along)

namespace SatakeTheory.IsPointEquivalence

variable {k : Type u} [CommRing k] {P Q S T C V W : ClassicalPrestack k}

/-- The identity is an equivalence. -/
protected theorem id : IsPointEquivalence (BasedFunctor.id P.toBasedCategory) :=
  ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩

/-- **A morphism is an equivalence when its composite after an equivalence is.** -/
theorem of_comp_left {Ψ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {F : Q.toBasedCategory ⥤ᵇ S.toBasedCategory} (hΨ : IsPointEquivalence Ψ)
    (h : IsPointEquivalence (Ψ.comp F)) : IsPointEquivalence F :=
  .of_isEquivalence_fibre fun R =>
    have := hΨ.isEquivalence_fibre R
    have : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R) ⋙
        Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence :=
      h.isEquivalence_fibre R
    Functor.isEquivalence_of_comp_left
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)) _

variable {Φ : CommAlgCat.{u} k ⥤ Type u} {z : S.toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory}

/-- **2-fibre products over a functor of points along equivalences** of the first prestacks. -/
theorem pairLift_of_ofFunctor {a : P.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {c : P.toBasedCategory ⥤ᵇ C.toBasedCategory} {a' : P.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {f : P.toBasedCategory ⥤ᵇ S.toBasedCategory} {u : C.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {u' : C.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {q : V.toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory}
    {r : W.toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory} {θ : a.comp q ⟶ f.comp z}
    (h : IsPointEquivalence (pairLift a f θ)) (hu : IsPointEquivalence u)
    (hu' : IsPointEquivalence u') (α : a ⟶ c.comp u) (κ : c.comp u' ⟶ a')
    (ε : u'.comp r ⟶ u.comp q) (δ : a'.comp r ⟶ f.comp z) :
    IsPointEquivalence (pairLift a' f δ) := by
  obtain ⟨τ⟩ := nonempty_pairLift_hom (A := c.comp u') (I := .id _) (θ' := δ)
    (CoarseFunctor.invTransformation κ) (𝟙 f) (transformation_eq_of_ofFunctor _ _)
  exact IsPointEquivalence.id.of_comp_hom (isPointEquivalence_pairLift_along hu hu' h α ε) τ

variable {g : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {e : Q.toBasedCategory ⥤ᵇ S.toBasedCategory}
  {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory}
  {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- **Pasting of 2-fibre products** over a functor of points. -/
theorem of_paste_ofFunctor {q : V.toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory}
    {γ : h.comp q ⟶ e.comp z} {δ : c.comp (b.comp q) ⟶ (g.comp e).comp z}
    (hQ : IsPointEquivalence (pairLift h e γ)) (hP : IsPointEquivalence (pairLift c (g.comp e) δ))
    (θ : c.comp b ⟶ g.comp h) : IsPointEquivalence (pairLift c g θ) :=
  hQ.of_paste hP fun y => congrArg (fun τ => τ.toNatTrans.app y)
    (transformation_eq_of_ofFunctor
      (BasedCategory.whiskerRight θ q ≫ BasedCategory.whiskerLeft g γ) δ)

variable {K : P.toBasedCategory ⥤ᵇ C.toBasedCategory} {t : Q.toBasedCategory ⥤ᵇ T.toBasedCategory}
  {r : C.toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory}
  {q : T.toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory}
  {δ : K.comp r ⟶ (g.comp e).comp z} {γ : t.comp q ⟶ e.comp z}
  {s : Q.toBasedCategory ⥤ᵇ P.toBasedCategory} {F : C.toBasedCategory ⥤ᵇ T.toBasedCategory}
  {I : C.toBasedCategory ⥤ᵇ W.toBasedCategory} {u : V.toBasedCategory ⥤ᵇ T.toBasedCategory}

/-- **2-fibre products over a functor of points and maps that have a section.**  Let `P` and `Q` be
the fibre products of `C` and `T` with `S`, and let `g : P ⟶ Q` lie over `F : C ⟶ T` and have a
section.  Then `g` is a base change of every map `b` that is `F` along equivalences. -/
theorem pairLift_of_section (hP : IsPointEquivalence (pairLift K (g.comp e) δ))
    (hQ : IsPointEquivalence (pairLift t e γ)) (hs : s.comp g = .id _) (ω : g.comp t ⟶ K.comp F)
    (ρ : F.comp q ⟶ r) (hI : IsPointEquivalence I) (hu : IsPointEquivalence u)
    (ε : F ⟶ I.comp (b.comp u)) (κ : K.comp I ⟶ c) (θ : c.comp b ⟶ g.comp h) :
    IsPointEquivalence (pairLift c g θ) := by
  let α : g.comp t ⟶ g.comp (h.comp u) := ω ≫ BasedCategory.whiskerLeft K ε ≫
    BasedCategory.whiskerRight (BasedCategory.whiskerRight κ b ≫ θ) u
  let β : t ⟶ h.comp u := eqToHom (congrArg (·.comp t) hs).symm ≫
    BasedCategory.whiskerLeft s α ≫ eqToHom (congrArg (·.comp (h.comp u)) hs)
  let γ' : h.comp (u.comp q) ⟶ e.comp z :=
    BasedCategory.whiskerRight (CoarseFunctor.invTransformation β) q ≫ γ
  have hγ : IsPointEquivalence (pairLift h e γ') :=
    hQ.pairLift_of_ofFunctor hu .id β (𝟙 _) (𝟙 _) γ'
  exact hγ.of_paste_ofFunctor (hP.pairLift_of_ofFunctor (r := b.comp (u.comp q)) .id hI (𝟙 _) κ
    (BasedCategory.whiskerRight (CoarseFunctor.invTransformation ε) q ≫ ρ)
    (BasedCategory.whiskerRight θ (u.comp q) ≫ BasedCategory.whiskerLeft g γ')) θ

end SatakeTheory.IsPointEquivalence

end
