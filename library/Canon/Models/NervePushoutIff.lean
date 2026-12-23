import Canon.Models.NervePushoutConverse

/-!
# Colimit cocones of spans in the nerve of a category are the pushouts

`Canon.Models.NervePushout` shows that a pushout of a category `C` gives a colimit cocone of the
nerve of `C`, and `Canon.Models.NervePushoutConverse` that such a colimit cocone has the two
halves of the universal property. This file puts them together.

## Main results

* `NervePushout.isColimitCocone_coconeVertex_iff`: the cocone of a pushout cocone `s` of `C` is a
  colimit cocone of `nerve C` exactly when `s` is a pushout.
* `NervePushout.exists_colimitCocone_hornSpan_iff`: a colimit cocone with apex `y` under a span
  out of `x` whose feet satisfy `P` exists exactly when `y` is a pushout of such a span in `C`.
* `CategoryTheory.IsPushout.isZero_of_isZero`, `CategoryTheory.IsPushout.of_isZero`: the pushouts
  of spans `0 ← x → 0` with zero feet are the zero objects.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

namespace CategoryTheory.IsPushout

variable {D : Type u} [Category.{v} D]

/-- A pushout of two zero objects is a zero object. -/
theorem isZero_of_isZero {x y z₁ z₂ : D} {g : x ⟶ z₁} {f : x ⟶ z₂} {inl : z₁ ⟶ y}
    {inr : z₂ ⟶ y} (h : IsPushout g f inl inr) (h₁ : IsZero z₁) (h₂ : IsZero z₂) : IsZero y :=
  IsZero.of_iso h₁
    { hom := h.desc (𝟙 z₁) (h₂.to_ z₁) (h₁.eq_of_tgt _ _)
      inv := inl
      hom_inv_id := h.hom_ext (h₁.eq_of_src _ _) (h₂.eq_of_src _ _)
      inv_hom_id := h₁.eq_of_src _ _ }

/-- A zero object is the pushout of the span `y ← x → y` of the maps from any object `x`. -/
theorem of_isZero {y : D} (hy : IsZero y) (x : D) :
    IsPushout (hy.from_ x) (hy.from_ x) (𝟙 y) (𝟙 y) :=
  have : Epi (hy.from_ x) := hy.epi _
  IsPushout.of_isColimit (PushoutCocone.isColimitMkIdId (hy.from_ x))

end CategoryTheory.IsPushout

noncomputable section

namespace NervePushout

variable {C : Type u} [SmallCategory C]

section Span

variable {x'' x y'' : C} {gpp : x'' ⟶ x} {fpp : x'' ⟶ y''}

/-- A pushout cocone of `C` whose cocone is a colimit cocone of `nerve C` is a pushout. -/
theorem isColimit_of_isColimitCocone_coconeVertex (s : PushoutCocone gpp fpp)
    (h : IsColimitCocone (coconeVertex s)) : Nonempty (IsColimit s) := by
  have edge : ∀ s' : PushoutCocone gpp fpp, Nonempty
      ((coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))).Edge (coconeVertex s)
        (coconeVertex s')) := fun s' => nonempty_edge_of_isHomInitial h (coconeVertex s')
  refine ⟨PushoutCocone.isColimitAux s (fun s' => nerve.homEquiv (apexEdge (edge s').some))
    (fun s' => apexEdge_comp (edge s').some hv₁ hornSpan_app_hv₁ s.inl s'.inl rfl rfl)
    (fun s' => apexEdge_comp (edge s').some hv₂ hornSpan_app_hv₂ s.inr s'.inr rfl rfl)
    fun s' m w => ?_⟩
  have hm : s.ι ≫ (Functor.const WalkingSpan).map m = s'.ι := NatTrans.ext (funext w)
  have h' := app_edge_eq_of_isHomInitial h
    (pullback.snd _ _ : coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) ⟶ _)
    (coconeEdge s s' m hm) (edge s').some
  rw [apex_coconeEdge] at h'
  exact mk₁_inj (h'.trans (edge_mk₁ (apexEdge (edge s').some)))

/-- The cocone of a pushout cocone of `C` is a colimit cocone of `nerve C` exactly when the
pushout cocone is a pushout. -/
theorem isColimitCocone_coconeVertex_iff (s : PushoutCocone gpp fpp) :
    IsColimitCocone (coconeVertex s) ↔ Nonempty (IsColimit s) :=
  ⟨isColimit_of_isColimitCocone_coconeVertex s, fun ⟨hs⟩ => isColimitCocone_coconeVertex s hs⟩

/-- The span at the vertex `0` is `x''`. -/
theorem hornSpan_app_hv₀ :
    (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _ hv₀ = nerveEquiv.symm x'' := by
  rw [← δ_app, hornSpan_app_ι₀₁]
  exact (edgeOf gpp).src_eq

end Span

/-- The vertex `0` of `Λ[2, 0]` as a constant simplex. -/
theorem horn_const_zero : horn.const 0 0 0 (op ⦋0⦌) = hv₀.{u} :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)

/-- The vertex `1` of `Λ[2, 0]` as a constant simplex. -/
theorem horn_const_one : horn.const 0 0 1 (op ⦋0⦌) = hv₁.{u} :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)

/-- The vertex `2` of `Λ[2, 0]` as a constant simplex. -/
theorem horn_const_two : horn.const 0 0 2 (op ⦋0⦌) = hv₂.{u} :=
  Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)

/-- In the nerve of a category `C`, a colimit cocone with apex `y` under a span out of `x` whose
two feet satisfy `P` exists exactly when `y` is a pushout in `C` of a span out of `x` whose two
feet satisfy `P`. -/
theorem exists_colimitCocone_hornSpan_iff (P : (nerve C) _⦋0⦌ → Prop) (x y : C) :
    (∃ (p : (Λ[2, 0] : SSet.{u}) ⟶ nerve C) (c : (coconeSpace p) _⦋0⦌),
      p.app (op ⦋0⦌) (horn.const 0 0 0 _) = nerveEquiv.symm x ∧
        P (p.app (op ⦋0⦌) (horn.const 0 0 1 _)) ∧ P (p.app (op ⦋0⦌) (horn.const 0 0 2 _)) ∧
          IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm y) ↔
      ∃ (z₁ z₂ : C) (g : x ⟶ z₁) (f : x ⟶ z₂) (inl : z₁ ⟶ y) (inr : z₂ ⟶ y),
        P (nerveEquiv.symm z₁) ∧ P (nerveEquiv.symm z₂) ∧ IsPushout g f inl inr := by
  constructor
  · rintro ⟨p, c, hx, h1, h2, hc, hy⟩
    obtain ⟨a, b, d, g, f, rfl⟩ := exists_eq_hornSpan p
    rw [horn_const_zero, hornSpan_app_hv₀] at hx
    rw [horn_const_one, hornSpan_app_hv₁] at h1
    rw [horn_const_two, hornSpan_app_hv₂] at h2
    obtain rfl : a = x := nerveEquiv.symm.injective hx
    have hc' : IsColimitCocone (coconeVertex (coconeOfVertex c)) := by
      rw [coconeVertex_coconeOfVertex]
      exact hc
    obtain ⟨hs⟩ := isColimit_of_isColimitCocone_coconeVertex _ hc'
    have hy' : (coconeOfVertex c).pt = y := nerveEquiv.symm.injective
      ((coconeApex_coconeVertex _).symm.trans
        ((congrArg coconeApex (coconeVertex_coconeOfVertex c)).trans hy))
    subst hy'
    exact ⟨b, d, g, f, (coconeOfVertex c).inl, (coconeOfVertex c).inr, h1, h2,
      IsPushout.of_isColimit hs⟩
  · rintro ⟨z₁, z₂, g, f, inl, inr, h1, h2, hP⟩
    refine ⟨hornSpan (edgeOf g) (edgeOf f), coconeVertex hP.cocone, ?_, ?_, ?_,
      isColimitCocone_coconeVertex _ hP.isColimit, coconeApex_coconeVertex _⟩
    · rw [horn_const_zero, hornSpan_app_hv₀]
    · rwa [horn_const_one, hornSpan_app_hv₁]
    · rwa [horn_const_two, hornSpan_app_hv₂]

end NervePushout
