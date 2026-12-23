import Canon.Lemmas.SatakeTheory.Unique.Linear.DoubledTuple
import Canon.Lemmas.SatakeTheory.Unique.Linear.UnitalTransports

/-!
# Objects of a family beside their units

In a family over the operators of the factorisation operad let the objects over a tuple depend only
on its base colours.  Then an object over a tuple has copies over the tuple beside its base colours:
the object at the base colours and the unit at the tuple.  They are transported to the object over
the base colours, to the unit, and by the action of the base colours to the object itself.

## Main definitions and results

* `SatakeTheory.BesideBase.HasDoubling p o`: objects can be put beside the units of a section.
* `SatakeTheory.BesideBase.hasDoubling`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsStatement

namespace SatakeTheory.BesideBase

variable {T : SSet.{w}} {p : T ⟶ nerve FactorisationOperad.{w}}
  {o : nerve FactorisationOperad.{w} ⟶ T} {b : T ⟶ T}

variable (p o) in
/-- Every object has a copy over the tuple beside its base colours.  It goes to the unit when the
base colours are forgotten, and to the object itself when they act. -/
def HasDoubling : Prop :=
  ∃ h₁ h₂ h₃ : T ⊗ Δ[1] ⟶ T, IsUnitalTransport p o keepBase h₁ ∧
    IsUnitalTransport p o keepSelf h₂ ∧ IsUnitalTransport p o actBase h₃ ∧
    ι₀ ≫ h₂ = ι₀ ≫ h₁ ∧ ι₀ ≫ h₃ = ι₀ ≫ h₁ ∧ ι₁ ≫ h₂ = p ≫ o ∧ ι₁ ≫ h₃ = 𝟙 T

/-- **Objects beside their units.** -/
theorem hasDoubling (hp : IsCoCartesianFibration p) (ho : o ≫ p = 𝟙 _)
    (hoc : ∀ e, IsCoCartesianEdge p (o.app _ e)) (sq : IsPullback b p p (nerveMap forgetKinds))
    (hob : o ≫ b = nerveMap forgetKinds ≫ o)
    (h₀ : ∀ x y : T ⟶ T, x ≫ p = p ≫ nerveMap ((Functor.const _).obj noColours) →
      y ≫ p = x ≫ p → x = y) : HasDoubling p o := by
  have := hp.1
  obtain ⟨c, hc₀, hc⟩ := exists_isUnitalTransport hp ho hoc sq.w hob putBase
  let t : T ⟶ T := sq.lift (ι₁ ≫ c) (p ≫ nerveMap withBase) (hc.ι₁_comp_proj.trans rfl)
  have htb : t ≫ b = ι₁ ≫ c := sq.lift_fst _ _ _
  have htp : t ≫ p = p ≫ nerveMap withBase := sq.lift_snd _ _ _
  have hot : o ≫ t = nerveMap withBase ≫ o := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, htb, hc.section_comp_ι₁, Category.assoc, hob]
      rfl
    · rw [Category.assoc, htp, reassoc_of% ho, Category.assoc, ho, Category.comp_id]
  -- the object at the base colours
  obtain ⟨h₁, h₁₀, h₁'⟩ := exists_isUnitalTransport hp ho hoc htp hot keepBase
  -- the object itself
  obtain ⟨k₃, hk₃, hk₃', hk⟩ := hc.exists_factor (β := Functor.whiskerRight actBase forgetKinds) hp
    ho (h' := fst T Δ[1] ≫ b) (putBase_comp_actBase ▸ .of_fst sq.w hob)
    (by rw [hc₀, ι₀_fst_assoc])
  obtain ⟨h₃, h₃₀, h₃₁, h₃'⟩ := hk.exists_lift (α := actBase) (a := t) (e := 𝟙 T) sq hob ho
    (hk₃.trans htb.symm) (by rw [hk₃', ι₁_fst_assoc, Category.id_comp]) htp
    (by rw [Category.id_comp]; exact (Category.comp_id p).symm)
  -- the unit
  obtain ⟨c₀, hc₀₀, hc₀'⟩ := exists_isUnitalTransport hp ho hoc sq.w hob forgetAll
  have hu := IsUnitalTransport.of_section ho hoc addAll.{w}
  obtain ⟨c₂, hc₂₀, hc₂₁, hc₂⟩ := hc₀'.exists_comp hp ho hu (h₀ _ _ hc₀'.ι₁_comp_proj (by
    rw [hc₀'.ι₁_comp_proj, Category.assoc, hu.comp_proj, ι₀_comp_assoc, ι₀_nerveHomotopy]))
  obtain ⟨k₂, hk₂, hk₂', hk'⟩ := hc.exists_factor (β := Functor.whiskerRight keepSelf forgetKinds)
    hp ho (h' := c₂) (putBase_comp_keepSelf ▸ hc₂) (by rw [hc₀, hc₂₀, hc₀₀])
  obtain ⟨h₂, h₂₀, h₂₁, h₂'⟩ := hk'.exists_lift (α := keepSelf) (a := t) (e := p ≫ o) sq hob ho
    (hk₂.trans htb.symm)
    (by rw [hk₂', hc₂₁, ι₁_comp_assoc, ι₁_nerveHomotopy_assoc, ← hob, Category.assoc]) htp
    (by rw [Category.assoc, ho]; rfl)
  exact ⟨h₁, h₂, h₃, h₁', h₂', h₃', h₂₀.trans h₁₀.symm, h₃₀.trans h₁₀.symm, h₂₁, h₃₁⟩

end SatakeTheory.BesideBase
