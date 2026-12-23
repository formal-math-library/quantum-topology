/-
Bordisms over a manifold may be glued in both orders.
-/
import Canon.Lemmas.Supergeometry.Line.GluedOver

/-!
# Gluing of bordisms is associative

## Main results

* `Supermanifold.LineBordism.IsGluing.existsUnique_assoc`: three bordisms may be glued in both
  orders.
* `Supermanifold.LineBordism.Over.Gluing.existsUnique_assoc`: the same over a manifold.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

namespace LineBordism

variable {S : Supermanifold.{0}} {Y₀ Y₁ Y₂ Y₃ : LineObject S}

/-- The core of a glued bordism without the outgoing boundary is the disjoint union of the cores of
the two others without theirs. -/
theorem IsGluing.bijective_compl {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}
    (g : IsGluing g₁ g₂) : ∃ u : ((range B₁.outgoing.toFun)ᶜ : Set B₁.core) ⊕
      ((range B₂.outgoing.toFun)ᶜ : Set B₂.core) → ((range B.outgoing.toFun)ᶜ : Set B.core),
      Function.Bijective u ∧ (∀ x, (u (.inl x)).1 = g₁.toFun x.1) ∧
        ∀ y, (u (.inr y)).1 = g₂.toFun y.1 := by
  have h : B.outgoing.toFun = g₂.toFun ∘ B₂.outgoing.toFun := funext fun z =>
    (congrArg (fun k => k.toFun z) g.2.1.2.1).symm.trans (Germ.toFun_comp _ _ _)
  have h₁ (x : ((range B₁.outgoing.toFun)ᶜ : Set B₁.core)) :
      g₁.toFun x.1 ∉ range B.outgoing.toFun := by
    rintro ⟨z, hz⟩
    exact Sum.inl_ne_inr (g.2.2.1 (a₁ := .inl x) (a₂ := .inr (B₂.outgoing.toFun z))
      (hz.symm.trans (congrFun h z)))
  have hg : Function.Injective g₂.toFun := g.2.2.1.comp Sum.inr_injective
  have h₂ (y : B₂.core) : g₂.toFun y ∈ range B.outgoing.toFun ↔ y ∈ range B₂.outgoing.toFun := by
    rw [h, range_comp, hg.mem_set_image]
  refine ⟨Sum.elim (fun x => ⟨g₁.toFun x.1, h₁ x⟩) fun y => ⟨g₂.toFun y.1, mt (h₂ y).1 y.2⟩, ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine ⟨Function.Injective.of_comp (f := Subtype.val) ((congrArg Function.Injective
    (funext ?_)).mp (g.2.2.1.comp (Function.injective_id.sumMap Subtype.val_injective))),
      fun w => ?_⟩
  · rintro (x | y) <;> rfl
  · obtain ⟨x | y, hw⟩ := g.2.2.2 w.1
    · exact ⟨.inl x, Subtype.ext hw⟩
    · exact ⟨.inr ⟨y, fun h => w.2 (hw.symm ▸ (h₂ y).2 h)⟩, Subtype.ext hw⟩

/-- **Gluing is associative**: a bordism that is glued from three bordisms, the first two of them
first, is also glued from the first one and any bordism that is glued from the last two, by exactly
one germ that is compatible with the others. -/
theorem IsGluing.existsUnique_assoc {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B₃ : LineBordism Y₂ Y₃} {B₁₂ : LineBordism Y₀ Y₂} {B₂₃ : LineBordism Y₁ Y₃}
    {B : LineBordism Y₀ Y₃} {a₁ : Germ B₁.core B₁₂.core} {a₂ : Germ B₂.core B₁₂.core}
    {b₁ : Germ B₁₂.core B.core} {b₂ : Germ B₃.core B.core} {c₁ : Germ B₂.core B₂₃.core}
    {c₂ : Germ B₃.core B₂₃.core} (a : IsGluing a₁ a₂) (b : IsGluing b₁ b₂) (c : IsGluing c₁ c₂) :
    ∃! d : Germ B₂₃.core B.core, IsGluing (b₁.comp a₁) d ∧ b₁.comp a₂ = d.comp c₁ ∧
      b₂ = d.comp c₂ := by
  obtain ⟨d, ⟨hd, e₁, e₂⟩, hu⟩ := c.existsUnique (b.1.1.comp a.1.2) b.1.2
    ((Germ.comp_assoc _ _ _).trans ((congrArg b₁.comp a.2.1.2.1).trans b.2.1.2.2))
  obtain ⟨u, hu', u₁, u₂⟩ := a.bijective_compl
  refine ⟨d, ⟨⟨⟨b.1.1.comp a.1.1, hd⟩, ⟨?_, ?_, ?_⟩, ?_⟩, e₁.symm, e₂.symm⟩,
    fun d' h => hu d' ⟨h.1.1.2, h.2.1.symm, h.2.2.symm⟩⟩
  · exact (Germ.comp_assoc _ _ _).trans ((congrArg b₁.comp a.2.1.1).trans b.2.1.1)
  · exact (congrArg d.comp c.2.1.2.1).symm.trans ((Germ.comp_assoc _ _ _).symm.trans
      ((congrArg (Germ.comp · _) e₂).trans b.2.1.2.1))
  · exact (Germ.comp_assoc _ _ _).trans ((congrArg b₁.comp a.2.1.2.2).trans
      ((Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) e₁).symm.trans
        ((Germ.comp_assoc _ _ _).trans (congrArg d.comp c.2.1.1)))))
  · refine (Function.Bijective.of_comp_iff _ (Function.bijective_id.sumMap c.2.2)).1
      ((congrArg Function.Bijective (funext ?_)).mp ((b.2.2.comp
        (hu'.sumMap Function.bijective_id)).comp (Equiv.sumAssoc _ _ _).symm.bijective))
    rintro (x | y | z)
    · exact (congrArg b₁.toFun (u₁ x)).trans (Germ.toFun_comp b₁ a₁ x.1).symm
    · exact (congrArg b₁.toFun (u₂ y)).trans ((Germ.toFun_comp b₁ a₂ y.1).symm.trans
        ((congrArg (fun g => g.toFun y.1) e₁).symm.trans (Germ.toFun_comp d c₁ y.1)))
    · exact (congrArg (fun g => g.toFun z) e₂).symm.trans (Germ.toFun_comp d c₂ z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- **Gluing of bordisms over a manifold is associative**: of the ways to glue `B` from `B₁` and
`B₂₃` exactly one is compatible with the given ways to glue `B₁₂` from `B₁` and `B₂`, `B` from `B₁₂`
and `B₃`, and `B₂₃` from `B₂` and `B₃`. -/
theorem Over.Gluing.existsUnique_assoc {A₀ A₁ A₂ A₃ : LineObject.Over I X S} {B₁ : Over A₀ A₁}
    {B₂ : Over A₁ A₂} {B₃ : Over A₂ A₃} {B₁₂ : Over A₀ A₂} {B₂₃ : Over A₁ A₃} {B : Over A₀ A₃}
    (g₁₂ : Gluing B₁ B₂ B₁₂) (g : Gluing B₁₂ B₃ B) (g₂₃ : Gluing B₂ B₃ B₂₃) :
    ∃! g' : Gluing B₁ B₂₃ B, g.first.comp g₁₂.first = g'.first ∧
      g.first.comp g₁₂.second = g'.second.comp g₂₃.first ∧
      g.second = g'.second.comp g₂₃.second := by
  obtain ⟨d, ⟨hd, e₁, e₂⟩, hu⟩ := g₁₂.isGluing.existsUnique_assoc g.isGluing g₂₃.isGluing
  refine ⟨⟨_, d, hd, g.isOver_first.comp g₁₂.isOver_first, Germ.isOver_of_cover g₂₃.isGluing.1.1
    g₂₃.isGluing.1.2 g₂₃.isGluing.cover g₂₃.isOver_first g₂₃.isOver_second
      (e₁ ▸ g.isOver_first.comp g₁₂.isOver_second) (e₂ ▸ g.isOver_second)⟩, ⟨rfl, e₁, e₂⟩, ?_⟩
  rintro ⟨k₁, k₂, hk, _, _⟩ ⟨rfl, h₁, h₂⟩
  obtain rfl := hu k₂ ⟨hk, h₁, h₂⟩
  rfl

end LineBordism

end Supermanifold

end
