import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Lemmas.Supergeometry.Line.GluedOver
import Canon.Lemmas.Supergeometry.Line.GluingObjects

/-!
# The composition functor of the bordism category over a manifold

Gluing is a functor: maps of two bordisms that agree on the object in the middle induce exactly one
map of the glued bordisms.

## Main results

* `Supermanifold.LineBordism.Over.Gluing.existsUnique_comp`: the map of the glued bordisms.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold.LineBordism

section

variable {S' S : Supermanifold.{0}} {f : Hom S' S} {Y₀' Y₁' Y₂' : LineObject S'}
  {Y₀ Y₁ Y₂ : LineObject S} {B₁' : LineBordism Y₀' Y₁'} {B₂' : LineBordism Y₁' Y₂'}
  {B' : LineBordism Y₀' Y₂'} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
  {B : LineBordism Y₀ Y₂} {g₁' : Germ B₁'.core B'.core} {g₂' : Germ B₂'.core B'.core}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}

/-- A map that is induced by maps that are bijective on the fibres is so, too. -/
theorem IsGluing.isFibrewise (g' : IsGluing g₁' g₂') (g : IsGluing g₁ g₂) {φ₁ : Map f B₁' B₁}
    {φ₂ : Map f B₂' B₂} (h₁ : φ₁.IsFibrewise) (h₂ : φ₂.IsFibrewise) {φ : Germ B'.core B.core}
    (hφ : LineFamily.IsIsometricGerm f B'.family B.family φ)
    (e₁ : φ.comp g₁' = g₁.comp φ₁.onFamily) (e₂ : φ.comp g₂' = g₂.comp φ₂.onFamily) :
    φ.IsFibrewise B'.family.proj B.family.proj f := by
  have p₁' := g'.1.1.proj_toFun
  have p₂' := g'.1.2.proj_toFun
  have p₁ := g.1.1.proj_toFun
  have p₂ := g.1.2.proj_toFun
  have k₁ (x) : φ.toFun (g₁'.toFun x) = g₁.toFun (φ₁.onFamily.toFun x) := by
    rw [← Germ.toFun_comp, e₁, Germ.toFun_comp]
  have k₂ (x) : φ.toFun (g₂'.toFun x) = g₂.toFun (φ₂.onFamily.toFun x) := by
    rw [← Germ.toFun_comp, e₂, Germ.toFun_comp]
  have q₁ := φ₁.isIsometric.proj_toFun
  have q₂ := φ₂.isIsometric.proj_toFun
  -- a point of the first bordism goes to the outgoing end only if it lies there
  have ho {x : B₁'.core} (hx : x ∉ range B₁'.outgoing.toFun) :
      φ₁.onFamily.toFun x ∉ range B₁.outgoing.toFun := by
    rintro ⟨c, hc⟩
    have hp : Y₁.proj c.1 = f (B₁'.family.proj x.1) :=
      (B₁.isIsometry_target.proj_apply ⟨c.1, B₁.core_subset_target c.2⟩).symm.trans
        ((congrArg (fun z => B₁.family.proj z.1) hc).trans (q₁ x))
    obtain ⟨c', hc', rfl⟩ := (h₁.2.1 _).surjOn hp
    refine hx ⟨c', (h₁.2.2 _).injOn (x₁ := B₁'.outgoing.toFun c') ?_ rfl ?_⟩
    · exact (B₁'.isIsometry_target.proj_apply ⟨c'.1, B₁'.core_subset_target c'.2⟩).trans hc'
    · rw [← Germ.toFun_comp, ← φ₁.outgoing_comp, Germ.toFun_comp, hc]
  refine fun s => ⟨fun x hx => (hφ.proj_toFun x).trans (congrArg f hx), fun x hx y hy e => ?_,
    fun y hy => ?_⟩
  · obtain ⟨a | a, rfl⟩ := g'.2.2.2 x <;> obtain ⟨b | b, rfl⟩ := g'.2.2.2 y
    · have h := g.2.2.1 (a₁ := .inl ⟨_, ho a.2⟩) (a₂ := .inl ⟨_, ho b.2⟩)
        ((k₁ a.1).symm.trans (e.trans (k₁ b.1)))
      exact congrArg g₁'.toFun ((h₁.2.2 s).injOn ((p₁' a.1).symm.trans hx)
        ((p₁' b.1).symm.trans hy) (congrArg Subtype.val (Sum.inl_injective h)))
    · cases g.2.2.1 (a₁ := .inl ⟨_, ho a.2⟩) (a₂ := .inr _)
        ((k₁ a.1).symm.trans (e.trans (k₂ b)))
    · cases g.2.2.1 (a₁ := .inr _) (a₂ := .inl ⟨_, ho b.2⟩)
        ((k₂ a).symm.trans (e.trans (k₁ b.1)))
    · have h := g.2.2.1 (a₁ := .inr _) (a₂ := .inr _) ((k₂ a).symm.trans (e.trans (k₂ b)))
      exact congrArg g₂'.toFun ((h₂.2.2 s).injOn ((p₂' a).symm.trans hx)
        ((p₂' b).symm.trans hy) (Sum.inr_injective h))
  · obtain ⟨a | a, rfl⟩ := g.2.2.2 y
    · obtain ⟨b, hb, hb'⟩ := (h₁.2.2 s).surjOn ((p₁ a.1).symm.trans hy)
      exact ⟨g₁'.toFun b, (p₁' b).trans hb, (k₁ b).trans (congrArg g₁.toFun hb')⟩
    · obtain ⟨b, hb, rfl⟩ := (h₂.2.2 s).surjOn ((p₂ a).symm.trans hy)
      exact ⟨g₂'.toFun b, (p₂' b).trans hb, k₂ b⟩

/-- Maps of two bordisms that agree on the object in the middle induce exactly one map of the glued
bordisms. -/
theorem IsGluing.existsUnique_comp (g' : IsGluing g₁' g₂') (g : IsGluing g₁ g₂) (φ₁ : Map f B₁' B₁)
    (φ₂ : Map f B₂' B₂) (h : φ₁.onTarget = φ₂.onSource) : ∃! φ : Map f B' B,
      φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily ∧ φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily := by
  have e : (g₁.comp φ₁.onFamily).comp B₁'.outgoing = (g₂.comp φ₂.onFamily).comp B₂'.incoming := by
    rw [Germ.comp_assoc, ← φ₁.outgoing_comp, ← Germ.comp_assoc, g.2.1.2.2, h, Germ.comp_assoc,
      φ₂.incoming_comp, Germ.comp_assoc]
  obtain ⟨φ, ⟨hφ, e₁, e₂⟩, hu⟩ := g'.existsUnique (g.1.1.comp φ₁.isIsometric)
    (g.1.2.comp φ₂.isIsometric) e
  refine ⟨⟨φ, hφ, φ₁.onSource, φ₂.onTarget, ?_, ?_⟩, ⟨e₁, e₂⟩, fun ψ hψ => ?_⟩
  · rw [← g.2.1.1, ← g'.2.1.1, ← Germ.comp_assoc, e₁, Germ.comp_assoc, Germ.comp_assoc,
      φ₁.incoming_comp]
  · rw [← g.2.1.2.1, ← g'.2.1.2.1, ← Germ.comp_assoc, e₂, Germ.comp_assoc, Germ.comp_assoc,
      φ₂.outgoing_comp]
  · have k := g'.onObjects g hψ.1 hψ.2
    exact Map.ext (hu _ ⟨ψ.isIsometric, hψ⟩) k.1 k.2.2

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {S' S : Supermanifold.{0}} {f : Hom S' S} {A₀' A₁' A₂' : LineObject.Over I X S'}
  {A₀ A₁ A₂ : LineObject.Over I X S}

namespace Over

/-- **The composition of bordisms over a manifold is a functor**: maps of two bordisms that agree on
the object in the middle induce exactly one map of the glued bordisms. -/
theorem Gluing.existsUnique_comp {B₁' : Over A₀' A₁'} {B₂' : Over A₁' A₂'} {B' : Over A₀' A₂'}
    {B₁ : Over A₀ A₁} {B₂ : Over A₁ A₂} {B : Over A₀ A₂} (g' : Gluing B₁' B₂' B')
    (g : Gluing B₁ B₂ B) (φ₁ : Map f B₁' B₁) (φ₂ : Map f B₂' B₂) (h : φ₁.onTarget = φ₂.onSource) :
    ∃! φ : Map f B' B, φ.onFamily.comp g'.first = g.first.comp φ₁.onFamily ∧
      φ.onFamily.comp g'.second = g.second.comp φ₂.onFamily := by
  obtain ⟨φ, ⟨e₁, e₂⟩, hu⟩ := g'.isGluing.existsUnique_comp g.isGluing φ₁.toMap φ₂.toMap h
  obtain ⟨h₀, -, h₂⟩ := g'.isGluing.onObjects g.isGluing e₁ e₂
  refine ⟨⟨φ, ⟨h₀ ▸ φ₁.isFibrewise.1, h₂ ▸ φ₂.isFibrewise.2.1,
    g'.isGluing.isFibrewise g.isGluing φ₁.isFibrewise φ₂.isFibrewise φ.isIsometric e₁ e₂⟩,
      Germ.isOver_of_cover g'.isGluing.1.1 g'.isGluing.1.2 g'.isGluing.cover g'.isOver_first
        g'.isOver_second (e₁ ▸ g.isOver_first.comp φ₁.isOver)
          (e₂ ▸ g.isOver_second.comp φ₂.isOver)⟩, ⟨e₁, e₂⟩, fun ψ hψ => ?_⟩
  exact Map.toMap_injective (hu _ hψ)

end Over

end Supermanifold.LineBordism

end
