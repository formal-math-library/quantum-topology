import Canon.Lemmas.Supergeometry.InternalTwist.Bordisms
import Canon.Lemmas.Supergeometry.InternalTwist.Functor
import Canon.Lemmas.Supergeometry.InternalTwist.Unions

/-!
# The disjoint union of bordisms over a manifold

Disjoint union is a functor, on objects and on bordisms, and it commutes with gluing.

## Main results

* `Supermanifold.LineObject.Over.Union.existsUnique_map`,
  `Supermanifold.LineBordism.Over.Union.existsUnique_map`: the map of the disjoint unions.
* `Supermanifold.LineBordism.Over.Gluing.existsUnique_union`: the composite of disjoint unions.
-/

open Function TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

/-- If the sets `B`, `C` and `D` are glued from two parts, and those of `D` are the disjoint unions
of those of `B` and `C`, then `D` is the disjoint union of `B` and `C`. -/
theorem bijective_sumElim_of_glued {B₁ B₂ B C₁ C₂ C D₁ D₂ D : Type*} {o : Set D₁} {b₁ : B₁ → D₁}
    {b₂ : B₂ → D₂} {c₁ : C₁ → D₁} {c₂ : C₂ → D₂} {g₁ : B₁ → B} {g₂ : B₂ → B} {h₁ : C₁ → C}
    {h₂ : C₂ → C} {k₁ : D₁ → D} {k₂ : D₂ → D}
    (hg : Bijective (Sum.elim (fun x : ((b₁ ⁻¹' o)ᶜ : Set B₁) => g₁ x) g₂))
    (hh : Bijective (Sum.elim (fun x : ((c₁ ⁻¹' o)ᶜ : Set C₁) => h₁ x) h₂))
    (hk : Bijective (Sum.elim (fun x : (oᶜ : Set D₁) => k₁ x) k₂))
    (w₁ : Bijective (Sum.elim b₁ c₁)) (w₂ : Bijective (Sum.elim b₂ c₂)) {φ : B → D} {ψ : C → D}
    (e₁ : ∀ x, φ (g₁ x) = k₁ (b₁ x)) (e₂ : ∀ x, φ (g₂ x) = k₂ (b₂ x))
    (e₃ : ∀ x, ψ (h₁ x) = k₁ (c₁ x)) (e₄ : ∀ x, ψ (h₂ x) = k₂ (c₂ x)) :
    Bijective (Sum.elim φ ψ) := by
  let v : ((b₁ ⁻¹' o)ᶜ : Set B₁) ⊕ ((c₁ ⁻¹' o)ᶜ : Set C₁) → B₁ ⊕ C₁ :=
    Sum.map Subtype.val Subtype.val
  have hv : Injective v := Subtype.val_injective.sumMap Subtype.val_injective
  let u : ((b₁ ⁻¹' o)ᶜ : Set B₁) ⊕ ((c₁ ⁻¹' o)ᶜ : Set C₁) → (oᶜ : Set D₁) :=
    Sum.elim (fun x => ⟨b₁ x, x.2⟩) fun x => ⟨c₁ x, x.2⟩
  have hu (x) : (u x).1 = Sum.elim b₁ c₁ (v x) := by
    cases x <;> rfl
  have hu' : Bijective u := by
    refine ⟨fun x y e => hv (w₁.1 ((hu x).symm.trans ((congrArg Subtype.val e).trans (hu y)))),
      fun z => ?_⟩
    obtain ⟨x | x, hx⟩ := w₁.2 z.1
    exacts [⟨.inl ⟨x, fun h => z.2 (hx ▸ h)⟩, Subtype.ext hx⟩,
      ⟨.inr ⟨x, fun h => z.2 (hx ▸ h)⟩, Subtype.ext hx⟩]
  refine (Bijective.of_comp_iff _ (hg.sumMap hh)).1 ((congrArg Bijective (funext fun x => ?_)).mp
    (hk.comp ((hu'.sumMap w₂).comp (Equiv.sumSumSumComm _ _ _ _).bijective)))
  rcases x with (x | x) | x | x
  exacts [(e₁ x).symm, (e₂ x).symm, (e₃ x).symm, (e₄ x).symm]

variable {S' S : Supermanifold.{0}} {f : Hom S' S}

/-- A germ between disjoint unions that consists of two fibrewise invertible ones is so, too. -/
theorem LineFamily.isFibrewise_of_union {Y₁' Y₂' Y' : LineFamily S'} {Y₁ Y₂ Y : LineFamily S}
    {A₁' : Set Y₁'.total.space} {A₂' : Set Y₂'.total.space} {B' : Set Y'.total.space}
    {A₁ : Set Y₁.total.space} {A₂ : Set Y₂.total.space} {B : Set Y.total.space}
    {g₁' : Germ A₁' B'} {g₂' : Germ A₂' B'} {g₁ : Germ A₁ B} {g₂ : Germ A₂ B}
    (i₁' : IsIsometricGerm (.id S') Y₁' Y' g₁') (i₂' : IsIsometricGerm (.id S') Y₂' Y' g₂')
    (i₁ : IsIsometricGerm (.id S) Y₁ Y g₁) (i₂ : IsIsometricGerm (.id S) Y₂ Y g₂)
    (hb' : Bijective (Sum.elim g₁'.toFun g₂'.toFun))
    (hb : Bijective (Sum.elim g₁.toFun g₂.toFun)) {φ : Germ B' B}
    (hφ : IsIsometricGerm f Y' Y φ) {φ₁ : Germ A₁' A₁} {φ₂ : Germ A₂' A₂}
    (e₁ : φ.comp g₁' = g₁.comp φ₁) (e₂ : φ.comp g₂' = g₂.comp φ₂)
    (h₁ : φ₁.IsFibrewise Y₁'.proj Y₁.proj f) (h₂ : φ₂.IsFibrewise Y₂'.proj Y₂.proj f) :
    φ.IsFibrewise Y'.proj Y.proj f := by
  have k₁ (x) : φ.toFun (g₁'.toFun x) = g₁.toFun (φ₁.toFun x) := by
    rw [← Germ.toFun_comp, e₁, Germ.toFun_comp]
  have k₂ (x) : φ.toFun (g₂'.toFun x) = g₂.toFun (φ₂.toFun x) := by
    rw [← Germ.toFun_comp, e₂, Germ.toFun_comp]
  have p₁' := i₁'.proj_toFun
  have p₂' := i₂'.proj_toFun
  refine fun s => ⟨fun x hx => (hφ.proj_toFun x).trans (congrArg f hx), fun x hx y hy e => ?_,
    fun y hy => ?_⟩
  · obtain ⟨a | a, rfl⟩ := hb'.2 x <;> obtain ⟨b | b, rfl⟩ := hb'.2 y
    · have h := hb.1 (a₁ := .inl _) (a₂ := .inl _) ((k₁ a).symm.trans (e.trans (k₁ b)))
      exact congrArg g₁'.toFun ((h₁ s).injOn ((p₁' a).symm.trans hx) ((p₁' b).symm.trans hy)
        (Sum.inl_injective h))
    · cases hb.1 (a₁ := .inl _) (a₂ := .inr _) ((k₁ a).symm.trans (e.trans (k₂ b)))
    · cases hb.1 (a₁ := .inr _) (a₂ := .inl _) ((k₂ a).symm.trans (e.trans (k₁ b)))
    · have h := hb.1 (a₁ := .inr _) (a₂ := .inr _) ((k₂ a).symm.trans (e.trans (k₂ b)))
      exact congrArg g₂'.toFun ((h₂ s).injOn ((p₂' a).symm.trans hx) ((p₂' b).symm.trans hy)
        (Sum.inr_injective h))
  · obtain ⟨a | a, rfl⟩ := hb.2 y
    · obtain ⟨b, hb, rfl⟩ := (h₁ s).surjOn ((i₁.proj_toFun a).symm.trans hy)
      exact ⟨g₁'.toFun b, (p₁' b).trans hb, k₁ b⟩
    · obtain ⟨b, hb, rfl⟩ := (h₂ s).surjOn ((i₂.proj_toFun a).symm.trans hy)
      exact ⟨g₂'.toFun b, (p₂' b).trans hb, k₂ b⟩

namespace LineBordism

variable {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
  {D : LineBordism W₀ W₁} {b : Map (.id S) B D} {c : Map (.id S) C D}

theorem Map.IsUnion.symm (h : b.IsUnion c) : c.IsUnion b :=
  have key {X Y Z : Type} {f : X → Z} {g : Y → Z} (h : Bijective (Sum.elim f g)) :
      Bijective (Sum.elim g f) := Sum.elim_swap ▸ h.comp (Equiv.sumComm _ _).bijective
  ⟨key h.1, key h.2.1, key h.2.2⟩

/-- Only points of the outgoing ends are sent to the outgoing end of a disjoint union. -/
theorem Map.IsUnion.preimage_outgoing (h : b.IsUnion c) :
    b.onFamily.toFun ⁻¹' range D.outgoing.toFun = range B.outgoing.toFun := by
  have key {Y Z : LineObject S} {B : LineBordism Y Z} (b : Map (.id S) B D) (y) :
      D.outgoing.toFun (b.onTarget.germ.toFun y) = b.onFamily.toFun (B.outgoing.toFun y) := by
    rw [← Germ.toFun_comp, b.outgoing_comp, Germ.toFun_comp]
  refine Subset.antisymm ?_ (range_subset_iff.2 fun y => ⟨_, key b y⟩)
  rintro x ⟨d, e⟩
  obtain ⟨y | y, rfl⟩ := h.2.1.2 d
  · exact ⟨y, Sum.inl_injective (h.2.2.1 (a₁ := .inl _) (a₂ := .inl _) ((key b y).symm.trans e))⟩
  · cases h.2.2.1 (a₁ := .inr _) (a₂ := .inl _) ((key c y).symm.trans e)

end LineBordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- **Disjoint union is a functor on objects over a manifold**: maps of two objects induce exactly
one map of the disjoint unions. -/
theorem LineObject.Over.Union.existsUnique_map {A' C' D' : LineObject.Over I X S'}
    {A C D : LineObject.Over I X S} (w' : Union A' C' D') (w : Union A C D) (φ : Map f A' A)
    (ψ : Map f C' C) : ∃! χ : Map f D' D, χ.toMap.comp w'.left = w.left.comp φ.toMap ∧
      χ.toMap.comp w'.right = w.right.comp ψ.toMap := by
  obtain ⟨χ, ⟨e₁, e₂⟩, hu⟩ := w'.isUnion.existsUnique (w.left.comp φ.toMap) (w.right.comp ψ.toMap)
  have k₁ : χ.germ.comp w'.left.germ = w.left.germ.comp φ.germ := congrArg LineObject.Map.germ e₁
  have k₂ : χ.germ.comp w'.right.germ = w.right.germ.comp ψ.germ := congrArg LineObject.Map.germ e₂
  refine ⟨⟨χ, LineFamily.isFibrewise_of_union w'.left.isIsometric w'.right.isIsometric
      w.left.isIsometric w.right.isIsometric w'.isUnion w.isUnion χ.isIsometric k₁ k₂ φ.isFibrewise
        ψ.isFibrewise, Germ.isOver_of_cover w'.left.isIsometric w'.right.isIsometric (fun y => ?_)
      w'.isOver_left w'.isOver_right (k₁ ▸ w.isOver_left.comp φ.isOver)
        (k₂ ▸ w.isOver_right.comp ψ.isOver)⟩, ⟨e₁, e₂⟩, fun χ' h' => ?_⟩
  · obtain ⟨x | x, e⟩ := w'.isUnion.2 y
    exacts [.inl ⟨x, e⟩, .inr ⟨x, e⟩]
  · exact Map.ext (congrArg LineObject.Map.germ (hu _ h'))

namespace LineBordism.Over

/-- **Disjoint union is a functor on bordisms over a manifold**: maps of two bordisms induce exactly
one map of the disjoint unions. -/
theorem Union.existsUnique_map {A₀' A₁' C₀' C₁' D₀' D₁' : LineObject.Over I X S'}
    {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S} {B' : Over A₀' A₁'} {C' : Over C₀' C₁'}
    {D' : Over D₀' D₁'} {B : Over A₀ A₁} {C : Over C₀ C₁} {D : Over D₀ D₁} (w' : Union B' C' D')
    (w : Union B C D) (φ : Map f B' B) (ψ : Map f C' C) : ∃! χ : Map f D' D,
      χ.toMap.comp w'.left = w.left.comp φ.toMap ∧
        χ.toMap.comp w'.right = w.right.comp ψ.toMap := by
  obtain ⟨χ, ⟨e₁, e₂⟩, hu⟩ := w'.isUnion.existsUnique (w.left.comp φ.toMap) (w.right.comp ψ.toMap)
  have k₁ : χ.onFamily.comp w'.left.onFamily = w.left.onFamily.comp φ.onFamily :=
    congrArg LineBordism.Map.onFamily e₁
  have k₂ : χ.onFamily.comp w'.right.onFamily = w.right.onFamily.comp ψ.onFamily :=
    congrArg LineBordism.Map.onFamily e₂
  refine ⟨⟨χ, ⟨?_, ?_, ?_⟩, Germ.isOver_of_cover w'.left.isIsometric w'.right.isIsometric
      (fun y => ?_) w'.isOver_left w'.isOver_right (k₁ ▸ w.isOver_left.comp φ.isOver)
        (k₂ ▸ w.isOver_right.comp ψ.isOver)⟩, ⟨e₁, e₂⟩, fun χ' h' => Map.toMap_injective (hu _ h')⟩
  · exact LineFamily.isFibrewise_of_union w'.left.onSource.isIsometric
      w'.right.onSource.isIsometric w.left.onSource.isIsometric w.right.onSource.isIsometric
      w'.isUnion.1 w.isUnion.1 χ.onSource.isIsometric (congrArg (fun φ => φ.onSource.germ) e₁)
      (congrArg (fun φ => φ.onSource.germ) e₂) φ.isFibrewise.1 ψ.isFibrewise.1
  · exact LineFamily.isFibrewise_of_union w'.left.onTarget.isIsometric
      w'.right.onTarget.isIsometric w.left.onTarget.isIsometric w.right.onTarget.isIsometric
      w'.isUnion.2.1 w.isUnion.2.1 χ.onTarget.isIsometric (congrArg (fun φ => φ.onTarget.germ) e₁)
      (congrArg (fun φ => φ.onTarget.germ) e₂) φ.isFibrewise.2.1 ψ.isFibrewise.2.1
  · exact LineFamily.isFibrewise_of_union w'.left.isIsometric w'.right.isIsometric
      w.left.isIsometric w.right.isIsometric w'.isUnion.2.2 w.isUnion.2.2 χ.isIsometric k₁ k₂
      φ.isFibrewise.2.2 ψ.isFibrewise.2.2
  · obtain ⟨x | x, e⟩ := w'.isUnion.2.2.2 y
    exacts [.inl ⟨x, e⟩, .inr ⟨x, e⟩]

/-- **Disjoint union commutes with composition**: if two pairs of bordisms have disjoint unions that
agree on the objects in the middle, then the composite of these is the disjoint union of the
composites in exactly one way. -/
theorem Gluing.existsUnique_union {A₀ A₁ A₂ C₀ C₁ C₂ D₀ D₁ D₂ : LineObject.Over I X S}
    {B₁ : Over A₀ A₁} {B₂ : Over A₁ A₂} {B : Over A₀ A₂} {B₁' : Over C₀ C₁} {B₂' : Over C₁ C₂}
    {B' : Over C₀ C₂} {D₁' : Over D₀ D₁} {D₂' : Over D₁ D₂} {D : Over D₀ D₂} (g : Gluing B₁ B₂ B)
    (g' : Gluing B₁' B₂' B') (k : Gluing D₁' D₂' D) (w₁ : Union B₁ B₁' D₁') (w₂ : Union B₂ B₂' D₂')
    (h : w₁.left.onTarget = w₂.left.onSource) (h' : w₁.right.onTarget = w₂.right.onSource) :
    ∃! w : Union B B' D, (w.left.onFamily.comp g.first = k.first.comp w₁.left.onFamily ∧
      w.left.onFamily.comp g.second = k.second.comp w₂.left.onFamily) ∧
      w.right.onFamily.comp g'.first = k.first.comp w₁.right.onFamily ∧
      w.right.onFamily.comp g'.second = k.second.comp w₂.right.onFamily := by
  obtain ⟨φ, hφ, hu⟩ := g.isGluing.existsUnique_comp k.isGluing w₁.left w₂.left h
  obtain ⟨ψ, hψ, hu'⟩ := g'.isGluing.existsUnique_comp k.isGluing w₁.right w₂.right h'
  obtain ⟨h₀, -, h₁⟩ := g.isGluing.onObjects k.isGluing hφ.1 hφ.2
  obtain ⟨h₀', -, h₁'⟩ := g'.isGluing.onObjects k.isGluing hψ.1 hψ.2
  have key {K L M N : Supermanifold.{0}} {A : Set K.space} {B : Set L.space} {C : Set M.space}
      {D : Set N.space} {φ : Germ B D} {g : Germ A B} {k : Germ C D} {b : Germ A C}
      (e : φ.comp g = k.comp b) (x) : φ.toFun (g.toFun x) = k.toFun (b.toFun x) := by
    rw [← Germ.toFun_comp, e, Germ.toFun_comp]
  refine ⟨⟨φ, ψ, ⟨h₀ ▸ h₀' ▸ w₁.isUnion.1, h₁ ▸ h₁' ▸ w₂.isUnion.2.1, ?_⟩, ?_, ?_⟩, ⟨hφ, hψ⟩,
    fun w hw => Union.ext (hu _ hw.1) (hu' _ hw.2)⟩
  · exact bijective_sumElim_of_glued (w₁.isUnion.preimage_outgoing.symm ▸ g.isGluing.2.2)
      (w₁.isUnion.symm.preimage_outgoing.symm ▸ g'.isGluing.2.2) k.isGluing.2.2 w₁.isUnion.2.2
      w₂.isUnion.2.2 (key hφ.1) (key hφ.2) (key hψ.1) (key hψ.2)
  · exact Germ.isOver_of_cover g.isGluing.1.1 g.isGluing.1.2 g.isGluing.cover g.isOver_first
      g.isOver_second (hφ.1 ▸ k.isOver_first.comp w₁.isOver_left)
        (hφ.2 ▸ k.isOver_second.comp w₂.isOver_left)
  · exact Germ.isOver_of_cover g'.isGluing.1.1 g'.isGluing.1.2 g'.isGluing.cover g'.isOver_first
      g'.isOver_second (hψ.1 ▸ k.isOver_first.comp w₁.isOver_right)
        (hψ.2 ▸ k.isOver_second.comp w₂.isOver_right)

end LineBordism.Over

end Supermanifold

end
