import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.SatakeTheory.GivenTransport.Spaces

/-!
# Families of universal edges from sections along spaces

Over an operator with one output a universal transformation of sections along a space, from the
tuple of the values at the inputs to the value at the output, gives a family of universal edges of
modules between these values.

## Main results

* `SatakeTheory.exists_family_of_spaces`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionPoints)

noncomputable section

namespace SatakeTheory

section Cast

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {B E W K : SSet.{u}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u}}

/-- Sections over a tuple, read over another name of the tuple. -/
theorem exists_cast_vertexSections {σ₀ σ₁ : ComposableArrows O 0} (h : σ₀ = σ₁)
    (a : K ⟶ (vertexSections ω β p σ₀ : SSet.{u})) :
    ∃ a' : K ⟶ (vertexSections ω β p σ₁ : SSet.{u}),
      a' ≫ toFamily ω β p σ₁ = a ≫ toFamily ω β p σ₀ ∧
      ∀ {r₀ : Fin (π.obj (σ₀.obj 0)).card} {r₁ : Fin (π.obj (σ₁.obj 0)).card} (_ : r₀ ≍ r₁)
        {X : SSet.{u}} {s : X ⟶ B} {j₀ : positionPoints ω σ₀ r₀ ⟶ X}
        {j₁ : positionPoints ω σ₁ r₁ ⟶ X} (_ : j₀ ≍ j₁) (h₀ : j₀ ≫ s = pullback.snd _ _ ≫ β)
        (h₁ : j₁ ≫ s = pullback.snd _ _ ≫ β)
        (V : K ⟶ (underlying (coCartesianSectionsProj p (s ▷ NFin.{u})) : SSet.{u})),
        a ≫ valueAt ω β p σ₀ r₀ = V ≫ positionSections p j₀ h₀ →
          a' ≫ valueAt ω β p σ₁ r₁ = V ≫ positionSections p j₁ h₁ := by
  subst h
  refine ⟨a, rfl, ?_⟩
  rintro r₀ r₁ ⟨⟩ X s j₀ j₁ ⟨⟩ h₀ h₁ V h
  exact h

end Cast

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W K : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {Y Z : O} {f : Y ⟶ Z}

/-- **A family of universal edges** over an operator with one output, from a universal
transformation of sections along a space. -/
theorem exists_family_of_spaces (hW : leftFibrations (lift ω β)) {c : Fin (π.obj Z).card}
    (hc : ∀ c', c' = c) {r : ℕ}
    (hr : (startPart (π := π) (σ := ComposableArrows.mk₁ f) c).leaves.card = r)
    {i₀ : Fin r → Fin (π.obj Y).card} (hi₀ : StrictMono i₀)
    (f' : ∀ i, startPart (σ := ComposableArrows.mk₁ f) c ⟶ inputPart (i₀ i))
    {a' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (v : ∀ i, PositionValue a' (i₀ i))
    {b' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Z) : SSet.{u + 1})}
    (n : PositionValue b' c)
    (hn : MarkedPair.Descends (moduleFamilyProj k) (lift n.base (SSet.const (NFin.pt 1))) n.map)
    {T : SSet.{u + 1}} {t : T ⟶ DGAlgebra k}
    {J : partSpace ω (startPart (σ := ComposableArrows.mk₁ f) c) ⟶ T}
    (hJ : J ≫ t = partSpace.base ω β _)
    (hJd : MarkedPair.Descends (moduleFamilyProj k) (lift t (SSet.const (NFin.pt 1))) J)
    {g : ∀ i, T ⟶ (v i).space} (hg : ∀ i, g i ≫ (v i).base = t)
    (hgv : ∀ i, IsTransportedMap β (f' i) (v i).base (J ≫ g i) (v i).map)
    {g' : T ⟶ n.space} (hg' : g' ≫ n.base = t)
    (hgn : IsTransportedMap β (pushHom (σ := ComposableArrows.mk₁ f) c) n.base (J ≫ g') n.map)
    {x : K ⟶ sectionsOn (moduleFamilyProj k) t}
    {pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) t)}
    {u : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) t}
    (hu : IsUniversalTransformation (fun i => ((v i).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (g i) (hg i))
      (n.sections ≫ (underlying _).ι) g' hg' x pr u) :
    ∃ F : K ⊗ Δ[1] ⟶ correspondenceFamily ω β (moduleFamilyProj k),
      F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
        snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
      ι₀ ≫ F = a' ≫ toFamily _ _ _ _ ∧ ι₁ ≫ F = b' ≫ toFamily _ _ _ _ ∧
      ∀ l : K _⦋0⦌, IsUniversalEdge ω β (moduleFamilyProj k)
        (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨a₁, ha₁, hva⟩ := exists_cast_vertexSections (σ₀ := ComposableArrows.mk₀ Y)
    (σ₁ := startTuple (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl) a'
  obtain ⟨b₁, hb₁, hvb⟩ := exists_cast_vertexSections (σ₀ := ComposableArrows.mk₀ Z)
    (σ₁ := endTuple (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl) b'
  let v' : ∀ i, PositionValue a₁ (i₀ i) := fun i =>
    ⟨(v i).space, (v i).base, (v i).map, (v i).map_base, (v i).sections,
      hva HEq.rfl HEq.rfl (v i).map_base _ _ (v i).valueAt_eq⟩
  let n' : PositionValue b₁ c := ⟨n.space, n.base, n.map, n.map_base, n.sections,
    hvb HEq.rfl HEq.rfl n.map_base _ _ n.valueAt_eq⟩
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hj := isJoinedAt_of_spaces hq hr hi₀ f' v' n' hn hJ hJd hg hgv hg' hgn hu
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ :=
    exists_family_of_isJoinedAt (a := a₁) (b := b₁) hW hq fun c' => (hc c').symm ▸ hj
  exact ⟨F, hF, hF₀.trans ha₁, hF₁.trans hb₁, hFu⟩

end SatakeTheory

end
