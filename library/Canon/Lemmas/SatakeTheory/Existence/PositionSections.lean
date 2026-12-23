import Canon.Lemmas.LanglandsTheory.Family.PositionRegions
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.SummandClasses

/-!
# Sections over a tuple as families of sections at its positions

If sections at each position of a tuple descend along some map, the homotopy category of the
coCartesian sections over the tuple is, by restriction along these maps, the product of those of
the sections on their sources.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main results

* `SatakeTheory.isEquivalence_pi'_positions`
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral (constantChain vertexBase)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}
  {I : Type} {r : I → Fin (π.obj (σ₀.obj 0)).card}

/-- **Sections over a tuple are families of sections at its positions**, on homotopy
categories. -/
theorem isEquivalence_pi'_positions [InnerFibration p] (hr : Function.Bijective r)
    {C : I → SSet.{w}}
    {g : ∀ i, C i ⟶ (positionRegion ω σ₀ fun _ : PUnit.{1} => r i : SSet.{w})}
    (h : ∀ i, Descends p ((positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι ≫ vertexBase ω β σ₀)
      (g i)) {k : ∀ i, C i ⟶ partPoints ω (constantChain σ₀ 0)}
    (hk : ∀ i, g i ≫ (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι = k i)
    {u : ∀ i, C i ⟶ B ⊗ NFin.{w}} (hu : ∀ i, k i ≫ vertexBase ω β σ₀ = u i) :
    (Functor.pi' fun i =>
      mapHomotopyCategory ((truncation 2).map (restriction p (k i) (hu i)))).IsEquivalence := by
  obtain rfl : (fun i => g i ≫ (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι) = k := funext hk
  obtain rfl : (fun i => (g i ≫ (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι) ≫
    vertexBase ω β σ₀) = u := funext hu
  have hA := Sections.isEquivalence_pi'_restriction (q := p) (u := vertexBase ω β σ₀)
    (fun i => (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι) (fun d => ?_)
  · let A := fun i => mapHomotopyCategory ((truncation 2).map
      (restriction p (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι
        (rfl : _ ≫ vertexBase ω β σ₀ = _)))
    let G := fun i => mapHomotopyCategory ((truncation 2).map (restriction p (g i)
      (rfl : g i ≫ (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι ≫ vertexBase ω β σ₀ = _)))
    have : ∀ i, (G i).IsEquivalence := fun i =>
      isEquivalence_hoFunctor_map ((descends_iff_isEquivalence rfl).1 (h i))
    have e : Functor.pi' A ⋙ Functor.pi G = Functor.pi' fun i => mapHomotopyCategory
        ((truncation 2).map (restriction p (g i ≫ (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι)
          (rfl : _ ≫ vertexBase ω β σ₀ = _))) := by
      refine Functor.pi_ext _ _ fun i => ?_
      have := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp
        (restriction p (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι
          (rfl : _ ≫ vertexBase ω β σ₀ = _)) (restriction p (g i) rfl))
      rw [restriction_comp] at this
      exact this.symm
    have : (Functor.pi' A).IsEquivalence := hA
    exact e ▸ (inferInstance : (Functor.pi' A ⋙ Functor.pi G).IsEquivalence)
  · refine ⟨?_, fun z => ?_⟩
    · rintro ⟨⟨i⟩, x⟩ ⟨⟨i'⟩, x'⟩ hx
      obtain ⟨_, y, hy⟩ := exists_toRegion_eq x
      obtain ⟨_, y', hy'⟩ := exists_toRegion_eq x'
      obtain rfl : i = i' := hr.1 (eq_of_toRegion_eq (e := r) (j := i) (j' := i')
        ((congrArg Subtype.val hy).trans (hx.trans (congrArg Subtype.val hy').symm)))
      exact congrArg (Sigma.mk _) (Subtype.ext hx)
    · obtain ⟨⟨⟨a⟩, x⟩, rfl⟩ := Sections.toParts_bijective ω σ₀ d |>.2 z
      obtain ⟨i, rfl⟩ := hr.2 a
      exact ⟨⟨⟨i⟩, (toRegion ω σ₀ (fun _ : PUnit.{1} => r i) ⟨⟩).app d x⟩, rfl⟩

end SatakeTheory

end
