import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColourTransport
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TransportFamilies

/-!
# Families carried along maps

For a family over the nerve of a category with transports, a family of objects over the start of a
map is carried to the families over its end that are its transports: they are unique up to natural
equivalence, compose, and are preserved by maps of families that keep coCartesian edges.

## Main definitions and results

* `SatakeTheory.Carries p f a b`: `a` is carried to `b` along `f`.
* `SatakeTheory.Carries.comp`, `SatakeTheory.Carries.right_of_comp`, `SatakeTheory.Carries.unique`
* `SatakeTheory.Carries.colourMap`
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {C : Type max u v} [Category.{v} C] {A K : SSet.{max u v}} {p : A ⟶ nerve C} {x y z : C}

/-- The family `b` over the end of `f` consists of the transports of the family `a`. -/
def Carries (p : A ⟶ nerve C) (f : x ⟶ y) (a : K ⟶ (fibre p (nerveEquiv.symm x) : SSet))
    (b : K ⟶ (fibre p (nerveEquiv.symm y) : SSet)) : Prop :=
  ∃ h, IsTransport p (nerve.edgeMk f) a b h

theorem exists_carries (hp : IsCoCartesianFibration p) (f : x ⟶ y)
    (a : K ⟶ (fibre p (nerveEquiv.symm x) : SSet)) : ∃ b, Carries p f a b :=
  exists_isTransport hp _ a

/-- A functor associated to a map carries every family to its image. -/
theorem carries_comp {f : x ⟶ y} {F : (fibre p (nerveEquiv.symm x) : SSet) ⟶ fibre p _}
    (hF : IsAssociatedFunctor p (nerve.edgeMk f) F)
    (a : K ⟶ (fibre p (nerveEquiv.symm x) : SSet)) : Carries p f a (a ≫ F) := by
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := hF
  refine ⟨a ▷ Δ[1] ≫ h, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hp, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

namespace Carries

variable {f : x ⟶ y} {g : y ⟶ z} {a a' : K ⟶ (fibre p (nerveEquiv.symm x) : SSet)}
  {b b' : K ⟶ (fibre p (nerveEquiv.symm y) : SSet)}
  {c : K ⟶ (fibre p (nerveEquiv.symm z) : SSet)}

/-- Being carried composes. -/
theorem comp [InnerFibration p] (h : Carries p f a b) (h' : Carries p g b c) :
    Carries p (f ≫ g) a c := by
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  obtain ⟨τ, -, -, -, hτ⟩ := h.choose_spec.exists_comp inferInstance σ h'.choose_spec
  exact ⟨_, hτ⟩

/-- The end may be changed by a natural equivalence. -/
theorem of_target [InnerFibration p] (h : Carries p f a b) (e : AreNaturallyEquivalent b b') :
    Carries p f a b' :=
  h.choose_spec.exists_of_target inferInstance e

/-- The start may be changed by a natural equivalence. -/
theorem of_source [InnerFibration p] (h : Carries p f a b) (e : AreNaturallyEquivalent a' a) :
    Carries p f a' b :=
  h.choose_spec.exists_of_source inferInstance e

/-- Equivalent families are carried to each other along the identity. -/
theorem of_areNaturallyEquivalent [InnerFibration p] (e : AreNaturallyEquivalent a a') :
    Carries p (𝟙 x) a a' := by
  rw [Carries, nerve.edgeMk_id]
  exact exists_isTransport_id inferInstance e

/-- A family is carried to itself along the identity. -/
theorem id [InnerFibration p] (a : K ⟶ (fibre p (nerveEquiv.symm x) : SSet)) :
    Carries p (𝟙 x) a a := by
  have : Quasicategory (fibre p (nerveEquiv.symm x) : SSet) := quasicategory_fibre p _
  exact of_areNaturallyEquivalent (areNaturallyEquivalent_refl a)

/-- A family is carried to one family up to natural equivalence. -/
theorem unique (hp : IsCoCartesianFibration p) (h : Carries p f a b) (h' : Carries p f a b') :
    AreNaturallyEquivalent b b' :=
  h.choose_spec.areNaturallyEquivalent hp h'.choose_spec

/-- The second of two steps is determined by the first and the composite. -/
theorem right_of_comp (hp : IsCoCartesianFibration p) (h : Carries p f a b)
    (h' : Carries p (f ≫ g) a c) : Carries p g b c := by
  have := hp.1
  obtain ⟨c', hc⟩ := exists_carries hp g b
  exact hc.of_target ((h.comp hc).unique hp h')

/-- Restriction to a family of parameters. -/
theorem precomp (h : Carries p f a b) {L : SSet} (i : L ⟶ K) : Carries p f (i ≫ a) (i ≫ b) := by
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := h
  refine ⟨i ▷ Δ[1] ≫ h, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hp, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [ι₀_comp_assoc, h₀, Category.assoc]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

/-- Maps over the nerve that keep coCartesian edges keep what is carried. -/
theorem map {B : SSet.{max u v}} {q : B ⟶ nerve C} {S : A ⟶ B} (hS : S ≫ q = p)
    (hc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (S.app _ e)) (h : Carries p f a b) :
    Carries q f (a ≫ fibreMap S hS _) (b ≫ fibreMap S hS _) := by
  obtain ⟨h, ⟨hp, hk⟩, h₀, h₁⟩ := h
  refine ⟨h ≫ S, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hS, hp]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hc _ (hk k)
  · rw [← Category.assoc, h₀, Category.assoc, Category.assoc]
    exact a ≫= (Subcomplex.lift_ι _ _).symm
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
    exact b ≫= (Subcomplex.lift_ι _ _).symm

end Carries

end SatakeTheory
