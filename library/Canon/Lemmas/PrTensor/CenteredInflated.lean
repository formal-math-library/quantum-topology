/-
The regular bimodule category of the representations of the Klein four-group has no centered
structure between its two central structures.
-/
import Canon.Lemmas.PrTensor.HalfBraidingTwist
import Canon.Lemmas.PrTensor.InflatedCentral
import Canon.Lemmas.PrTensor.InflatedRigidity
import Canon.PrTensor.Centered

/-!
# No centered structure between two central structures with different half-braidings

The representations of the Klein four-group are a central algebra over the representations of the
group of signs in two ways, `inflFlipCentralAlg k` and `inflKleinCentralAlg k`, with the same
central objects and different half-braidings.

* `PrTensorLemmas.not_exists_toBimodCatB_eq_regular`: the representations of the Klein four-group,
  as a bimodule category over themselves, have no centered structure from the second to the first.
  The half-braidings of either one satisfy all conditions on a centered structure but one: those of
  the first fail the compatibility with the left action, those of the second the compatibility with
  the right action.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

universe u

variable (k : Type u) [Field k] [NeZero (2 : k)]

/-- The representations of the Klein four-group, as a bimodule category over themselves, have no
centered structure between the central algebras `inflKleinCentralAlg k` and
`inflFlipCentralAlg k`: it would identify their half-braidings. -/
theorem not_exists_toBimodCatB_eq_regular :
    ¬ ∃ M : CenteredBimod (inflKleinCentralAlg k) (inflFlipCentralAlg k),
      M.toBimodCatB = BimodCatB.regular (repBrTensCat k (ℤˣ × ℤˣ)).toTensCat := by
  rintro ⟨⟨M, e, hnat, hleft, hright, htensor⟩, hM⟩
  dsimp only at hM
  subst hM
  let x : Action (ModuleCat.{u} k) ℤˣ := 𝟙_ _
  let y := charRep ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ))
  refine inflFlipHalfBraiding_β_hom_ne k x y (Iso.refl _) (Iso.refl _) ?_
  let X : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ) := (inflSnd k).obj x ⊗ (inflSnd k).obj y
  let f (m : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) : X ⊗ m ≅ m ⊗ X := e (x, y) m
  have hf {m m' : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)} (g : m ⟶ m') :
      (X ◁ g) ≫ (f m').hom = (f m).hom ≫ (g ▷ X) := by
    have key : ∀ a b : X ⟶ X, a = 𝟙 X → b = 𝟙 X →
        (a ⊗ₘ g) ≫ (f m').hom = (f m).hom ≫ (g ⊗ₘ b) →
          (X ◁ g) ≫ (f m').hom = (f m).hom ≫ (g ▷ X) := by
      rintro _ _ rfl rfl h
      simpa using h
    exact key _ _ (congrArg Center.Hom.f ((inflKleinFunctor k).map_id (x, y)))
      (congrArg Center.Hom.f ((inflFlipFunctor k).map_id (x, y))) (hnat (𝟙 (x, y)) g)
  let t := (ρ_ X).inv ≫ (f (𝟙_ _)).hom ≫ (λ_ X).hom
  let c := charRep (kleinChar₁ k)
  have h1 : (f c).hom = ((inflKleinHalfBraiding k x y).β c).hom ≫ (c ◁ t) :=
    eq_halfBraiding_comp_whiskerLeft ⟨X, inflKleinHalfBraiding k x y⟩ (fun m => (f m).hom) hf
      (fun c m => hleft (x, y) c m) c
  have h2 : (f c).hom = (t ▷ c) ≫ ((inflFlipHalfBraiding k x y).β c).hom :=
    eq_whiskerRight_comp_halfBraiding ⟨X, inflFlipHalfBraiding k x y⟩ (fun m => (f m).hom) hf
      (fun c m => hright (x, y) c m) c
  rw [← cancel_mono (c ◁ t), ← h1, h2, inflFlipHalfBraiding_β_hom_eq_braiding]
  exact (BraidedCategory.braiding_naturality_left t c).symm

end PrTensorLemmas
