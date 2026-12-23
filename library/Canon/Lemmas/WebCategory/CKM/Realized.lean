/-
A realization of the exterior algebra model is a full and faithful functor.
-/
import Canon.Lemmas.WebCategory.CKM.Faithful
import Canon.Lemmas.WebCategory.CKM.FullWords
import Canon.Lemmas.WebCategory.StrandRealization

/-!
# Realizations of the exterior algebra model

A realization of the exterior algebra model by representations gives a faithful functor from the
spider, and a full one when the algebra has elements that act on the coordinates of the powers of
`1⁺` as the torus ratios and the raising and lowering operators.

* `Skein.CKM.range_wordStates`: the words are all the states of a power of `1⁺`.
* `Skein.CKM.wordEquiv`: the coordinates of a power of `1⁺` as words.
* `Skein.CKM.faithful_of_realization`, `full_of_realization`.
-/

universe u w

open CategoryTheory MonoidalCategory Skein Skein.PlanarWebSignature Skein.PlanarWebCategory
open PresentedBicategory QuantumGroup QuantumSchurWeyl HeckeAlgebraB

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] {v : Kˣ}

/-- The combinations of words are the combinations of states of a power of `1⁺`. -/
theorem range_wordStates (hn : 1 < n) (a : ℕ) :
    LinearMap.range (wordStates K (m := a) (n := n)) =
      Finsupp.supported K K ((model n v).states (ones hn a)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact (wordEmbedding v hn a w).2
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨f, rfl⟩ := exists_wordState v hn hs
    exact ⟨TensorRep.bas f, wordStates_bas f⟩

variable {A : Type w} [Ring A] [Bialgebra K A] (R : StrandRealization (model n v) A)

/-- The coordinates of a power of `1⁺` as combinations of words. -/
noncomputable def wordEquiv (hn : 1 < n) (a : ℕ) :
    (tensorWord R.obj (ones hn a)).V ≃ₗ[K] ((Fin a → Fin n) →₀ K) :=
  LinearEquiv.ofInjective _ (R.wordCoord_injective _) ≪≫ₗ
    LinearEquiv.ofEq _ _ ((R.range_wordCoord _).trans (range_wordStates hn a).symm) ≪≫ₗ
      (LinearEquiv.ofInjective _ wordStates_injective).symm

/-- The states of the words of a vector are its coordinates. -/
theorem wordStates_wordEquiv (hn : 1 < n) (a : ℕ) (w : (tensorWord R.obj (ones hn a)).V) :
    wordStates K (wordEquiv R hn a w) = R.wordCoord _ w := by
  simp only [wordEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.ofInjective_symm_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]

variable (hv : ∀ i : ℤ, v ^ i = 1 → i = 0)
  (hpiece : ∀ p : (signature n).Piece, ∃ φ : tensorWord R.obj p.dom ⟶ tensorWord R.obj p.cod,
    R.Realizes (layer K [] p []) φ)
  (hrel : ∀ {x y : List (signature n).Colour} {m : (signature n).Diagram K},
    m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations n v)) () x y →
    ∀ w ∈ Finsupp.supported K K ((model n v).states x), stateOp (model n v).loc m w = 0)

include hv in
/-- A realization is faithful on the spider. -/
theorem faithful_of_realization (hn : 1 < n) :
    (StrandRealization.functor hpiece hrel).Faithful := by
  have := StrandRealization.functor_additive hpiece hrel
  refine ⟨fun {X Y} f g h => ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_modelHom_eq_zero v hn hv (isSMulRegular_qInt v hv) _
    (LinearMap.ext fun w => ?_)
  obtain ⟨m, hm, e⟩ := Hom₂.exists_mk (f - g)
  rw [e]
  obtain ⟨z, hz⟩ : w.1 ∈ LinearMap.range (R.wordCoord X.word) := by
    rw [R.range_wordCoord]; exact w.2
  have h1 := StrandRealization.realizes_map hpiece hrel hm z
  have h2 : (StrandRealization.functor hpiece hrel).map
      (PlanarWebCategory.homMk (s := X) (t := Y) m hm) = 0 :=
    (congrArg _ e.symm).trans (by rw [Functor.map_sub, h, sub_self])
  rw [h2] at h1
  change modelOp v m w.1 = 0
  rw [← hz, modelOp]
  exact h1.symm.trans (map_zero _)

include hv in
/-- A realization is full when the algebra acts on the powers of `1⁺` as quantum `sl_n`. -/
theorem full_of_realization [MonoidalPreadditive (Hopf.FDRep K A)]
    [MonoidalLinear K (Hopf.FDRep K A)] (hn : 1 < n)
    (actK actE actF : ∀ a b : Fin n, (b : ℕ) = a + 1 → A)
    (hK : ∀ a b hab m w, wordEquiv R hn m ((tensorWord R.obj (ones hn m)).ρ (actK a b hab) w) =
      diagonal (fun g => (v : K) ^ ((letterCount g a : ℤ) - letterCount g b))
        (wordEquiv R hn m w))
    (hE : ∀ a b hab m w, wordEquiv R hn m ((tensorWord R.obj (ones hn m)).ρ (actE a b hab) w) =
      raise (v : K) a b (wordEquiv R hn m w))
    (hF : ∀ a b hab m w, wordEquiv R hn m ((tensorWord R.obj (ones hn m)).ρ (actF a b hab) w) =
      lower (v : K) a b (wordEquiv R hn m w)) :
    (StrandRealization.functor hpiece hrel).Full := by
  have := StrandRealization.functor_additive hpiece hrel
  have := StrandRealization.functor_linear hpiece hrel
  let _ := StrandRealization.functorMonoidal hpiece hrel
  refine full_of_words v hn hv (isSMulRegular_qInt v hv) _ (wordEquiv R hn) (fun a f w => ?_)
    actK actE actF hK hE hF
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  refine (wordStates_wordEquiv R hn a _).trans ?_
  refine (StrandRealization.realizes_map hpiece hrel hm w).trans ?_
  rw [← wordStates_wordEquiv R hn a w]
  rfl

end Skein.CKM
