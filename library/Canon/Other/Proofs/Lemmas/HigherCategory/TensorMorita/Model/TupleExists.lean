import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CanonicalTupling
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.PairingExists
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.MoritaSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleObject

/-!
# Diagrams with given collages at the points

Over a perfect field every finite family of collages of the Morita 3-category has a canonical
tupling, hence is the family of collages at the points of a diagram with canonical unit data, and
the diagram of strings satisfies the conditions of a Segal diagram.

## Main results

* `Canon.Tupling.exists_isCanonical`: canonical tuplings exist;
* `Canon.moritaCondition.exists_collage_proj`: diagrams with given collages at the points;
* `Canon.moritaStrings.isSegalDiagram`: the diagram of strings is a Segal diagram.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Deligne,
Catégories tannakiennes, Proposition 5.13; Lischka, Generalised 6j symbols over the category of
G-graded vector spaces, arXiv:2409.09055; Kong, Zheng, Semisimple and separable algebras in
multi-fusion categories, arXiv:1706.06904, Remark 2.9 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory

namespace Canon

variable {k : Type} [Field k] [PerfectField k]

open CollageSpan UnitVect

/-- Collages of the Morita 3-category have a canonical tupling with the given collages at the
single points. -/
theorem Tupling.exists_isCanonical {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}
    (hB : ∀ a, (B a).IsMoritaDiagram) :
    ∃ M : Tupling B, M.IsCanonical ∧ ∀ S a, S a = true → (∀ s, S s = true → s = a) →
      (M.span S).collage = B a := by
  have hs : ∀ S : Fin m → Bool, ∃ X : CollageSpan B S,
      (∀ hS : IsColourEmpty S, X = CollageSpan.trivial B hS) ∧
        (¬ IsColourEmpty S → X.IsComplete) ∧
          ∀ a, S a = true → (∀ s, S s = true → s = a) → X.collage = B a := fun S ↦ by
    by_cases hS : IsColourEmpty S
    · exact ⟨CollageSpan.trivial B hS, fun _ ↦ rfl, fun h ↦ absurd hS h,
        fun a ha _ ↦ Bool.noConfusion ((hS a).symm.trans ha)⟩
    · obtain ⟨X, hX, h⟩ := exists_isComplete hB S hS
      exact ⟨X, fun h' ↦ absurd h' hS, fun _ ↦ hX, h⟩
  choose span h₀ h₁ h₂ using hs
  have hp : ∀ {T U W : Fin m → Bool} (d : IsColourSum T U W),
      ∃ p : Pairing d (span T) (span U) (span W),
        (∀ hT : IsColourEmpty T, HEq p (emptyLeftPairing hT (span U)
          (fun i j h ↦ copower ((span U).collage.hom i j h)) (hT.sum U))) ∧
        (¬ IsColourEmpty T → ∀ hU : IsColourEmpty U, HEq p (emptyRightPairing hU (span T)
          (fun i j h ↦ rightCopower ((span T).collage.hom i j h)) (hU.sum T).symm)) :=
    fun {T U W} d ↦ by
      by_cases hT : IsColourEmpty T
      · obtain ⟨p, hp⟩ := exists_emptyLeft span d hT (h₀ T hT)
          fun i j h ↦ copower ((span U).collage.hom i j h)
        exact ⟨p, fun _ ↦ hp, fun h ↦ absurd hT h⟩
      by_cases hU : IsColourEmpty U
      · obtain ⟨p, hp⟩ := exists_emptyRight span d hU (h₀ U hU)
          fun i j h ↦ rightCopower ((span T).collage.hom i j h)
        exact ⟨p, fun h ↦ absurd h hT, fun _ _ ↦ hp⟩
      have hW : ¬ IsColourEmpty W := fun hW ↦ hT fun x ↦ (d.apply_eq_false (hW x)).1
      exact ⟨(exists_pairing d (h₁ T hT) (h₁ U hU) (h₁ W hW)).some, fun h ↦ absurd h hT,
        fun _ h ↦ absurd h hU⟩
  choose pairing h₃ h₄ using @hp
  exact ⟨⟨span, fun d ↦ pairing d⟩,
    ⟨h₀, fun d ↦ h₃ d, fun d hT hU ↦ h₄ d hT hU⟩, h₂⟩

/-- Every finite family of collages of the Morita 3-category is the family of collages at the
points of a diagram with canonical unit data. -/
theorem moritaCondition.exists_collage_proj {m : ℕ} {P : Type} [Preorder P]
    (B : Fin m → Collage k P) (hB : ∀ a, (B a).IsMoritaDiagram) :
    ∃ L : (moritaCondition k).Obj m P,
      ∀ i, L.1.collage ((SegalGamma.colour (SegalGamma.proj m i)).toFun (fullColour 1)) = B i := by
  obtain ⟨M, hM, h⟩ := Tupling.exists_isCanonical hB
  exact ⟨⟨M.level, hM.isMoritaLevel, hM.hasCanonicalUnits⟩,
    fun i ↦ h _ i ((SegalGamma.isSingleColour_proj m).apply_self i)
      fun s hs ↦ (SegalGamma.isSingleColour_proj m i s).1 hs⟩

variable (k) in
/-- The diagram of strings of the Morita 3-category is a Segal diagram. -/
theorem moritaStrings.isSegalDiagram : (moritaStrings k).IsSegalDiagram :=
  moritaStrings.isSegalDiagram_of_exists_tuple fun {m a} x ↦ by
    obtain ⟨L, hL⟩ := moritaCondition.exists_collage_proj
      (fun i ↦ ((x i).1 0).1.collage (fullColour 1)) fun i ↦ ((x i).1 0).2.1.isMoritaDiagram _
    exact ⟨LevelCondition.constString L,
      fun i ↦ moritaStrings.nonempty_restrPoint_iso L x i (hL i)⟩

end Canon

end
