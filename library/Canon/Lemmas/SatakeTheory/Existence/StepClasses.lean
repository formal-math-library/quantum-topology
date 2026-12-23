import Canon.Lemmas.SatakeTheory.Existence.Exchange.Operations
import Canon.Lemmas.SatakeTheory.Existence.FullTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor
import Canon.Lemmas.SatakeTheory.Existence.StepMaps

/-!
# Classes of tuples over steps

A class of objects that contains the tuples of its objects contains an object over some steps as
soon as it contains its members at the single steps; so it contains pairs and triples.

## Main results

* `SatakeTheory.IsTupleClass.of_steps`: objects over steps.
* `SatakeTheory.IsTupleClass.pair`, `SatakeTheory.IsTupleClass.triple`: pairs and triples.
-/

universe w v₂ u₂

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.IsTupleClass

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {𝒬 : ObjectProperty 𝒳} (h𝒬 : IsTupleClass P 𝒬) {T : 𝒳}

include h𝒬

/-- **Objects over steps** are in the class when their members are. -/
theorem of_steps {p : ℕ} (hT : P.obj T = steps p) (h : ∀ i : Fin p, ∃ (U : 𝒳) (π : T ⟶ U),
    P.IsStronglyCocartesian (singleStep i) π ∧ 𝒬 U) : 𝒬 T := by
  choose U π hπ hU using h
  have e (i : Fin p) : singleStep.{w} i = positionMap (steps p) i := selectSteps_eq_positionMap _
  exact h𝒬.tuple hT (fun i => e i ▸ hπ i) hU

/-- The class contains the pairs of its objects. -/
theorem pair {U V : 𝒳} {a : T ⟶ U} {b : T ⟶ V} (ha : P.IsStronglyCocartesian (firstSteps 1) a)
    (hb : P.IsStronglyCocartesian (lastSteps 1) b) (hU : 𝒬 U) (hV : 𝒬 V) : 𝒬 T := by
  have e (g : Fin 1 ↪ Fin 2) : selectSteps.{w} g = singleStep (g 0) :=
    congrArg selectSteps (Function.Embedding.ext fun i => congrArg g (Subsingleton.elim i 0))
  have hT := IsHomLift.domain_eq P (firstSteps 1) a
  rw [firstSteps, e] at ha
  rw [lastSteps, e] at hb
  exact h𝒬.of_steps hT (Fin.forall_fin_two.2 ⟨⟨U, a, ha, hU⟩, V, b, hb, hV⟩)

/-- The class contains an object over three steps when it contains the pairs of its first and its
last two members. -/
theorem triple (hP : HasImages P) {D E : 𝒳} {a : T ⟶ D} {b : T ⟶ E}
    (ha : P.IsStronglyCocartesian (firstSteps 2) a) (hb : P.IsStronglyCocartesian (lastSteps 2) b)
    (hD : 𝒬 D) (hE : 𝒬 E) : 𝒬 T := by
  refine h𝒬.of_steps (IsHomLift.domain_eq P (firstSteps 2) a) fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨V, β, hβ⟩ := hP (singleStep (1 : Fin 2)) E (IsHomLift.codomain_eq P (lastSteps 2) b)
    exact ⟨V, b ≫ β, isStronglyCocartesian_comp hb hβ
      (selectSteps_singleStep (Fin.succEmb 2) 1).symm, h𝒬.image hβ hE⟩
  | cast i =>
    obtain ⟨U, α, hα⟩ := hP (singleStep i) D (IsHomLift.codomain_eq P (firstSteps 2) a)
    exact ⟨U, a ≫ α, isStronglyCocartesian_comp ha hα
      (selectSteps_singleStep Fin.castSuccEmb i).symm, h𝒬.image hα hD⟩

end SatakeTheory.IsTupleClass

end
