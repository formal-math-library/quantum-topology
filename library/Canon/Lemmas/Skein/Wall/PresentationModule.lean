/-
From a function on the classes of stated tangles to a linear map on the stated skein module,
when the relations are known only on representatives in good position.
-/
import Canon.Lemmas.Skein.StatedEmbedding

/-!
# Presentation of the stated skein module by tangles in good position

Let `P` be a property of stated tangles of a surface `S` (in the application: transversality to a
wall curve) such that every isotopy class has a representative with `P`.  Let `Φ` be a function
on stated tangles with values in an `R`-module `N` whose values on the tangles with `P` depend
only on the isotopy class, that is, which agrees there with a function `Ψ` on classes.  Suppose
that every picture of a defining relation of the stated skein module (skein triple, trivial
loop, trivial arcs, exchange of states) is isotopic, member by member, to a picture of a special
kind whose members have `P`, and that `Φ` satisfies the relation on the special pictures.  Then
there is exactly one linear map from the stated skein module to `N` which sends the class of
every tangle with `P` to its value under `Φ`.

No topology is used: the proof is the universal property `Skein.StatedSkein.exists_lift` and the
fact that the classes of stated tangles span (`Skein.StatedSkein.linearMap_ext`).

## Main statements

* `Skein.StatedSkein.exists_rep_of_existsUnique`: a criterion for the existence of
  representatives, from a uniqueness statement for functions on classes with values in `Bool`.
* `Skein.StatedSkein.existsUnique_linearMap_of_class_fun`: the presentation.
-/

open scoped Manifold ContDiff

namespace Skein.StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- If a function on the isotopy classes of stated tangles with values in `Bool` is determined
by the requirement that it is `true` on the classes of the tangles with the property `P`, then
every class has a representative with `P`. -/
theorem exists_rep_of_existsUnique {P : StatedSurfaceTangle I S → Prop}
    (h : ∃! Ψ : StatedTangle.Class I (I.boundary S) ℤˣ → Bool,
      ∀ T : StatedSurfaceTangle I S, P T → Ψ (Quot.mk _ T) = true)
    (T : StatedSurfaceTangle I S) :
    ∃ T' : StatedSurfaceTangle I S, P T' ∧
      (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = Quot.mk _ T' := by
  classical
  by_contra hT
  have hT' : ∀ T' : StatedSurfaceTangle I S, P T' →
      (Quot.mk _ T' : StatedTangle.Class I (I.boundary S) ℤˣ) ≠ Quot.mk _ T :=
    fun T' hP he => hT ⟨T', hP, he.symm⟩
  let Ψ₁ : StatedTangle.Class I (I.boundary S) ℤˣ → Bool := fun _ => true
  let Ψ₂ : StatedTangle.Class I (I.boundary S) ℤˣ → Bool := fun q => decide (q ≠ Quot.mk _ T)
  have h1 : ∀ T' : StatedSurfaceTangle I S, P T' → Ψ₁ (Quot.mk _ T') = true := fun _ _ => rfl
  have h2 : ∀ T' : StatedSurfaceTangle I S, P T' → Ψ₂ (Quot.mk _ T') = true :=
    fun T' hP => decide_eq_true (hT' T' hP)
  have h3 : Ψ₁ (Quot.mk _ T) = Ψ₂ (Quot.mk _ T) := congrFun (h.unique h1 h2) (Quot.mk _ T)
  have h4 : Ψ₂ (Quot.mk _ T) = false := decide_eq_false (not_not.2 rfl)
  rw [h4] at h3
  exact Bool.noConfusion h3

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- **Presentation of the stated skein module by tangles in good position.**  Let `P` be a
property of stated tangles such that every isotopy class has a representative with `P`, and let
`Φ` be a function on stated tangles with values in the `R`-module `N` which agrees on the tangles
with `P` with a function `Ψ` of their classes.  Let `Q₁, …, Q₅` be properties of triples and
pairs of stated tangles (the special pictures) such that

* every skein triple, union with a trivial loop, union with a trivial arc with states `+`, `-`,
  union with a trivial arc with equal states, and exchange of states is isotopic, member by
  member, to a special picture of the same kind whose members have `P`, and
* `Φ` satisfies the five defining relations of the stated skein module on the special pictures
  whose members have `P`.

Then there is exactly one `R`-linear map from the stated skein module to `N` which sends the
class of every stated tangle with `P` to its value under `Φ`. -/
theorem existsUnique_linearMap_of_class_fun {N : Type*} [AddCommGroup N] [Module R N]
    {P : StatedSurfaceTangle I S → Prop}
    {Q₁ : StatedSurfaceTangle I S → StatedSurfaceTangle I S → StatedSurfaceTangle I S → Prop}
    {Q₂ Q₃ Q₄ : StatedSurfaceTangle I S → StatedSurfaceTangle I S → Prop}
    {Q₅ : StatedSurfaceTangle I S → StatedSurfaceTangle I S → StatedSurfaceTangle I S → Prop}
    (Φ : StatedSurfaceTangle I S → N)
    (Ψ : StatedTangle.Class I (I.boundary S) ℤˣ → N)
    (hΨ : ∀ T : StatedSurfaceTangle I S, P T → Ψ (Quot.mk _ T) = Φ T)
    (hrep : ∀ T : StatedSurfaceTangle I S, ∃ T' : StatedSurfaceTangle I S, P T' ∧
      (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = Quot.mk _ T')
    (G₁ : ∀ Tp TA TB : StatedSurfaceTangle I S, StatedTangle.IsSkeinTriple o Tp TA TB →
      ∃ Tp' TA' TB' : StatedSurfaceTangle I S, Q₁ Tp' TA' TB' ∧
        Tp.IsotopicB Tp' ∧ TA.IsotopicB TA' ∧ TB.IsotopicB TB' ∧ P Tp' ∧ P TA' ∧ P TB')
    (G₂ : ∀ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialLoopUnion o T T' →
      ∃ T₁ T₁' : StatedSurfaceTangle I S, Q₂ T₁ T₁' ∧
        T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧ P T₁ ∧ P T₁')
    (G₃ : ∀ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialArcUnion o 1 (-1) T T' →
      ∃ T₁ T₁' : StatedSurfaceTangle I S, Q₃ T₁ T₁' ∧
        T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧ P T₁ ∧ P T₁')
    (G₄ : ∀ T T' : StatedSurfaceTangle I S,
      StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
        StatedTangle.IsTrivialArcUnion o (-1) (-1) T T' →
      ∃ T₁ T₁' : StatedSurfaceTangle I S, Q₄ T₁ T₁' ∧
        T.IsotopicB T₁ ∧ T'.IsotopicB T₁' ∧ P T₁ ∧ P T₁')
    (G₅ : ∀ T₁ T₂ T₃ : StatedSurfaceTangle I S, StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ →
      ∃ T₁' T₂' T₃' : StatedSurfaceTangle I S, Q₅ T₁' T₂' T₃' ∧
        T₁.IsotopicB T₁' ∧ T₂.IsotopicB T₂' ∧ T₃.IsotopicB T₃' ∧ P T₁' ∧ P T₂' ∧ P T₃')
    (hskein : ∀ Tp TA TB : StatedSurfaceTangle I S, P Tp → P TA → P TB → Q₁ Tp TA TB →
      Φ Tp = ((r ^ 2 : Rˣ) : R) • Φ TA + (((r ^ 2)⁻¹ : Rˣ) : R) • Φ TB)
    (hloop : ∀ T T' : StatedSurfaceTangle I S, P T → P T' → Q₂ T T' →
      Φ T' = -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • Φ T))
    (harc : ∀ T T' : StatedSurfaceTangle I S, P T → P T' → Q₃ T T' →
      Φ T' = ((r⁻¹ : Rˣ) : R) • Φ T)
    (harc' : ∀ T T' : StatedSurfaceTangle I S, P T → P T' → Q₄ T T' → Φ T' = 0)
    (hexch : ∀ T₁ T₂ T₃ : StatedSurfaceTangle I S, P T₁ → P T₂ → P T₃ → Q₅ T₁ T₂ T₃ →
      Φ T₁ = ((r ^ 4 : Rˣ) : R) • Φ T₂ + ((r⁻¹ : Rˣ) : R) • Φ T₃) :
    ∃! θ : StatedSkein o R r →ₗ[R] N,
      ∀ T : StatedSurfaceTangle I S, P T → θ (StatedSkein.mk o R r T) = Φ T := by
  -- the value of `Ψ` on the class of a tangle isotopic to a tangle with `P`
  have hval : ∀ T T' : StatedSurfaceTangle I S, T.IsotopicB T' → P T' →
      Ψ (Quot.mk _ T) = Φ T' := fun T T' h hP => by
    rw [Quot.sound h, hΨ T' hP]
  obtain ⟨F, hF⟩ := exists_lift o R r (fun T : StatedSurfaceTangle I S => Ψ (Quot.mk _ T))
    (fun T T' h => by rw [Quot.sound h])
    (fun Tp TA TB h => by
      obtain ⟨Tp', TA', TB', hQ, h1, h2, h3, p1, p2, p3⟩ := G₁ Tp TA TB h
      rw [hval Tp Tp' h1 p1, hval TA TA' h2 p2, hval TB TB' h3 p3]
      exact hskein Tp' TA' TB' p1 p2 p3 hQ)
    (fun T T' h => by
      obtain ⟨T₁, T₁', hQ, h1, h2, p1, p2⟩ := G₂ T T' h
      rw [hval T T₁ h1 p1, hval T' T₁' h2 p2]
      exact hloop T₁ T₁' p1 p2 hQ)
    (fun T T' h => by
      obtain ⟨T₁, T₁', hQ, h1, h2, p1, p2⟩ := G₃ T T' h
      rw [hval T T₁ h1 p1, hval T' T₁' h2 p2]
      exact harc T₁ T₁' p1 p2 hQ)
    (fun T T' h => by
      obtain ⟨T₁, T₁', hQ, -, h2, p1, p2⟩ := G₄ T T' h
      rw [hval T' T₁' h2 p2]
      exact harc' T₁ T₁' p1 p2 hQ)
    (fun T₁ T₂ T₃ h => by
      obtain ⟨T₁', T₂', T₃', hQ, h1, h2, h3, p1, p2, p3⟩ := G₅ T₁ T₂ T₃ h
      rw [hval T₁ T₁' h1 p1, hval T₂ T₂' h2 p2, hval T₃ T₃' h3 p3]
      exact hexch T₁' T₂' T₃' p1 p2 p3 hQ)
  refine ⟨F, fun T hT => (hF T).trans (hΨ T hT), fun F' hF' => ?_⟩
  refine linearMap_ext o R r fun T => ?_
  obtain ⟨T', hP, he⟩ := hrep T
  have hmk : StatedSkein.mk o R r T = StatedSkein.mk o R r T' := by
    unfold StatedSkein.mk
    rw [he]
  rw [hmk, hF' T' hP, hF T', hΨ T' hP]

end Skein.StatedSkein
