import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.CrossCyclic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Respects

/-!
# Brundan's isomorphism

The map from `U(g)` respects all relations, hence Rouquier's graded 2-Kac–Moody algebra is
isomorphic to the categorified quantum group with bubble scalars, generator by generator.

## Main statements

* `Canon.TwoKacMoody.Brundan.respects_fromCyclic`: the relations of `U(g)` hold in `A`.
* `Canon.TwoKacMoody.Brundan.exists_iso_cyclicPresentation`: the isomorphism and the adjunction.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open CategorifiedQuantumGroup SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} (C : BubbleParameters R P)

/-- The right rotation of the crossing is the downward crossing. -/
lemma fromCyclic_crossCyclicRight (x : X) (i j : I) :
    fromAr C x [neg i, neg j]
      ((CategorifiedQuantumGroup.quiver R).slice k [neg i, neg j] (.cup (pos i)) [] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i, neg j, pos i] (.cup (pos j)) [neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i, neg j] (.crossUp i j) [neg j, neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i] (.cap (neg j)) [pos i, neg j, neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [neg j, neg i]) =
      fromAr C x [neg i, neg j]
        ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossDown i j) []) := by
  have hd : fromAr C x [neg i, neg j]
      ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossDown i j) []) =
        tauD R P x [] i j [] := by
    show ar x [neg i, neg j] (fromCyclicDiagrams C x _) = _
    rw [fromCyclic_slice, whisker_nil_nil]
    exact loc_crossDownDiagram [] [] i j
  simp only [mul_assoc]
  rw [fromAr_cupL_mul C (w := [neg i, neg j]) [neg i, neg j] i [] rfl, hd,
    ← mul_one ((CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [neg j, neg i])]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_cupL_mul C (w := [neg i, neg j, pos i, neg i]) [neg i, neg j, pos i] j [neg i] rfl]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_crossUp_mul C (w := [neg i, neg j, pos i, pos j, neg j, neg i]) [neg i, neg j] i j
    [neg j, neg i] rfl]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_capL_mul C (w := [neg i, neg j, pos j, pos i, neg j, neg i]) [neg i] j
    [pos i, neg j, neg i] rfl]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_capL_mul C (w := [neg i, pos i, neg j, neg i]) [] i [neg j, neg i] rfl, fromAr_one,
    capL_mul_e C (by simp)]
  exact cupL_mul_cross_mul_capL_eq_tauD C [] i j []

/-- The relations of `U(g)` hold in `A`. -/
theorem respects_fromCyclic : (fromCyclic C).Respects :=
  respects_fromCyclic_of_crossCyclicRight C (fromCyclic_crossCyclicRight C)

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The classes of one combination of diagrams in two equal degrees. -/
lemma heq_twoHom_mk {lam : X} {s t : SignedSequence I} {n m : ℤ}
    {a b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k}
    {ha : a ∈ (cyclicPresentation C).quiver.homogeneousDiagrams k lam s t n}
    {hb : b ∈ (cyclicPresentation C).quiver.homogeneousDiagrams k lam s t m}
    (h : n = m) (hab : a = b) :
    HEq (Submodule.Quotient.mk ⟨a, ha⟩ : (cyclicPresentation C).TwoHom lam s t n)
      (Submodule.Quotient.mk ⟨b, hb⟩ : (cyclicPresentation C).TwoHom lam s t m) := by
  subst h hab
  rfl

/-- Brundan's isomorphism, with the images of dots, upward crossings, units and counits, and the
second adjunction. -/
theorem exists_iso_cyclicPresentation :
    (∃ Φ : TwoPresentation.Iso (gradedTwoKacMoody R P) (cyclicPresentation C),
      (∀ lam i, Φ.hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam (.dot i)) =
        (cyclicPresentation C).generatorHom lam (.dot (.pos i))) ∧
      (∀ lam i j, Φ.hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam (.cross i j)) =
        (cyclicPresentation C).generatorHom lam (.crossUp i j)) ∧
      (∀ lam i, HEq (Φ.hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam (.unit i)))
        ((cyclicPresentation C).generatorHom lam (.cup (.neg i)))) ∧
      ∀ lam i, HEq (Φ.hom lam _ _ _ ((gradedTwoKacMoody R P).generatorHom lam (.counit i)))
        ((cyclicPresentation C).generatorHom lam (.cap (.pos i)))) ∧
    ∀ (i : I) (lam : X), (gradedTwoKacMoody R P).IsAdjointPair lam (lam + R.root i)
      [.neg i] [.pos i] := by
  refine ⟨⟨isoOfRespects (respects_fromCyclic C), ?_, ?_, ?_, ?_⟩, isAdjointPair_neg_pos C⟩
  · intro lam i
    rw [isoOfRespects_generatorHom]
    rfl
  · intro lam i j
    rw [isoOfRespects_generatorHom]
    rfl
  · intro lam i
    rw [isoOfRespects_generatorHom]
    exact heq_twoHom_mk C (by simp [TwoKacMoody.Generator.degree,
      CategorifiedQuantumGroup.Generator.degree, SignedIndex.sign, SignedIndex.index]) rfl
  · intro lam i
    rw [isoOfRespects_generatorHom]
    exact heq_twoHom_mk C (by simp [TwoKacMoody.Generator.degree,
      CategorifiedQuantumGroup.Generator.degree, SignedIndex.sign, SignedIndex.index]) rfl

end TwoKacMoody.Brundan

end Canon

end
