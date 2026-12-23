/-
Objects of `Rep_q(G)` with a projective restriction to the small quantum group.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying
import Canon.Lemmas.StatementNotions.SmallHopf.ProjectiveRep
import Canon.Lemmas.StatementNotions.SmallHopf.Restriction
import Canon.Lemmas.StatementNotions.SmallHopf.Steinberg

/-!
# Objects with a projective restriction

* `StatementNotions.SmallHopf.exists_projective_epi`
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup FurtherNotions.ModuliAlgebra

noncomputable section

namespace StatementNotions.SmallHopf

attribute [local instance] Functor.Monoidal.mapExactPairing

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The restriction of a tensor product is projective if that of the first factor is and the second
one has a dual. -/
theorem projective_restriction_tensorObj_left {T M M' : LocallyFiniteLusztigRep G ℂ q}
    [ExactPairing M M'] (hT : Projective ((restriction G q).obj T)) :
    Projective ((restriction G q).obj (T ⊗ M)) := by
  have := BialgebraRep.tensorRight_preservesColimits ((restriction G q).obj M')
  exact Projective.of_iso (Functor.Monoidal.μIso (restriction G q) T M)
    ((tensorRightAdjunction ((restriction G q).obj M) ((restriction G q).obj M')).map_projective
      _ hT)

/-- The restriction of a tensor product is projective if that of the second factor is and the first
one is a dual. -/
theorem projective_restriction_tensorObj_right {T M M' : LocallyFiniteLusztigRep G ℂ q}
    [ExactPairing M M'] (hT : Projective ((restriction G q).obj T)) :
    Projective ((restriction G q).obj (M' ⊗ T)) := by
  have := BialgebraRep.tensorLeft_preservesColimits ((restriction G q).obj M)
  exact Projective.of_iso (Functor.Monoidal.μIso (restriction G q) M' T)
    ((tensorLeftAdjunction ((restriction G q).obj M) ((restriction G q).obj M')).map_projective
      _ hT)

variable [hq : Fact (G.IsFrobeniusOrder q)]

variable (G q) in
/-- **The unit object** is the image of an object of finite dimension whose restriction to the small
quantum group is projective. -/
theorem exists_projective_epi : ∃ (T : LocallyFiniteLusztigRep G ℂ q) (p : T ⟶ 𝟙_ _),
    Module.Finite ℂ T.obj.V ∧ Projective ((restriction G q).obj T) ∧
      Function.Surjective p.hom.1 := by
  obtain ⟨L, x, v, e, hv0, hvx, -, hvE, hev, hgen, hee, hS⟩ := exists_steinberg (G := G) (q := q)
  obtain ⟨t, ht, hl⟩ := Hopf.exists_isLeftIntegral_ne_zero ℂ (SmallHopf G q)
  have hr := (isUnimodular t).1 hl
  obtain ⟨f, hf⟩ := (exists_conjMap_eq_one ht hl hr hee hS (rep L) hv0 hev hgen).2
  have hL : Projective ((restriction G q).obj (ofFree L)) :=
    projective_of_conjMap_eq_one (X := (restriction G q).obj (ofFree L)) hr hf
  refine ⟨(ofFree L)ᘁ ⊗ ofFree L, ε_ _ _, ?_,
    projective_restriction_tensorObj_right (M := ofFree L) hL, fun (c : ℂ) => ?_⟩
  · exact inferInstanceAs (Module.Finite ℂ (Module.Dual ℂ L.obj.V ⊗[ℂ] L.obj.V))
  · obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℂ hv0
    refine ⟨(c • ψ : Module.Dual ℂ L.obj.V) ⊗ₜ[ℂ] v, ?_⟩
    exact (congrArg (c • ·) hψ).trans (mul_one c)

end StatementNotions.SmallHopf

end
