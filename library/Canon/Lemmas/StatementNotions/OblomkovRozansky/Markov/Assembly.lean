/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CyclicSwap
import Canon.Lemmas.OblomkovRozansky.Markov.FlattenRight
import Canon.Lemmas.OblomkovRozansky.Markov.Rotate
import Canon.Lemmas.OblomkovRozansky.TraceInvariance
import Canon.Lemmas.StatementNotions.OblomkovRozansky.FactorizationRelations

/-!
# Stabilisation from the locus of the last strands

A stabilised word is conjugate to a word on the last strands followed by the crossing of the first
two.  Its homology is the Čech homology of the cyclic product of the word with that crossing, so of
the word of rank `n` against the crossing on the locus of the last strands, so of the word of rank
`n` once the crossing projects.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.braidHomology_stabilised`.
* `OblomkovRozansky.Markov.braidHomology_stabilised_of_steps`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace Braid

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- Against the exterior twists of `D` a factorisation of rank `n` on the locus of the last strands
has the homology of its closure, with these shifts, and none below the shift of the power. -/
def Projects (D : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1)))
    (dk : ℕ) (dq dt : ℤ) (dε : ZMod 2) : Prop :=
  ∀ (X : MixedFactorization (configurationSpace n 2) (potential n)) (q t : ℤ) (ε : ZMod 2),
    (∀ k : ℕ, Nonempty (((blockTrace X (exteriorTwist (k + dk) D)).cechModule
          (strandsCover n)).Homology Finset.univ
          (cochainDegree (n + 1) 2 (q + dq) (t + dt) (ε + dε + n)) ≃ₗ[ℂ]
        ((invariantComplex (restrictToClosureObj X)).tensorExteriorDual k).Hypercohomology q t ε)) ∧
    ∀ k < dk, Subsingleton (((blockTrace X (exteriorTwist k D)).cechModule
      (strandsCover n)).Homology Finset.univ (cochainDegree (n + 1) 2 q t (ε + n)))

variable {U : MixedFactorization (configurationSpace n 2) (potential n)}
  {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}
  {U' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
  {P' N' : Fin n → MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}

/-- Conjugate braids have the same homology. -/
theorem nonempty_braidHomology_conjugate (hU : IsUnitFactorization U)
    (hP : ∀ i, IsPositiveCrossing i (P i)) (hN : ∀ i, IsNegativeCrossing i (N i))
    {w w' : List (Fin (n - 1) × Bool)} {γ : BraidGroup n}
    (h : BraidGroup.mk n (FreeGroup.mk w') = γ * BraidGroup.mk n (FreeGroup.mk w) * γ⁻¹) (k : ℕ)
    (q t : ℤ) (ε : ZMod 2) :
    Nonempty (BraidHomology U P N w k q t ε ≃ₗ[ℂ] BraidHomology U P N w' k q t ε) := by
  obtain ⟨-, -, -, -, happ, hwd⟩ := braidFactorization_relations hU hP hN
  exact nonempty_braidHomology_conj happ (fun w w' e => (hwd w w' e).1)
    (fun A B => nonempty_closureHomology_convolution_comm A B k q t ε)
    (fun e => nonempty_closureHomology_of_iso e k q t ε) rfl h

/-- A word followed by one crossing has the homology of the Čech complex of their cyclic
product. -/
theorem nonempty_braidHomology_append (hU : IsUnitFactorization U)
    (hP : ∀ i, IsPositiveCrossing i (P i)) (hN : ∀ i, IsNegativeCrossing i (N i))
    (v : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (BraidHomology U P N (v ++ [a]) k q t ε ≃ₗ[ℂ]
      ((cyclicObj (braidFactorization U P N v)
        (exteriorTwist k (if a.2 then P a.1 else N a.1))).cechModule (frameCover 1)).Homology
          Finset.univ (cochainDegree n 2 q t ε)) := by
  obtain ⟨-, -, -, -, happ, -⟩ := braidFactorization_relations hU hP hN
  obtain ⟨r⟩ := hU.nonempty_rightUnitor
  set D := (if a.2 then P a.1 else N a.1)
  obtain ⟨e⟩ := happ v [a]
  let e' : (homotopyClass n).obj (braidFactorization U P N (v ++ [a])) ≅
      (homotopyClass n).obj (convolutionObj (braidFactorization U P N v) D) :=
    e ≪≫ (convolution n).mapIso
      (((Iso.refl ((homotopyClass n).obj (braidFactorization U P N v))).prod
        (r.app ((homotopyClass n).obj D))))
  obtain ⟨e₁⟩ := nonempty_closureHomology_of_iso e' k q t ε
  obtain ⟨e₂⟩ :=
    nonempty_closureHomology_convolution_comm (braidFactorization U P N v) D k q t ε
  obtain ⟨e₃⟩ := nonempty_closureHomology_convolution D (braidFactorization U P N v) k q t ε
  obtain ⟨e₄⟩ := nonempty_cyclicObj_exchange (braidFactorization U P N v) (exteriorTwist k D) q t ε
  exact ⟨((e₁.trans e₂).trans e₃).trans e₄.symm⟩

/-- **Stabilisation**, for the crossing of the first two strands that projects with these
shifts. -/
theorem braidHomology_stabilised (hn : 1 ≤ n) (hU : IsUnitFactorization U)
    (hP : ∀ i, IsPositiveCrossing i (P i)) (hN : ∀ i, IsNegativeCrossing i (N i))
    (hU' : IsUnitFactorization U') (hP' : ∀ i, IsPositiveCrossing (n := n + 1) i (P' i))
    (hN' : ∀ i, IsNegativeCrossing (n := n + 1) i (N' i))
    (hind : ∀ v : List (Fin (n - 1) × Bool),
      IsBlockInduced (braidFactorization (n := n + 1) U' P' N' (lastStrandsWord v))
        (braidFactorization U P N v))
    (s : Bool) {dk : ℕ} {dq dt : ℤ} {dε : ZMod 2}
    (hD : Projects (if s then P' ⟨0, by omega⟩ else N' ⟨0, by omega⟩) dk dq dt dε)
    (w : List (Fin (n - 1) × Bool)) :
    let w' : List (Fin n × Bool) :=
      w.map (fun a => (⟨a.1, by omega⟩, a.2)) ++ [(⟨n - 1, by omega⟩, s)]
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      Nonempty (BraidHomology (n := n + 1) U' P' N' w' (k + dk) (q + dq) (t + dt) (ε + dε)
        ≃ₗ[ℂ] BraidHomology U P N w k q t ε)) ∧
      ∀ k < dk, ∀ (q t : ℤ) (ε : ZMod 2),
        Subsingleton (BraidHomology (n := n + 1) U' P' N' w' k q t ε) := by
  intro w'
  obtain ⟨⟨γ, hγ⟩, γ', hγ'⟩ := exists_conj_stabilised hn w s
  set v := reversedWord w
  have key : ∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty
      (BraidHomology (n := n + 1) U' P' N' w' k q t ε ≃ₗ[ℂ]
        ((blockTrace (braidFactorization U P N v)
          (exteriorTwist k (if s then P' ⟨0, by omega⟩ else N' ⟨0, by omega⟩))).cechModule
            (strandsCover n)).Homology Finset.univ
              (cochainDegree (n + 1) 2 q t (ε + n))) := fun k q t ε => by
    obtain ⟨e₁⟩ := nonempty_braidHomology_conjugate (n := n + 1) hU' hP' hN' hγ' k q t ε
    obtain ⟨e₂⟩ := nonempty_braidHomology_append (n := n + 1) hU' hP' hN'
      (lastStrandsWord v) (⟨0, by omega⟩, s) k q t ε
    obtain ⟨e₃⟩ := hind v (exteriorTwist k (if s then P' ⟨0, by omega⟩ else N' ⟨0, by omega⟩)) q t ε
    exact ⟨(e₁.trans e₂).trans e₃⟩
  refine ⟨fun k q t ε => ?_, fun k hk q t ε => ?_⟩
  · obtain ⟨e₁⟩ := key (k + dk) (q + dq) (t + dt) (ε + dε)
    obtain ⟨e₂⟩ := (hD (braidFactorization U P N v) q t ε).1 k
    obtain ⟨e₃⟩ := nonempty_braidHomology_conjugate hU hP hN hγ k q t ε
    exact ⟨(e₁.trans e₂).trans e₃.symm⟩
  · obtain ⟨e₁⟩ := key k q t ε
    have := (hD (braidFactorization U P N v) q t ε).2 k hk
    exact e₁.toEquiv.subsingleton

/-- **Stabilisation**, from the base and the steps of the induction over the letters and the
projection of the first crossing. -/
theorem braidHomology_stabilised_of_steps (hn : 1 ≤ n) (hU : IsUnitFactorization U)
    (hP : ∀ i, IsPositiveCrossing i (P i)) (hN : ∀ i, IsNegativeCrossing i (N i))
    (hU' : IsUnitFactorization U') (hP' : ∀ i, IsPositiveCrossing (n := n + 1) i (P' i))
    (hN' : ∀ i, IsNegativeCrossing (n := n + 1) i (N' i)) (hl : CanUnfoldLeft n)
    (hbase : IsBlockInduced U' U)
    (hagreeP : ∀ i : Fin (n - 1), Agree (P i) (P' ⟨i.val + 1, by omega⟩))
    (hagreeN : ∀ i : Fin (n - 1), Agree (N i) (N' ⟨i.val + 1, by omega⟩))
    (s : Bool) {dk : ℕ} {dq dt : ℤ} {dε : ZMod 2}
    (hD : Projects (if s then P' ⟨0, by omega⟩ else N' ⟨0, by omega⟩) dk dq dt dε)
    (w : List (Fin (n - 1) × Bool)) :
    let w' : List (Fin n × Bool) :=
      w.map (fun a => (⟨a.1, by omega⟩, a.2)) ++ [(⟨n - 1, by omega⟩, s)]
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      Nonempty (BraidHomology (n := n + 1) U' P' N' w' (k + dk) (q + dq) (t + dt) (ε + dε)
        ≃ₗ[ℂ] BraidHomology U P N w k q t ε)) ∧
      ∀ k < dk, ∀ (q t : ℤ) (ε : ZMod 2),
        Subsingleton (BraidHomology (n := n + 1) U' P' N' w' k q t ε) :=
  braidHomology_stabilised hn hU hP hN hU' hP' hN'
    (isBlockInduced_word (canRotate (n + 1)) (canUnfoldRight n) hl hbase hagreeP hagreeN) s hD w

end OblomkovRozansky.Markov
