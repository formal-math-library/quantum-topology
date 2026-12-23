import Canon.NumberTheory.ModularForms.ModularSymbols.HeckeOperator
import Canon.NumberTheory.ModularForms.ModularSymbols.HeckeOperator.Sanity

open CongruenceSubgroup ModularSymbols

noncomputable section
namespace NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.HeckeOperator

/-- See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, Lemma 8.7, p. 128. -/
theorem isHeckePair_gamma1_one_two : IsHeckePair (Gamma1 1) (gamma1HeckeSetGL 1 2) :=
  HeckeOperatorSanity.pairT2

end NT.Witnesses.NumberTheory.ModularForms.ModularSymbols.HeckeOperator
