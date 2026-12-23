/-
What the ranks of the modular categories of small rank use of the Cartan data of type `A`.
-/
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.RootSystem.TypeD4
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Lemmas.RootSystem.TypeASimple
import Canon.Tilting.QuantumGroupRibbon
import Canon.Tilting.QuantumGroupIntegerWeight
import Canon.TensorCat.Prime
import Canon.TensorCat.RestrictTwist
import Canon.TensorCat.GrothendieckEquivalence
import Canon.TensorCat.Invertible
import Canon.TensorCat.Integral

/-!
# Cartan data and modular categories of small rank

The classification of the prime modular categories of rank at most `5` names the quantum groups
of the types `A₁`, ..., `A₄` and `D₄`.  The ranks, the duals and the dimensions of their
categories are computed for the Cartan datum of a simple Lie algebra; type `D₄` is simple by
`QuantumGroup.CartanDatum.isSimple_typeD4`, type `A` by
`QuantumGroup.CartanDatum.isSimple_typeA`.  This file collects the imports.
-/
