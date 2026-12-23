import Canon.Lemmas.PrincipalGraph.PerronVectors
import Canon.Published3.PrincipalGraph.PerronFrobeniusWeight

/-!
# The Perron–Frobenius weights of the exotic principal graphs

The eigenvectors that some proofs write down for the principal graphs of the Haagerup and the
Asaeda–Haagerup subfactor are the official Perron–Frobenius weights of these graphs.  A connected
graph has only one system of such weights (`Published3.IsPerronFrobeniusWeight.unique`, among the
properties of the official notion), so the official notion determines these vectors.
-/

namespace Published3.Links.PerronVectors

open PointedGraph

/-- **The first graph of the Asaeda–Haagerup pair.** The vector of the proofs consists of its
Perron–Frobenius weights, with eigenvalue `√((5 + √17) / 2)`. -/
theorem asaedaHaagerupPerron_agreement :
    IsPerronFrobeniusWeight asaedaHaagerup √((5 + √17) / 2) asaedaHaagerupPerron :=
  ⟨rfl, asaedaHaagerupPerron_pos, asaedaHaagerup_adj_perron⟩

/-- **The second graph of the Asaeda–Haagerup pair.** The vector of the proofs consists of its
Perron–Frobenius weights, with eigenvalue `√((5 + √17) / 2)`. -/
theorem asaedaHaagerupDualPerron_agreement :
    IsPerronFrobeniusWeight asaedaHaagerupDual √((5 + √17) / 2) asaedaHaagerupDualPerron :=
  ⟨rfl, asaedaHaagerupDualPerron_pos, asaedaHaagerupDual_adj_perron⟩

/-- **The first graph of the Haagerup pair.** The vector of the proofs consists of its
Perron–Frobenius weights, with eigenvalue `√((5 + √13) / 2)`. -/
theorem haagerupPerron_agreement :
    IsPerronFrobeniusWeight haagerup √((5 + √13) / 2) haagerupPerron :=
  ⟨rfl, haagerupPerron_pos, haagerup_adj_perron⟩

/-- **The second graph of the Haagerup pair.** The vector of the proofs consists of its
Perron–Frobenius weights, with eigenvalue `√((5 + √13) / 2)`. -/
theorem haagerupDualPerron_agreement :
    IsPerronFrobeniusWeight haagerupDual √((5 + √13) / 2) haagerupDualPerron :=
  ⟨rfl, haagerupDualPerron_pos, haagerupDual_adj_perron⟩

end Published3.Links.PerronVectors
