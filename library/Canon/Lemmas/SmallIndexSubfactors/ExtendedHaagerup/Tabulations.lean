/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.ArmEndData
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.ConnectionData
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.DepthFourData
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.DepthTwoData
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.TableField
import Canon.Lemmas.SmallIndexSubfactors.Foundations.ConnectionTranspose

/-!
# The tabulations of the four connections and of their conjugates

Rows, residues and edges of the connection of the extended Haagerup graphs, of the three
sub-connections and of their conjugates, for the tests of the tables of fields.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.connTabulation`, `connDualTabulation`.
* `SmallIndexSubfactors.ExtendedHaagerup.depthTwoTabulation`, `depthTwoDualTabulation`.
* `SmallIndexSubfactors.ExtendedHaagerup.depthFourTabulation`, `depthFourDualTabulation`.
* `SmallIndexSubfactors.ExtendedHaagerup.armEndTabulation`, `armEndDualTabulation`.
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The connection of the two graphs. -/
noncomputable def connTabulation : Tabulation upperGauge lowerGauge conn :=
  tabulationOfTable conn_checks _ _ _ _ _ _

/-- Its conjugate. -/
noncomputable def connDualTabulation : Tabulation lowerGauge upperGauge conn.dual :=
  dualTabulationOfTable conn_checks _ _ _ _ _ _

/-- The sub-connection at the vertex `2`. -/
noncomputable def depthTwoTabulation : Tabulation upperGauge upperGauge depthTwo :=
  tabulationOfTable depthTwo_checks _ _ _ _ _ _

/-- Its conjugate. -/
noncomputable def depthTwoDualTabulation : Tabulation upperGauge upperGauge (connDual depthTwo) :=
  dualTabulationOfTable depthTwo_checks _ _ _ _ _ _

/-- The sub-connection at the vertex `4`. -/
noncomputable def depthFourTabulation : Tabulation upperGauge upperGauge depthFour :=
  tabulationOfTable depthFour_checks _ _ _ _ _ _

/-- Its conjugate. -/
noncomputable def depthFourDualTabulation :
    Tabulation upperGauge upperGauge (connDual depthFour) :=
  dualTabulationOfTable depthFour_checks _ _ _ _ _ _

/-- The sub-connection at the end of an arm. -/
noncomputable def armEndTabulation : Tabulation upperGauge upperGauge armEnd :=
  tabulationOfTable armEnd_checks _ _ _ _ _ _

/-- Its conjugate. -/
noncomputable def armEndDualTabulation : Tabulation upperGauge upperGauge (connDual armEnd) :=
  dualTabulationOfTable armEnd_checks _ _ _ _ _ _

end ExtendedHaagerup

end SmallIndexSubfactors
