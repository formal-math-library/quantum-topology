import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.FourArms.AlgebraRows
import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.FieldResidue
import Canon.Lemmas.Subfactor.Connection.Category

/-!
# The tabulations of the connection of the 4442 graphs

The connection, the algebra object and its square, with their rows.

## Main definitions

* `FarTopology.Subfactor.FourArms.graph`, `conn`.
* `FarTopology.Subfactor.FourArms.algebraTab`, `squareTab`.
* `FarTopology.Subfactor.FourArms.squareResidues`: the rows of the square on residues.
-/

open SmallIndexSubfactors Subfactor

namespace FarTopology.Subfactor.FourArms

/-- The upper graph. -/
noncomputable abbrev graph : StringGraph :=
  ConnTable.upperGraph upper_check

/-- The lower graph. -/
noncomputable abbrev dualGraph : StringGraph :=
  ConnTable.lowerGraph lower_check

/-- The connection. -/
@[reducible] noncomputable def conn : Connection graph dualGraph :=
  ConnTable.conn (hG := upper_check) (hH := lower_check) connTable_check rfl

/-- The numbers of the vertices tell them apart. -/
theorem num_injective : Function.Injective fun a : Fin upper.n => a.1 :=
  Fin.val_injective

/-- The rows of the algebra object `α ᾱ`. -/
noncomputable def algebraTab :
    Tabulation (GoldenCell.coding 3) (fun a : Fin upper.n => a.1) (fun a : Fin upper.n => a.1)
      (upper.upperGauge (GoldenCell.coding 3)) (upper.upperGauge (GoldenCell.coding 3))
      (conn.comp conn.dual) :=
  ((ConnTable.tabulation (hG := upper_check) (hH := lower_check) connTable_check rfl).comp
    (ConnTable.dualTabulation (hG := upper_check) (hH := lower_check) connTable_check rfl)
    Fin.val_injective (GraphTable.upperGauge_pos upper_check)
    (GraphTable.lowerGauge_pos lower_check)).withRows algebraRows.get (by decide +kernel)

/-- The rows of the square of the algebra object. -/
noncomputable def squareTab :
    Tabulation (GoldenCell.coding 3) (fun a : Fin upper.n => a.1) (fun a : Fin upper.n => a.1)
      (upper.upperGauge (GoldenCell.coding 3)) (upper.upperGauge (GoldenCell.coding 3))
      ((conn.comp conn.dual).comp (conn.comp conn.dual)) :=
  algebraTab.comp algebraTab num_injective (GraphTable.upperGauge_pos upper_check)
    (GraphTable.upperGauge_pos upper_check)

/-- The rows of the square of the algebra object, on residues. -/
noncomputable def squareResidues : ℕ → List (ℕ × GoldenResidue 3) :=
  SparseRow.compRow algebraTab.bound algebraTab.ends algebraTab.ends
    (SparseRow.mapTable GoldenResidue.ofCell algebraRows.get)
    (SparseRow.mapTable GoldenResidue.ofCell algebraRows.get)

/-- The residues of the square have the values of its rows, which are bounded. -/
theorem evaluated_squareTab :
    GoldenResidue.Evaluated squareTab.rows squareResidues
      (GoldenCell.heightFactor 3 * (2 ^ 23 * 2 ^ 23)) :=
  (GoldenResidue.evaluated_table (T := algebraRows) (by decide +kernel)).comp
    (GoldenResidue.evaluated_table (T := algebraRows) (by decide +kernel)) _ _ _

end FarTopology.Subfactor.FourArms
