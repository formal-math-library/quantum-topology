import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.TableData

/-!
# The extended Haagerup connection

The biunitary connection between the two extended Haagerup graphs: twenty-four vertical edges and
thirty-five cells up to symmetry, in `ℤ[l][s]` after rescaling. Biunitarity is checked by
evaluation of the sparse tests.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.connData`: the scaled data.
* `SmallIndexSubfactors.ExtendedHaagerup.conn`: the connection.
-/

open Subfactor

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The ends of the 24 vertical edges. -/
def connEndsTable : Table (ℕ × ℕ) :=
  (.branch 12
   (.branch 6
    (.branch 3
     (.branch 1
      (.leaf (0, 1))
      (.branch 2
       (.leaf (2, 1))
       (.leaf (2, 3))))
     (.branch 4
      (.leaf (4, 3))
      (.branch 5
       (.leaf (4, 5))
       (.leaf (6, 5)))))
    (.branch 9
     (.branch 7
      (.leaf (6, 7))
      (.branch 8
       (.leaf (8, 7))
       (.leaf (8, 10))))
     (.branch 10
      (.leaf (10, 11))
      (.branch 11
       (.leaf (11, 7))
       (.leaf (11, 11))))))
   (.branch 18
    (.branch 15
     (.branch 13
      (.leaf (13, 10))
      (.branch 14
       (.leaf (1, 0))
       (.leaf (1, 2))))
     (.branch 16
      (.leaf (3, 2))
      (.branch 17
       (.leaf (3, 4))
       (.leaf (5, 4)))))
    (.branch 21
     (.branch 19
      (.leaf (5, 6))
      (.branch 20
       (.leaf (7, 6))
       (.leaf (7, 8))))
     (.branch 22
      (.leaf (7, 9))
      (.branch 23
       (.leaf (9, 8))
       (.leaf (12, 8)))))))

/-- The ends of an edge. -/
noncomputable def connEnds (e : ℕ) : ℕ × ℕ :=
  connEndsTable.get e

/-- The rows of the cells without their scales. -/
def connCellsTable : Table (List (ℕ × CellInt)) :=
  (.branch 12
   (.branch 6
    (.branch 3
     (.branch 1
      (.leaf [(13, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (14, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
      (.branch 2
       (.leaf [(13, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩), (14, ⟨⟨10, -7, 1⟩, ⟨0, 0, 0⟩⟩), (15, ⟨⟨5, 0,
           0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(14, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩), (15, ⟨⟨6, -1, 0⟩, ⟨0, 0, 0⟩⟩), (16, ⟨⟨5, 0,
           0⟩, ⟨0, 0, 0⟩⟩)])))
     (.branch 4
      (.leaf [(15, ⟨⟨25, 0, 0⟩, ⟨0, 0, 0⟩⟩), (16, ⟨⟨555, -307, 41⟩, ⟨0, 0, 0⟩⟩), (17,
          ⟨⟨25, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
      (.branch 5
       (.leaf [(16, ⟨⟨25, 0, 0⟩, ⟨0, 0, 0⟩⟩), (17, ⟨⟨-8, 29, -6⟩, ⟨0, 0, 0⟩⟩), (18, ⟨⟨25,
           0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(17, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩), (18, ⟨⟨-2760, 1449, -187⟩, ⟨0, 0, 0⟩⟩), (19,
           ⟨⟨625, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))))
    (.branch 9
     (.branch 7
      (.leaf [(18, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (19, ⟨⟨17, -54, 12⟩, ⟨0, 0, 0⟩⟩), (20, ⟨⟨1, 0,
          0⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
      (.branch 8
       (.leaf [(19, ⟨⟨-5, 10, -5⟩, ⟨250, -790, 215⟩⟩), (20, ⟨⟨5, 2, -1⟩, ⟨10, 2, -1⟩⟩),
           (21, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (22, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(20, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (22, ⟨⟨0, -7, 2⟩, ⟨0, 13, -3⟩⟩)])))
     (.branch 10
      (.leaf [(22, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
      (.branch 11
       (.leaf [(19, ⟨⟨-5, 10, -5⟩, ⟨-250, 790, -215⟩⟩), (20, ⟨⟨5, 2, -1⟩, ⟨-10, -2, 1⟩⟩),
           (21, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (23, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(20, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (23, ⟨⟨0, -7, 2⟩, ⟨0, -13, 3⟩⟩)])))))
   (.branch 18
    (.branch 15
     (.branch 13
      (.leaf [(23, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
      (.branch 14
       (.leaf [(0, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (1, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(0, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (1, ⟨⟨10, -7, 1⟩, ⟨0, 0, 0⟩⟩), (2, ⟨⟨5, 0, 0⟩,
           ⟨0, 0, 0⟩⟩)])))
     (.branch 16
      (.leaf [(1, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩), (2, ⟨⟨6, -1, 0⟩, ⟨0, 0, 0⟩⟩), (3, ⟨⟨25, 0, 0⟩,
          ⟨0, 0, 0⟩⟩)])
      (.branch 17
       (.leaf [(2, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩), (3, ⟨⟨555, -307, 41⟩, ⟨0, 0, 0⟩⟩), (4, ⟨⟨25,
           0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(3, ⟨⟨25, 0, 0⟩, ⟨0, 0, 0⟩⟩), (4, ⟨⟨-8, 29, -6⟩, ⟨0, 0, 0⟩⟩), (5, ⟨⟨5, 0,
           0⟩, ⟨0, 0, 0⟩⟩)]))))
    (.branch 21
     (.branch 19
      (.leaf [(4, ⟨⟨25, 0, 0⟩, ⟨0, 0, 0⟩⟩), (5, ⟨⟨-2760, 1449, -187⟩, ⟨0, 0, 0⟩⟩), (6,
          ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
      (.branch 20
       (.leaf [(5, ⟨⟨625, 0, 0⟩, ⟨0, 0, 0⟩⟩), (6, ⟨⟨17, -54, 12⟩, ⟨0, 0, 0⟩⟩), (7, ⟨⟨-5,
           10, -5⟩, ⟨-250, 790, -215⟩⟩), (10, ⟨⟨-5, 10, -5⟩, ⟨250, -790, 215⟩⟩)])
       (.leaf [(6, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (7, ⟨⟨5, 2, -1⟩, ⟨-10, -2, 1⟩⟩), (8, ⟨⟨10, 0,
           0⟩, ⟨0, 0, 0⟩⟩), (10, ⟨⟨5, 2, -1⟩, ⟨10, 2, -1⟩⟩), (11, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])))
     (.branch 22
      (.leaf [(6, ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩⟩), (7, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (10, ⟨⟨10, 0, 0⟩,
          ⟨0, 0, 0⟩⟩)])
      (.branch 23
       (.leaf [(7, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (8, ⟨⟨0, -7, 2⟩, ⟨0, -13, 3⟩⟩), (9, ⟨⟨1, 0,
           0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(10, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩), (11, ⟨⟨0, -7, 2⟩, ⟨0, 13, -3⟩⟩), (12, ⟨⟨1,
           0, 0⟩, ⟨0, 0, 0⟩⟩)]))))))

/-- The row of an edge. -/
noncomputable def connCells (e : ℕ) : List (ℕ × CellInt) :=
  connCellsTable.get e

/-- The scales. -/
def connScaleTable : Table IndexInt :=
  (.branch 12
   (.branch 6
    (.branch 3
     (.branch 1
      (.leaf ⟨62500, 0, 0⟩)
      (.branch 2
       (.leaf ⟨2500, 0, 0⟩)
       (.leaf ⟨2000, 200, -100⟩)))
     (.branch 4
      (.leaf ⟨20, 76, -16⟩)
      (.branch 5
       (.leaf ⟨16880, -8912, 1156⟩)
       (.leaf ⟨-3100, 9600, -2000⟩))))
    (.branch 9
     (.branch 7
      (.leaf ⟨37812500, -15750000, 1625000⟩)
      (.branch 8
       (.leaf ⟨378125, -157500, 16250⟩)
       (.leaf ⟨-1668125, 922250, -123625⟩)))
     (.branch 10
      (.leaf ⟨-29687500, 25937500, -4375000⟩)
      (.branch 11
       (.leaf ⟨378125, -157500, 16250⟩)
       (.leaf ⟨-1668125, 922250, -123625⟩)))))
   (.branch 18
    (.branch 15
     (.branch 13
      (.leaf ⟨-29687500, 25937500, -4375000⟩)
      (.branch 14
       (.leaf ⟨622500, -327500, 42500⟩)
       (.leaf ⟨622500, -327500, 42500⟩)))
     (.branch 16
      (.leaf ⟨512500, -270000, 35000⟩)
      (.branch 17
       (.leaf ⟨276000, -141500, 18000⟩)
       (.leaf ⟨86862500, -46370000, 6060000⟩))))
    (.branch 21
     (.branch 19
      (.leaf ⟨-5900, 22100, -4700⟩)
      (.branch 20
       (.leaf ⟨20780, -11068, 1444⟩)
       (.leaf ⟨740, -160, 20⟩)))
     (.branch 22
      (.leaf ⟨740, -160, 20⟩)
      (.branch 23
       (.leaf ⟨-3460, 1740, -180⟩)
       (.leaf ⟨-3460, 1740, -180⟩))))))

/-- The scale of an edge. -/
noncomputable def connScale (e : ℕ) : IndexInt :=
  connScaleTable.get e

/-- The constant. -/
def connConst : IndexInt :=
  ⟨62500, 0, 0⟩

/-- The upper end. -/
noncomputable def connSource (e : Fin 24) : Fin 14 :=
  Fin.ofNat 14 (connEnds e).1

/-- The lower end. -/
noncomputable def connTarget (e : Fin 24) : Fin 12 :=
  Fin.ofNat 12 (connEnds e).2

/-- The tables pass the tests. -/
theorem conn_checks : TableChecks upperGauge lowerGauge 24 connSource connTarget
    connEnds connCells connScale connConst where
  start_iff := by decide +kernel
  ends_eq := by decide +kernel
  num_lt := by decide +kernel
  num_lt' := by decide +kernel
  Δ_pos := by decide +kernel
  k_pos := by decide +kernel
  cells := by decide +kernel
  left := by decide +kernel
  right := by decide +kernel

/-- The scaled data. -/
@[reducible] noncomputable def connData :
    ComplexScaledData (RingHom.id ℂ) graph dualGraph :=
  tableData upperGauge lowerGauge conn_checks
    (show indexValue * 1 = β * β by rw [mul_one, β_mul_self]) rfl β β_pos
    (fun a => sum_weightOf (fun e => connSource e = a) dualWeightTable isDualEvenVertex
      weightTable isEvenVertex connTarget a (by revert a; decide +kernel)
      (by revert a; decide +kernel))
    (fun b => sum_weightOf (fun e => connTarget e = b) weightTable isEvenVertex
      dualWeightTable isDualEvenVertex connSource b (by revert b; decide +kernel)
      (by revert b; decide +kernel))

/-- The connection. -/
noncomputable def conn : Connection graph dualGraph :=
  connData.toConnection

/-- The square of the dimension is the index. -/
theorem dim_conn_mul_dim_dual : conn.dim * conn.dual.dim = indexValue :=
  β_mul_self

end ExtendedHaagerup

end SmallIndexSubfactors
