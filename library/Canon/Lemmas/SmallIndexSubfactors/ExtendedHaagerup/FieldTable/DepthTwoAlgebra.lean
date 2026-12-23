import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Ring
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table

/-!
# The field table `depthTwoAlgebra`

The rows, in the unscaled gauge, of a flat field from
`depthTwo`
to
`conn ⊗ the conjugate of conn`.
The edges of products are numbered by `SparseRow.pairKey`, associated to the left. The entry at
the pair `(1, 0)` out of the base vertex is not zero.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.depthTwoAlgebraField`: the row of a target edge.
-/

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The rows of the field at the edges of the target. -/
noncomputable def depthTwoAlgebraFieldTable : Table (List (ℕ × CellInt)) :=
  (.branch 275
   (.branch 151
    (.branch 74
     (.branch 25
      (.branch 1
       (.leaf [])
       (.branch 24
        (.leaf [(0, ⟨⟨2500, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(3, ⟨⟨12500, 0, 0⟩, ⟨0, 0, 0⟩⟩)])))
      (.branch 50
       (.leaf [(4, ⟨⟨-550000, 287500, -37500⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 51
        (.leaf [(4, ⟨⟨-410000, 227500, -30000⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(5, ⟨⟨0, 0, 0⟩, ⟨312500, 0, 0⟩⟩)]))))
     (.branch 101
      (.branch 75
       (.leaf [(9, ⟨⟨0, 0, 0⟩, ⟨312500, 0, 0⟩⟩)])
       (.branch 100
        (.leaf [(10, ⟨⟨0, 0, 0⟩, ⟨7812500, -4250000, 562500⟩⟩)])
        (.leaf [(10, ⟨⟨0, 0, 0⟩, ⟨-45000, 200000, -42500⟩⟩)])))
      (.branch 125
       (.branch 124
        (.leaf [(11, ⟨⟨-1062500, 500000, -62500⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(15, ⟨⟨-1062500, 500000, -62500⟩, ⟨0, 0, 0⟩⟩)]))
       (.branch 150
        (.leaf [(16, ⟨⟨72062500, -38512500, 5037500⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(16, ⟨⟨8, 28, -16⟩, ⟨0, 0, 0⟩⟩)])))))
    (.branch 204
     (.branch 175
      (.branch 154
       (.leaf [(17, ⟨⟨140, -60, 20⟩, ⟨1200, -3700, 1000⟩⟩)])
       (.branch 174
        (.leaf [(18, ⟨⟨140, -60, 20⟩, ⟨-1200, 3700, -1000⟩⟩)])
        (.leaf [(24, ⟨⟨140, -60, 20⟩, ⟨-1200, 3700, -1000⟩⟩)])))
      (.branch 178
       (.leaf [(25, ⟨⟨-4400, 18600, -5200⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 200
        (.leaf [(26, ⟨⟨-23900, 75100, -20700⟩, ⟨-1000, 3500, -1000⟩⟩)])
        (.leaf [(25, ⟨⟨8200, -27800, 7600⟩, ⟨0, 0, 0⟩⟩)]))))
     (.branch 246
      (.branch 225
       (.leaf [(27, ⟨⟨-15500, 49000, -13500⟩, ⟨-200, 1000, -300⟩⟩)])
       (.branch 227
        (.leaf [])
        (.leaf [(30, ⟨⟨-15500, 49000, -13500⟩, ⟨-200, 1000, -300⟩⟩)])))
      (.branch 250
       (.branch 247
        (.leaf [(31, ⟨⟨140, -60, 20⟩, ⟨1200, -3700, 1000⟩⟩)])
        (.leaf [(32, ⟨⟨-23900, 75100, -20700⟩, ⟨1000, -3500, 1000⟩⟩)]))
       (.branch 273
        (.leaf [(34, ⟨⟨-4400, 18600, -5200⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(33, ⟨⟨15500, -49000, 13500⟩, ⟨-200, 1000, -300⟩⟩)]))))))
   (.branch 451
    (.branch 374
     (.branch 325
      (.branch 296
       (.leaf [(34, ⟨⟨8200, -27800, 7600⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 300
        (.leaf [(37, ⟨⟨15500, -49000, 13500⟩, ⟨-200, 1000, -300⟩⟩)])
        (.leaf [])))
      (.branch 350
       (.leaf [(1, ⟨⟨0, 0, 0⟩, ⟨500, -1200, 200⟩⟩)])
       (.branch 351
        (.leaf [(1, ⟨⟨0, 0, 0⟩, ⟨0, 500, -100⟩⟩)])
        (.leaf [(2, ⟨⟨0, 0, 0⟩, ⟨-500, 1700, -200⟩⟩)]))))
     (.branch 401
      (.branch 375
       (.leaf [(6, ⟨⟨0, 0, 0⟩, ⟨-500, 1700, -200⟩⟩)])
       (.branch 400
        (.leaf [(7, ⟨⟨-500, 1100, -100⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(7, ⟨⟨-2000, -200, 100⟩, ⟨0, 0, 0⟩⟩)])))
      (.branch 425
       (.branch 424
        (.leaf [(8, ⟨⟨0, 0, -100⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(12, ⟨⟨0, 0, -100⟩, ⟨0, 0, 0⟩⟩)]))
       (.branch 450
        (.leaf [(13, ⟨⟨1600, -5100, 1500⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(13, ⟨⟨-30500, 13200, -1600⟩, ⟨0, 0, 0⟩⟩)])))))
    (.branch 525
     (.branch 500
      (.branch 474
       (.leaf [(14, ⟨⟨0, -312500, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 475
        (.leaf [(19, ⟨⟨0, -312500, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(20, ⟨⟨5312500, -16750000, 4250000⟩, ⟨0, 0, 0⟩⟩)])))
      (.branch 502
       (.leaf [(20, ⟨⟨-233750, 104750, -11750⟩, ⟨0, 0, 0⟩⟩), (21,
           ⟨⟨807500, -350500, 37750⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 503
        (.leaf [(22, ⟨⟨63625, -17700, 725⟩, ⟨25750, -34300, 6525⟩⟩)])
        (.leaf [(23, ⟨⟨63625, -17700, 725⟩, ⟨-25750, 34300, -6525⟩⟩)]))))
     (.branch 551
      (.branch 548
       (.leaf [(20, ⟨⟨-233750, 104750, -11750⟩, ⟨0, 0, 0⟩⟩), (21,
           ⟨⟨257500, -343000, 65250⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 550
        (.leaf [(28, ⟨⟨127250, -35400, 1450⟩, ⟨-51500, 68600, -13050⟩⟩)])
        (.leaf [])))
      (.branch 574
       (.branch 572
        (.leaf [(29, ⟨⟨31125, -58450, 11725⟩, ⟨-14500, -5200, 1975⟩⟩)])
        (.leaf [(35, ⟨⟨127250, -35400, 1450⟩, ⟨51500, -68600, 13050⟩⟩)]))
       (.branch 575
        (.leaf [(36, ⟨⟨-31125, 58450, -11725⟩, ⟨-14500, -5200, 1975⟩⟩)])
        (.leaf [])))))))

/-- The row of the field at a target edge. -/
noncomputable def depthTwoAlgebraField (q : ℕ) : List (ℕ × CellInt) :=
  depthTwoAlgebraFieldTable.get q

end ExtendedHaagerup

end SmallIndexSubfactors
