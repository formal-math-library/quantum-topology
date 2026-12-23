import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Ring
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table

/-!
# The field table `depthTwoConj`

The rows, in the unscaled gauge, of a flat field from
`depthTwo`
to
`the conjugate of depthTwo`.
The edges of products are numbered by `SparseRow.pairKey`, associated to the left. The entry at
the pair `(3, 0)` out of the base vertex is not zero.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.depthTwoConjField`: the row of a target edge.
-/

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The rows of the field at the edges of the target. -/
noncomputable def depthTwoConjFieldTable : Table (List (ℕ × CellInt)) :=
  (.branch 19
   (.branch 9
    (.branch 4
     (.branch 2
      (.branch 1
       (.leaf [(3, ⟨⟨50, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(1, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 3
       (.leaf [(6, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(0, ⟨⟨2, 0, 0⟩, ⟨0, 0, 0⟩⟩)])))
     (.branch 6
      (.branch 5
       (.leaf [(4, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(9, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 7
       (.leaf [(2, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 8
        (.leaf [(7, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(12, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])))))
    (.branch 14
     (.branch 11
      (.branch 10
       (.leaf [(5, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(10, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 12
       (.leaf [(15, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 13
        (.leaf [(8, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(13, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))))
     (.branch 16
      (.branch 15
       (.leaf [(19, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(11, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 17
       (.leaf [(16, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 18
        (.leaf [(24, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(31, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))))))
   (.branch 28
    (.branch 23
     (.branch 21
      (.branch 20
       (.leaf [(14, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(20, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 22
       (.leaf [(21, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(28, ⟨⟨20, 0, 0⟩, ⟨0, 0, 0⟩⟩)])))
     (.branch 25
      (.branch 24
       (.leaf [(35, ⟨⟨20, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(17, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 26
       (.leaf [(25, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 27
        (.leaf [(32, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(37, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])))))
    (.branch 33
     (.branch 30
      (.branch 29
       (.leaf [(22, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(36, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 31
       (.leaf [(33, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 32
        (.leaf [(18, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(26, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))))
     (.branch 35
      (.branch 34
       (.leaf [(30, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.leaf [(34, ⟨⟨10, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
      (.branch 36
       (.leaf [(23, ⟨⟨5, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
       (.branch 37
        (.leaf [(29, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
        (.leaf [(27, ⟨⟨-10, 0, 0⟩, ⟨0, 0, 0⟩⟩)])))))))

/-- The row of the field at a target edge. -/
noncomputable def depthTwoConjField (q : ℕ) : List (ℕ × CellInt) :=
  depthTwoConjFieldTable.get q

end ExtendedHaagerup

end SmallIndexSubfactors
