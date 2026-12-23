import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.Tabulation
import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.GoldenCell
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table

/-!
# The connection of the spoke graph with the cyclic group

The biunitary connection from the graph with four arms of length three, whose ends form the
group `ℤ/4`, to the forked graph with eleven vertices. The cells at the centre lie in
`ℚ(√φ, i)`.

## Main results

* `FarTopology.Subfactor.Cyclic.connTable_check`: the test of the connection.
-/

open SmallIndexSubfactors.ExtendedHaagerup (Table)

namespace FarTopology.Subfactor.Cyclic

open GoldenCell

/-- The neighbours in the upper graph. -/
def upperNb : Table (List ℕ) :=
  (.branch 6
   (.branch 3
    (.branch 1
     (.leaf [1])
     (.branch 2
      (.leaf [0, 2])
      (.leaf [1, 12])))
    (.branch 4
     (.leaf [4])
     (.branch 5
      (.leaf [3, 5])
      (.leaf [4, 12]))))
   (.branch 9
    (.branch 7
     (.leaf [7])
     (.branch 8
      (.leaf [6, 8])
      (.leaf [7, 12])))
    (.branch 11
     (.branch 10
      (.leaf [10])
      (.leaf [9, 11]))
     (.branch 12
      (.leaf [10, 12])
      (.leaf [2, 5, 8, 11])))))

/-- The parities in the upper graph. -/
def upperEven : Table Bool :=
  (.branch 6
   (.branch 3
    (.branch 1
     (.leaf true)
     (.branch 2
      (.leaf false)
      (.leaf true)))
    (.branch 4
     (.leaf true)
     (.branch 5
      (.leaf false)
      (.leaf true))))
   (.branch 9
    (.branch 7
     (.leaf true)
     (.branch 8
      (.leaf false)
      (.leaf true)))
    (.branch 11
     (.branch 10
      (.leaf true)
      (.leaf false))
     (.branch 12
      (.leaf true)
      (.leaf false)))))

/-- The weights of the upper graph, times the eigenvalue at the odd vertices. -/
def upperWeight : Table (GoldenCell 1) :=
  (.branch 6
   (.branch 3
    (.branch 1
     (.leaf (golden 1 0))
     (.branch 2
      (.leaf (golden 2 2))
      (.leaf (golden 1 2))))
    (.branch 4
     (.leaf (golden 1 0))
     (.branch 5
      (.leaf (golden 2 2))
      (.leaf (golden 1 2)))))
   (.branch 9
    (.branch 7
     (.leaf (golden 1 0))
     (.branch 8
      (.leaf (golden 2 2))
      (.leaf (golden 1 2))))
    (.branch 11
     (.branch 10
      (.leaf (golden 1 0))
      (.leaf (golden 2 2)))
     (.branch 12
      (.leaf (golden 1 2))
      (.leaf (golden 4 8))))))

/-- The upper graph. -/
noncomputable def upper : GraphTable (GoldenCell 1) where
  n := 13
  nb := upperNb.get
  even := upperEven.get
  w := upperWeight.get
  U := golden 2 2

/-- The table of the upper graph passes its test. -/
theorem upper_check : upper.check (coding 1) = true := by
  decide +kernel

/-- The neighbours in the lower graph. -/
def lowerNb : Table (List ℕ) :=
  (.branch 5
   (.branch 2
    (.branch 1
     (.leaf [1])
     (.leaf [0, 2]))
    (.branch 3
     (.leaf [1, 3])
     (.branch 4
      (.leaf [2, 4, 7, 10])
      (.leaf [3, 5]))))
   (.branch 8
    (.branch 6
     (.leaf [4, 6])
     (.branch 7
      (.leaf [5])
      (.leaf [3, 8, 9])))
    (.branch 9
     (.leaf [7])
     (.branch 10
      (.leaf [7])
      (.leaf [3])))))

/-- The parities in the lower graph. -/
def lowerEven : Table Bool :=
  (.branch 5
   (.branch 2
    (.branch 1
     (.leaf true)
     (.leaf false))
    (.branch 3
     (.leaf true)
     (.branch 4
      (.leaf false)
      (.leaf true))))
   (.branch 8
    (.branch 6
     (.leaf false)
     (.branch 7
      (.leaf true)
      (.leaf true)))
    (.branch 9
     (.leaf false)
     (.branch 10
      (.leaf false)
      (.leaf true)))))

/-- The weights of the lower graph, times the eigenvalue at the odd vertices. -/
def lowerWeight : Table (GoldenCell 1) :=
  (.branch 5
   (.branch 2
    (.branch 1
     (.leaf (golden 1 0))
     (.leaf (golden 2 2)))
    (.branch 3
     (.leaf (golden 1 2))
     (.branch 4
      (.leaf (golden 4 8))
      (.leaf (golden 1 2)))))
   (.branch 8
    (.branch 6
     (.leaf (golden 2 2))
     (.branch 7
      (.leaf (golden 1 0))
      (.leaf (golden 2 2))))
    (.branch 9
     (.leaf (golden 2 2))
     (.branch 10
      (.leaf (golden 2 2))
      (.leaf (golden 0 2))))))

/-- The lower graph. -/
noncomputable def lower : GraphTable (GoldenCell 1) where
  n := 11
  nb := lowerNb.get
  even := lowerEven.get
  w := lowerWeight.get
  U := golden 2 2

/-- The table of the lower graph passes its test. -/
theorem lower_check : lower.check (coding 1) = true := by
  decide +kernel

/-- The ends of the vertical edges. -/
def edgeEnds : Table (ℕ × ℕ) :=
  (.branch 11
   (.branch 5
    (.branch 2
     (.branch 1
      (.leaf (0, 1))
      (.leaf (2, 1)))
     (.branch 3
      (.leaf (2, 3))
      (.branch 4
       (.leaf (3, 9))
       (.leaf (5, 8)))))
    (.branch 8
     (.branch 6
      (.leaf (5, 3))
      (.branch 7
       (.leaf (6, 5))
       (.leaf (8, 5))))
     (.branch 9
      (.leaf (8, 3))
      (.branch 10
       (.leaf (9, 8))
       (.leaf (11, 9))))))
   (.branch 16
    (.branch 13
     (.branch 12
      (.leaf (11, 3))
      (.leaf (1, 0)))
     (.branch 14
      (.leaf (1, 2))
      (.branch 15
       (.leaf (4, 7))
       (.leaf (7, 6)))))
    (.branch 19
     (.branch 17
      (.leaf (7, 4))
      (.branch 18
       (.leaf (10, 7))
       (.leaf (12, 2))))
     (.branch 20
      (.leaf (12, 4))
      (.branch 21
       (.leaf (12, 7))
       (.leaf (12, 10)))))))

/-- The rows of the cells. -/
def cellRows : Table (List (ℕ × GoldenCell 1)) :=
  (.branch 11
   (.branch 5
    (.branch 2
     (.branch 1
      (.leaf [(12, golden 20 (-12)), (13, golden 20 (-12))])
      (.leaf [(12, golden 20 (-12)), (13, golden 84 (-52)), (18, mk' 0 (-84) 0 52 0 0 0 0)]))
     (.branch 3
      (.leaf
       [(13, mk' 0 (-84) 0 52 0 0 0 0), (18, golden (-55) 34), (19, golden 13 (-8)), (20, golden
       13 (-8)), (21, golden 13 (-8))])
      (.branch 4
       (.leaf [(14, golden 10 (-6))])
       (.leaf [(14, mk' 0 (-26) 0 16 0 0 0 0), (20, golden 26 (-16))]))))
    (.branch 8
     (.branch 6
      (.leaf
       [(14, mk' 0 0 0 0 26 0 (-16) 0), (18, mk' 21 0 (-13) 0 0 (-21) 0 13), (19, mk' 21 0 (-13)
       0 0 21 0 (-13)), (20, mk' 0 0 0 0 0 34 0 (-21)), (21, golden 13 (-8))])
      (.branch 7
       (.leaf [(15, golden 20 (-12)), (16, golden 20 (-12))])
       (.leaf [(15, golden 20 (-12)), (16, golden 84 (-52)), (19, mk' 0 (-84) 0 52 0 0 0 0)])))
     (.branch 9
      (.leaf
       [(16, mk' 0 84 0 (-52) 0 0 0 0), (18, golden (-13) 8), (19, golden 55 (-34)), (20, golden
       13 (-8)), (21, golden (-13) 8)])
      (.branch 10
       (.leaf [(17, golden 10 (-6))])
       (.leaf [(17, mk' 0 (-26) 0 16 0 0 0 0), (20, golden 26 (-16))])))))
   (.branch 16
    (.branch 13
     (.branch 12
      (.leaf
       [(17, mk' 0 0 0 0 (-26) 0 16 0), (18, mk' 21 0 (-13) 0 0 21 0 (-13)), (19, mk' 21 0 (-13)
       0 0 (-21) 0 13), (20, mk' 0 0 0 0 0 (-34) 0 21), (21, golden 13 (-8))])
      (.leaf [(0, golden 20 (-12)), (1, golden 20 (-12))]))
     (.branch 14
      (.leaf [(0, golden 20 (-12)), (1, golden 84 (-52)), (2, mk' 0 (-84) 0 52 0 0 0 0)])
      (.branch 15
       (.leaf [(3, golden 10 (-6)), (4, mk' 0 (-26) 0 16 0 0 0 0), (5, mk' 0 0 0 0 (-26) 0 16 0)])
       (.leaf [(6, golden 20 (-12)), (7, golden 20 (-12))]))))
    (.branch 19
     (.branch 17
      (.leaf [(6, golden 20 (-12)), (7, golden 84 (-52)), (8, mk' 0 84 0 (-52) 0 0 0 0)])
      (.branch 18
       (.leaf
        [(9, golden 10 (-6)), (10, mk' 0 (-26) 0 16 0 0 0 0), (11, mk' 0 0 0 0 26 0 (-16) 0)])
       (.leaf
        [(1, mk' 0 (-84) 0 52 0 0 0 0), (2, golden (-55) 34), (5, mk' 21 0 (-13) 0 0 21 0 (-13)),
        (8, golden (-13) 8), (11, mk' 21 0 (-13) 0 0 (-21) 0 13)])))
     (.branch 20
      (.leaf
       [(2, golden 13 (-8)), (5, mk' 21 0 (-13) 0 0 (-21) 0 13), (7, mk' 0 (-84) 0 52 0 0 0 0),
       (8, golden 55 (-34)), (11, mk' 21 0 (-13) 0 0 21 0 (-13))])
      (.branch 21
       (.leaf
        [(2, golden 13 (-8)), (4, golden 26 (-16)), (5, mk' 0 0 0 0 0 (-34) 0 21), (8, golden 13
        (-8)), (10, golden 26 (-16)), (11, mk' 0 0 0 0 0 34 0 (-21))])
       (.leaf
        [(2, golden 13 (-8)), (5, golden 13 (-8)), (8, golden (-13) 8), (11, golden 13 (-8))]))))))

/-- The scales of the edges. -/
def edgeScale : Table (GoldenCell 1) :=
  (.branch 11
   (.branch 5
    (.branch 2
     (.branch 1
      (.leaf (golden 2 2))
      (.leaf (golden 2 2)))
     (.branch 3
      (.leaf (golden 4 8))
      (.branch 4
       (.leaf (golden 4 4))
       (.leaf (golden 4 4)))))
    (.branch 8
     (.branch 6
      (.leaf (golden 4 8))
      (.branch 7
       (.leaf (golden 2 2))
       (.leaf (golden 2 2))))
     (.branch 9
      (.leaf (golden 4 8))
      (.branch 10
       (.leaf (golden 4 4))
       (.leaf (golden 4 4))))))
   (.branch 16
    (.branch 13
     (.branch 12
      (.leaf (golden 4 8))
      (.leaf (golden 2 2)))
     (.branch 14
      (.leaf (golden 2 2))
      (.branch 15
       (.leaf (golden 4 4))
       (.leaf (golden 2 2)))))
    (.branch 19
     (.branch 17
      (.leaf (golden 2 2))
      (.branch 18
       (.leaf (golden 4 4))
       (.leaf (golden 4 8))))
     (.branch 20
      (.leaf (golden 4 8))
      (.branch 21
       (.leaf (golden 4 8))
       (.leaf (golden 4 8)))))))

/-- The table of the connection. -/
noncomputable def connTable : ConnTable (GoldenCell 1) where
  m := 22
  ends := edgeEnds.get
  S := cellRows.get
  Δ := edgeScale.get
  k := golden 16 0

/-- **The table of the connection passes its test.** -/
theorem connTable_check : connTable.check (coding 1) upper lower = true := by
  decide +kernel

/-- The automorphism `shiftOne` of the upper graph. -/
def shiftOne : upper.Automorphism where
  img a := ([3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 12] : List ℕ).getD a 0
  pre a := ([9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 12] : List ℕ).getD a 0

/-- The table of `shiftOne` passes its test. -/
theorem shiftOne_check : shiftOne.check = true := by
  decide +kernel

/-- The automorphism `shiftTwo` of the upper graph. -/
def shiftTwo : upper.Automorphism where
  img a := ([6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 12] : List ℕ).getD a 0
  pre a := ([6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 12] : List ℕ).getD a 0

/-- The table of `shiftTwo` passes its test. -/
theorem shiftTwo_check : shiftTwo.check = true := by
  decide +kernel

/-- The automorphism `shiftThree` of the upper graph. -/
def shiftThree : upper.Automorphism where
  img a := ([9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 12] : List ℕ).getD a 0
  pre a := ([3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 12] : List ℕ).getD a 0

end FarTopology.Subfactor.Cyclic
