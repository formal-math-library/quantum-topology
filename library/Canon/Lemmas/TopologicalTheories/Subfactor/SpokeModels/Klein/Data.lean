import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.Tabulation
import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.GoldenCell
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table

/-!
# The connection of the spoke graphs with the Klein group

The biunitary connection on two copies of the graph with four arms of length three whose ends
form the group `ℤ/2 × ℤ/2`: at the centre the cells are `1 / d` on the diagonal, `d = 2 + √5`,
and a real skew conference matrix off it. The translations permute the arms.

## Main results

* `FarTopology.Subfactor.Klein.connTable_check`: the test of the connection.
-/

open SmallIndexSubfactors.ExtendedHaagerup (Table)

namespace FarTopology.Subfactor.Klein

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

/-- The parities in the lower graph. -/
def lowerEven : Table Bool :=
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

/-- The weights of the lower graph, times the eigenvalue at the odd vertices. -/
def lowerWeight : Table (GoldenCell 1) :=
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

/-- The lower graph. -/
noncomputable def lower : GraphTable (GoldenCell 1) where
  n := 13
  nb := lowerNb.get
  even := lowerEven.get
  w := lowerWeight.get
  U := golden 2 2

/-- The table of the lower graph passes its test. -/
theorem lower_check : lower.check (coding 1) = true := by
  decide +kernel

/-- The ends of the vertical edges. -/
def edgeEnds : Table (ℕ × ℕ) :=
  (.branch 12
   (.branch 6
    (.branch 3
     (.branch 1
      (.leaf (0, 1))
      (.branch 2
       (.leaf (2, 1))
       (.leaf (2, 12))))
     (.branch 4
      (.leaf (3, 4))
      (.branch 5
       (.leaf (5, 4))
       (.leaf (5, 12)))))
    (.branch 9
     (.branch 7
      (.leaf (6, 7))
      (.branch 8
       (.leaf (8, 7))
       (.leaf (8, 12))))
     (.branch 10
      (.leaf (9, 10))
      (.branch 11
       (.leaf (11, 10))
       (.leaf (11, 12))))))
   (.branch 18
    (.branch 15
     (.branch 13
      (.leaf (1, 0))
      (.branch 14
       (.leaf (1, 2))
       (.leaf (12, 2))))
     (.branch 16
      (.leaf (4, 3))
      (.branch 17
       (.leaf (4, 5))
       (.leaf (12, 5)))))
    (.branch 21
     (.branch 19
      (.leaf (7, 6))
      (.branch 20
       (.leaf (7, 8))
       (.leaf (12, 8))))
     (.branch 22
      (.leaf (10, 9))
      (.branch 23
       (.leaf (10, 11))
       (.leaf (12, 11)))))))

/-- The rows of the cells. -/
def cellRows : Table (List (ℕ × GoldenCell 1)) :=
  (.branch 12
   (.branch 6
    (.branch 3
     (.branch 1
      (.leaf [(12, golden 20 (-12)), (13, golden 20 (-12))])
      (.branch 2
       (.leaf [(12, golden 20 (-12)), (13, golden 84 (-52)), (14, mk' 0 (-84) 0 52 0 0 0 0)])
       (.leaf
        [(13, mk' 0 (-84) 0 52 0 0 0 0), (14, golden (-55) 34), (17, golden 13 (-8)), (20, golden
        13 (-8)), (23, golden 13 (-8))])))
     (.branch 4
      (.leaf [(15, golden 20 (-12)), (16, golden 20 (-12))])
      (.branch 5
       (.leaf [(15, golden 20 (-12)), (16, golden 84 (-52)), (17, mk' 0 (-84) 0 52 0 0 0 0)])
       (.leaf
        [(14, golden (-13) 8), (16, mk' 0 (-84) 0 52 0 0 0 0), (17, golden (-55) 34), (20, golden
        (-13) 8), (23, golden 13 (-8))]))))
    (.branch 9
     (.branch 7
      (.leaf [(18, golden 20 (-12)), (19, golden 20 (-12))])
      (.branch 8
       (.leaf [(18, golden 20 (-12)), (19, golden 84 (-52)), (20, mk' 0 (-84) 0 52 0 0 0 0)])
       (.leaf
        [(14, golden (-13) 8), (17, golden 13 (-8)), (19, mk' 0 (-84) 0 52 0 0 0 0), (20, golden
        (-55) 34), (23, golden (-13) 8)])))
     (.branch 10
      (.leaf [(21, golden 20 (-12)), (22, golden 20 (-12))])
      (.branch 11
       (.leaf [(21, golden 20 (-12)), (22, golden 84 (-52)), (23, mk' 0 (-84) 0 52 0 0 0 0)])
       (.leaf
        [(14, golden (-13) 8), (17, golden (-13) 8), (20, golden 13 (-8)), (22, mk' 0 (-84) 0 52
        0 0 0 0), (23, golden (-55) 34)])))))
   (.branch 18
    (.branch 15
     (.branch 13
      (.leaf [(0, golden 20 (-12)), (1, golden 20 (-12))])
      (.branch 14
       (.leaf [(0, golden 20 (-12)), (1, golden 84 (-52)), (2, mk' 0 (-84) 0 52 0 0 0 0)])
       (.leaf
        [(1, mk' 0 (-84) 0 52 0 0 0 0), (2, golden (-55) 34), (5, golden (-13) 8), (8, golden
        (-13) 8), (11, golden (-13) 8)])))
     (.branch 16
      (.leaf [(3, golden 20 (-12)), (4, golden 20 (-12))])
      (.branch 17
       (.leaf [(3, golden 20 (-12)), (4, golden 84 (-52)), (5, mk' 0 (-84) 0 52 0 0 0 0)])
       (.leaf
        [(2, golden 13 (-8)), (4, mk' 0 (-84) 0 52 0 0 0 0), (5, golden (-55) 34), (8, golden 13
        (-8)), (11, golden (-13) 8)]))))
    (.branch 21
     (.branch 19
      (.leaf [(6, golden 20 (-12)), (7, golden 20 (-12))])
      (.branch 20
       (.leaf [(6, golden 20 (-12)), (7, golden 84 (-52)), (8, mk' 0 (-84) 0 52 0 0 0 0)])
       (.leaf
        [(2, golden 13 (-8)), (5, golden (-13) 8), (7, mk' 0 (-84) 0 52 0 0 0 0), (8, golden
        (-55) 34), (11, golden 13 (-8))])))
     (.branch 22
      (.leaf [(9, golden 20 (-12)), (10, golden 20 (-12))])
      (.branch 23
       (.leaf [(9, golden 20 (-12)), (10, golden 84 (-52)), (11, mk' 0 (-84) 0 52 0 0 0 0)])
       (.leaf
        [(2, golden 13 (-8)), (5, golden 13 (-8)), (8, golden (-13) 8), (10, mk' 0 (-84) 0 52 0 0
        0 0), (11, golden (-55) 34)]))))))

/-- The scales of the edges. -/
def edgeScale : Table (GoldenCell 1) :=
  (.branch 12
   (.branch 6
    (.branch 3
     (.branch 1
      (.leaf (golden 2 2))
      (.branch 2
       (.leaf (golden 2 2))
       (.leaf (golden 4 8))))
     (.branch 4
      (.leaf (golden 2 2))
      (.branch 5
       (.leaf (golden 2 2))
       (.leaf (golden 4 8)))))
    (.branch 9
     (.branch 7
      (.leaf (golden 2 2))
      (.branch 8
       (.leaf (golden 2 2))
       (.leaf (golden 4 8))))
     (.branch 10
      (.leaf (golden 2 2))
      (.branch 11
       (.leaf (golden 2 2))
       (.leaf (golden 4 8))))))
   (.branch 18
    (.branch 15
     (.branch 13
      (.leaf (golden 2 2))
      (.branch 14
       (.leaf (golden 2 2))
       (.leaf (golden 4 8))))
     (.branch 16
      (.leaf (golden 2 2))
      (.branch 17
       (.leaf (golden 2 2))
       (.leaf (golden 4 8)))))
    (.branch 21
     (.branch 19
      (.leaf (golden 2 2))
      (.branch 20
       (.leaf (golden 2 2))
       (.leaf (golden 4 8))))
     (.branch 22
      (.leaf (golden 2 2))
      (.branch 23
       (.leaf (golden 2 2))
       (.leaf (golden 4 8)))))))

/-- The table of the connection. -/
noncomputable def connTable : ConnTable (GoldenCell 1) where
  m := 24
  ends := edgeEnds.get
  S := cellRows.get
  Δ := edgeScale.get
  k := golden 16 0

/-- **The table of the connection passes its test.** -/
theorem connTable_check : connTable.check (coding 1) upper lower = true := by
  decide +kernel

/-- The automorphism `shiftFirst` of the upper graph. -/
def shiftFirst : upper.Automorphism where
  img a := ([3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8, 12] : List ℕ).getD a 0
  pre a := ([3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8, 12] : List ℕ).getD a 0

/-- The table of `shiftFirst` passes its test. -/
theorem shiftFirst_check : shiftFirst.check = true := by
  decide +kernel

/-- The automorphism `shiftSecond` of the upper graph. -/
def shiftSecond : upper.Automorphism where
  img a := ([6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 12] : List ℕ).getD a 0
  pre a := ([6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 12] : List ℕ).getD a 0

/-- The table of `shiftSecond` passes its test. -/
theorem shiftSecond_check : shiftSecond.check = true := by
  decide +kernel

/-- The automorphism `shiftBoth` of the upper graph. -/
def shiftBoth : upper.Automorphism where
  img a := ([9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 1, 2, 12] : List ℕ).getD a 0
  pre a := ([9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 1, 2, 12] : List ℕ).getD a 0

/-- The table of `shiftBoth` passes its test. -/
theorem shiftBoth_check : shiftBoth.check = true := by
  decide +kernel

end FarTopology.Subfactor.Klein
