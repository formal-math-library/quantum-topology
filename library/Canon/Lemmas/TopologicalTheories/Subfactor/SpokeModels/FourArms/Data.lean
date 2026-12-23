import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.Tabulation
import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.GoldenCell
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table

/-!
# The connection of the 4442 graphs

The biunitary connection on two copies of the graph with three arms of length four and one of
length two. At the centre the cells of the long arms form a circulant with diagonal `-1 / (3 d)`,
`d = 2 + √5`, bordered by the short arm.

## Main results

* `FarTopology.Subfactor.FourArms.connTable_check`: the test of the connection.
-/

open SmallIndexSubfactors.ExtendedHaagerup (Table)

namespace FarTopology.Subfactor.FourArms

open GoldenCell

/-- The neighbours in the upper graph. -/
def upperNb : Table (List ℕ) :=
  (.branch 7
   (.branch 3
    (.branch 1
     (.leaf [1])
     (.branch 2
      (.leaf [0, 2])
      (.leaf [1, 3])))
    (.branch 5
     (.branch 4
      (.leaf [2, 12])
      (.leaf [5]))
     (.branch 6
      (.leaf [4, 6])
      (.leaf [5, 7]))))
   (.branch 11
    (.branch 9
     (.branch 8
      (.leaf [6, 12])
      (.leaf [9]))
     (.branch 10
      (.leaf [8, 10])
      (.leaf [9, 11])))
    (.branch 13
     (.branch 12
      (.leaf [10, 12])
      (.leaf [3, 7, 11, 13]))
     (.branch 14
      (.leaf [12, 14])
      (.leaf [13])))))

/-- The parities in the upper graph. -/
def upperEven : Table Bool :=
  (.branch 7
   (.branch 3
    (.branch 1
     (.leaf true)
     (.branch 2
      (.leaf false)
      (.leaf true)))
    (.branch 5
     (.branch 4
      (.leaf false)
      (.leaf true))
     (.branch 6
      (.leaf false)
      (.leaf true))))
   (.branch 11
    (.branch 9
     (.branch 8
      (.leaf false)
      (.leaf true))
     (.branch 10
      (.leaf false)
      (.leaf true)))
    (.branch 13
     (.branch 12
      (.leaf false)
      (.leaf true))
     (.branch 14
      (.leaf false)
      (.leaf true)))))

/-- The weights of the upper graph, times the eigenvalue at the odd vertices. -/
def upperWeight : Table (GoldenCell 3) :=
  (.branch 7
   (.branch 3
    (.branch 1
     (.leaf (golden 1 0))
     (.branch 2
      (.leaf (golden 2 2))
      (.leaf (golden 1 2))))
    (.branch 5
     (.branch 4
      (.leaf (golden 4 8))
      (.leaf (golden 1 0)))
     (.branch 6
      (.leaf (golden 2 2))
      (.leaf (golden 1 2)))))
   (.branch 11
    (.branch 9
     (.branch 8
      (.leaf (golden 4 8))
      (.leaf (golden 1 0)))
     (.branch 10
      (.leaf (golden 2 2))
      (.leaf (golden 1 2))))
    (.branch 13
     (.branch 12
      (.leaf (golden 4 8))
      (.leaf (golden 3 6)))
     (.branch 14
      (.leaf (golden 6 6))
      (.leaf (golden 3 0))))))

/-- The upper graph. -/
noncomputable def upper : GraphTable (GoldenCell 3) where
  n := 15
  nb := upperNb.get
  even := upperEven.get
  w := upperWeight.get
  U := golden 2 2

/-- The table of the upper graph passes its test. -/
theorem upper_check : upper.check (coding 3) = true := by
  decide +kernel

/-- The neighbours in the lower graph. -/
def lowerNb : Table (List ℕ) :=
  (.branch 7
   (.branch 3
    (.branch 1
     (.leaf [1])
     (.branch 2
      (.leaf [0, 2])
      (.leaf [1, 3])))
    (.branch 5
     (.branch 4
      (.leaf [2, 12])
      (.leaf [5]))
     (.branch 6
      (.leaf [4, 6])
      (.leaf [5, 7]))))
   (.branch 11
    (.branch 9
     (.branch 8
      (.leaf [6, 12])
      (.leaf [9]))
     (.branch 10
      (.leaf [8, 10])
      (.leaf [9, 11])))
    (.branch 13
     (.branch 12
      (.leaf [10, 12])
      (.leaf [3, 7, 11, 13]))
     (.branch 14
      (.leaf [12, 14])
      (.leaf [13])))))

/-- The parities in the lower graph. -/
def lowerEven : Table Bool :=
  (.branch 7
   (.branch 3
    (.branch 1
     (.leaf true)
     (.branch 2
      (.leaf false)
      (.leaf true)))
    (.branch 5
     (.branch 4
      (.leaf false)
      (.leaf true))
     (.branch 6
      (.leaf false)
      (.leaf true))))
   (.branch 11
    (.branch 9
     (.branch 8
      (.leaf false)
      (.leaf true))
     (.branch 10
      (.leaf false)
      (.leaf true)))
    (.branch 13
     (.branch 12
      (.leaf false)
      (.leaf true))
     (.branch 14
      (.leaf false)
      (.leaf true)))))

/-- The weights of the lower graph, times the eigenvalue at the odd vertices. -/
def lowerWeight : Table (GoldenCell 3) :=
  (.branch 7
   (.branch 3
    (.branch 1
     (.leaf (golden 1 0))
     (.branch 2
      (.leaf (golden 2 2))
      (.leaf (golden 1 2))))
    (.branch 5
     (.branch 4
      (.leaf (golden 4 8))
      (.leaf (golden 1 0)))
     (.branch 6
      (.leaf (golden 2 2))
      (.leaf (golden 1 2)))))
   (.branch 11
    (.branch 9
     (.branch 8
      (.leaf (golden 4 8))
      (.leaf (golden 1 0)))
     (.branch 10
      (.leaf (golden 2 2))
      (.leaf (golden 1 2))))
    (.branch 13
     (.branch 12
      (.leaf (golden 4 8))
      (.leaf (golden 3 6)))
     (.branch 14
      (.leaf (golden 6 6))
      (.leaf (golden 3 0))))))

/-- The lower graph. -/
noncomputable def lower : GraphTable (GoldenCell 3) where
  n := 15
  nb := lowerNb.get
  even := lowerEven.get
  w := lowerWeight.get
  U := golden 2 2

/-- The table of the lower graph passes its test. -/
theorem lower_check : lower.check (coding 3) = true := by
  decide +kernel

/-- The ends of the vertical edges. -/
def edgeEnds : Table (ℕ × ℕ) :=
  (.branch 14
   (.branch 7
    (.branch 3
     (.branch 1
      (.leaf (0, 1))
      (.branch 2
       (.leaf (2, 1))
       (.leaf (2, 3))))
     (.branch 5
      (.branch 4
       (.leaf (12, 3))
       (.leaf (4, 5)))
      (.branch 6
       (.leaf (6, 5))
       (.leaf (6, 7)))))
    (.branch 10
     (.branch 8
      (.leaf (12, 7))
      (.branch 9
       (.leaf (8, 9))
       (.leaf (10, 9))))
     (.branch 12
      (.branch 11
       (.leaf (10, 11))
       (.leaf (12, 11)))
      (.branch 13
       (.leaf (12, 13))
       (.leaf (14, 13))))))
   (.branch 21
    (.branch 17
     (.branch 15
      (.leaf (1, 0))
      (.branch 16
       (.leaf (1, 2))
       (.leaf (3, 2))))
     (.branch 19
      (.branch 18
       (.leaf (3, 12))
       (.leaf (5, 4)))
      (.branch 20
       (.leaf (5, 6))
       (.leaf (7, 6)))))
    (.branch 24
     (.branch 22
      (.leaf (7, 12))
      (.branch 23
       (.leaf (9, 8))
       (.leaf (9, 10))))
     (.branch 26
      (.branch 25
       (.leaf (11, 10))
       (.leaf (11, 12)))
      (.branch 27
       (.leaf (13, 12))
       (.leaf (13, 14)))))))

/-- The rows of the cells. -/
def cellRows : Table (List (ℕ × GoldenCell 3)) :=
  (.branch 14
   (.branch 7
    (.branch 3
     (.branch 1
      (.leaf [(14, golden 540 (-324)), (15, golden 540 (-324))])
      (.branch 2
       (.leaf
        [(14, golden 540 (-324)), (15, golden 2268 (-1404)), (16, mk' 0 (-2268) 0 1404 0 0 0 0)])
       (.leaf
        [(15, mk' 0 (-2268) 0 1404 0 0 0 0), (16, golden (-1485) 918), (17, golden 351 (-216))])))
     (.branch 5
      (.branch 4
       (.leaf
        [(16, golden 351 (-216)), (17, golden 495 (-306)), (21, mk' 495 0 (-306) 0 (-117) 0 72
        0), (25, mk' 495 0 (-306) 0 117 0 (-72) 0), (26, mk' 0 (-252) 0 156 0 0 0 0)])
       (.leaf [(18, golden 540 (-324)), (19, golden 540 (-324))]))
      (.branch 6
       (.leaf
        [(18, golden 540 (-324)), (19, golden 2268 (-1404)), (20, mk' 0 (-2268) 0 1404 0 0 0 0)])
       (.leaf
        [(19, mk' 0 (-2268) 0 1404 0 0 0 0), (20, golden (-1485) 918), (21, golden 351 (-216))]))))
    (.branch 10
     (.branch 8
      (.leaf
       [(17, mk' 495 0 (-306) 0 117 0 (-72) 0), (20, golden 351 (-216)), (21, golden 495 (-306)),
       (25, mk' 495 0 (-306) 0 (-117) 0 72 0), (26, mk' 0 (-252) 0 156 0 0 0 0)])
      (.branch 9
       (.leaf [(22, golden 540 (-324)), (23, golden 540 (-324))])
       (.leaf
        [(22, golden 540 (-324)), (23, golden 2268 (-1404)), (24, mk' 0 (-2268) 0 1404 0 0 0 0)])))
     (.branch 12
      (.branch 11
       (.leaf
        [(23, mk' 0 (-2268) 0 1404 0 0 0 0), (24, golden (-1485) 918), (25, golden 351 (-216))])
       (.leaf
        [(17, mk' 495 0 (-306) 0 (-117) 0 72 0), (21, mk' 495 0 (-306) 0 117 0 (-72) 0), (24,
        golden 351 (-216)), (25, golden 495 (-306)), (26, mk' 0 (-252) 0 156 0 0 0 0)]))
      (.branch 13
       (.leaf
        [(17, mk' 0 (-252) 0 156 0 0 0 0), (21, mk' 0 (-252) 0 156 0 0 0 0), (25, mk' 0 (-252) 0
        156 0 0 0 0), (26, golden (-84) 52), (27, golden 20 (-12))])
       (.leaf [(26, golden 20 (-12)), (27, golden (-20) 12)])))))
   (.branch 21
    (.branch 17
     (.branch 15
      (.leaf [(0, golden 540 (-324)), (1, golden 540 (-324))])
      (.branch 16
       (.leaf
        [(0, golden 540 (-324)), (1, golden 2268 (-1404)), (2, mk' 0 (-2268) 0 1404 0 0 0 0)])
       (.leaf
        [(1, mk' 0 (-2268) 0 1404 0 0 0 0), (2, golden (-1485) 918), (3, golden 351 (-216))])))
     (.branch 19
      (.branch 18
       (.leaf
        [(2, golden 351 (-216)), (3, golden 495 (-306)), (7, mk' 495 0 (-306) 0 (-117) 0 72 0),
        (11, mk' 495 0 (-306) 0 117 0 (-72) 0), (12, mk' 0 (-252) 0 156 0 0 0 0)])
       (.leaf [(4, golden 540 (-324)), (5, golden 540 (-324))]))
      (.branch 20
       (.leaf
        [(4, golden 540 (-324)), (5, golden 2268 (-1404)), (6, mk' 0 (-2268) 0 1404 0 0 0 0)])
       (.leaf
        [(5, mk' 0 (-2268) 0 1404 0 0 0 0), (6, golden (-1485) 918), (7, golden 351 (-216))]))))
    (.branch 24
     (.branch 22
      (.leaf
       [(3, mk' 495 0 (-306) 0 117 0 (-72) 0), (6, golden 351 (-216)), (7, golden 495 (-306)),
       (11, mk' 495 0 (-306) 0 (-117) 0 72 0), (12, mk' 0 (-252) 0 156 0 0 0 0)])
      (.branch 23
       (.leaf [(8, golden 540 (-324)), (9, golden 540 (-324))])
       (.leaf
        [(8, golden 540 (-324)), (9, golden 2268 (-1404)), (10, mk' 0 (-2268) 0 1404 0 0 0 0)])))
     (.branch 26
      (.branch 25
       (.leaf
        [(9, mk' 0 (-2268) 0 1404 0 0 0 0), (10, golden (-1485) 918), (11, golden 351 (-216))])
       (.leaf
        [(3, mk' 495 0 (-306) 0 (-117) 0 72 0), (7, mk' 495 0 (-306) 0 117 0 (-72) 0), (10,
        golden 351 (-216)), (11, golden 495 (-306)), (12, mk' 0 (-252) 0 156 0 0 0 0)]))
      (.branch 27
       (.leaf
        [(3, mk' 0 (-252) 0 156 0 0 0 0), (7, mk' 0 (-252) 0 156 0 0 0 0), (11, mk' 0 (-252) 0
        156 0 0 0 0), (12, golden (-84) 52), (13, golden 20 (-12))])
       (.leaf [(12, golden 20 (-12)), (13, golden (-20) 12)]))))))

/-- The scales of the edges. -/
def edgeScale : Table (GoldenCell 3) :=
  (.branch 14
   (.branch 7
    (.branch 3
     (.branch 1
      (.leaf (golden 2 2))
      (.branch 2
       (.leaf (golden 2 2))
       (.leaf (golden 4 8))))
     (.branch 5
      (.branch 4
       (.leaf (golden 4 8))
       (.leaf (golden 2 2)))
      (.branch 6
       (.leaf (golden 2 2))
       (.leaf (golden 4 8)))))
    (.branch 10
     (.branch 8
      (.leaf (golden 4 8))
      (.branch 9
       (.leaf (golden 2 2))
       (.leaf (golden 2 2))))
     (.branch 12
      (.branch 11
       (.leaf (golden 4 8))
       (.leaf (golden 4 8)))
      (.branch 13
       (.leaf (golden 18 18))
       (.leaf (golden 18 18))))))
   (.branch 21
    (.branch 17
     (.branch 15
      (.leaf (golden 2 2))
      (.branch 16
       (.leaf (golden 2 2))
       (.leaf (golden 4 8))))
     (.branch 19
      (.branch 18
       (.leaf (golden 4 8))
       (.leaf (golden 2 2)))
      (.branch 20
       (.leaf (golden 2 2))
       (.leaf (golden 4 8)))))
    (.branch 24
     (.branch 22
      (.leaf (golden 4 8))
      (.branch 23
       (.leaf (golden 2 2))
       (.leaf (golden 2 2))))
     (.branch 26
      (.branch 25
       (.leaf (golden 4 8))
       (.leaf (golden 4 8)))
      (.branch 27
       (.leaf (golden 18 18))
       (.leaf (golden 18 18)))))))

/-- The table of the connection. -/
noncomputable def connTable : ConnTable (GoldenCell 3) where
  m := 28
  ends := edgeEnds.get
  S := cellRows.get
  Δ := edgeScale.get
  k := golden 432 0

/-- **The table of the connection passes its test.** -/
theorem connTable_check : connTable.check (coding 3) upper lower = true := by
  decide +kernel

/-- The automorphism `rotation` of the upper graph. -/
def rotation : upper.Automorphism where
  img a := ([4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 12, 13, 14] : List ℕ).getD a 0
  pre a := ([8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14] : List ℕ).getD a 0

/-- The table of `rotation` passes its test. -/
theorem rotation_check : rotation.check = true := by
  decide +kernel

end FarTopology.Subfactor.FourArms
