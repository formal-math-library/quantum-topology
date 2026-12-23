import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Ring
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Table

/-!
# The field table `depthTwoSquare`

The rows, in the unscaled gauge, of a flat field from
`depthTwo`
to
`depthTwo ⊗ depthTwo`.
The edges of products are numbered by `SparseRow.pairKey`, associated to the left. The entry at
the pair `(4, 0)` out of the base vertex is not zero.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.depthTwoSquareField`: the row of a target edge.
-/

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

/-- The rows of the field at the edges of the target. -/
noncomputable def depthTwoSquareFieldTable : Table (List (ℕ × CellInt)) :=
  (.branch 779
   (.branch 435
    (.branch 229
     (.branch 84
      (.branch 39
       (.branch 4
        (.leaf [])
        (.branch 5
         (.leaf [(0, ⟨⟨250, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [])))
       (.branch 82
        (.branch 40
         (.leaf [(1, ⟨⟨0, 0, 0⟩, ⟨2500, -1250, 0⟩⟩)])
         (.leaf [(2, ⟨⟨0, 0, 0⟩, ⟨1250, 0, 0⟩⟩)]))
        (.branch 83
         (.leaf [(1, ⟨⟨0, 0, 0⟩, ⟨3500, -1650, 200⟩⟩)])
         (.leaf [(2, ⟨⟨0, 500, -250⟩, ⟨0, 0, 0⟩⟩)]))))
      (.branch 157
       (.branch 155
        (.branch 114
         (.leaf [])
         (.leaf [(4, ⟨⟨31650, -16850, 2200⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 156
         (.leaf [(3, ⟨⟨250, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(4, ⟨⟨500, -300, 50⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 200
        (.branch 199
         (.leaf [(5, ⟨⟨250, -300, 50⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(4, ⟨⟨-3840, 2060, -270⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 201
         (.leaf [(5, ⟨⟨0, 0, 0⟩, ⟨3750, -1250, 0⟩⟩)])
         (.leaf [])))))
     (.branch 345
      (.branch 274
       (.branch 272
        (.branch 230
         (.leaf [(6, ⟨⟨0, 0, 0⟩, ⟨1250, 0, 0⟩⟩)])
         (.leaf [(7, ⟨⟨-2500, 1750, -250⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 273
         (.leaf [(6, ⟨⟨0, 500, -250⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(7, ⟨⟨1250, 500, -250⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 317
        (.branch 316
         (.leaf [(8, ⟨⟨1250, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(7, ⟨⟨121250, -60000, 7500⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 318
         (.leaf [(8, ⟨⟨-2500, 1500, -250⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf []))))
      (.branch 390
       (.branch 347
        (.branch 346
         (.leaf [])
         (.leaf [(9, ⟨⟨250, -300, 50⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 389
         (.leaf [(10, ⟨⟨0, 0, 0⟩, ⟨1592, -854, 112⟩⟩)])
         (.leaf [(9, ⟨⟨0, 0, 0⟩, ⟨3750, -1250, 0⟩⟩)])))
       (.branch 433
        (.branch 391
         (.leaf [(10, ⟨⟨0, 0, 0⟩, ⟨7500, -3000, 250⟩⟩)])
         (.leaf [(11, ⟨⟨0, 0, 0⟩, ⟨3750, -1750, 250⟩⟩)]))
        (.branch 434
         (.leaf [(10, ⟨⟨0, 0, 0⟩, ⟨-300, 110, -10⟩⟩)])
         (.leaf [(11, ⟨⟨500, -250, 0⟩, ⟨0, 0, 0⟩⟩)]))))))
    (.branch 581
     (.branch 508
      (.branch 463
       (.branch 436
        (.leaf [])
        (.branch 462
         (.leaf [])
         (.leaf [])))
       (.branch 506
        (.branch 464
         (.leaf [(12, ⟨⟨1250, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(13, ⟨⟨-60000, 33750, -5000⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 507
         (.leaf [(12, ⟨⟨-2500, 1500, -250⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(13, ⟨⟨-3750, 6250, -1250⟩, ⟨0, 0, 0⟩⟩)]))))
      (.branch 554
       (.branch 552
        (.branch 551
         (.leaf [(14, ⟨⟨-1250, 4750, -1000⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(13, ⟨⟨50, -130, 40⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 553
         (.leaf [(14, ⟨⟨-2500, 10000, -2500⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [])))
       (.branch 579
        (.branch 555
         (.leaf [])
         (.leaf []))
        (.branch 580
         (.leaf [])
         (.leaf [(15, ⟨⟨0, 0, 0⟩, ⟨3750, -1750, 250⟩⟩)])))))
     (.branch 673
      (.branch 626
       (.branch 624
        (.branch 623
         (.leaf [(16, ⟨⟨-750, 1250, -250⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(15, ⟨⟨500, -250, 0⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 625
         (.leaf [(16, ⟨⟨1500, -1500, 250⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(17, ⟨⟨1000, -1250, 250⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 671
        (.branch 670
         (.leaf [(18, ⟨⟨1000, -1250, 250⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(16, ⟨⟨750, -1250, 250⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 672
         (.leaf [(17, ⟨⟨-500, 600, -100⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(18, ⟨⟨-1000, -2000, 500⟩, ⟨0, 0, 0⟩⟩)]))))
      (.branch 718
       (.branch 716
        (.branch 715
         (.leaf [])
         (.leaf [(16, ⟨⟨750, -1250, 250⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 717
         (.leaf [(17, ⟨⟨-1000, -2000, 500⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [])))
       (.branch 735
        (.branch 734
         (.leaf [(18, ⟨⟨-500, 600, -100⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf []))
        (.branch 736
         (.leaf [(19, ⟨⟨-1250, 4750, -1000⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(20, ⟨⟨50, 70, -20⟩, ⟨0, 0, 0⟩⟩)])))))))
   (.branch 1087
    (.branch 928
     (.branch 819
      (.branch 782
       (.branch 780
        (.leaf [(19, ⟨⟨-2500, 10000, -2500⟩, ⟨0, 0, 0⟩⟩)])
        (.branch 781
         (.leaf [(20, ⟨⟨-1250, 7250, -1750⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(21, ⟨⟨1250, -2750, 750⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 817
        (.branch 783
         (.leaf [(22, ⟨⟨1250, -2750, 750⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(23, ⟨⟨1250, -2750, 750⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 818
         (.leaf [])
         (.leaf [(21, ⟨⟨1250, -2750, 750⟩, ⟨0, 0, 0⟩⟩)]))))
      (.branch 865
       (.branch 821
        (.branch 820
         (.leaf [(20, ⟨⟨200, -250, 50⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨-500, 0, 0⟩,
             ⟨0, 0, 0⟩⟩)])
         (.leaf [(22, ⟨⟨-500, 250, 0⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 864
         (.leaf [(23, ⟨⟨-500, 250, 0⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(20, ⟨⟨-1250, -1750, 500⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨6250, 0,
             0⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 910
        (.branch 909
         (.leaf [(23, ⟨⟨0, 0, 0⟩, ⟨-2500, 0, 0⟩⟩)])
         (.leaf [(20, ⟨⟨-1250, -1750, 500⟩, ⟨0, 0, 0⟩⟩), (21, ⟨⟨6250, 0,
             0⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 927
         (.leaf [(22, ⟨⟨0, 0, 0⟩, ⟨-2500, 0, 0⟩⟩)])
         (.leaf [])))))
     (.branch 1020
      (.branch 975
       (.branch 930
        (.branch 929
         (.leaf [(24, ⟨⟨1000, -1250, 250⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(25, ⟨⟨375, -175, 25⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 974
         (.leaf [(26, ⟨⟨-125, 275, -75⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(24, ⟨⟨-500, 600, -100⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 977
        (.branch 976
         (.leaf [(25, ⟨⟨-1000, 600, -100⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(26, ⟨⟨-500, 600, -100⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 1019
         (.leaf [(27, ⟨⟨-500, 0, 0⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(24, ⟨⟨-1000, -2000, 500⟩, ⟨0, 0, 0⟩⟩)]))))
      (.branch 1083
       (.branch 1022
        (.branch 1021
         (.leaf [(25, ⟨⟨14000, -1000, -500⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf []))
        (.branch 1063
         (.leaf [(26, ⟨⟨-500, 600, -100⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(25, ⟨⟨-305, 245, -40⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 1085
        (.branch 1084
         (.leaf [])
         (.leaf [(28, ⟨⟨1250, -2750, 750⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 1086
         (.leaf [(28, ⟨⟨-500, 250, 0⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf []))))))
    (.branch 1284
     (.branch 1193
      (.branch 1171
       (.branch 1137
        (.leaf [(29, ⟨⟨0, 0, 0⟩, ⟨0, 1500, -250⟩⟩)])
        (.branch 1138
         (.leaf [(28, ⟨⟨0, 0, 0⟩, ⟨-2500, 0, 0⟩⟩)])
         (.leaf [])))
       (.branch 1173
        (.branch 1172
         (.leaf [])
         (.leaf []))
        (.branch 1174
         (.leaf [])
         (.leaf [(30, ⟨⟨-500, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))))
      (.branch 1240
       (.branch 1195
        (.branch 1194
         (.leaf [])
         (.leaf [(31, ⟨⟨1000, -1250, 250⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 1196
         (.leaf [(32, ⟨⟨-125, 275, -75⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(34, ⟨⟨375, -175, 25⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 1242
        (.branch 1241
         (.leaf [(31, ⟨⟨-1000, -2000, 500⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(32, ⟨⟨-500, 600, -100⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 1243
         (.leaf [(34, ⟨⟨14000, -1000, -500⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [])))))
     (.branch 1352
      (.branch 1326
       (.branch 1324
        (.branch 1323
         (.leaf [(34, ⟨⟨-305, 245, -40⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(31, ⟨⟨-500, 600, -100⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 1325
         (.leaf [(32, ⟨⟨-500, 600, -100⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(33, ⟨⟨-500, 0, 0⟩, ⟨0, 0, 0⟩⟩)])))
       (.branch 1350
        (.branch 1349
         (.leaf [(34, ⟨⟨-1000, 600, -100⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf []))
        (.branch 1351
         (.leaf [(35, ⟨⟨1250, -2750, 750⟩, ⟨0, 0, 0⟩⟩)])
         (.leaf [(35, ⟨⟨-500, 250, 0⟩, ⟨0, 0, 0⟩⟩)]))))
      (.branch 1430
       (.branch 1396
        (.branch 1353
         (.leaf [(36, ⟨⟨0, 0, 0⟩, ⟨0, 1500, -250⟩⟩)])
         (.leaf []))
        (.branch 1397
         (.leaf [(35, ⟨⟨0, 0, 0⟩, ⟨-2500, 0, 0⟩⟩)])
         (.leaf [])))
       (.branch 1432
        (.branch 1431
         (.leaf [])
         (.leaf [(37, ⟨⟨-500, 0, 0⟩, ⟨0, 0, 0⟩⟩)]))
        (.branch 1433
         (.leaf [])
         (.leaf []))))))))

/-- The row of the field at a target edge. -/
noncomputable def depthTwoSquareField (q : ℕ) : List (ℕ × CellInt) :=
  depthTwoSquareFieldTable.get q

end ExtendedHaagerup

end SmallIndexSubfactors
