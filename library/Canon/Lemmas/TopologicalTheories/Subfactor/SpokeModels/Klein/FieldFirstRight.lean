import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.Data

/-!
# A table of a field from the algebra object times the translation to the square

The rows of a field between two products of connections, in the numbering of
`FarTopology.Subfactor.Tabulation.comp`.

## Main definitions

* `FarTopology.Subfactor.Klein.shiftFirstFieldRight`
-/

open SmallIndexSubfactors.ExtendedHaagerup (Table)

namespace FarTopology.Subfactor.Klein

open GoldenCell

/-- The rows of the field from the algebra object times the translation to the square.
Its entry at row `14450`, column `694` is positive. -/
def shiftFirstFieldRight : Table (List (ℕ × GoldenCell 1)) :=
  (.branch 144249
   (.branch 72125
    (.branch 32456
     (.branch 28824
      (.branch 13824
       (.branch 626
        (.branch 600
         (.branch 1
          (.leaf [])
          (.leaf []))
         (.branch 601
          (.leaf [])
          (.leaf [])))
        (.branch 632
         (.branch 629
          (.leaf [])
          (.leaf [(15, golden 4 4)]))
         (.branch 635
          (.leaf [])
          (.leaf []))))
       (.branch 14450
        (.branch 14424
         (.branch 13825
          (.leaf [])
          (.leaf [(694, golden 96 160)]))
         (.branch 14425
          (.leaf [])
          (.leaf [(694, golden (-32) (-32))])))
        (.branch 14456
         (.branch 14453
          (.leaf [(694, golden 8 0)])
          (.leaf [(327, golden 4 (-4)), (652, golden 8 0)]))
         (.branch 14459
          (.leaf [(778, golden (-8) (-16))])
          (.leaf [(736, golden (-8) (-16))])))))
      (.branch 30650
       (.branch 28856
        (.branch 28850
         (.branch 28825
          (.leaf [])
          (.leaf [(694, golden 8 0)]))
         (.branch 28853
          (.leaf [(694, golden (-4) 2)])
          (.leaf [(327, golden (-3) 2), (652, golden (-4) 2)])))
        (.branch 30627
         (.branch 28859
          (.leaf [(778, golden 0 2)])
          (.leaf [(736, golden 0 2)]))
         (.branch 30628
          (.leaf [(312, golden (-4) (-4))])
          (.leaf [(327, golden (-4) 4), (652, golden (-8) 0)]))))
       (.branch 32430
        (.branch 30656
         (.branch 30653
          (.leaf [(694, golden 4 2)])
          (.leaf [(327, golden 3 (-2)), (652, golden 4 (-2))]))
         (.branch 30659
          (.leaf [(778, golden 0 (-2))])
          (.leaf [(736, golden 0 2)])))
        (.branch 32450
         (.branch 32431
          (.leaf [])
          (.leaf [(778, golden (-8) (-16))]))
         (.branch 32453
          (.leaf [(694, golden 0 (-2))])
          (.leaf [(327, golden (-1) 0), (652, golden 0 2)]))))))
     (.branch 57099
      (.branch 43275
       (.branch 34250
        (.branch 34233
         (.branch 32459
          (.leaf [(778, golden 0 2)])
          (.leaf [(736, golden 0 (-2))]))
         (.branch 34234
          (.leaf [])
          (.leaf [(736, golden 8 16)])))
        (.branch 34256
         (.branch 34253
          (.leaf [(694, golden 0 (-2))])
          (.leaf [(327, golden 1 0), (652, golden 0 (-2))]))
         (.branch 34259
          (.leaf [(778, golden 0 (-2))])
          (.leaf [(736, golden 0 (-2))]))))
       (.branch 43898
        (.branch 43875
         (.branch 43276
          (.leaf [])
          (.leaf []))
         (.branch 43876
          (.leaf [])
          (.leaf [])))
        (.branch 43904
         (.branch 43901
          (.leaf [(993, golden 4 4)])
          (.leaf []))
         (.branch 43907
          (.leaf [])
          (.leaf [])))))
      (.branch 70296
       (.branch 57722
        (.branch 57699
         (.branch 57100
          (.leaf [])
          (.leaf [(1588, golden 96 160)]))
         (.branch 57700
          (.leaf [])
          (.leaf [(1588, golden (-32) (-32))])))
        (.branch 57728
         (.branch 57725
          (.leaf [(1305, golden 4 (-4)), (1630, golden 8 0)])
          (.leaf [(1588, golden 8 0)]))
         (.branch 57731
          (.leaf [(1714, golden (-8) (-16))])
          (.leaf [(1672, golden (-8) (-16))]))))
       (.branch 70328
        (.branch 70322
         (.branch 70297
          (.leaf [(1290, golden (-4) (-4))])
          (.leaf [(1305, golden (-4) 4), (1630, golden (-8) 0)]))
         (.branch 70325
          (.leaf [(1305, golden 3 (-2)), (1630, golden 4 (-2))])
          (.leaf [(1588, golden 4 2)])))
        (.branch 72099
         (.branch 70331
          (.leaf [(1714, golden 0 2)])
          (.leaf [(1672, golden 0 (-2))]))
         (.branch 72100
          (.leaf [])
          (.branch 72122
           (.leaf [(1588, golden 8 0)])
           (.leaf [(1305, golden (-3) 2), (1630, golden (-4) 2)]))))))))
    (.branch 111769
     (.branch 86551
      (.branch 73931
       (.branch 73903
        (.branch 72131
         (.branch 72128
          (.leaf [(1588, golden (-4) 2)])
          (.leaf [(1714, golden 0 2)]))
         (.branch 73902
          (.leaf [(1672, golden 0 2)])
          (.leaf [])))
        (.branch 73925
         (.branch 73922
          (.leaf [(1714, golden 8 16)])
          (.leaf [(1305, golden 1 0), (1630, golden 0 (-2))]))
         (.branch 73928
          (.leaf [(1588, golden 0 (-2))])
          (.leaf [(1714, golden 0 (-2))]))))
       (.branch 75725
        (.branch 75706
         (.branch 75705
          (.leaf [(1672, golden 0 (-2))])
          (.leaf []))
         (.branch 75722
          (.leaf [(1672, golden (-8) (-16))])
          (.leaf [(1305, golden (-1) 0), (1630, golden 0 2)])))
        (.branch 75731
         (.branch 75728
          (.leaf [(1588, golden 0 (-2))])
          (.leaf [(1714, golden 0 (-2))]))
         (.branch 86550
          (.leaf [(1672, golden 0 2)])
          (.leaf [])))))
      (.branch 100375
       (.branch 87173
        (.branch 87151
         (.branch 87150
          (.leaf [])
          (.leaf []))
         (.branch 87170
          (.leaf [])
          (.leaf [])))
        (.branch 87179
         (.branch 87176
          (.leaf [])
          (.leaf []))
         (.branch 100374
          (.leaf [(1971, golden 4 4)])
          (.leaf []))))
       (.branch 100997
        (.branch 100975
         (.branch 100974
          (.leaf [(2650, golden 96 160)])
          (.leaf []))
         (.branch 100994
          (.leaf [(2650, golden (-32) (-32))])
          (.leaf [(2566, golden (-8) (-16))])))
        (.branch 101003
         (.branch 101000
          (.leaf [(2524, golden (-8) (-16))])
          (.leaf [(2650, golden 8 0)]))
         (.branch 111768
          (.leaf [(2283, golden 4 (-4)), (2608, golden 8 0)])
          (.leaf []))))))
     (.branch 115403
      (.branch 113597
       (.branch 111803
        (.branch 111797
         (.branch 111794
          (.leaf [(2566, golden (-8) (-16))])
          (.leaf [(2566, golden 0 2)]))
         (.branch 111800
          (.leaf [(2524, golden 0 (-2))])
          (.leaf [(2650, golden 0 (-2))])))
        (.branch 113572
         (.branch 113571
          (.leaf [(2283, golden (-1) 0), (2608, golden 0 2)])
          (.leaf []))
         (.branch 113594
          (.leaf [(2524, golden 8 16)])
          (.leaf [(2566, golden 0 (-2))]))))
       (.branch 115375
        (.branch 113603
         (.branch 113600
          (.leaf [(2524, golden 0 (-2))])
          (.leaf [(2650, golden 0 (-2))]))
         (.branch 115374
          (.leaf [(2283, golden 1 0), (2608, golden 0 (-2))])
          (.leaf [])))
        (.branch 115397
         (.branch 115394
          (.leaf [(2650, golden 8 0)])
          (.leaf [(2566, golden 0 2)]))
         (.branch 115400
          (.leaf [(2524, golden 0 2)])
          (.leaf [(2650, golden (-4) 2)])))))
      (.branch 129826
       (.branch 117197
        (.branch 117178
         (.branch 117177
          (.leaf [(2283, golden (-3) 2), (2608, golden (-4) 2)])
          (.leaf [(2268, golden (-4) (-4))]))
         (.branch 117194
          (.leaf [(2283, golden (-4) 4), (2608, golden (-8) 0)])
          (.leaf [(2566, golden 0 (-2))])))
        (.branch 117203
         (.branch 117200
          (.leaf [(2524, golden 0 2)])
          (.leaf [(2650, golden 4 2)]))
         (.branch 129825
          (.leaf [(2283, golden 3 (-2)), (2608, golden 4 (-2))])
          (.leaf []))))
       (.branch 130445
        (.branch 130426
         (.branch 130425
          (.leaf [])
          (.leaf []))
         (.branch 130442
          (.leaf [])
          (.leaf [])))
        (.branch 130451
         (.branch 130448
          (.leaf [])
          (.leaf [(2949, golden 4 4)]))
         (.branch 143649
          (.leaf [])
          (.branch 143650
           (.leaf [])
           (.leaf [(3544, golden 96 160)])))))))))
   (.branch 231475
    (.branch 173126
     (.branch 155072
      (.branch 153266
       (.branch 144272
        (.branch 144266
         (.branch 144250
          (.leaf [])
          (.leaf [(3544, golden (-32) (-32))]))
         (.branch 144269
          (.leaf [(3502, golden (-8) (-16))])
          (.leaf [(3460, golden (-8) (-16))])))
        (.branch 153240
         (.branch 144275
          (.leaf [(3261, golden 4 (-4)), (3586, golden 8 0)])
          (.leaf [(3544, golden 8 0)]))
         (.branch 153241
          (.leaf [])
          (.leaf [(3502, golden 8 16)]))))
       (.branch 155043
        (.branch 153272
         (.branch 153269
          (.leaf [(3502, golden 0 (-2))])
          (.leaf [(3460, golden 0 (-2))]))
         (.branch 153275
          (.leaf [(3261, golden 1 0), (3586, golden 0 (-2))])
          (.leaf [(3544, golden 0 (-2))])))
        (.branch 155066
         (.branch 155044
          (.leaf [])
          (.leaf [(3460, golden (-8) (-16))]))
         (.branch 155069
          (.leaf [(3502, golden 0 (-2))])
          (.leaf [(3460, golden 0 2)])))))
      (.branch 158649
       (.branch 156866
        (.branch 156846
         (.branch 155075
          (.leaf [(3261, golden (-1) 0), (3586, golden 0 2)])
          (.leaf [(3544, golden 0 (-2))]))
         (.branch 156847
          (.leaf [(3246, golden (-4) (-4))])
          (.leaf [(3261, golden (-4) 4), (3586, golden (-8) 0)])))
        (.branch 156872
         (.branch 156869
          (.leaf [(3502, golden 0 2)])
          (.leaf [(3460, golden 0 (-2))]))
         (.branch 156875
          (.leaf [(3261, golden 3 (-2)), (3586, golden 4 (-2))])
          (.leaf [(3544, golden 4 2)]))))
       (.branch 158672
        (.branch 158666
         (.branch 158650
          (.leaf [])
          (.leaf [(3544, golden 8 0)]))
         (.branch 158669
          (.leaf [(3502, golden 0 2)])
          (.leaf [(3460, golden 0 2)])))
        (.branch 173100
         (.branch 158675
          (.leaf [(3261, golden (-3) 2), (3586, golden (-4) 2)])
          (.leaf [(3544, golden (-4) 2)]))
         (.branch 173125
          (.leaf [])
          (.leaf []))))))
     (.branch 201950
      (.branch 188275
       (.branch 188125
        (.branch 187525
         (.branch 187500
          (.leaf [(4250, golden (-40) (-64))])
          (.leaf []))
         (.branch 187526
          (.leaf [])
          (.leaf [(4250, golden 8 16)])))
        (.branch 188200
         (.branch 188126
          (.leaf [])
          (.leaf [(4250, golden 0 (-2))]))
         (.branch 188201
          (.leaf [(3901, golden 4 4), (4226, golden (-4) (-4))])
          (.leaf [(4250, golden 0 2)]))))
       (.branch 201324
        (.branch 188350
         (.branch 188276
          (.leaf [])
          (.leaf [(4250, golden (-4) (-6))]))
         (.branch 188351
          (.leaf [])
          (.leaf [(4250, golden 4 6)])))
        (.branch 201350
         (.branch 201349
          (.leaf [(5516, golden 40 64)])
          (.leaf [(5516, golden (-8) (-16))]))
         (.branch 201949
          (.leaf
           [(4562, golden (-4) (-4)), (5537, golden 4 4), (6512, golden (-12) (-20)), (7487,
           golden 12 20)])
          (.leaf [(5516, golden 0 2)])))))
      (.branch 216400
       (.branch 202100
        (.branch 202025
         (.branch 202024
          (.leaf
           [(4562, golden 1 0), (5537, golden (-1) 0), (6512, golden 1 2), (7487, golden (-1)
           (-2))])
          (.leaf [(4538, golden 0 2)]))
         (.branch 202099
          (.leaf
           [(4562, golden (-1) 0), (5537, golden 3 4), (6512, golden (-1) (-2)), (7487, golden
           (-1) (-2))])
          (.leaf [(7472, golden (-4) (-6))])))
        (.branch 202175
         (.branch 202174
          (.leaf
           [(4562, golden 1 2), (5537, golden (-1) (-2)), (6512, golden (-1) (-2)), (7487, golden
           1 2)])
          (.leaf [(6494, golden (-4) (-6))]))
         (.branch 216375
          (.leaf
           [(4562, golden (-1) (-2)), (5537, golden (-1) (-2)), (6512, golden 1 2), (7487, golden
           1 2)])
          (.leaf []))))
       (.branch 230801
        (.branch 230775
         (.branch 216401
          (.leaf [])
          (.leaf [(5225, golden 40 64)]))
         (.branch 230800
          (.leaf [])
          (.leaf [])))
        (.branch 231326
         (.branch 231325
          (.leaf [(5225, golden (-8) (-16))])
          (.leaf [(4879, golden (-4) (-4)), (5204, golden 4 4)]))
         (.branch 231400
          (.leaf [(5225, golden 0 (-2))])
          (.branch 231401
           (.leaf [])
           (.leaf [(5225, golden 0 2)]))))))))
    (.branch 288349
     (.branch 259675
      (.branch 245150
       (.branch 244599
        (.branch 231550
         (.branch 231476
          (.leaf [])
          (.leaf [(5225, golden (-4) (-6))]))
         (.branch 231551
          (.leaf [])
          (.leaf [(5225, golden 4 6)])))
        (.branch 244625
         (.branch 244624
          (.leaf [(4538, golden (-40) (-64))])
          (.leaf [(4538, golden 8 16)]))
         (.branch 245149
          (.leaf
           [(4562, golden (-4) (-4)), (5537, golden 4 4), (6512, golden (-12) (-20)), (7487,
           golden 12 20)])
          (.leaf [(5516, golden 0 (-2))]))))
       (.branch 245300
        (.branch 245225
         (.branch 245224
          (.leaf
           [(4562, golden (-3) (-4)), (5537, golden 1 0), (6512, golden 1 2), (7487, golden 1
           2)])
          (.leaf [(4538, golden 0 (-2))]))
         (.branch 245299
          (.leaf
           [(4562, golden 1 0), (5537, golden (-1) 0), (6512, golden 1 2), (7487, golden (-1)
           (-2))])
          (.leaf [(7472, golden 4 6)])))
        (.branch 245375
         (.branch 245374
          (.leaf
           [(4562, golden 1 2), (5537, golden 1 2), (6512, golden (-1) (-2)), (7487, golden (-1)
           (-2))])
          (.leaf [(6494, golden 4 6)]))
         (.branch 259650
          (.leaf
           [(4562, golden 1 2), (5537, golden (-1) (-2)), (6512, golden (-1) (-2)), (7487, golden
           1 2)])
          (.leaf [])))))
      (.branch 274601
       (.branch 274076
        (.branch 274050
         (.branch 259676
          (.leaf [])
          (.leaf [(6200, golden 40 64)]))
         (.branch 274075
          (.leaf [])
          (.leaf [])))
        (.branch 274526
         (.branch 274525
          (.leaf [(6200, golden (-8) (-16))])
          (.leaf []))
         (.branch 274600
          (.leaf [(6200, golden 4 6)])
          (.leaf []))))
       (.branch 274751
        (.branch 274676
         (.branch 274675
          (.leaf [(6200, golden (-4) (-6))])
          (.leaf []))
         (.branch 274750
          (.leaf [(6200, golden 0 2)])
          (.leaf [(5857, golden (-4) (-4)), (6182, golden 4 4)])))
        (.branch 287899
         (.branch 287874
          (.leaf [(6200, golden 0 (-2))])
          (.leaf [(7472, golden (-40) (-64))]))
         (.branch 287900
          (.leaf [(7472, golden 8 16)])
          (.leaf
           [(4562, golden 12 20), (5537, golden (-12) (-20)), (6512, golden 4 4), (7487, golden
           (-4) (-4))]))))))
     (.branch 317800
      (.branch 302925
       (.branch 288499
        (.branch 288424
         (.branch 288350
          (.leaf [(5516, golden 4 6)])
          (.leaf
           [(4562, golden 1 2), (5537, golden (-1) (-2)), (6512, golden (-1) (-2)), (7487, golden
           1 2)]))
         (.branch 288425
          (.leaf [(4538, golden 4 6)])
          (.leaf
           [(4562, golden (-1) (-2)), (5537, golden (-1) (-2)), (6512, golden 1 2), (7487, golden
           1 2)])))
        (.branch 288574
         (.branch 288500
          (.leaf [(7472, golden 0 (-2))])
          (.leaf
           [(4562, golden (-1) (-2)), (5537, golden 1 2), (6512, golden (-1) 0), (7487, golden 1
           0)]))
         (.branch 288575
          (.leaf [(6494, golden 0 (-2))])
          (.leaf
           [(4562, golden 1 2), (5537, golden 1 2), (6512, golden 1 0), (7487, golden (-3)
           (-4))]))))
       (.branch 317350
        (.branch 302951
         (.branch 302950
          (.leaf [])
          (.leaf []))
         (.branch 317325
          (.leaf [(7175, golden (-40) (-64))])
          (.leaf [])))
        (.branch 317725
         (.branch 317351
          (.leaf [])
          (.leaf [(7175, golden 8 16)]))
         (.branch 317726
          (.leaf [])
          (.leaf [(7175, golden 4 6)])))))
      (.branch 331175
       (.branch 317950
        (.branch 317875
         (.branch 317801
          (.leaf [])
          (.leaf [(7175, golden (-4) (-6))]))
         (.branch 317876
          (.leaf [(6835, golden 4 4), (7160, golden (-4) (-4))])
          (.leaf [(7175, golden 0 2)])))
        (.branch 331149
         (.branch 317951
          (.leaf [])
          (.leaf [(7175, golden 0 (-2))]))
         (.branch 331174
          (.leaf [(6494, golden 40 64)])
          (.leaf [(6494, golden (-8) (-16))]))))
       (.branch 331625
        (.branch 331550
         (.branch 331549
          (.leaf
           [(4562, golden 12 20), (5537, golden (-12) (-20)), (6512, golden 4 4), (7487, golden
           (-4) (-4))])
          (.leaf [(5516, golden (-4) (-6))]))
         (.branch 331624
          (.leaf
           [(4562, golden 1 2), (5537, golden 1 2), (6512, golden (-1) (-2)), (7487, golden (-1)
           (-2))])
          (.leaf [(4538, golden (-4) (-6))])))
        (.branch 331700
         (.branch 331699
          (.leaf
           [(4562, golden 1 2), (5537, golden (-1) (-2)), (6512, golden (-1) (-2)), (7487, golden
           1 2)])
          (.leaf [(7472, golden 0 2)]))
         (.branch 331774
          (.leaf
           [(4562, golden (-1) (-2)), (5537, golden (-1) (-2)), (6512, golden 3 4), (7487, golden
           (-1) 0)])
          (.branch 331775
           (.leaf [(6494, golden 0 2)])
           (.leaf
            [(4562, golden (-1) (-2)), (5537, golden 1 2), (6512, golden (-1) 0), (7487, golden 1
            0)]))))))))))

end FarTopology.Subfactor.Klein
