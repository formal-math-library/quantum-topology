import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Cyclic.Data

/-!
# A table of a field from the algebra object times the translation to the square

The rows of a field between two products of connections, in the numbering of
`FarTopology.Subfactor.Tabulation.comp`.

## Main definitions

* `FarTopology.Subfactor.Cyclic.shiftTwoFieldRight`
-/

open SmallIndexSubfactors.ExtendedHaagerup (Table)

namespace FarTopology.Subfactor.Cyclic

open GoldenCell

/-- The rows of the field from the algebra object times the translation to the square.
Its entry at row `198260`, column `6291` is positive. -/
def shiftTwoFieldRight : Table (List (ℕ × GoldenCell 1)) :=
  (.branch 111543
   (.branch 55775
    (.branch 25352
     (.branch 22286
      (.branch 10648
       (.branch 530
        (.branch 506
         (.branch 1
          (.leaf [])
          (.leaf []))
         (.branch 507
          (.leaf [])
          (.leaf [])))
        (.branch 536
         (.branch 533
          (.leaf [])
          (.leaf []))
         (.branch 539
          (.leaf [(15, golden 4 (-4))])
          (.leaf []))))
       (.branch 11178
        (.branch 11154
         (.branch 10649
          (.leaf [])
          (.leaf [(684, golden (-32) (-32))]))
         (.branch 11155
          (.leaf [])
          (.leaf [(684, golden (-32) 32)])))
        (.branch 11184
         (.branch 11181
          (.leaf [(684, golden 24 (-16))])
          (.leaf [(726, mk' 24 0 (-16) 0 0 32 0 (-16))]))
         (.branch 11187
          (.leaf [(301, golden 20 (-12)), (600, golden 24 (-16))])
          (.leaf [(642, mk' 24 0 (-16) 0 0 (-32) 0 16)])))))
      (.branch 23828
       (.branch 22316
        (.branch 22310
         (.branch 22287
          (.leaf [])
          (.leaf [(684, golden 24 (-16))]))
         (.branch 22313
          (.leaf [(684, golden (-16) 10)])
          (.leaf [(726, mk' (-16) 0 10 0 0 (-20) 0 12)])))
        (.branch 23808
         (.branch 22319
          (.leaf [(301, golden (-13) 8), (600, golden (-16) 10)])
          (.leaf [(642, mk' (-16) 0 10 0 0 20 0 (-12))]))
         (.branch 23813
          (.leaf [(726, mk' (-12) 0 8 0 0 (-16) 0 8)])
          (.leaf []))))
       (.branch 25328
        (.branch 23834
         (.branch 23831
          (.leaf [(684, golden 4 (-2))])
          (.leaf [(726, mk' 16 0 (-10) 0 0 20 0 (-12))]))
         (.branch 23837
          (.leaf [(301, mk' 13 0 (-8) 0 0 16 0 (-10)), (600, mk' 16 0 (-10) 0 0 20 0 (-12))])
          (.leaf [(642, golden 4 (-2))])))
        (.branch 25346
         (.branch 25329
          (.leaf [(286, golden 4 (-4))])
          (.leaf [(301, golden 20 (-12)), (600, golden 24 (-16))]))
         (.branch 25349
          (.leaf [(684, golden 8 (-6))])
          (.leaf [(726, golden (-4) 2)]))))))
     (.branch 44620
      (.branch 33465
       (.branch 26864
        (.branch 26843
         (.branch 25355
          (.leaf [(301, golden (-13) 8), (600, golden (-16) 10)])
          (.leaf [(642, golden (-4) 2)]))
         (.branch 26850
          (.leaf [])
          (.leaf [(642, mk' (-12) 0 8 0 0 16 0 (-8))])))
        (.branch 26870
         (.branch 26867
          (.leaf [(684, golden 4 (-2))])
          (.leaf [(726, golden 4 (-2))]))
         (.branch 26873
          (.leaf [(301, mk' 13 0 (-8) 0 0 (-16) 0 10), (600, mk' 16 0 (-10) 0 0 (-20) 0 12)])
          (.leaf [(642, mk' 16 0 (-10) 0 0 (-20) 0 12)]))))
       (.branch 37028
        (.branch 37007
         (.branch 33472
          (.leaf [])
          (.leaf []))
         (.branch 37014
          (.leaf [])
          (.leaf [])))
        (.branch 37034
         (.branch 37031
          (.leaf [])
          (.leaf [(999, golden 4 (-4))]))
         (.branch 37037
          (.leaf [])
          (.leaf [])))))
      (.branch 54230
       (.branch 44646
        (.branch 44640
         (.branch 44625
          (.leaf [(1584, golden (-8) 8)])
          (.leaf []))
         (.branch 44643
          (.leaf [(1542, mk' 12 0 (-8) 0 0 (-16) 0 8)])
          (.leaf [(1584, golden 12 (-8))])))
        (.branch 47150
         (.branch 44649
          (.leaf [(1458, mk' 12 0 (-8) 0 0 16 0 (-8))])
          (.leaf [(1201, golden 20 (-12)), (1500, golden 12 (-8))]))
         (.branch 47155
          (.leaf [(1584, golden (-8) (-8))])
          (.leaf []))))
       (.branch 54260
        (.branch 54254
         (.branch 54231
          (.leaf [])
          (.leaf [(1542, mk' (-24) 0 16 0 0 32 0 (-16))]))
         (.branch 54257
          (.leaf [(1542, mk' 16 0 (-10) 0 0 (-20) 0 12)])
          (.leaf [(1584, golden 4 (-2))])))
        (.branch 55752
         (.branch 54263
          (.leaf [(1458, golden 4 (-2))])
          (.leaf [(1201, mk' 26 0 (-16) 0 0 (-32) 0 20), (1500, mk' 16 0 (-10) 0 0 (-20) 0 12)]))
         (.branch 55757
          (.leaf [(1584, golden 12 (-8))])
          (.branch 55772
           (.leaf [])
           (.leaf [(1542, mk' (-16) 0 10 0 0 20 0 (-12))]))))))))
    (.branch 86175
     (.branch 66931
      (.branch 57299
       (.branch 57273
        (.branch 55781
         (.branch 55778
          (.leaf [(1584, golden (-16) 10)])
          (.leaf [(1458, mk' (-16) 0 10 0 0 (-20) 0 12)]))
         (.branch 57272
          (.leaf [(1201, golden (-26) 16), (1500, golden (-16) 10)])
          (.leaf [])))
        (.branch 57293
         (.branch 57290
          (.leaf [(1458, mk' (-24) 0 16 0 0 (-32) 0 16)])
          (.leaf [(1542, golden 4 (-2))]))
         (.branch 57296
          (.leaf [(1584, golden 4 (-2))])
          (.leaf [(1458, mk' 16 0 (-10) 0 0 20 0 (-12))]))))
       (.branch 58811
        (.branch 58794
         (.branch 58787
          (.leaf [(1201, mk' 26 0 (-16) 0 0 32 0 (-20)), (1500, mk' 16 0 (-10) 0 0 20 0 (-12))])
          (.leaf [(1270, golden 4 (-4))]))
         (.branch 58808
          (.leaf [(1201, golden 20 (-12)), (1500, golden 12 (-8))])
          (.leaf [(1542, golden (-4) 2)])))
        (.branch 58817
         (.branch 58814
          (.leaf [(1584, golden 8 (-6))])
          (.leaf [(1458, golden (-4) 2)]))
         (.branch 66930
          (.leaf [(1201, golden (-26) 16), (1500, golden (-16) 10)])
          (.leaf [])))))
      (.branch 77579
       (.branch 67457
        (.branch 67437
         (.branch 67436
          (.leaf [])
          (.leaf []))
         (.branch 67454
          (.leaf [])
          (.leaf [(1815, golden 4 (-4))])))
        (.branch 67463
         (.branch 67460
          (.leaf [])
          (.leaf []))
         (.branch 77578
          (.leaf [])
          (.leaf []))))
       (.branch 78105
        (.branch 78085
         (.branch 78084
          (.leaf [(2316, golden (-32) (-32))])
          (.leaf []))
         (.branch 78102
          (.leaf [(2316, golden (-32) 32)])
          (.leaf [(2101, golden 20 (-12)), (2400, golden 24 (-16))])))
        (.branch 78111
         (.branch 78108
          (.leaf [(2442, mk' 24 0 (-16) 0 0 (-32) 0 16)])
          (.leaf [(2316, golden 24 (-16))]))
         (.branch 86174
          (.leaf [(2358, mk' 24 0 (-16) 0 0 32 0 (-16))])
          (.leaf [(2086, golden 4 (-4))]))))))
     (.branch 89243
      (.branch 87719
       (.branch 86207
        (.branch 86201
         (.branch 86198
          (.leaf [(2101, golden 20 (-12)), (2400, golden 24 (-16))])
          (.leaf [(2101, golden (-13) 8), (2400, golden (-16) 10)]))
         (.branch 86204
          (.leaf [(2442, golden (-4) 2)])
          (.leaf [(2316, golden 8 (-6))])))
        (.branch 87701
         (.branch 87696
          (.leaf [(2358, golden (-4) 2)])
          (.leaf [(2442, mk' (-12) 0 8 0 0 16 0 (-8))]))
         (.branch 87716
          (.leaf [])
          (.leaf [(2101, mk' 13 0 (-8) 0 0 (-16) 0 10), (2400, mk' 16 0 (-10) 0 0 (-20) 0 12)]))))
       (.branch 89217
        (.branch 87725
         (.branch 87722
          (.leaf [(2442, mk' 16 0 (-10) 0 0 (-20) 0 12)])
          (.leaf [(2316, golden 4 (-2))]))
         (.branch 89216
          (.leaf [(2358, golden 4 (-2))])
          (.leaf [])))
        (.branch 89237
         (.branch 89234
          (.leaf [(2316, golden 24 (-16))])
          (.leaf [(2101, golden (-13) 8), (2400, golden (-16) 10)]))
         (.branch 89240
          (.leaf [(2442, mk' (-16) 0 10 0 0 20 0 (-12))])
          (.leaf [(2316, golden (-16) 10)])))))
      (.branch 97865
       (.branch 90755
        (.branch 90738
         (.branch 90731
          (.leaf [(2358, mk' (-16) 0 10 0 0 (-20) 0 12)])
          (.leaf []))
         (.branch 90752
          (.leaf [(2358, mk' (-12) 0 8 0 0 (-16) 0 8)])
          (.leaf [(2101, mk' 13 0 (-8) 0 0 16 0 (-10)), (2400, mk' 16 0 (-10) 0 0 20 0 (-12))])))
        (.branch 90761
         (.branch 90758
          (.leaf [(2442, golden 4 (-2))])
          (.leaf [(2316, golden 4 (-2))]))
         (.branch 97860
          (.leaf [(2358, mk' 16 0 (-10) 0 0 20 0 (-12))])
          (.leaf []))))
       (.branch 97889
        (.branch 97883
         (.branch 97880
          (.leaf [])
          (.leaf []))
         (.branch 97886
          (.leaf [])
          (.leaf [])))
        (.branch 100395
         (.branch 100390
          (.leaf [(2631, golden 4 (-4))])
          (.leaf []))
         (.branch 108001
          (.leaf [])
          (.branch 108008
           (.leaf [])
           (.leaf [(3216, golden (-8) (-8))])))))))))
   (.branch 179978
    (.branch 133888
     (.branch 119666
      (.branch 118142
       (.branch 111570
        (.branch 111564
         (.branch 111550
          (.leaf [])
          (.leaf [(3216, golden (-8) 8)]))
         (.branch 111567
          (.leaf [(3258, mk' 12 0 (-8) 0 0 16 0 (-8))])
          (.leaf [(3001, golden 20 (-12)), (3300, golden 12 (-8))])))
        (.branch 118118
         (.branch 111573
          (.leaf [(3174, mk' 12 0 (-8) 0 0 (-16) 0 8)])
          (.leaf [(3216, golden 12 (-8))]))
         (.branch 118119
          (.leaf [])
          (.leaf [(3258, mk' (-24) 0 16 0 0 (-32) 0 16)]))))
       (.branch 119640
        (.branch 118148
         (.branch 118145
          (.leaf [(3258, mk' 16 0 (-10) 0 0 20 0 (-12))])
          (.leaf [(3001, mk' 26 0 (-16) 0 0 32 0 (-20)), (3300, mk' 16 0 (-10) 0 0 20 0 (-12))]))
         (.branch 118151
          (.leaf [(3174, golden 4 (-2))])
          (.leaf [(3216, golden 4 (-2))])))
        (.branch 119660
         (.branch 119645
          (.leaf [(3001, golden 20 (-12)), (3300, golden 12 (-8))])
          (.leaf [(2902, golden 4 (-4))]))
         (.branch 119663
          (.leaf [(3258, golden (-4) 2)])
          (.leaf [(3001, golden (-26) 16), (3300, golden (-16) 10)])))))
      (.branch 122675
       (.branch 121178
        (.branch 121160
         (.branch 119669
          (.leaf [(3174, golden (-4) 2)])
          (.leaf [(3216, golden 8 (-6))]))
         (.branch 121161
          (.leaf [])
          (.leaf [(3174, mk' (-24) 0 16 0 0 32 0 (-16))])))
        (.branch 121184
         (.branch 121181
          (.leaf [(3258, golden 4 (-2))])
          (.leaf [(3001, mk' 26 0 (-16) 0 0 (-32) 0 20), (3300, mk' 16 0 (-10) 0 0 (-20) 0 12)]))
         (.branch 121187
          (.leaf [(3174, mk' 16 0 (-10) 0 0 (-20) 0 12)])
          (.leaf [(3216, golden 4 (-2))]))))
       (.branch 122702
        (.branch 122696
         (.branch 122682
          (.leaf [])
          (.leaf [(3216, golden 12 (-8))]))
         (.branch 122699
          (.leaf [(3258, mk' (-16) 0 10 0 0 (-20) 0 12)])
          (.leaf [(3001, golden (-26) 16), (3300, golden (-16) 10)])))
        (.branch 133860
         (.branch 122705
          (.leaf [(3174, mk' (-16) 0 10 0 0 20 0 (-12))])
          (.leaf [(3216, golden (-16) 10)]))
         (.branch 133883
          (.leaf [])
          (.leaf []))))))
     (.branch 157691
      (.branch 147590
       (.branch 147545
        (.branch 145015
         (.branch 144992
          (.leaf [(3964, golden 8 16)])
          (.leaf []))
         (.branch 145020
          (.leaf [])
          (.leaf [(3964, golden (-8) 0)])))
        (.branch 147570
         (.branch 147550
          (.leaf [])
          (.leaf [(3964, golden 4 (-2))]))
         (.branch 147573
          (.leaf [(3589, golden (-4) 4), (3888, golden 4 (-4))])
          (.leaf [(3964, golden 4 (-2))]))))
       (.branch 156170
        (.branch 147596
         (.branch 147593
          (.leaf [])
          (.leaf []))
         (.branch 147619
          (.leaf [(3964, golden 0 (-2))])
          (.leaf [(3964, golden 0 2)])))
        (.branch 156176
         (.branch 156173
          (.leaf [])
          (.leaf []))
         (.branch 157688
          (.leaf [])
          (.leaf [(4235, golden 0 8)])))))
      (.branch 159212
       (.branch 159186
        (.branch 159161
         (.branch 157694
          (.leaf [])
          (.leaf [(4276, golden (-4) 0)]))
         (.branch 159166
          (.leaf [])
          (.leaf [(4276, mk' 4 0 (-2) 0 0 (-4) 0 4)])))
        (.branch 159206
         (.branch 159189
          (.leaf [])
          (.leaf [(4276, mk' 4 0 (-2) 0 0 4 0 (-4))]))
         (.branch 159209
          (.leaf [(4235, golden 4 (-4))])
          (.leaf []))))
       (.branch 167351
        (.branch 167325
         (.branch 159235
          (.leaf [(4276, golden 4 (-2))])
          (.leaf [(4276, golden 0 (-2))]))
         (.branch 167348
          (.leaf [])
          (.leaf [])))
        (.branch 178480
         (.branch 178457
          (.leaf [(4835, golden 8 16)])
          (.leaf []))
         (.branch 178483
          (.leaf [])
          (.branch 179973
           (.leaf [(4835, golden (-8) 0)])
           (.leaf [(4492, golden (-4) 4), (4791, golden 4 (-4))]))))))))
    (.branch 210401
     (.branch 191133
      (.branch 188117
       (.branch 180021
        (.branch 180001
         (.branch 179998
          (.leaf [(4835, golden 4 (-2))])
          (.leaf []))
         (.branch 180018
          (.leaf [(4835, golden 4 (-2))])
          (.leaf [])))
        (.branch 180047
         (.branch 180024
          (.leaf [])
          (.leaf [(4835, golden 0 (-2))]))
         (.branch 188114
          (.leaf [(4835, golden 0 2)])
          (.leaf []))))
       (.branch 189638
        (.branch 189632
         (.branch 188120
          (.leaf [(5048, golden 0 8)])
          (.leaf [(5134, golden (-4) 0)]))
         (.branch 189635
          (.leaf [])
          (.leaf [])))
        (.branch 191110
         (.branch 191105
          (.leaf [])
          (.leaf []))
         (.branch 191130
          (.leaf [(5134, mk' 4 0 (-2) 0 0 4 0 (-4))])
          (.leaf [])))))
      (.branch 200785
       (.branch 191179
        (.branch 191153
         (.branch 191150
          (.leaf [(5134, mk' 4 0 (-2) 0 0 (-4) 0 4)])
          (.leaf []))
         (.branch 191156
          (.leaf [(5048, golden 4 (-4))])
          (.leaf [(5134, golden 4 (-2))])))
        (.branch 198255
         (.branch 198232
          (.leaf [(5134, golden 0 (-2))])
          (.leaf [(5649, golden 8 16)]))
         (.branch 198260
          (.leaf [(5649, golden (-8) 0)])
          (.leaf
           [(5394, golden (-4) 4), (5693, golden (-4) 4), (5992, golden 0 (-8)), (6291, golden 8
           0)]))))
       (.branch 200830
        (.branch 200810
         (.branch 200790
          (.leaf [(5649, golden 4 (-2))])
          (.leaf
           [(5394, golden 3 (-2)), (5693, golden 3 (-2)), (5992, golden (-2) 2), (6291, golden
           (-4) 2)]))
         (.branch 200813
          (.leaf [(5318, golden 4 (-2))])
          (.leaf
           [(5394, golden 3 (-2)), (5693, golden (-5) 2), (5992, golden 10 (-6)), (6291, golden
           (-8) 6)])))
        (.branch 200836
         (.branch 200833
          (.leaf [(5951, mk' 4 0 (-2) 0 0 4 0 (-4))])
          (.leaf [(5906, mk' 4 0 (-2) 0 0 (-4) 0 4)]))
         (.branch 200859
          (.leaf
           [(5394, golden 1 0), (5693, golden (-3) 2), (5992, golden 6 (-4)), (6291, golden (-4)
           2)])
          (.leaf [(5394, golden (-1) 0), (5693, golden (-1) 2), (5992, golden 2 (-2))]))))))
     (.branch 221582
      (.branch 211965
       (.branch 211922
        (.branch 210427
         (.branch 210424
          (.leaf [(5318, golden 8 16)])
          (.leaf [(5318, golden (-8) 0)]))
         (.branch 211917
          (.leaf
           [(5394, golden (-4) 4), (5693, golden (-4) 4), (5992, golden 0 (-8)), (6291, golden 8
           0)])
          (.leaf [(5649, golden 4 (-2))])))
        (.branch 211945
         (.branch 211942
          (.leaf
           [(5394, golden (-5) 2), (5693, golden 3 (-2)), (5992, golden 10 (-6)), (6291, golden
           (-8) 6)])
          (.leaf [(5318, golden 4 (-2))]))
         (.branch 211962
          (.leaf
           [(5394, golden 3 (-2)), (5693, golden 3 (-2)), (5992, golden (-2) 2), (6291, golden
           (-4) 2)])
          (.leaf [(5951, mk' 4 0 (-2) 0 0 (-4) 0 4)]))))
       (.branch 220061
        (.branch 211991
         (.branch 211968
          (.leaf [(5906, mk' 4 0 (-2) 0 0 4 0 (-4))])
          (.leaf
           [(5394, golden (-3) 2), (5693, golden 1 0), (5992, golden 6 (-4)), (6291, golden (-4)
           2)]))
         (.branch 220058
          (.leaf [(5394, golden (-1) 2), (5693, golden (-1) 0), (5992, golden 2 (-2))])
          (.leaf [])))
        (.branch 221576
         (.branch 220064
          (.leaf [(5906, golden (-4) 0)])
          (.leaf
           [(5394, mk' 1 0 0 0 0 0 0 (-2)), (5693, mk' 1 0 0 0 0 0 0 2), (5992, golden (-2) 2),
           (6291, golden 0 (-2))]))
         (.branch 221579
          (.leaf [(5951, golden (-4) 0)])
          (.leaf [])))))
      (.branch 223123
       (.branch 223077
        (.branch 223054
         (.branch 223049
          (.leaf
           [(5394, mk' 1 0 0 0 0 0 0 2), (5693, mk' 1 0 0 0 0 0 0 (-2)), (5992, golden (-2) 2),
           (6291, golden 0 (-2))])
          (.leaf [(5649, golden 0 (-2))]))
         (.branch 223074
          (.leaf
           [(5394, golden (-3) 2), (5693, golden 1 0), (5992, golden 6 (-4)), (6291, golden (-4)
           2)])
          (.leaf [(5318, golden 0 (-2))])))
        (.branch 223097
         (.branch 223094
          (.leaf
           [(5394, golden 1 0), (5693, golden (-3) 2), (5992, golden 6 (-4)), (6291, golden (-4)
           2)])
          (.leaf [(5951, golden 4 (-2))]))
         (.branch 223100
          (.leaf [(5906, golden 4 (-2))])
          (.leaf
           [(5394, golden (-2) 1), (5693, golden (-2) 1), (5992, golden 6 (-4)), (6291, golden
           (-2) 2)]))))
       (.branch 234209
        (.branch 234186
         (.branch 234181
          (.leaf [(5394, golden (-1) 0), (5693, golden (-1) 0), (5992, golden 2 0)])
          (.leaf [(5649, golden 0 2)]))
         (.branch 234206
          (.leaf [(5394, golden (-1) 2), (5693, golden (-1) 0), (5992, golden 2 (-2))])
          (.leaf [(5318, golden 0 2)])))
        (.branch 234229
         (.branch 234226
          (.leaf [(5394, golden (-1) 0), (5693, golden (-1) 2), (5992, golden 2 (-2))])
          (.leaf [(5951, golden 0 (-2))]))
         (.branch 234232
          (.leaf [(5906, golden 0 (-2))])
          (.branch 234255
           (.leaf [(5394, golden (-1) 0), (5693, golden (-1) 0), (5992, golden 2 0)])
           (.leaf []))))))))))

end FarTopology.Subfactor.Cyclic
