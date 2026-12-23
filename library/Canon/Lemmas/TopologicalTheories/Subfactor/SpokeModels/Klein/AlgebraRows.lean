import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.Klein.Data

/-!
# The evaluated rows of the algebra object, Klein

The rows of the product of the connection with its conjugate, multiplied out. They agree with the
computed rows by `FarTopology.Subfactor.Klein.algebraTab`.

## Main definitions

* `FarTopology.Subfactor.Klein.algebraRows`
-/

open SmallIndexSubfactors.ExtendedHaagerup (Table)

namespace FarTopology.Subfactor.Klein

open GoldenCell

/-- The rows of the connection times its conjugate; the edge `(i, j)` has the number
`24 * i + j`. -/
def algebraRows : Table (List (ℕ × GoldenCell 1)) :=
  (.branch 249
   (.branch 125
    (.branch 56
     (.branch 25
      (.branch 1
       (.leaf [(300, golden 256 (-128)), (325, golden 0 128)])
       (.branch 24
        (.leaf [(300, golden 256 (-128)), (325, golden (-256) 128), (326, mk' 0 512 0 0 0 0 0 0)])
        (.leaf
         [(300, golden 256 (-128)), (325, golden (-256) 128), (349, mk' 0 (-256) 0 256 0 0 0 0)])))
      (.branch 50
       (.leaf
        [(300, golden 256 (-128)), (325, golden (-1024) 640),
         (326, mk' 0 1536 0 (-1024) 0 0 0 0), (349, mk' 0 (-1280) 0 768 0 0 0 0),
         (350, golden (-1024) 1024)])
       (.branch 53
        (.leaf
         [(325, golden 640 (-384)), (326, mk' 0 (-1024) 0 640 0 0 0 0),
          (349, mk' 0 832 0 (-512) 0 0 0 0), (350, golden 832 (-512)), (425, golden 64 0),
          (500, golden 64 0), (575, golden 64 0)])
        (.leaf
         [(326, mk' 0 (-256) 0 128 0 0 0 0), (350, golden 192 (-128)),
          (424, mk' 0 (-192) 0 128 0 0 0 0), (425, golden (-192) 128), (500, golden (-64) 0),
          (575, golden 64 0)]))))
     (.branch 76
      (.branch 59
       (.leaf
        [(326, mk' 0 (-256) 0 128 0 0 0 0), (350, golden 192 (-128)), (425, golden 64 0),
         (499, mk' 0 (-192) 0 128 0 0 0 0), (500, golden (-192) 128), (575, golden (-64) 0)])
       (.branch 75
        (.leaf
         [(326, mk' 0 (-256) 0 128 0 0 0 0), (350, golden 192 (-128)), (425, golden (-64) 0),
          (500, golden 64 0), (574, mk' 0 (-192) 0 128 0 0 0 0), (575, golden (-192) 128)])
        (.leaf [(375, golden 256 (-128)), (400, golden 0 128)])))
      (.branch 100
       (.branch 99
        (.leaf [(375, golden 256 (-128)), (400, golden (-256) 128), (401, mk' 0 512 0 0 0 0 0 0)])
        (.leaf
         [(375, golden 256 (-128)), (400, golden (-256) 128), (424, mk' 0 (-256) 0 256 0 0 0 0)]))
       (.branch 122
        (.leaf
         [(375, golden 256 (-128)), (400, golden (-1024) 640),
          (401, mk' 0 1536 0 (-1024) 0 0 0 0), (424, mk' 0 (-1280) 0 768 0 0 0 0),
          (425, golden (-1024) 1024)])
        (.leaf
         [(349, mk' 0 192 0 (-128) 0 0 0 0), (350, golden 192 (-128)),
          (401, mk' 0 256 0 (-128) 0 0 0 0), (425, golden (-192) 128), (500, golden (-64) 0),
          (575, golden 64 0)])))))
    (.branch 175
     (.branch 150
      (.branch 128
       (.leaf
        [(350, golden 64 0), (400, golden 640 (-384)), (401, mk' 0 (-1024) 0 640 0 0 0 0),
         (424, mk' 0 832 0 (-512) 0 0 0 0), (425, golden 832 (-512)), (500, golden 64 0),
         (575, golden 64 0)])
       (.branch 131
        (.leaf
         [(350, golden 64 0), (401, mk' 0 256 0 (-128) 0 0 0 0), (425, golden (-192) 128),
          (499, mk' 0 192 0 (-128) 0 0 0 0), (500, golden 192 (-128)), (575, golden (-64) 0)])
        (.leaf
         [(350, golden 64 0), (401, mk' 0 (-256) 0 128 0 0 0 0), (425, golden 192 (-128)),
          (500, golden (-64) 0), (574, mk' 0 (-192) 0 128 0 0 0 0), (575, golden (-192) 128)])))
      (.branch 151
       (.leaf [(450, golden 256 (-128)), (475, golden 0 128)])
       (.branch 174
        (.leaf [(450, golden 256 (-128)), (475, golden (-256) 128), (476, mk' 0 512 0 0 0 0 0 0)])
        (.leaf
         [(450, golden 256 (-128)), (475, golden (-256) 128), (499, mk' 0 (-256) 0 256 0 0 0 0)]))))
     (.branch 200
      (.branch 194
       (.leaf
        [(450, golden 256 (-128)), (475, golden (-1024) 640),
         (476, mk' 0 1536 0 (-1024) 0 0 0 0), (499, mk' 0 (-1280) 0 768 0 0 0 0),
         (500, golden (-1024) 1024)])
       (.branch 197
        (.leaf
         [(349, mk' 0 192 0 (-128) 0 0 0 0), (350, golden 192 (-128)), (425, golden 64 0),
          (476, mk' 0 256 0 (-128) 0 0 0 0), (500, golden (-192) 128), (575, golden (-64) 0)])
        (.leaf
         [(350, golden 64 0), (424, mk' 0 (-192) 0 128 0 0 0 0), (425, golden (-192) 128),
          (476, mk' 0 (-256) 0 128 0 0 0 0), (500, golden 192 (-128)), (575, golden (-64) 0)])))
      (.branch 225
       (.branch 203
        (.leaf
         [(350, golden 64 0), (425, golden 64 0), (475, golden 640 (-384)),
          (476, mk' 0 (-1024) 0 640 0 0 0 0), (499, mk' 0 832 0 (-512) 0 0 0 0),
          (500, golden 832 (-512)), (575, golden 64 0)])
        (.leaf
         [(350, golden 64 0), (425, golden (-64) 0), (476, mk' 0 256 0 (-128) 0 0 0 0),
          (500, golden (-192) 128), (574, mk' 0 192 0 (-128) 0 0 0 0), (575, golden 192 (-128))]))
       (.branch 226
        (.leaf [(525, golden 256 (-128)), (550, golden 0 128)])
        (.leaf
         [(525, golden 256 (-128)), (550, golden (-256) 128), (551, mk' 0 512 0 0 0 0 0 0)]))))))
   (.branch 401
    (.branch 300
     (.branch 269
      (.branch 250
       (.leaf
        [(525, golden 256 (-128)), (550, golden (-256) 128), (574, mk' 0 (-256) 0 256 0 0 0 0)])
       (.branch 266
        (.leaf
         [(525, golden 256 (-128)), (550, golden (-1024) 640),
          (551, mk' 0 1536 0 (-1024) 0 0 0 0), (574, mk' 0 (-1280) 0 768 0 0 0 0),
          (575, golden (-1024) 1024)])
        (.leaf
         [(349, mk' 0 192 0 (-128) 0 0 0 0), (350, golden 192 (-128)), (425, golden (-64) 0),
          (500, golden 64 0), (551, mk' 0 256 0 (-128) 0 0 0 0), (575, golden (-192) 128)])))
      (.branch 272
       (.leaf
        [(350, golden 64 0), (424, mk' 0 192 0 (-128) 0 0 0 0), (425, golden 192 (-128)),
         (500, golden (-64) 0), (551, mk' 0 256 0 (-128) 0 0 0 0), (575, golden (-192) 128)])
       (.branch 275
        (.leaf
         [(350, golden 64 0), (425, golden (-64) 0), (499, mk' 0 (-192) 0 128 0 0 0 0),
          (500, golden (-192) 128), (551, mk' 0 (-256) 0 128 0 0 0 0), (575, golden 192 (-128))])
        (.leaf
         [(350, golden 64 0), (425, golden 64 0), (500, golden 64 0), (550, golden 640 (-384)),
          (551, mk' 0 (-1024) 0 640 0 0 0 0), (574, mk' 0 832 0 (-512) 0 0 0 0),
          (575, golden 832 (-512))]))))
     (.branch 349
      (.branch 325
       (.leaf [(0, golden 256 0), (1, golden 256 512), (24, golden 256 0), (25, golden 256 512)])
       (.branch 326
        (.leaf
         [(0, golden 256 0), (1, golden (-256) 0), (24, golden 768 (-512)),
          (25, golden (-768) 512), (50, golden 0 2048)])
        (.leaf
         [(1, mk' 0 256 0 0 0 0 0 0), (25, mk' 0 768 0 (-512) 0 0 0 0),
          (50, mk' 0 1024 0 (-512) 0 0 0 0), (53, mk' 0 0 0 (-512) 0 0 0 0),
          (56, mk' 0 0 0 (-512) 0 0 0 0), (59, mk' 0 0 0 (-512) 0 0 0 0)])))
      (.branch 375
       (.branch 350
        (.leaf
         [(24, mk' 0 (-768) 0 512 0 0 0 0), (25, mk' 0 768 0 (-512) 0 0 0 0),
          (50, mk' 0 1024 0 (-512) 0 0 0 0), (122, mk' 0 0 0 (-512) 0 0 0 0),
          (194, mk' 0 0 0 (-512) 0 0 0 0), (266, mk' 0 0 0 (-512) 0 0 0 0)])
        (.leaf
         [(25, golden 512 (-256)), (50, golden 640 (-384)), (53, golden 128 (-128)),
          (56, golden 128 (-128)), (59, golden 128 (-128)), (122, golden 128 (-128)),
          (125, golden 128 128), (128, golden 128 128), (131, golden 128 128),
          (194, golden 128 (-128)), (197, golden 128 128), (200, golden 128 128),
          (203, golden 128 128), (266, golden 128 (-128)), (269, golden 128 128),
          (272, golden 128 128), (275, golden 128 128)]))
       (.branch 400
        (.leaf
         [(75, golden 256 0), (76, golden 256 512), (99, golden 256 0), (100, golden 256 512)])
        (.leaf
         [(75, golden 256 0), (76, golden (-256) 0), (99, golden 768 (-512)),
          (100, golden (-768) 512), (125, golden 0 2048)])))))
    (.branch 499
     (.branch 450
      (.branch 424
       (.leaf
        [(76, mk' 0 256 0 0 0 0 0 0), (100, mk' 0 768 0 (-512) 0 0 0 0),
         (122, mk' 0 0 0 512 0 0 0 0), (125, mk' 0 1024 0 (-512) 0 0 0 0),
         (128, mk' 0 0 0 512 0 0 0 0), (131, mk' 0 0 0 (-512) 0 0 0 0)])
       (.branch 425
        (.leaf
         [(53, mk' 0 0 0 512 0 0 0 0), (99, mk' 0 (-768) 0 512 0 0 0 0),
          (100, mk' 0 768 0 (-512) 0 0 0 0), (125, mk' 0 1024 0 (-512) 0 0 0 0),
          (197, mk' 0 0 0 512 0 0 0 0), (269, mk' 0 0 0 (-512) 0 0 0 0)])
        (.leaf
         [(50, golden 128 128), (53, golden (-128) 128), (56, golden 128 128),
          (59, golden (-128) (-128)), (100, golden 512 (-256)), (122, golden (-128) 128),
          (125, golden 640 (-384)), (128, golden (-128) 128), (131, golden 128 (-128)),
          (194, golden 128 128), (197, golden (-128) 128), (200, golden 128 128),
          (203, golden (-128) (-128)), (266, golden (-128) (-128)), (269, golden 128 (-128)),
          (272, golden (-128) (-128)), (275, golden 128 128)])))
      (.branch 475
       (.leaf
        [(150, golden 256 0), (151, golden 256 512), (174, golden 256 0), (175, golden 256 512)])
       (.branch 476
        (.leaf
         [(150, golden 256 0), (151, golden (-256) 0), (174, golden 768 (-512)),
          (175, golden (-768) 512), (200, golden 0 2048)])
        (.leaf
         [(151, mk' 0 256 0 0 0 0 0 0), (175, mk' 0 768 0 (-512) 0 0 0 0),
          (194, mk' 0 0 0 512 0 0 0 0), (197, mk' 0 0 0 (-512) 0 0 0 0),
          (200, mk' 0 1024 0 (-512) 0 0 0 0), (203, mk' 0 0 0 512 0 0 0 0)]))))
     (.branch 550
      (.branch 500
       (.leaf
        [(56, mk' 0 0 0 512 0 0 0 0), (128, mk' 0 0 0 (-512) 0 0 0 0),
         (174, mk' 0 (-768) 0 512 0 0 0 0), (175, mk' 0 768 0 (-512) 0 0 0 0),
         (200, mk' 0 1024 0 (-512) 0 0 0 0), (272, mk' 0 0 0 512 0 0 0 0)])
       (.branch 525
        (.leaf
         [(50, golden 128 128), (53, golden (-128) (-128)), (56, golden (-128) 128),
          (59, golden 128 128), (122, golden (-128) (-128)), (125, golden 128 128),
          (128, golden 128 (-128)), (131, golden (-128) (-128)), (175, golden 512 (-256)),
          (194, golden (-128) 128), (197, golden 128 (-128)), (200, golden 640 (-384)),
          (203, golden (-128) 128), (266, golden 128 128), (269, golden (-128) (-128)),
          (272, golden (-128) 128), (275, golden 128 128)])
        (.leaf
         [(225, golden 256 0), (226, golden 256 512), (249, golden 256 0),
          (250, golden 256 512)])))
      (.branch 574
       (.branch 551
        (.leaf
         [(225, golden 256 0), (226, golden (-256) 0), (249, golden 768 (-512)),
          (250, golden (-768) 512), (275, golden 0 2048)])
        (.leaf
         [(226, mk' 0 256 0 0 0 0 0 0), (250, mk' 0 768 0 (-512) 0 0 0 0),
          (266, mk' 0 0 0 512 0 0 0 0), (269, mk' 0 0 0 512 0 0 0 0),
          (272, mk' 0 0 0 (-512) 0 0 0 0), (275, mk' 0 1024 0 (-512) 0 0 0 0)]))
       (.branch 575
        (.leaf
         [(59, mk' 0 0 0 512 0 0 0 0), (131, mk' 0 0 0 512 0 0 0 0),
          (203, mk' 0 0 0 (-512) 0 0 0 0), (249, mk' 0 (-768) 0 512 0 0 0 0),
          (250, mk' 0 768 0 (-512) 0 0 0 0), (275, mk' 0 1024 0 (-512) 0 0 0 0)])
        (.leaf
         [(50, golden 128 128), (53, golden 128 128), (56, golden (-128) (-128)),
          (59, golden (-128) 128), (122, golden 128 128), (125, golden 128 128),
          (128, golden (-128) (-128)), (131, golden (-128) 128), (194, golden (-128) (-128)),
          (197, golden (-128) (-128)), (200, golden 128 128), (203, golden 128 (-128)),
          (250, golden 512 (-256)), (266, golden (-128) 128), (269, golden (-128) 128),
          (272, golden 128 (-128)), (275, golden 640 (-384))])))))))

end FarTopology.Subfactor.Klein
