/-
The derivation of membership, the generators and the stages in genus four.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourSteps0
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourSteps1
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourSteps2
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourSteps3
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourSteps4
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourSteps5
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourSteps6
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourSteps7
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourTables0
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourTables1
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourTables2
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourTables3
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourOps

/-!
# The data of genus four

The derivation of membership, the generators and the stages in genus four.
-/

noncomputable section

namespace StableMappingClass.WordTable

/-- All steps. -/
def fourSteps : List MemberStep :=
  fourSteps0 ++ fourSteps1 ++ fourSteps2 ++ fourSteps3 ++ fourSteps4 ++ fourSteps5 ++ fourSteps6
  ++ fourSteps7

/-- All tables, in blocks of sixteen. -/
def fourBlocks : List (List (List (List ℕ))) :=
  [fourTables0Part0, fourTables0Part1, fourTables0Part2, fourTables0Part3, fourTables0Part4,
  fourTables0Part5, fourTables0Part6, fourTables0Part7, fourTables1Part0, fourTables1Part1,
  fourTables1Part2, fourTables1Part3, fourTables1Part4, fourTables1Part5, fourTables1Part6,
  fourTables1Part7, fourTables2Part0, fourTables2Part1, fourTables2Part2, fourTables2Part3,
  fourTables2Part4, fourTables2Part5, fourTables2Part6, fourTables2Part7, fourTables3Part0,
  fourTables3Part1, fourTables3Part2, fourTables3Part3, fourTables3Part4, fourTables3Part5,
  fourTables3Part6, fourTables3Part7]

/-- The places of the generators and of their inverses among the tables, in blocks of sixteen. -/
def fourPlaceBlocks : List (List ℕ) :=
    [[0, 1, 2, 71, 72, 73, 3, 4, 74, 75, 76, 5, 143, 144, 145, 146], [147, 148, 149, 150, 151, 6,
    7, 77, 78, 79, 8, 225, 243, 244, 207, 226], [227, 228, 229, 230, 9, 231, 245, 246, 208, 232,
    233, 234, 235, 236, 152, 153], [154, 155, 156, 185, 186, 187, 188, 85, 10, 11, 80, 81, 82,
    12, 237, 247], [248, 209, 238, 239, 210, 211, 212, 13, 240, 249, 250, 213, 241, 242, 214,
    215], [216, 157, 158, 159, 160, 161, 189, 190, 191, 192, 86, 14, 15, 16, 17, 18], [19, 20,
    21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [35, 36, 37, 38, 39, 40, 41, 42, 43,
    44, 45, 46, 47, 48, 49, 162], [163, 164, 165, 166, 167, 168, 169, 170, 87, 88, 171, 172, 173,
    174, 89, 175], [90, 91, 92, 93, 176, 177, 193, 178, 94, 95, 96, 97, 98, 99, 100, 83], [84,
    194, 195, 196, 197, 198, 217, 218, 219, 220, 101, 102, 103, 104, 179, 105], [106, 107, 108,
    180, 109, 110, 199, 200, 201, 202, 203, 221, 222, 223, 224, 111], [112, 113, 114, 181, 115,
    116, 117, 118, 182, 119, 120, 50, 51, 52, 53, 54], [55, 56, 121, 122, 123, 124, 125, 126,
    127, 128, 129, 132, 133, 134, 135, 136], [137, 138, 139, 140, 141, 142, 251, 252, 253, 322,
    323, 324, 254, 255, 325, 326], [327, 256, 394, 395, 396, 397, 398, 399, 400, 401, 402, 257,
    258, 328, 329, 330], [259, 476, 494, 495, 458, 477, 478, 479, 480, 481, 260, 482, 496, 497,
    459, 483], [484, 485, 486, 487, 403, 404, 405, 406, 407, 436, 437, 438, 439, 336, 261, 262],
    [331, 332, 333, 263, 488, 498, 499, 460, 489, 490, 461, 462, 463, 264, 491, 500], [501, 464,
    492, 493, 465, 466, 467, 408, 409, 410, 411, 412, 440, 441, 442, 443], [337, 265, 266, 267,
    268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279], [280, 281, 282, 283, 284, 285,
    286, 287, 288, 289, 290, 291, 292, 293, 294, 295], [296, 297, 298, 299, 300, 413, 414, 415,
    416, 417, 418, 419, 420, 421, 338, 339], [422, 423, 424, 425, 340, 426, 341, 342, 343, 344,
    427, 428, 444, 429, 345, 346], [347, 348, 349, 350, 351, 334, 335, 445, 446, 447, 448, 449,
    468, 469, 470, 471], [352, 353, 354, 355, 430, 356, 357, 358, 359, 431, 360, 361, 450, 451,
    452, 453], [454, 472, 473, 474, 475, 362, 363, 364, 365, 432, 366, 367, 368, 369, 433, 370],
    [371, 301, 302, 303, 304, 305, 306, 307, 372, 373, 374, 375, 376, 377, 378, 379], [380, 383,
    384, 385, 386, 387, 388, 389, 390, 391, 392, 393]]

/-- The twists of single handles. -/
def fourSupport : List (List ℕ) :=
    [[0], [2], [4], [6], [14], [16], [24], [26]]

set_option maxRecDepth 20000 in
/-- The places of the generators among the elements. -/
def fourPlaces : List ℕ :=
    [0, 1, 2, 71, 72, 73, 3, 4, 74, 75, 76, 5, 143, 144, 145, 146, 147, 148, 149, 150, 151, 6, 7,
    77, 78, 79, 8, 225, 243, 244, 207, 226, 227, 228, 229, 230, 9, 231, 245, 246, 208, 232, 233,
    234, 235, 236, 152, 153, 154, 155, 156, 185, 186, 187, 188, 85, 10, 11, 80, 81, 82, 12, 237,
    247, 248, 209, 238, 239, 210, 211, 212, 13, 240, 249, 250, 213, 241, 242, 214, 215, 216, 157,
    158, 159, 160, 161, 189, 190, 191, 192, 86, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 162, 163, 164, 165, 166, 167, 168, 169, 170, 87, 88, 171, 172, 173, 174, 89, 175, 90, 91,
    92, 93, 176, 177, 193, 178, 94, 95, 96, 97, 98, 99, 100, 83, 84, 194, 195, 196, 197, 198,
    217, 218, 219, 220, 101, 102, 103, 104, 179, 105, 106, 107, 108, 180, 109, 110, 199, 200,
    201, 202, 203, 221, 222, 223, 224, 111, 112, 113, 114, 181, 115, 116, 117, 118, 182, 119,
    120, 50, 51, 52, 53, 54, 55, 56, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 134,
    135, 136, 137, 138, 139, 140, 141, 142]

/-- The chain of eight twists and one more twist, as programs. -/
def fourStages : List (List ℕ) :=
    [[0], [8], [4], [14], [28], [24], [25, 26, 24], [18], [7, 9, 1, 2, 0, 3, 0, 8, 6]]

set_option maxRecDepth 20000 in
/-- The products of stages that give the fifteen twists. -/
def fourTwists : List (List ℕ) :=
    [[0], [17, 15, 5, 7, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8,
    10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 17, 13, 11, 9, 7, 15, 5, 3, 1,
    13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9,
    7, 15, 5, 3, 1, 0, 15, 17, 7, 15, 5, 0, 3, 0, 2, 1, 4, 14, 6, 16, 14, 1, 0, 2, 4, 14, 6, 8,
    10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0,
    2, 4, 14, 6, 8, 10, 12, 16, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9,
    7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 6, 4, 14, 16], [4], [3,
    15, 5, 7, 15, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10,
    12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 17, 13, 11, 9, 7, 15, 5, 3, 1, 13,
    11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7,
    15, 5, 3, 1, 0, 7, 2, 4, 14, 16, 15, 5, 3, 6, 1, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6,
    8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12,
    16, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11,
    9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 14, 6, 4, 14, 2], [2], [4], [3, 15, 5, 7, 15,
    0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14,
    6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 17, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5,
    3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 0, 7,
    2, 4, 14, 16, 15, 5, 3, 6, 1, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4,
    14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 16, 13, 11, 9, 7, 15,
    5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13,
    11, 9, 7, 15, 5, 3, 1, 14, 6, 4, 14, 2], [6], [15, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6,
    8, 10, 12, 0, 2, 4, 14, 6, 6, 16, 16, 17, 17, 7, 15, 5, 3, 1, 8, 7, 15, 5, 3, 1, 7, 15, 5, 3,
    1, 16, 0, 2, 4, 14, 6, 0, 2, 4, 14, 6, 9, 0, 2, 4, 14, 6, 16, 16, 17, 17, 7, 7, 15, 5, 3, 1,
    13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 14], [14], [6], [15, 0, 2, 4, 14, 6, 8,
    10, 12, 0, 2, 4, 14, 6, 8, 10, 12, 0, 2, 4, 14, 6, 6, 16, 16, 17, 17, 7, 15, 5, 3, 1, 8, 7,
    15, 5, 3, 1, 7, 15, 5, 3, 1, 16, 0, 2, 4, 14, 6, 0, 2, 4, 14, 6, 9, 0, 2, 4, 14, 6, 16, 16,
    17, 17, 7, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 13, 11, 9, 7, 15, 5, 3, 1, 14], [10],
    [10, 12, 11], [8]]

end StableMappingClass.WordTable
