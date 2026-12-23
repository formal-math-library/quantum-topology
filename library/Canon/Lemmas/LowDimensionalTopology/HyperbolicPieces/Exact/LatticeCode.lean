/-
Exact data of certificates of lattices over a listed presentation.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Certificate
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Representation

/-!
# Exact data of certificates

A lattice code consists of exact numbers, exact vectors and lists of words.  At a number and over
a presentation it decodes to the data of a certificate at the base point.  With an exact
representation the points of the orbit of the base point and the translated cusp vectors are
computed.

## Main definitions

* `LowDimensionalTopology.Exact.CuspCode`, `LowDimensionalTopology.Exact.LatticeCode`,
  `LowDimensionalTopology.Exact.LatticeCode.data`.

## Main results

* `LowDimensionalTopology.Exact.Realizes.hyperboloid_orbit`, `LowDimensionalTopology.Exact.Realizes.cosh_dist_base`,
  `LowDimensionalTopology.Exact.Realizes.nullAt_data`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy
open FreeGroup (invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

/-- The exact data of one cusp. -/
structure CuspCode where
  /-- The null vector. -/
  null : Vec
  /-- The vector of the first translation. -/
  fstVec : Vec
  /-- The vector of the second translation. -/
  sndVec : Vec
  /-- The first translation. -/
  fstGen : GenWord
  /-- The second translation. -/
  sndGen : GenWord
  /-- Representatives of the translates that may meet the ball. -/
  cuspList : List GenWord
  /-- Representatives of the translates that cover. -/
  coverCusps : List GenWord
  /-- The elements of the stabiliser up to translations. -/
  stabList : List GenWord
  /-- The bound on the exponents of short translations. -/
  bound : ℕ

/-- The exact data of a lattice. -/
structure LatticeCode where
  /-- The exponential of the radius of the balls. -/
  bigRadius : Num
  /-- The exponential of the room. -/
  room : Num
  /-- The hyperbolic cosine of the radius of the covered ball. -/
  coverCosh : Num
  /-- The elements that may move the ball onto one meeting it. -/
  nearList : List GenWord
  /-- The elements whose balls cover. -/
  coverList : List GenWord
  /-- Elements whose balls meet the ball and that generate. -/
  shortList : List GenWord
  /-- The cusps. -/
  cusps : List CuspCode
  /-- The side of the grid is the inverse of one more. -/
  gridSide : ℕ
  /-- The number of cubes in each direction on each side. -/
  gridSize : ℕ

/-- A cusp as a tuple. -/
def CuspCode.equiv : CuspCode ≃ (Vec × Vec × Vec) × (GenWord × GenWord) ×
    (List GenWord × List GenWord × List GenWord) × ℕ where
  toFun c := ((c.null, c.fstVec, c.sndVec), (c.fstGen, c.sndGen),
    (c.cuspList, c.coverCusps, c.stabList), c.bound)
  invFun x := ⟨x.1.1, x.1.2.1, x.1.2.2, x.2.1.1, x.2.1.2, x.2.2.1.1, x.2.2.1.2.1, x.2.2.1.2.2,
    x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable CuspCode := Primcodable.ofEquiv _ CuspCode.equiv

/-- A lattice as a tuple. -/
def LatticeCode.equiv : LatticeCode ≃
    (Num × Num × Num) × (List GenWord × List GenWord × List GenWord) × List CuspCode × ℕ × ℕ where
  toFun L := ((L.bigRadius, L.room, L.coverCosh), (L.nearList, L.coverList, L.shortList), L.cusps,
    L.gridSide, L.gridSize)
  invFun x := ⟨x.1.1, x.1.2.1, x.1.2.2, x.2.1.1, x.2.1.2.1, x.2.1.2.2, x.2.2.1, x.2.2.2.1,
    x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Inhabited CuspCode :=
  ⟨CuspCode.equiv.symm (((unitVecs.1, unitVecs.1, unitVecs.1)), ([], []), ([], [], []), 0)⟩

/-- A cusp of a code by its number. -/
def LatticeCode.cuspAt (L : LatticeCode) (i : ℕ) : CuspCode :=
  L.cusps.getD i default

/-- A number of a cusp gives the cusp. -/
theorem LatticeCode.cuspAt_val (L : LatticeCode) (j : Fin L.cusps.length) :
    L.cuspAt j = L.cusps[j] :=
  List.getD_eq_getElem _ _ j.2

instance : Primcodable LatticeCode := Primcodable.ofEquiv _ LatticeCode.equiv

/-- The image of the base point under a word. -/
def orbit (P : Presentation) (Ms : List Mat) (w : GenWord) : Vec :=
  applyWord Ms (trim P.1 w) unitVecs.1

/-- The translated null vector of a cusp. -/
def CuspCode.nullVec (c : CuspCode) (P : Presentation) (Ms : List Mat) (f : GenWord) : Vec :=
  applyWord Ms (trim P.1 f) c.null

/-- The value of a power of a word with exponent `i - b`. -/
def powWord (w : GenWord) (i b : ℕ) : GenWord :=
  (List.range (i - b)).flatMap (fun _ => w) ++ (List.range (b - i)).flatMap fun _ => invRev w

/-- The translations and the list of a stabiliser. -/
def CuspCode.stabGens (c : CuspCode) : List GenWord :=
  c.fstGen :: c.sndGen :: c.stabList

/-- The elements given by the words. -/
def valueSet (P : Presentation) (l : List GenWord) : Finset (listedGroup P) :=
  open Classical in (l.map (listedVal P)).toFinset

/-- **The data of a certificate given by a code.** -/
def LatticeCode.data (L : LatticeCode) (θ : ℝ) (P : Presentation) :
    LatticeData (listedGroup P) (Fin L.cusps.length) where
  center := (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)
  bigRadius := numVal θ L.bigRadius
  room := numVal θ L.room
  coverCosh := numVal θ L.coverCosh
  nearList := valueSet P L.nearList
  coverList := valueSet P L.coverList
  cuspList j := valueSet P L.cusps[j].cuspList
  coverCusps j := valueSet P L.cusps[j].coverCusps
  null j := vecVal θ L.cusps[j].null
  fstVec j := vecVal θ L.cusps[j].fstVec
  sndVec j := vecVal θ L.cusps[j].sndVec
  fstGen j := listedVal P L.cusps[j].fstGen
  sndGen j := listedVal P L.cusps[j].sndGen
  stabList j := valueSet P L.cusps[j].stabList
  bound j := L.cusps[j].bound

variable {P : Presentation} {Ms : List Mat} {θ : ℝ}

/-- The elements given by words. -/
@[simp] theorem mem_valueSet {l : List GenWord} {x : listedGroup P} :
    x ∈ valueSet P l ↔ ∃ w ∈ l, listedVal P w = x := by
  simp [valueSet]

/-- The value of a power. -/
theorem listedVal_powWord (w : GenWord) (i b : ℕ) :
    listedVal P (powWord w i b) = listedVal P w ^ ((i : ℤ) - b) := by
  have h : ∀ (v : GenWord) (m : ℕ),
      listedVal P ((List.range m).flatMap fun _ => v) = listedVal P v ^ m := fun v m => by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, List.flatMap_append, pow_succ, ih]
  rw [powWord, listedVal_append, h, h, listedVal_invRev]
  rcases le_total b i with hbi | hbi <;>
    simp [Nat.sub_eq_zero_of_le hbi, ← Nat.cast_sub hbi, ← zpow_natCast,
      show (i : ℤ) - b = -((b : ℤ) - i) by ring]

variable {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} (h : Realizes θ P Ms ρ)

include h

/-- **The orbit of the base point is computed.** -/
theorem Realizes.hyperboloid_orbit (w : GenWord) :
    hyperboloid (ρ (listedVal P w) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) = vecVal θ
        (orbit P Ms w) := by
  rw [← linearRep_hyperboloid, hyperboloid_base, orbit, ← h.linearRep_word,
    (vecVal_unitVecs θ).1]
  congr 1
  exact Prod.ext rfl (by ext i; fin_cases i <;> rfl)

/-- **Distances in the orbit of the base point are computed.** -/
theorem Realizes.cosh_dist_orbit (v w : GenWord) :
    cosh (dist (ρ (listedVal P v) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
        (ρ (listedVal P w) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))) =
      numVal θ (lorentzNum (orbit P Ms v) (orbit P Ms w)) := by
  rw [← lorentzProd_hyperboloid, h.hyperboloid_orbit, h.hyperboloid_orbit, lorentz_vecVal]

/-- The distance from the base point is the time. -/
theorem Realizes.cosh_dist_base (w : GenWord) :
    cosh (dist (ρ (listedVal P w) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
        (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) = numVal θ (orbit P Ms w).1 := by
  rw [← lorentzProd_hyperboloid, h.hyperboloid_orbit, hyperboloid_base]
  simp [lorentzProd_apply, vecVal, point]

/-- Levels in the orbit of the base point are computed. -/
theorem Realizes.level_orbit (w : GenWord) (v : Vec) :
    level (ρ (listedVal P w) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) (vecVal θ v) = numVal θ
        (lorentzNum (orbit P Ms w) v) := by
  rw [level, h.hyperboloid_orbit, lorentz_vecVal]

/-- **Translated cusp vectors are computed.** -/
theorem Realizes.nullAt_data (L : LatticeCode) (j : Fin L.cusps.length) (f : GenWord) :
    (L.data θ P).nullAt ρ j (listedVal P f) = vecVal θ (L.cusps[j].nullVec P Ms f) :=
  h.linearRep_word f _

omit h in
/-- The level of an exact vector at the base point is its time. -/
theorem level_base_vecVal (v : Vec) : level (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)
    (vecVal θ v) = numVal θ v.1 := by
  rw [level_base]
  rfl

end LowDimensionalTopology.Exact
