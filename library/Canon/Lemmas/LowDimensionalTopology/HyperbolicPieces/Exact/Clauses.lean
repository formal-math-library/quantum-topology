/-
Elementary clauses of demands and exact vector arithmetic.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Demands
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticeCode

/-!
# Elementary clauses

Alternatives of equations, of inequalities and of memberships, clauses that say that the value of
a word is listed or lies in a listed coset, and the exact form of a parabolic translation.

## Main definitions

* `LowDimensionalTopology.Exact.posAlt`, `LowDimensionalTopology.Exact.listedAlts`, `LowDimensionalTopology.Exact.cosetAlts`,
  `LowDimensionalTopology.Exact.translationEquations`.

## Main results

* `LowDimensionalTopology.Exact.meetsClause_listedAlts`, `LowDimensionalTopology.Exact.meetsClause_cosetAlts`,
  `LowDimensionalTopology.Exact.translationEquations_iff`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy
open FreeGroup (invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

/-- An alternative of strict inequalities. -/
def posAlt (xs : List Num) : Alternative :=
  (([], xs), [])

/-- An alternative of equations. -/
def zeroAlt (xs : List Num) : Alternative :=
  ((xs, []), [])

/-- An alternative of one membership. -/
def memAlt (gens : List GenWord) (w : GenWord) : Alternative :=
  (([], []), [(gens, w)])

/-- The value of the word is one of those listed. -/
def listedAlts (l : List GenWord) (w : GenWord) : List Alternative :=
  l.map fun v => memAlt [] (w ++ invRev v)

/-- The coset of the value of the word is one of those listed. -/
def cosetAlts (gens l : List GenWord) (w : GenWord) : List Alternative :=
  l.map fun f => memAlt gens (invRev w ++ f)

/-- The clause has an alternative that holds. -/
def MeetsClause (θ : ℝ) (P : Presentation) (cl : List Alternative) : Prop :=
  ∃ a ∈ cl, MeetsAlternative θ P a

/-- The sum of two vectors. -/
def vecAdd (v w : Vec) : Vec :=
  (numAdd v.1 w.1, numAdd v.2.1 w.2.1, numAdd v.2.2.1 w.2.2.1, numAdd v.2.2.2 w.2.2.2)

/-- A multiple of a vector. -/
def vecScale (x : Num) (v : Vec) : Vec :=
  (numMul x v.1, numMul x v.2.1, numMul x v.2.2.1, numMul x v.2.2.2)

/-- The difference of two vectors. -/
def vecSub (v w : Vec) : Vec :=
  (numSub v.1 w.1, numSub v.2.1 w.2.1, numSub v.2.2.1 w.2.2.1, numSub v.2.2.2 w.2.2.2)

/-- The exact unipotent map at a null vector. -/
def translateVec (n b z : Vec) : Vec :=
  vecSub (vecAdd z (vecScale (lorentzNum z n) b))
    (vecScale (numAdd (lorentzNum z b)
      (numMul (numMul (lorentzNum z n) (lorentzNum b b)) (numConst 1 1))) n)

/-- The equations saying that a word acts as a translation. -/
def translationEquations (P : Presentation) (Ms : List Mat) (n b : Vec) (g : GenWord) : List Num :=
  (columns unitMat).flatMap fun a =>
    eqObligations (applyWord Ms (trim P.1 g) a.1) (translateVec n b a.1)

variable {θ : ℝ} {P : Presentation}

/-- No words generate the trivial subgroup. -/
@[simp] theorem wordsSubgroup_nil : wordsSubgroup P [] = ⊥ := by
  simp [wordsSubgroup]

/-- All clauses of both lists. -/
@[simp] theorem meets_append {D D' : Demands} :
    Meets θ P (D ++ D') ↔ Meets θ P D ∧ Meets θ P D' :=
  List.forall_mem_append

/-- The first clause and the others. -/
@[simp] theorem meets_cons {cl : List Alternative} {D : Demands} :
    Meets θ P (cl :: D) ↔ MeetsClause θ P cl ∧ Meets θ P D :=
  List.forall_mem_cons

/-- There is nothing to meet. -/
@[simp] theorem meets_nil : Meets θ P [] :=
  fun _ h => absurd h List.not_mem_nil

/-- Clauses given for each member of a list. -/
@[simp] theorem meets_flatMap {α : Type*} {l : List α} {F : α → Demands} :
    Meets θ P (l.flatMap F) ↔ ∀ a ∈ l, Meets θ P (F a) := by
  simp only [Meets, List.mem_flatMap]
  exact ⟨fun h a ha cl hcl => h cl ⟨a, ha, hcl⟩, fun h cl ⟨a, ha, hcl⟩ => h a ha cl hcl⟩

/-- One clause for each member of a list. -/
@[simp] theorem meets_map {α : Type*} {l : List α} {F : α → List Alternative} :
    Meets θ P (l.map F) ↔ ∀ a ∈ l, MeetsClause θ P (F a) :=
  List.forall_mem_map

/-- The first alternative or a later one. -/
@[simp] theorem meetsClause_cons {a : Alternative} {cl : List Alternative} :
    MeetsClause θ P (a :: cl) ↔ MeetsAlternative θ P a ∨ MeetsClause θ P cl := by
  simp [MeetsClause]

/-- An empty clause fails. -/
@[simp] theorem meetsClause_nil : ¬MeetsClause θ P [] := by
  simp [MeetsClause]

/-- An alternative from either list. -/
@[simp] theorem meetsClause_append {cl cl' : List Alternative} :
    MeetsClause θ P (cl ++ cl') ↔ MeetsClause θ P cl ∨ MeetsClause θ P cl' := by
  simp [MeetsClause, or_and_right, exists_or]

/-- An alternative for each member of a list. -/
@[simp] theorem meetsClause_map {α : Type*} {l : List α} {F : α → Alternative} :
    MeetsClause θ P (l.map F) ↔ ∃ a ∈ l, MeetsAlternative θ P (F a) := by
  simp [MeetsClause]

/-- Inequalities. -/
@[simp] theorem meetsAlternative_posAlt {xs : List Num} :
    MeetsAlternative θ P (posAlt xs) ↔ ∀ x ∈ xs, 0 < numVal θ x := by
  simp [MeetsAlternative, posAlt, Holds]

/-- Equations. -/
@[simp] theorem meetsAlternative_zeroAlt {xs : List Num} :
    MeetsAlternative θ P (zeroAlt xs) ↔ ∀ x ∈ xs, numVal θ x = 0 := by
  simp [MeetsAlternative, zeroAlt, Holds]

/-- A membership. -/
@[simp] theorem meetsAlternative_memAlt {gens : List GenWord} {w : GenWord} :
    MeetsAlternative θ P (memAlt gens w) ↔ listedVal P w ∈ wordsSubgroup P gens := by
  simp [MeetsAlternative, memAlt, Holds]

/-- **The value is listed.** -/
@[simp] theorem meetsClause_listedAlts {l : List GenWord} {w : GenWord} :
    MeetsClause θ P (listedAlts l w) ↔ listedVal P w ∈ valueSet P l := by
  simp [listedAlts, mul_inv_eq_one, eq_comm]

/-- **The coset of the value is listed.** -/
@[simp] theorem meetsClause_cosetAlts {gens l : List GenWord} {w : GenWord} :
    MeetsClause θ P (cosetAlts gens l w) ↔
      ∃ x ∈ valueSet P l, (listedVal P w)⁻¹ * x ∈ wordsSubgroup P gens := by
  simp [cosetAlts]

/-- Sums of points. -/
theorem point_add (a b c e a' b' c' e' : ℝ) :
    point a b c e + point a' b' c' e' = point (a + a') (b + b') (c + c') (e + e') := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> rfl

/-- Multiples of points. -/
theorem smul_point (r a b c e : ℝ) : r • point a b c e = point (r * a) (r * b) (r * c) (r * e) := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> rfl

/-- Differences of points. -/
theorem point_sub (a b c e a' b' c' e' : ℝ) :
    point a b c e - point a' b' c' e' = point (a - a') (b - b') (c - c') (e - e') := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> rfl

variable (θ)

/-- The exact unipotent map is the unipotent map. -/
theorem vecVal_translateVec (n b z : Vec) :
    vecVal θ (translateVec n b z) = translate (vecVal θ n) (vecVal θ b) (vecVal θ z) := by
  rw [translate, lorentz_vecVal, lorentz_vecVal, lorentz_vecVal]
  simp [translateVec, vecSub, vecAdd, vecScale, vecVal, point_add, point_sub, smul_point,
    div_eq_mul_inv, show (1 : ℝ) + 1 = 2 by norm_num]

variable {θ} {Ms : List Mat} {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- **The equations say that the word acts as the translation.** -/
theorem translationEquations_iff (h : Realizes θ P Ms ρ) (n b : Vec) (g : GenWord) :
    (∀ x ∈ translationEquations P Ms n b g, numVal θ x = 0) ↔
      IsTranslation (vecVal θ n) (vecVal θ b) (ρ (listedVal P g)) := by
  have hv : (∀ x ∈ translationEquations P Ms n b g, numVal θ x = 0) ↔
      ∀ a ∈ columns unitMat, linearRep (ρ (listedVal P g)) (vecVal θ a.1) =
        translate (vecVal θ n) (vecVal θ b) (vecVal θ a.1) := by
    simp only [translationEquations, List.forall_mem_flatMap, eqObligations_iff, h.linearRep_word,
      vecVal_translateVec]
  rw [hv]
  refine ⟨fun ha z => ?_, fun ht a _ => ht _⟩
  simp only [columns, unitMat, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    imp_true_iff, and_true, (vecVal_unitVecs θ).1, (vecVal_unitVecs θ).2.1,
    (vecVal_unitVecs θ).2.2.1, (vecVal_unitVecs θ).2.2.2] at ha
  obtain ⟨h₀, h₁, h₂, h₃⟩ := ha
  have hz : z = z.1 • point 1 0 0 0 + z.2 0 • point 0 1 0 0 + z.2 1 • point 0 0 1 0 +
      z.2 2 • point 0 0 0 1 := by
    conv_lhs => rw [eq_point z]
    simp [smul_point, point_add]
  rw [hz]
  simp only [map_add, map_smul, h₀, h₁, h₂, h₃, translate, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  module

end LowDimensionalTopology.Exact
