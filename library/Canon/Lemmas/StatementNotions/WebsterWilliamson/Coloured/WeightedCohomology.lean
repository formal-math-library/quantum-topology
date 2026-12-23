import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.TorusClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ScalarWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightTheory

/-!
# The weights of the `ℓ`-adic cohomology of quotient stacks

The Frobenius automorphism acts on the `ℓ`-adic cohomology of quotient stacks. Let an integer `l` be
given. The parts of weight `p` of the cohomology in the degree `p - l`, for all even `p`, form a
module with inverse images and with the products with the classes of characters. It is graded by the
weight. For an open web it is zero, unless `l = 0`. If each degree has its own twist, then all these
parts have the same weight.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.frobenius`: the Frobenius automorphism.
* `WebsterWilliamson.QuotientStack.ChernClasses.grading`: the grading by the degree.
* `WebsterWilliamson.QuotientStack.ChernClasses.weightTheory`: the parts of one weight, if each
  degree has its own twist.
* `WebsterWilliamson.QuotientStack.ChernClasses.cohomologyTheory`: the parts of weight `p` in the
  degrees `p - l`.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.subsingleton_cohomologyTheory`: open webs.
-/

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open scoped DirectSum TensorProduct

noncomputable section

universe w

section Degrees

variable {R : Type*} [CommRing R] {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  (g : ℕ → ℤ)

variable (R E) in
/-- The elements of a direct sum with components of one degree only. -/
def DirectSum.degreePart (p : ℤ) : Submodule R (⨁ n, E n) where
  carrier := {x | ∀ n, g n ≠ p → x n = 0}
  add_mem' hx hy n hn := by rw [add_apply, hx n hn, hy n hn, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r x hx n hn := by rw [smul_apply, hx n hn, smul_zero]

theorem DirectSum.isInternal_degreePart : IsInternal (degreePart R E g) := by
  refine Soergel.Internal.isInternal_of_proj _ (eq_top_iff.2 fun x _ ↦ ?_)
    (fun p ↦ lmap fun n ↦ if g n = p then LinearMap.id else 0) (fun p x hx ↦ ?_)
      fun p q hpq x hx ↦ ?_
  · induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of n x =>
      refine Submodule.mem_iSup_of_mem (g n) fun m hm ↦ of_eq_of_ne _ _ _ fun h ↦ hm (h ▸ rfl)
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  · refine DFinsupp.ext fun n ↦ (lmap_apply _ x n).trans ?_
    split_ifs with h
    · rfl
    · exact (hx n h).symm
  · refine DFinsupp.ext fun n ↦ (lmap_apply _ x n).trans ?_
    split_ifs with h
    · exact hx n (h ▸ hpq)
    · rfl

end Degrees

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T : QuotientStack k} {b : ℤ} {ε n : ℕ}

/-- The Frobenius automorphism of the cohomology in one degree. -/
def frobeniusPiece : Module.End ℤ_[ℓ] (Piece F ℓ S b ε n) :=
  (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (X := regularSheaf S F ℓ)
    (Y := regularSheaf S F ℓ) (regularEnd F ℓ S)).precompOfLinear ℤ_[ℓ] _ (zero_add _)

theorem frobeniusPiece_pullPiece {φ : Map S T} (hφ : φ.IsSmooth) (x : Piece F ℓ T b ε n) :
    frobeniusPiece (pullPiece F ℓ hφ b ε n x) = pullPiece F ℓ hφ b ε n (frobeniusPiece x) := by
  refine .symm ((extMap_comp ℤ_[ℓ] _ (regularIso F hφ ℓ) (constantIso F hφ ℓ (b + n)) _ x
    (zero_add _)).trans ?_)
  refine congrArg (Ext.comp · _ _) ?_
  exact extMap_mk₀ ℤ_[ℓ] _ rfl

namespace ChernClasses

variable (c : ChernClasses.{w} k F ℓ)

theorem frobeniusPiece_mulPiece (χ : Character S) (x : Piece F ℓ S b ε n) :
    frobeniusPiece (c.mulPiece χ n x) = c.mulPiece χ n (frobeniusPiece x) :=
  (Ext.comp_assoc _ _ _ (zero_add _) (by ring) (by ring)).symm

section Frobenius

variable [IsAlgClosed F] (b) (hε : ε ≤ 1)

include c in
theorem frobeniusPiece_unitPiece (S : QuotientStack k) : frobeniusPiece (unitPiece F ℓ S b) =
    (twistUnit k ℓ b).1 • unitPiece F ℓ S b := by
  obtain ⟨G, e, he, -, hf, hu⟩ := c.exists_gysinTheory
  let e' (n : ℕ) : G.Even S b n ≃ₗ[ℤ_[ℓ]] Piece F ℓ S b 0 n := e S (b + n) (2 * n + 0)
  have h₁ : e' 0 (G.evenUnit S b) = unitPiece F ℓ S b := hu S _
  have h₂ (n) (x : G.Even S b n) : e' n (G.evenFrobenius x) = frobeniusPiece (e' n x) := hf S _ _ x
  have h₃ : G.evenFrobenius (G.evenUnit S b) = G.eigenvalue b • G.evenUnit S b :=
    (G.frobenius_unit S _).trans (congrArg (G.eigenvalue · • G.evenUnit S b) (by simp))
  rw [← h₁, ← h₂, h₃, map_smul, he]

/-- The Frobenius automorphism of the cohomology. -/
def frobenius : (c.flagTheory b hε).Endomorphism where
  app S := DirectSum.lmap fun n ↦ frobeniusPiece (F := F) (S := S) (b := b) (ε := ε) (n := n)
  app_pull {S T φ} hφ (x : ⨁ n, Piece F ℓ T b ε n) := by
    have (y : ⨁ n, Piece F ℓ T b ε n) : DirectSum.lmap (fun n ↦ frobeniusPiece)
      (pullSum F ℓ hφ b ε y) = pullSum F ℓ hφ b ε (DirectSum.lmap (fun n ↦ frobeniusPiece) y) :=
        DFinsupp.ext fun n ↦ frobeniusPiece_pullPiece hφ (y n)
    exact this x
  commute {S} χ := by
    have : Commute (DirectSum.lmap fun n ↦ frobeniusPiece (F := F) (S := S) (b := b) (ε := ε)
      (n := n)) (c.mulSum χ) := by
      refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ ?_
      change DirectSum.lmap _ (c.mulSum χ (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x)) =
        c.mulSum χ (DirectSum.lmap _ (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x))
      rw [c.mulSum_lof, DirectSum.lmap_lof, DirectSum.lmap_lof, c.mulSum_lof,
        frobeniusPiece_mulPiece]
    exact this

/-- The grading of the cohomology by the degree. The number `a` is the degree of the units. -/
def grading (a : ℤ) : (c.flagTheory b hε).Grading where
  piece S := DirectSum.degreePart ℤ_[ℓ] (Piece F ℓ S b ε) fun n ↦ 2 * n + a
  isInternal S := DirectSum.isInternal_degreePart _
  pull_mem {S T φ} hφ p (x : ⨁ n, Piece F ℓ T b ε n) hx n hn :=
    (congrArg (pullPiece F ℓ hφ b ε n) (hx n hn)).trans (map_zero _)
  mul_mem {S} χ p (x : ⨁ n, Piece F ℓ S b ε n) hx := by
    change c.mulSum χ x ∈ DirectSum.degreePart ℤ_[ℓ] (Piece F ℓ S b ε) (fun n ↦ 2 * n + a) (p + 2)
    rintro (_ | n) hn
    · exact congr($(pow_one (c.mulSum χ)) x 0).symm.trans
        (c.mulSum_pow_apply_of_lt χ Nat.zero_lt_one x)
    · refine congr($(pow_one (c.mulSum χ)) x (n + 1)).symm.trans
        ((c.mulSum_pow_apply χ 1 rfl x).trans ?_)
      rw [hx n fun h ↦ hn ?_, map_zero]
      push_cast
      rw [← h]
      ring

theorem frobenius_app_mem {a p : ℤ} {S : QuotientStack k} {x : (c.flagTheory b hε).H S}
    (hx : x ∈ (c.grading b hε a).piece S p) :
    (c.frobenius b hε).app S x ∈ (c.grading b hε a).piece S p :=
  fun n hn ↦ (congrArg frobeniusPiece (hx n hn)).trans (map_zero _)

theorem frobenius_app_one (S : QuotientStack k) : (c.frobenius b (Nat.zero_le 1)).app S
    ((c.unitClass b).one S) = (twistUnit k ℓ b).1 • (c.unitClass b).one S := by
  have := (DirectSum.lmap_lof _ 0 (unitPiece F ℓ S b)).trans
    ((congrArg _ (c.frobeniusPiece_unitPiece b S)).trans (map_smul _ _ _))
  exact this

section Weight

variable (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K] (v : ℤ)

/-- The part of weight `v` of the cohomology in the degrees of one parity, for each degree with the
twist that belongs to it. -/
def weightTheory : FlagTheory.{w} k K :=
  ((c.frobenius b hε).baseChange K).part {α | IsWeilNumber (Nat.card k) v α}

/-- The grading of the part of weight `v`. The number `a` is the degree of the units. -/
def weightGrading (a : ℤ) : (c.weightTheory b hε K v).Grading :=
  ((c.grading b hε a).baseChange K).part (φ := (c.frobenius b hε).baseChange K)
    (fun _ _ _ ↦ baseChange_apply_mem fun _ ↦ c.frobenius_app_mem b hε) _

/-- The part of the weight of the units. -/
abbrev unitTheory : FlagTheory.{w} k K :=
  c.weightTheory b (Nat.zero_le 1) K (-2 * b)

/-- The grading of the part of the weight of the units. -/
abbrev unitGrading : (c.unitTheory b K).Grading :=
  c.weightGrading b (Nat.zero_le 1) K (-2 * b) 0

variable {b hε K v}

/-- The twist of the units determines their weight. -/
def weightUnit (h : ε = 0) (hv : v = -2 * b) : (c.weightTheory b hε K v).UnitClass :=
  match ε, v, h, hv with
  | _, _, rfl, rfl =>
    FlagTheory.Endomorphism.unitClass (φ := (c.frobenius b (Nat.zero_le 1)).baseChange K)
      ((c.frobenius b (Nat.zero_le 1)).baseChange_app_one (c.frobenius_app_one b) K)
      (A := {α | IsWeilNumber (Nat.card k) (-2 * b) α}) (by
        rw [algebraMap_twistUnit]
        exact (isWeilNumber_zpow_iff K).2 rfl)

theorem one_mem_weightGrading (h : ε = 0) (hv : v = -2 * b) {a p : ℤ} (hp : a = p)
    (S : QuotientStack k) :
    (c.weightUnit (hε := hε) (K := K) h hv).one S ∈ (c.weightGrading b hε K v a).piece S p := by
  subst h hv hp
  have h₁ : (c.unitClass b).one S ∈ (c.grading b hε a).piece S a := fun n hn ↦
    DirectSum.of_eq_of_ne _ _ _ fun h ↦ hn (by simp [h])
  exact Submodule.tmul_mem_baseChange_of_mem 1 h₁

/-- The cohomology of an open web is in even degrees, and the twist determines its weight. -/
theorem subsingleton_weightTheory {N : ℕ} {W : Web N} [Finite W.Vertex] [Fintype W.Edge]
    (hW : W.IsOpen) (h : ε = 0 → v ≠ -2 * b) :
    Subsingleton ((c.weightTheory b hε K v).H (W.stack k)) := by
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
  · refine FlagTheory.Endomorphism.subsingleton_part
      (φ := (c.frobenius b (Nat.zero_le 1)).baseChange K)
      ((c.frobenius b (Nat.zero_le 1)).baseChange_app_one (c.frobenius_app_one b) K)
      (A := {α | IsWeilNumber (Nat.card k) v α}) ?_ hW
    rw [algebraMap_twistUnit]
    exact mt (isWeilNumber_zpow_iff K).1 (h rfl)
  · refine FlagTheory.subsingleton_of_isOpen (fun V _ _ ↦ ?_) hW
    have := c.subsingleton_flagTheory b V
    have : Subsingleton (((c.flagTheory b hε).baseChange K).H (V.flags.stack k)) :=
      inferInstanceAs (Subsingleton (K ⊗[ℤ_[ℓ]] (c.flagTheory b le_rfl).H (V.flags.stack k)))
    exact Subtype.val_injective.subsingleton

end Weight

end Frobenius

section Cohomology

variable [IsAlgClosed F] (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]

/-- The part of weight `p` of the cohomology in the degree `p - l`, for all even numbers `p`. -/
def cohomologyTheory (l : ℤ) : FlagTheory.{w} k K :=
  c.weightTheory ((l + l % 2) / 2) (ε := (l % 2).toNat) (by omega) K 0

/-- The grading by the weight `p`. -/
def cohomologyGrading (l : ℤ) : (c.cohomologyTheory K l).Grading :=
  c.weightGrading _ _ K 0 (l + l % 2)

/-- The units. -/
def cohomologyUnit : (c.cohomologyTheory K 0).UnitClass :=
  c.weightUnit rfl rfl

theorem one_mem_cohomologyGrading (S : QuotientStack k) :
    (c.cohomologyUnit K).one S ∈ (c.cohomologyGrading K 0).piece S 0 :=
  c.one_mem_weightGrading _ _ (by decide) S

/-- The cohomology of an open web in the degree `p` has weight `p`. -/
theorem subsingleton_cohomologyTheory {N : ℕ} {W : Web N} [Finite W.Vertex] [Fintype W.Edge]
    (hW : W.IsOpen) {l : ℤ} (hl : l ≠ 0) : Subsingleton ((c.cohomologyTheory K l).H (W.stack k)) :=
  c.subsingleton_weightTheory hW fun h ↦ by omega

end Cohomology

end ChernClasses

end WebsterWilliamson.QuotientStack
