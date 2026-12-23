/-
Models of general planar algebras with adjoints that miss one law of C*-planar algebras.
-/
import Canon.PlanarAlgebra.Basic
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Canon.Lemmas.PlanarAlgebra.Adjoint
import Canon.Lemmas.PlanarAlgebra.Charge
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Models that miss one law of C*-planar algebras

The tensor evaluation commutes with a change of the colours and a homomorphism of the rings of
scalars (`Tensor.eval_map`).  With it three presentations are built, which do not mention the
adjoint of tangles.

* `StarModels.dual`: two colours over the dual numbers and one box on one string, the
  infinitesimal diagonal matrix with entries `ε` and `-ε`.  It is a planar algebra of finite
  dimension whose closures have non-negative values on `y* y`, and it is degenerate: all
  closures of the box vanish.
* `StarModels.swapped`: the complex tensors on two colours, the adjoint of each matrix being
  twisted by the exchange of the colours.  The presenting maps do not respect this adjoint.
* `StarModels.twoChar`: two characters of the charge at once.  Its space of closed networks is
  the plane, so it is not a planar algebra, though it is non-degenerate and finite-dimensional.
-/

namespace PlanarAlgebraB

universe u

open WordCalc

/-! ### Change of colours and of scalars in the tensor evaluation -/

namespace Tensor

section Map

variable {K K' : Type*} [CommRing K] [CommRing K'] {I J : Type*} (φ : K →+* K') (π : I ≃ J)

/-- Words renamed by `π`, coefficients changed by `φ`. -/
noncomputable def relabelHom : W K I →+* W K' J :=
  (MonoidAlgebra.mapDomainRingHom K' (FreeMonoid.map π)).comp (MonoidAlgebra.mapRingHom _ φ)

/-- The renaming of a word. -/
theorem relabelHom_wd (v : List I) : relabelHom φ π (wd v) = wd (v.map π) := by
  show MonoidAlgebra.mapDomain (FreeMonoid.map π) (MonoidAlgebra.map (φ : K →+ K') (wd v)) = _
  rw [wd, MonoidAlgebra.map_single, MonoidAlgebra.mapDomain_single]
  show MonoidAlgebra.single _ (φ 1) = _
  rw [map_one]
  rfl

/-- The renaming is semilinear. -/
theorem relabelHom_smul (c : K) (x : W K I) :
    relabelHom φ π (c • x) = φ c • relabelHom φ π x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, map_add, map_add, hf, hg, smul_add]
  | single v a =>
    show MonoidAlgebra.mapDomain (FreeMonoid.map π)
        (MonoidAlgebra.map (φ : K →+ K') (c • MonoidAlgebra.single v a)) =
      φ c • MonoidAlgebra.mapDomain (FreeMonoid.map π)
        (MonoidAlgebra.map (φ : K →+ K') (MonoidAlgebra.single v a))
    rw [MonoidAlgebra.smul_single, MonoidAlgebra.map_single, MonoidAlgebra.map_single,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.smul_single]
    show MonoidAlgebra.single _ (φ (c * a)) = _
    rw [map_mul]
    rfl

/-- The coefficients after renaming. -/
theorem cf_relabelHom [DecidableEq I] [DecidableEq J] (w : List I) (x : W K I) :
    cf (w.map π) (relabelHom φ π x) = φ (cf w x) := by
  induction x using induction_wd with
  | zero => simp [cf_zero]
  | add f g hf hg => rw [map_add, cf_add, cf_add, hf, hg, map_add]
  | smul_wd c v =>
    rw [relabelHom_smul, relabelHom_wd, cf_smul, cf_smul, cf_wd, cf_wd, map_mul]
    by_cases h : v = w
    · subst h
      simp
    · rw [if_neg h, if_neg fun e => h (List.map_injective_iff.2 π.injective e), map_zero]

variable {L : ℕ → Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)
  (τ' : ∀ k, L k → Matrix (Fin k → J) (Fin k → J) K')
  (hτ : ∀ k x α β, τ' k x (π ∘ α) (π ∘ β) = φ (τ k x α β))

include hτ

/-- The operator of a slice commutes with the renaming, on words. -/
theorem relabelHom_kindOp (t : Bool ⊕ Sigma L) (v : List I) :
    relabelHom φ π (kindOp τ t (wd v)) = kindOp τ' t (wd (v.map π)) := by
  rcases t with (_ | _) | ⟨k, x⟩
  · simp only [kindOp, cupOp, LinearMap.mulRight_apply]
    rw [map_mul, relabelHom_wd]
    have hp : relabelHom φ π (pairElt : W K I) = (pairElt : W K' J) := by
      rw [pairElt, pairElt, map_sum]
      exact Fintype.sum_equiv π _ _ fun c => relabelHom_wd φ π [c, c]
    rw [hp]
  · show relabelHom φ π (capOp (wd v)) = capOp (wd (v.map π))
    rw [capOp_wd, capOp_wd]
    match v with
    | [] => simp
    | [_] => simp
    | [c, d] =>
      by_cases h : c = d
      · simp [h]
      · simp [h]
    | _ :: _ :: _ :: _ => simp
  · simp only [kindOp, matOp_apply]
    rw [map_sum]
    refine Fintype.sum_equiv ((Equiv.refl (Fin k)).arrowCongr π) _ _ fun α => ?_
    rw [map_sum]
    refine Fintype.sum_equiv ((Equiv.refl (Fin k)).arrowCongr π) _ _ fun β => ?_
    rw [relabelHom_smul, relabelHom_wd, map_mul]
    have e1 : ∀ γ : Fin k → I, (Equiv.refl (Fin k)).arrowCongr π γ = π ∘ γ := fun γ => rfl
    rw [e1, e1, hτ, List.map_ofFn, ← cf_relabelHom φ π (List.ofFn β) (wd v), relabelHom_wd,
      List.map_ofFn]

/-- The operator of a list of slices commutes with the renaming. -/
theorem relabelHom_wordOp (w : List (Slice L)) (x : W K I) :
    relabelHom φ π (wordOp τ w x) = wordOp τ' w (relabelHom φ π x) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [wordOp_cons, wordOp_cons, LinearMap.comp_apply, LinearMap.comp_apply, ← ih]
    generalize wordOp τ w x = y
    induction y using induction_wd with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | smul_wd c v =>
      rw [map_smul, relabelHom_smul, relabelHom_smul, map_smul, relabelHom_wd]
      congr 1
      unfold sliceOp
      rw [locAt_wd, locAt_wd, List.length_map]
      split_ifs
      · rw [map_mul, map_mul, relabelHom_wd, relabelHom_kindOp φ π τ τ' hτ, relabelHom_wd,
          List.map_take, List.map_take, List.map_drop, List.map_drop]
      · rw [map_zero]

/-- The tensor evaluation commutes with a change of colours and of scalars. -/
theorem eval_map {s : Bool} {a b : ℕ} (T : TangleB L s a b) (α : Fin a → I) (β : Fin b → I) :
    eval τ' T (π ∘ α) (π ∘ β) = φ (eval τ T α β) := by
  obtain ⟨w, hw⟩ := T
  show cf (List.ofFn (π ∘ α)) (wordOp τ' w (wd (List.ofFn (π ∘ β)))) =
    φ (cf (List.ofFn α) (wordOp τ w (wd (List.ofFn β))))
  rw [← List.map_ofFn, ← List.map_ofFn, ← relabelHom_wd φ π,
    ← relabelHom_wordOp φ π τ τ' hτ, cf_relabelHom]

end Map

section Straight

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type u}
  (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- A tangle on one string whose string no slice touches evaluates to a scalar matrix. -/
theorem exists_eval_eq_smul_one_of_straight {w : List (Slice L)} (h : Valid false 1 w 1)
    (hpass : ∀ p < 1, Presentation.straight.passWord w p = some p) :
    ∃ c : K, eval τ (TangleB.ofWord w h) = c • (1 : Matrix (Fin 1 → I) (Fin 1 → I) K) := by
  refine eval_eq_smul_one_of_comm τ h fun N => ?_
  have key : ∀ (v : List (Slice L)) (p q : ℕ), Presentation.straight.passWord v p = some q →
      wordOp τ v ∘ₗ locAt q 1 (matOp N) = locAt p 1 (matOp N) ∘ₗ wordOp τ v := by
    intro v
    induction v with
    | nil =>
      intro p q hp
      obtain rfl : p = q := Option.some.inj hp
      rfl
    | cons g v ih =>
      intro p q hp
      obtain ⟨r, hr, hv⟩ := Option.bind_eq_some_iff.mp hp
      have hg : sliceOp τ g ∘ₗ locAt r 1 (matOp N) = locAt p 1 (matOp N) ∘ₗ sliceOp τ g := by
        unfold Presentation.straight.pass at hr
        split_ifs at hr with h1 h2
        · obtain rfl : p = r := Option.some.inj hr
          exact sliceOp_comp_locAt_of_lt τ h1 (mapsDeg_matOp N)
        · obtain rfl : p + g.bot - g.top = r := Option.some.inj hr
          exact sliceOp_comp_locAt_of_le τ h2
      rw [wordOp_cons, LinearMap.comp_assoc, ih r q hv, ← LinearMap.comp_assoc, hg,
        LinearMap.comp_assoc]
  exact key w 0 0 (hpass 0 Nat.one_pos)

end Straight

end Tensor

/-! ### Closing after a box, as an annular tangle, and the reflected list -/

section Words

variable {L : ℕ → Type u}

/-- Multiplying by a fixed tangle and closing all strings around the right is surrounding by an
annular tangle, built from the closings of one string. -/
theorem AnnularTangle.exists_act_eq_mul_closure {k : ℕ} (S : TangleB L false k k) :
    ∃ A : AnnularTangle L k 0, ∀ T, A.act T = TangleB.closure k (T * S) := by
  have hc : ∀ n, ∃ A : AnnularTangle L n 0, ∀ T, A.act T = TangleB.closure n T := by
    intro n
    induction n with
    | zero => exact AnnularTangle.exists_act_eq_self 0
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨C, hC⟩ := AnnularTangle.exists_act_eq_closeRight (L := L) n
      obtain ⟨A, hA⟩ := AnnularTangle.exists_comp B C
      exact ⟨A, fun T => by rw [hA, hB, hC]; rfl⟩
  obtain ⟨B, hB⟩ := hc k
  obtain ⟨I, hI⟩ := AnnularTangle.exists_act_eq_self (L := L) k
  obtain ⟨C, hC⟩ := AnnularTangle.exists_mul_right I S
  obtain ⟨A, hA⟩ := AnnularTangle.exists_comp B C
  exact ⟨A, fun T => by rw [hA, hB, hC, hI]⟩

/-- A list of slices reflected in a horizontal line is valid. -/
theorem Valid.adjWord (st : ∀ k, L k → L k) {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (h : Valid s a w b) : Valid s b (WordCalc.adjWord st w) a := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := h
    rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [adjWord_cons]
    refine (ih hw).append ?_
    rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
    · have hg' : i + 2 ≤ a := hg
      refine ⟨show i ≤ a - 2 + 0 by omega, ?_⟩
      show a - 2 + 0 - 0 + 2 = a
      omega
    · have hg' : i ≤ a := hg
      refine ⟨show i + 2 ≤ a - 0 + 2 by omega, ?_⟩
      show a - 0 + 2 - 2 + 0 = a
      omega
    · have hg' : i + k ≤ a ∧ shade s i = false := hg
      refine ⟨⟨show i + k ≤ a - k + k by omega, hg'.2⟩, ?_⟩
      show a - k + k - k + k = a
      omega

end Words

namespace StarModels

/-! ### The degenerate model -/

section Dual

open scoped DualNumber

/-- The exchange of two colours. -/
def colourSwap : Bool ≃ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- One label, for boxes on one string. -/
def DualLabel (k : ℕ) : Type :=
  PLift (k = 1)

/-- The one label. -/
def dualLabel : DualLabel 1 :=
  PLift.up rfl

/-- The label is self-adjoint. -/
instance (k : ℕ) : InvolutiveStar (DualLabel k) where
  star := id
  star_involutive _ := rfl

/-- The sign of a colouring. -/
def colourSign {k : ℕ} (α : Fin k → Bool) : ℝ :=
  ∏ i, if α i then 1 else -1

/-- The matrix of the label: `ε` times the signs of the colourings on the diagonal. -/
noncomputable def dualMatrix (k : ℕ) (_ : DualLabel k) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℝ[ε] :=
  (DualNumber.eps : ℝ[ε]) • Matrix.diagonal fun α => algebraMap ℝ ℝ[ε] (colourSign α)

/-- The evaluation over the dual numbers, of real combinations of tangles. -/
noncomputable def dualEval (k : ℕ) :
    MonoidAlgebra ℝ (TangleB DualLabel false k k) →ₐ[ℝ]
      Matrix (Fin k → Bool) (Fin k → Bool) ℝ[ε] :=
  MonoidAlgebra.lift ℝ _ _ (Tensor.evalHom dualMatrix false k)

/-- The evaluation of a multiple of a tangle. -/
theorem dualEval_single (k : ℕ) (T : TangleB DualLabel false k k) (c : ℝ) :
    dualEval k (MonoidAlgebra.single T c) = c • Tensor.eval dualMatrix T :=
  MonoidAlgebra.lift_single _ _ _

/-- The levels: the real algebras of values of combinations of tangles. -/
def DualLevel (k : ℕ) : Type :=
  ↥(dualEval k).range

/-- A level is a ring. -/
noncomputable instance (k : ℕ) : Ring (DualLevel k) :=
  inferInstanceAs (Ring ↥(dualEval k).range)

/-- A level is a real algebra. -/
noncomputable instance (k : ℕ) : Algebra ℝ (DualLevel k) :=
  inferInstanceAs (Algebra ℝ ↥(dualEval k).range)

/-- The reflected list evaluates to the transpose. -/
theorem toMat_adjWord_dual {s : Bool} {a b : ℕ} {w : List (Slice DualLabel)}
    (h : Valid s a w b) :
    toMat b a (wordOp dualMatrix (WordCalc.adjWord (fun _ x => x) w)) =
      (toMat a b (wordOp dualMatrix w)).transpose := by
  let _ : StarRing ℝ[ε] := starRingOfComm
  have e := toMat_wordOp_adjWord dualMatrix (fun _ x => x) (fun k x => ?_) (Tensor.wf_of_valid h)
  · rw [e]
    rfl
  · show dualMatrix k x = (dualMatrix k x).transpose
    rw [dualMatrix, Matrix.transpose_smul, Matrix.diagonal_transpose]

/-- The transpose of a value is a value. -/
theorem transpose_mem_range {k : ℕ} {M : Matrix (Fin k → Bool) (Fin k → Bool) ℝ[ε]}
    (hM : M ∈ (dualEval k).range) : M.transpose ∈ (dualEval k).range := by
  obtain ⟨x, rfl⟩ := hM
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    change (dualEval k (f + g)).transpose ∈ _
    rw [map_add, Matrix.transpose_add]
    exact add_mem hf hg
  | single T c =>
    obtain ⟨w, hw⟩ := T
    refine ⟨MonoidAlgebra.single (TangleB.ofWord _ (hw.adjWord fun _ x => x)) c, ?_⟩
    show dualEval k (MonoidAlgebra.single _ c) =
      (dualEval k (MonoidAlgebra.single (TangleB.ofWord w hw) c)).transpose
    rw [dualEval_single, dualEval_single, Matrix.transpose_smul, Tensor.eval_ofWord,
      Tensor.eval_ofWord, toMat_adjWord_dual hw]

/-- The adjoint of a value is its transpose. -/
noncomputable instance (k : ℕ) : StarRing (DualLevel k) where
  star M := ⟨M.1.transpose, transpose_mem_range M.2⟩
  star_involutive M := Subtype.ext (Matrix.transpose_transpose M.1)
  star_mul M N := Subtype.ext (Matrix.transpose_mul M.1 N.1)
  star_add M N := Subtype.ext (Matrix.transpose_add M.1 N.1)

/-- The adjoint is linear. -/
instance (k : ℕ) : StarModule ℝ (DualLevel k) where
  star_smul c M := Subtype.ext (Matrix.transpose_smul c M.1)

/-- One more string extends the value by an untouched point. -/
theorem dualEval_addStrand (k : ℕ) (x : MonoidAlgebra ℝ (TangleB DualLabel false k k)) :
    dualEval (k + 1) (MonoidAlgebra.mapDomain TangleB.addStrand x) =
      inclMat ℝ[ε] Bool k (dualEval k x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, dualEval_single, dualEval_single,
      ← algebraMap_smul ℝ[ε] c (Tensor.eval dualMatrix T), map_smul, algebraMap_smul,
      Tensor.eval_addStrand]
    rfl

/-- The inclusion of the levels. -/
noncomputable def dualIncl (k : ℕ) : DualLevel k →ₐ[ℝ] DualLevel (k + 1) :=
  (((inclMat ℝ[ε] Bool k).restrictScalars ℝ).comp (dualEval k).range.val).codRestrict
    (dualEval (k + 1)).range fun M => by
      obtain ⟨x, hx⟩ := M.2
      exact ⟨MonoidAlgebra.mapDomain TangleB.addStrand x,
        (dualEval_addStrand k x).trans (congrArg _ hx)⟩

/-- An annular tangle acts linearly on the values. -/
theorem dualEval_mapDomain_act {j k : ℕ} (A : AnnularTangle DualLabel j k)
    (x : MonoidAlgebra ℝ (TangleB DualLabel false j j)) :
    dualEval k (MonoidAlgebra.mapDomain A.act x) =
      Tensor.annular dualMatrix A (dualEval j x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, dualEval_single, dualEval_single,
      LinearMap.map_smul_of_tower, Tensor.eval_act]

/-- The degenerate model. -/
noncomputable def dual : Presentation ℝ DualLabel DualLevel dualIncl where
  toFun k := (dualEval k).rangeRestrict
  surjective k := (dualEval k).rangeRestrict_surjective
  incl_injective k M N h := Subtype.ext (inclMat_injective k (congrArg Subtype.val h))
  map_addStrand k T := Subtype.ext (by
    show dualEval (k + 1) (MonoidAlgebra.of ℝ _ T.addStrand) =
      inclMat ℝ[ε] Bool k (dualEval k (MonoidAlgebra.of ℝ _ T))
    rw [← dualEval_addStrand, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single])
  annular j k A x h := Subtype.ext (by
    have h' : dualEval j x = 0 := congrArg Subtype.val h
    show dualEval k (MonoidAlgebra.mapDomain A.act x) = 0
    rw [dualEval_mapDomain_act, h', map_zero])

/-- The automorphism `ε ↦ -ε` is the effect of exchanging the colours. -/
theorem eval_not {s : Bool} {a b : ℕ} (T : TangleB DualLabel s a b) (α : Fin a → Bool)
    (β : Fin b → Bool) :
    Tensor.eval dualMatrix T (not ∘ α) (not ∘ β) =
      TrivSqZeroExt.map (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Tensor.eval dualMatrix T α β) := by
  refine Tensor.eval_map (π := colourSwap)
    (φ := (TrivSqZeroExt.map (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toRingHom) dualMatrix dualMatrix
    (fun k x γ δ => ?_) T α β
  obtain ⟨rfl⟩ := x
  show dualMatrix 1 ⟨rfl⟩ (not ∘ γ) (not ∘ δ) =
    TrivSqZeroExt.map (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (dualMatrix 1 ⟨rfl⟩ γ δ)
  by_cases hh : γ = δ
  · subst hh
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [dualMatrix, TrivSqZeroExt.algebraMap_eq_inl]
    · cases hb : γ 0 <;>
        simp [dualMatrix, TrivSqZeroExt.algebraMap_eq_inl, colourSign, hb]
  · have h' : ¬ (not ∘ γ = not ∘ δ) := fun e => hh (funext fun i => Bool.not_inj (congrFun e i))
    simp [dualMatrix, Matrix.diagonal_apply_ne _ hh, Matrix.diagonal_apply_ne _ h']

/-- The value of a closed network is real. -/
theorem snd_eval_closed {s : Bool} (T : TangleB DualLabel s 0 0) :
    (Tensor.closedHom dualMatrix s T).snd = 0 := by
  have key : ∀ α : Fin 0 → Bool, (Tensor.eval dualMatrix T α α).snd = 0 := fun α => by
    have h := congrArg TrivSqZeroExt.snd (eval_not T α α)
    rw [TrivSqZeroExt.snd_map, Subsingleton.elim (not ∘ α) α] at h
    have h' : (Tensor.eval dualMatrix T α α).snd = -(Tensor.eval dualMatrix T α α).snd := h
    linarith
  exact key _

/-- The real value of a combination of closed networks. -/
noncomputable def dualValue (s : Bool) : MonoidAlgebra ℝ (TangleB DualLabel s 0 0) →ₐ[ℝ] ℝ[ε] :=
  MonoidAlgebra.lift ℝ _ _ (Tensor.closedHom dualMatrix s)

/-- The value of a closed network is the entry at any colouring of no points. -/
theorem closedHom_eq {s : Bool} (T : TangleB DualLabel s 0 0) (α β : Fin 0 → Bool) :
    Tensor.closedHom dualMatrix s T = Tensor.eval dualMatrix T α β :=
  congrArg₂ (Tensor.eval dualMatrix T) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- A loop has the value two. -/
theorem fst_loop (s : Bool) :
    TrivSqZeroExt.fst (Tensor.closedHom dualMatrix s
      (TangleB.closeRight (1 : TangleB DualLabel s 1 1))) = 2 := by
  rw [closedHom_eq _ default default,
    congrFun (congrFun (Tensor.eval_closeRight_one dualMatrix s) default) default,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, TrivSqZeroExt.fst_natCast,
    Fintype.card_bool]
  rfl

/-- The value of a multiple of a closed network. -/
theorem dualValue_single (s : Bool) (T : TangleB DualLabel s 0 0) (c : ℝ) :
    dualValue s (MonoidAlgebra.single T c) = c • Tensor.closedHom dualMatrix s T := by
  rw [dualValue, MonoidAlgebra.lift_single]

/-- The value of a combination of closed networks has no infinitesimal part. -/
theorem dualValue_eq (s : Bool) (x : MonoidAlgebra ℝ (TangleB DualLabel s 0 0)) :
    dualValue s x = algebraMap ℝ ℝ[ε] (dualValue s x).fst := by
  rw [TrivSqZeroExt.algebraMap_eq_inl]
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [TrivSqZeroExt.snd_inl]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, TrivSqZeroExt.snd_add, hf, hg, add_zero]
  | single T c =>
    rw [dualValue_single, TrivSqZeroExt.snd_smul, snd_eval_closed, smul_zero]

/-- A real number as an element of a level. -/
theorem coe_algebraMap (k : ℕ) (c : ℝ) :
    (algebraMap ℝ (DualLevel k) c).1 =
      algebraMap ℝ[ε] (Matrix (Fin k → Bool) (Fin k → Bool) ℝ[ε]) (algebraMap ℝ ℝ[ε] c) :=
  rfl

/-- A closed network presents its value. -/
theorem dual_toFun_zero (x : MonoidAlgebra ℝ (TangleB DualLabel false 0 0)) :
    dual.toFun 0 x = algebraMap ℝ (DualLevel 0) (dualValue false x).fst := by
  refine Subtype.ext ?_
  rw [coe_algebraMap, ← dualValue_eq]
  show dualEval 0 x = _
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [dualEval_single, dualValue_single, Tensor.matrix_zero_points (c • _), Matrix.smul_apply]
    rfl

/-- A closed network on the right of a string presents its value. -/
theorem dual_toFun_one (x : MonoidAlgebra ℝ (TangleB DualLabel true 0 0)) :
    dual.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) =
      algebraMap ℝ (DualLevel 1) (dualValue true x).fst := by
  refine Subtype.ext ?_
  rw [coe_algebraMap, ← dualValue_eq]
  show dualEval 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) = _
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, dualEval_single, dualValue_single,
      Tensor.eval_addStrandLeft, addStrandLeftMat_eq_smul_one, ← smul_assoc,
      Algebra.algebraMap_eq_smul_one]
    rfl

/-- The real numbers embed into the levels. -/
theorem dual_algebraMap_injective (k : ℕ) : Function.Injective (algebraMap ℝ (DualLevel k)) := by
  intro c d h
  have h1 := congrFun (congrFun (congrArg Subtype.val h) fun _ => true) fun _ => true
  rw [coe_algebraMap, coe_algebraMap, Matrix.algebraMap_matrix_apply,
    Matrix.algebraMap_matrix_apply, if_pos rfl, if_pos rfl] at h1
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.fst h1

/-- The partition function of the model is the value. -/
theorem dual_partitionFunction (s : Bool) (x : MonoidAlgebra ℝ (TangleB DualLabel s 0 0)) :
    dual.partitionFunction s x = (dualValue s x).fst := by
  cases s
  · have hex : ∃! c : ℝ, algebraMap ℝ (DualLevel 0) c = dual.toFun 0 x :=
      ⟨_, (dual_toFun_zero x).symm,
        fun d hd => dual_algebraMap_injective 0 (hd.trans (dual_toFun_zero x))⟩
    rw [Presentation.partitionFunction, dif_pos hex]
    exact dual_algebraMap_injective 0 (hex.exists.choose_spec.trans (dual_toFun_zero x))
  · have hex : ∃! c : ℝ, algebraMap ℝ (DualLevel 1) c =
        dual.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) :=
      ⟨_, (dual_toFun_one x).symm,
        fun d hd => dual_algebraMap_injective 1 (hd.trans (dual_toFun_one x))⟩
    rw [Presentation.partitionFunction, dif_pos hex]
    exact dual_algebraMap_injective 1 (hex.exists.choose_spec.trans (dual_toFun_one x))

/-- The straight tangles on one string present real scalars. -/
theorem dual_straight_one_one : dual.straight 1 1 = ⊥ := by
  refine le_bot_iff.mp (Algebra.adjoin_le ?_)
  rintro y ⟨w, h, hpass, rfl⟩
  obtain ⟨c, hc⟩ := Tensor.exists_eval_eq_smul_one_of_straight dualMatrix h hpass
  have hsnd : c.snd = 0 := by
    have e := congrArg TrivSqZeroExt.snd
      (eval_not (TangleB.ofWord w h) (fun _ => true) fun _ => true)
    rw [TrivSqZeroExt.snd_map, hc] at e
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
    have e' : c.snd = -c.snd := e
    linarith
  refine Algebra.mem_bot.mpr ⟨c.fst, Subtype.ext ?_⟩
  rw [coe_algebraMap]
  show algebraMap ℝ[ε] _ _ = dualEval 1 (MonoidAlgebra.single (TangleB.ofWord w h) 1)
  rw [dualEval_single, one_smul, hc, Algebra.algebraMap_eq_smul_one]
  congr 1
  rw [TrivSqZeroExt.algebraMap_eq_inl]
  exact TrivSqZeroExt.ext (by simp) (by simp [hsnd])

/-- The degenerate model is a planar algebra. -/
theorem dual_isPlanar : dual.IsPlanar := by
  have h1 : ∀ k, Nontrivial (DualLevel k) := fun k => ⟨⟨1, 0, fun h => one_ne_zero
    (dual_algebraMap_injective k ((map_one _).trans (h.trans (map_zero _).symm)))⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h1 0
    refine finrank_eq_one (1 : DualLevel 0) one_ne_zero fun y => ?_
    obtain ⟨x, rfl⟩ := dual.surjective 0 y
    exact ⟨(dualValue false x).fst,
      (Algebra.algebraMap_eq_smul_one _).symm.trans (dual_toFun_zero x).symm⟩
  · have := h1 1
    rw [dual_straight_one_one]
    exact Subalgebra.finrank_bot
  · rw [dual_toFun_zero, MonoidAlgebra.of_apply, dualValue_single, one_smul,
      fst_loop]
    exact fun h => two_ne_zero (dual_algebraMap_injective 0 (h.trans (map_zero _).symm))
  · have e : MonoidAlgebra.of ℝ (TangleB DualLabel false 1 1)
        (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB DualLabel true 1 1))) =
        MonoidAlgebra.mapDomain TangleB.addStrandLeft
          (MonoidAlgebra.of ℝ _ (TangleB.closeRight (1 : TangleB DualLabel true 1 1))) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    rw [e, dual_toFun_one, MonoidAlgebra.of_apply, dualValue_single, one_smul,
      fst_loop]
    exact fun h => two_ne_zero (dual_algebraMap_injective 1 (h.trans (map_zero _).symm))

/-- The levels are finite-dimensional. -/
theorem dual_finite (k : ℕ) : Module.Finite ℝ (DualLevel k) := by
  have h1 : Module.Finite ℝ ℝ[ε] := inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))
  have h2 : Module.Finite ℝ (Matrix (Fin k → Bool) (Fin k → Bool) ℝ[ε]) :=
    inferInstanceAs (Module.Finite ℝ ((Fin k → Bool) → (Fin k → Bool) → ℝ[ε]))
  exact Module.Finite.of_injective (dualEval k).range.val.toLinearMap Subtype.val_injective

/-- If `z` presents the adjoint of what `x` presents, the left closure of `z * x` has a
non-negative value. -/
theorem dual_positive (k : ℕ) (x z : MonoidAlgebra ℝ (TangleB DualLabel false k k))
    (h : dual.toFun k z = star (dual.toFun k x)) :
    ∃ r : ℝ, 0 ≤ r ∧ dual.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (z * x)) = r := by
  have key : ∀ y : MonoidAlgebra ℝ (TangleB DualLabel false k k),
      dualValue (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y) =
        Matrix.trace (dualEval k y) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, Matrix.trace_add, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single, dualEval_single, dualValue_single,
        closedHom_eq _ default default, Tensor.eval_closureLeft, Matrix.trace_smul]
  refine ⟨∑ i, ∑ j, (dualEval k x j i).fst ^ 2,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _, ?_⟩
  have h' : dualEval k z = (dualEval k x).transpose := congrArg Subtype.val h
  rw [dual_partitionFunction, key, map_mul, h', Matrix.trace, TrivSqZeroExt.fst_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, TrivSqZeroExt.fst_mul, sq]

/-- The model is degenerate: its box is not zero and all closures of it vanish. -/
theorem dual_not_isNondegenerate : ¬ dual.IsNondegenerate := by
  intro h
  have hb := h 1 (MonoidAlgebra.of ℝ _ (TangleB.box dualLabel)) fun A => by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, dual_toFun_zero, dualValue_single,
      one_smul, closedHom_eq _ default default, Tensor.eval_act, Tensor.eval_box, dualMatrix,
      map_smul, Matrix.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_mul, DualNumber.fst_eps,
      zero_mul, map_zero]
  have h1 := congrFun (congrFun (congrArg Subtype.val hb) fun _ => true) fun _ => true
  change dualEval 1 (MonoidAlgebra.of ℝ _ _) (fun _ => true) (fun _ => true) = 0 at h1
  rw [MonoidAlgebra.of_apply, dualEval_single, one_smul, Tensor.eval_box] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp [dualMatrix, colourSign, TrivSqZeroExt.algebraMap_eq_inl] at h2

/-- The presenting maps take a reflected list of slices to the transpose. -/
theorem dual_toFun_adjWord {k : ℕ} (w : List (Slice DualLabel)) (h : Valid false k w k)
    (h' : Valid false k (WordCalc.adjWord (fun _ x => x) w) k) :
    dual.toFun k (MonoidAlgebra.of ℝ _ (TangleB.ofWord _ h')) =
      star (dual.toFun k (MonoidAlgebra.of ℝ _ (TangleB.ofWord w h))) := by
  refine Subtype.ext ?_
  show dualEval k (MonoidAlgebra.single _ 1) = (dualEval k (MonoidAlgebra.single _ 1)).transpose
  rw [dualEval_single, dualEval_single, one_smul, one_smul, Tensor.eval_ofWord,
    Tensor.eval_ofWord, toMat_adjWord_dual h]

end Dual

/-! ### The model with a twisted adjoint -/

section Swapped

open Matrix

/-- The levels of the twisted model: matrices on the colourings by two colours. -/
def SwapLevel (k : ℕ) : Type :=
  Matrix (Fin k → Bool) (Fin k → Bool) ℂ

/-- A level is a ring. -/
noncomputable instance (k : ℕ) : Ring (SwapLevel k) :=
  inferInstanceAs (Ring (Matrix (Fin k → Bool) (Fin k → Bool) ℂ))

/-- A level is a complex algebra. -/
noncomputable instance (k : ℕ) : Algebra ℂ (SwapLevel k) :=
  inferInstanceAs (Algebra ℂ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ))

/-- The exchange of the colours at every point. -/
def swapColours (k : ℕ) : (Fin k → Bool) ≃ (Fin k → Bool) :=
  (Equiv.refl (Fin k)).arrowCongr colourSwap

/-- Exchanging the colours twice changes nothing. -/
theorem swapColours_swapColours {k : ℕ} (α : Fin k → Bool) :
    swapColours k (swapColours k α) = α :=
  funext fun i => by simp [swapColours, colourSwap]

/-- The twisted adjoint: the conjugate transpose with the colours exchanged. -/
noncomputable instance (k : ℕ) : StarRing (SwapLevel k) where
  star M := (Matrix.conjTranspose M).submatrix (swapColours k) (swapColours k)
  star_involutive M := by
    funext α β
    show star (star (M (swapColours k (swapColours k α)) (swapColours k (swapColours k β)))) = _
    rw [swapColours_swapColours, swapColours_swapColours, star_star]
  star_mul M N :=
    (congrArg (fun A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ =>
        A.submatrix (swapColours k) (swapColours k)) (Matrix.conjTranspose_mul M N)).trans
      (Matrix.submatrix_mul_equiv _ _ _ (swapColours k) _).symm
  star_add M N :=
    congrArg (fun A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ =>
      A.submatrix (swapColours k) (swapColours k)) (Matrix.conjTranspose_add M N)

/-- The twisted adjoint is conjugate linear. -/
instance (k : ℕ) : StarModule ℂ (SwapLevel k) where
  star_smul c M :=
    congrArg (fun A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ =>
      A.submatrix (swapColours k) (swapColours k))
      (Matrix.conjTranspose_smul c (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ))

/-- The inclusion of the levels. -/
noncomputable def swapIncl (k : ℕ) : SwapLevel k →ₐ[ℂ] SwapLevel (k + 1) :=
  inclMat ℂ Bool k

/-- The labels: all matrices, with their conjugate transposes as adjoints. -/
abbrev SwapLabel (k : ℕ) : Type :=
  Matrix (Fin k → Bool) (Fin k → Bool) ℂ

/-- The twisted model. -/
noncomputable def swapped : Presentation ℂ SwapLabel SwapLevel swapIncl where
  toFun := Tensor.toFun fun _ x => x
  surjective := Tensor.toFun_surjective _ fun _ => Function.surjective_id
  incl_injective := inclMat_injective
  map_addStrand := Tensor.toFun_addStrand _
  annular := fun _ _ A x h => Tensor.toFun_annular _ A x h

/-- The complex numbers embed into the levels. -/
theorem swapped_algebraMap_injective (k : ℕ) :
    Function.Injective (algebraMap ℂ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) := by
  intro c d h
  have h' := congrFun (congrFun h fun _ => true) fun _ => true
  rwa [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply, if_pos rfl, if_pos rfl]
    at h'

/-- The partition function of the twisted model is the tensor evaluation. -/
theorem swapped_partitionFunction (s : Bool) (x : MonoidAlgebra ℂ (TangleB SwapLabel s 0 0)) :
    swapped.partitionFunction s x = Tensor.Z (fun _ x => x) s x := by
  cases s
  · have hinj : Function.Injective (algebraMap ℂ (SwapLevel 0)) := swapped_algebraMap_injective 0
    have e : swapped.toFun 0 x = algebraMap ℂ (SwapLevel 0) (Tensor.Z (fun _ x => x) false x) :=
      Tensor.toFun_zero _ x
    have hex : ∃! c : ℂ, algebraMap ℂ (SwapLevel 0) c = swapped.toFun 0 x :=
      ⟨_, e.symm, fun d hd => hinj (hd.trans e)⟩
    rw [Presentation.partitionFunction, dif_pos hex]
    exact hinj (hex.exists.choose_spec.trans e)
  · have hinj : Function.Injective (algebraMap ℂ (SwapLevel 1)) := swapped_algebraMap_injective 1
    have e : swapped.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) =
        algebraMap ℂ (SwapLevel 1) (Tensor.Z (fun _ x => x) true x) :=
      Tensor.toFun_one_mapDomain_addStrandLeft _ x
    have hex : ∃! c : ℂ, algebraMap ℂ (SwapLevel 1) c =
        swapped.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) :=
      ⟨_, e.symm, fun d hd => hinj (hd.trans e)⟩
    rw [Presentation.partitionFunction, dif_pos hex]
    exact hinj (hex.exists.choose_spec.trans e)

/-- The twisted model is a planar algebra. -/
theorem swapped_isPlanar : swapped.IsPlanar := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Module.finrank ℂ (Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) = 1
    rw [Module.finrank_matrix, Fintype.card_unique, Module.finrank_self]
  · have : Nontrivial (SwapLevel 1) :=
      inferInstanceAs (Nontrivial (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    have hb : swapped.straight 1 1 = ⊥ := by
      refine le_bot_iff.mp (Algebra.adjoin_le ?_)
      rintro y ⟨w, h, hpass, rfl⟩
      obtain ⟨c, hc⟩ :=
        Tensor.exists_eval_eq_smul_one_of_straight (fun _ (x : SwapLabel _) => x) h hpass
      refine Algebra.mem_bot.mpr ⟨c, ?_⟩
      exact ((Algebra.algebraMap_eq_smul_one c).trans hc.symm).trans (Tensor.toFun_of _ 1 _).symm
    rw [hb]
    exact Subalgebra.finrank_bot
  · intro h
    have h' : Tensor.toFun (fun _ (x : SwapLabel _) => x) 0
        (MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB SwapLabel false 1 1))) = 0 := h
    rw [Tensor.toFun_of, Tensor.eval_closeRight_one] at h'
    have h2 := congrFun (congrFun h' default) default
    simp at h2
  · intro h
    have h' : Tensor.toFun (fun _ (x : SwapLabel _) => x) 1 (MonoidAlgebra.of ℂ _
        (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB SwapLabel true 1 1)))) = 0 := h
    rw [Tensor.toFun_of, Tensor.eval_addStrandLeft, Tensor.eval_closeRight_one,
      addStrandLeftMat_eq_smul_one] at h'
    have h2 := congrFun (congrFun h' fun _ => true) fun _ => true
    simp at h2

/-- The levels are finite-dimensional. -/
theorem swapped_finite (k : ℕ) : Module.Finite ℂ (SwapLevel k) :=
  inferInstanceAs (Module.Finite ℂ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ))

/-- The twisted model is non-degenerate. -/
theorem swapped_isNondegenerate : swapped.IsNondegenerate := by
  intro k x hx
  funext α β
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_mul_closure
    (TangleB.box (L := SwapLabel) (Matrix.single β α (1 : ℂ)))
  have key : ∀ y : MonoidAlgebra ℂ (TangleB SwapLabel false k k),
      Tensor.toFun (fun _ (x : SwapLabel _) => x) 0 (MonoidAlgebra.mapDomain A.act y) =
        algebraMap ℂ _ ((Tensor.toFun (fun _ (x : SwapLabel _) => x) k y) α β) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg =>
      rw [MonoidAlgebra.mapDomain_add, map_add, map_add, Matrix.add_apply, map_add, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single, Tensor.toFun_single, Tensor.toFun_single, hA,
        Tensor.eval_closure, Tensor.eval_mul, Tensor.eval_box, Matrix.trace_mul_single,
        Matrix.smul_apply]
      ext γ δ
      rw [Matrix.algebraMap_matrix_apply, if_pos (Subsingleton.elim γ δ)]
      simp
      rfl
  have h1 : Tensor.toFun (fun _ (x : SwapLabel _) => x) 0 (MonoidAlgebra.mapDomain A.act x) = 0 :=
    hx A
  rw [key] at h1
  exact swapped_algebraMap_injective 0 (h1.trans (map_zero _).symm)

/-- If `z` is evaluated to the conjugate transpose of the value of `x`, the left closure of
`z * x` has a non-negative value. -/
theorem swapped_positive (k : ℕ) (x z : MonoidAlgebra ℂ (TangleB SwapLabel false k k))
    (h : Tensor.toFun (fun _ (x : SwapLabel _) => x) k z =
      (Tensor.toFun (fun _ (x : SwapLabel _) => x) k x).conjTranspose) :
    ∃ r : ℝ, 0 ≤ r ∧ swapped.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (z * x)) = (r : ℂ) := by
  have key : ∀ y : MonoidAlgebra ℂ (TangleB SwapLabel false k k),
      Tensor.Z (fun _ (x : SwapLabel _) => x) (shade false k)
          (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y) =
        Matrix.trace (Tensor.toFun (fun _ (x : SwapLabel _) => x) k y) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, Matrix.trace_add, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single, Tensor.Z_single, Tensor.eval_closureLeft,
        Tensor.toFun_single, Matrix.trace_smul, smul_eq_mul]
  refine ⟨∑ i, ∑ j, Complex.normSq (Tensor.toFun (fun _ (x : SwapLabel _) => x) k x j i),
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _, ?_⟩
  rw [swapped_partitionFunction, key, map_mul, h, Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
  rfl

/-- The presenting maps do not respect the twisted adjoint: they take the box of the first
diagonal unit matrix to itself, whose twisted adjoint is the second one. -/
theorem swapped_box_ne :
    swapped.toFun 1 (MonoidAlgebra.of ℂ _
        (TangleB.box (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1))) ≠
      star (swapped.toFun 1 (MonoidAlgebra.of ℂ _
        (TangleB.box (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1)))) := by
  intro h
  have e : swapped.toFun 1 (MonoidAlgebra.of ℂ _
      (TangleB.box (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1))) =
      (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1) :=
    (Tensor.toFun_of _ 1 _).trans (Tensor.eval_box _ _)
  rw [e] at h
  have h' := congrFun (congrFun h fun _ => true) fun _ => true
  change _ = star ((Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1)
    (swapColours 1 fun _ => true) (swapColours 1 fun _ => true)) at h'
  rw [Matrix.single_apply_same, Matrix.single_apply_of_ne] at h'
  · simp at h'
  · rintro ⟨e', -⟩
    exact Bool.noConfusion (congrFun e' 0)

end Swapped

/-! ### The model with two characters -/

section TwoChar

/-- No labels. -/
def NoBox (_ : ℕ) : Type :=
  Empty

/-- The adjoint on no labels. -/
instance (k : ℕ) : InvolutiveStar (NoBox k) where
  star := id
  star_involutive _ := rfl

/-- Two characters of the charge: the trivial one and the powers of two. -/
noncomputable def twoCharFun (k : ℕ) :
    MonoidAlgebra ℝ (TangleB NoBox false k k) →ₐ[ℝ] ℝ × ℝ :=
  (chargeFun 1 k).prod (chargeFun (Units.mk0 2 two_ne_zero) k)

/-- A loop on the right of straight strings has a charge that is not zero. -/
theorem exists_charge_ne_zero (k : ℕ) :
    ∃ T : TangleB NoBox false k k, T.charge = 1 ∨ T.charge = -1 := by
  refine ⟨TangleB.ofWord [Slice.cap k, Slice.cup k] ⟨Nat.le_refl k, Nat.le_refl (k + 2), rfl⟩, ?_⟩
  show ((if shade false (k + 1) then (1 : ℤ) else 0) +
      ((if shade false (k + 1) then (0 : ℤ) else -1) + 0) = 1) ∨
    ((if shade false (k + 1) then (1 : ℤ) else 0) +
      ((if shade false (k + 1) then (0 : ℤ) else -1) + 0) = -1)
  cases shade false (k + 1)
  · right; rfl
  · left; rfl

/-- The two characters are onto the plane. -/
theorem twoCharFun_surjective (k : ℕ) : Function.Surjective (twoCharFun k) := by
  rintro ⟨a, b⟩
  obtain ⟨T, hT⟩ := exists_charge_ne_zero k
  set d : ℝ := (((Units.mk0 (2 : ℝ) two_ne_zero) ^ T.charge : ℝˣ) : ℝ) with hd
  have hd1 : d - 1 ≠ 0 := by
    rcases hT with h | h <;> rw [hd, h] <;> norm_num
  refine ⟨MonoidAlgebra.single 1 (a - (b - a) / (d - 1)) +
    MonoidAlgebra.single T ((b - a) / (d - 1)), Prod.ext ?_ ?_⟩
  · show chargeFun 1 k _ = a
    rw [map_add, chargeFun_single, chargeFun_single]
    simp
  · show chargeFun (Units.mk0 2 two_ne_zero) k _ = b
    rw [map_add, chargeFun_single, chargeFun_single, TangleB.charge_one, ← hd]
    simp only [zpow_zero, Units.val_one, mul_one]
    field_simp
    ring

/-- The model with two characters. -/
noncomputable def twoChar : Presentation ℝ NoBox (fun _ => ℝ × ℝ) (fun _ => AlgHom.id ℝ _) where
  toFun := twoCharFun
  surjective := twoCharFun_surjective
  incl_injective _ := Function.injective_id
  map_addStrand k T :=
    Prod.ext (chargeFun_addStrand _ k T) (chargeFun_addStrand _ k T)
  annular _ _ A x h :=
    Prod.ext (chargeFun_annular _ A x (congrArg Prod.fst h))
      (chargeFun_annular _ A x (congrArg Prod.snd h))

/-- The closed networks span a plane: this is not a planar algebra. -/
theorem twoChar_not_isPlanar : ¬ twoChar.IsPlanar := fun h => by
  have h1 : Module.finrank ℝ (ℝ × ℝ) = 1 := h.1
  rw [Module.finrank_prod, Module.finrank_self] at h1
  omega

/-- The model is non-degenerate. -/
theorem twoChar_isNondegenerate : twoChar.IsNondegenerate := by
  intro k x hx
  obtain ⟨A, -⟩ := AnnularTangle.exists_act_eq_mul_closure (1 : TangleB NoBox false k k)
  obtain ⟨n, hn⟩ := A.exists_charge_act
  have key : ∀ (c : ℝˣ) (y : MonoidAlgebra ℝ (TangleB NoBox false k k)),
      chargeFun c 0 (MonoidAlgebra.mapDomain A.act y) = ((c ^ n : ℝˣ) : ℝ) * chargeFun c k y := by
    intro c y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg, mul_add]
    | single T a =>
      rw [MonoidAlgebra.mapDomain_single, chargeFun_single, chargeFun_single, hn, zpow_add,
        Units.val_mul]
      ring
  refine Prod.ext ?_ ?_
  · have h1 : chargeFun (1 : ℝˣ) 0 (MonoidAlgebra.mapDomain A.act x) = 0 :=
      congrArg Prod.fst (hx A)
    rw [key] at h1
    exact (Units.mul_right_eq_zero _).mp h1
  · have h1 : chargeFun (Units.mk0 (2 : ℝ) two_ne_zero) 0 (MonoidAlgebra.mapDomain A.act x) = 0 :=
      congrArg Prod.snd (hx A)
    rw [key] at h1
    exact (Units.mul_right_eq_zero _).mp h1

/-- The reflected list has the charge of the list, between equal numbers of end points. -/
theorem charge_adjWord {s : Bool} {a b : ℕ} {w : List (Slice NoBox)} (h : Valid s a w b) :
    2 * charge s (WordCalc.adjWord (fun _ x => x) w) = 2 * charge s w + a - b := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := h
    show 2 * (0 : ℤ) = 2 * 0 + (a : ℤ) - a
    ring
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [adjWord_cons, charge_append, charge_cons, mul_add, ih hw]
    rcases g with ⟨i, (_ | _) | ⟨_, x⟩⟩
    · have hg' : i + 2 ≤ a := hg
      show 2 * charge s w + ((a - 2 + 0 : ℕ) : ℤ) - b +
          2 * ((if shade s (i + 1) then (1 : ℤ) else 0) + 0) =
        2 * ((if shade s (i + 1) then (0 : ℤ) else -1) + charge s w) + a - b
      have e : ((a - 2 + 0 : ℕ) : ℤ) = (a : ℤ) - 2 := by omega
      rw [e]
      cases shade s (i + 1) <;> simp <;> ring
    · show 2 * charge s w + ((a - 0 + 2 : ℕ) : ℤ) - b +
          2 * ((if shade s (i + 1) then (0 : ℤ) else -1) + 0) =
        2 * ((if shade s (i + 1) then (1 : ℤ) else 0) + charge s w) + a - b
      have e : ((a - 0 + 2 : ℕ) : ℤ) = (a : ℤ) + 2 := by omega
      rw [e]
      cases shade s (i + 1) <;> simp <;> ring
    · exact Empty.elim x

/-- The presenting maps do not see the reflection of a list of slices. -/
theorem twoChar_toFun_adjWord {k : ℕ} (w : List (Slice NoBox)) (h : Valid false k w k)
    (h' : Valid false k (WordCalc.adjWord (fun _ x => x) w) k) :
    twoChar.toFun k (MonoidAlgebra.of ℝ _ (TangleB.ofWord _ h')) =
      star (twoChar.toFun k (MonoidAlgebra.of ℝ _ (TangleB.ofWord w h))) := by
  have e : (TangleB.ofWord _ h').charge = (TangleB.ofWord w h).charge := by
    have := charge_adjWord h
    show charge false (WordCalc.adjWord (fun _ x => x) w) = charge false w
    omega
  show twoCharFun k _ = star (twoCharFun k _)
  refine Prod.ext ?_ ?_
  · show chargeFun _ k _ = star (chargeFun _ k _)
    rw [chargeFun_of, chargeFun_of, e, star_trivial]
  · show chargeFun _ k _ = star (chargeFun _ k _)
    rw [chargeFun_of, chargeFun_of, e, star_trivial]

/-- If `z` presents what `x` presents, the left closure of `z * x` has a non-negative value:
either the value of the trivial character, or zero. -/
theorem twoChar_positive (k : ℕ) (x z : MonoidAlgebra ℝ (TangleB NoBox false k k))
    (h : twoChar.toFun k z = twoChar.toFun k x) :
    ∃ r : ℝ, 0 ≤ r ∧ twoChar.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (z * x)) = r := by
  have hval : ∀ (s : Bool) (y : MonoidAlgebra ℝ (TangleB NoBox s 0 0)),
      twoChar.partitionFunction s y = 0 ∨
        twoChar.partitionFunction s y = MonoidAlgebra.lift ℝ ℝ _ (chargeHom 1 s 0) y := by
    intro s y
    cases s
    · simp only [Presentation.partitionFunction]
      split_ifs with hex
      · exact Or.inr (congrArg Prod.fst hex.exists.choose_spec)
      · exact Or.inl rfl
    · simp only [Presentation.partitionFunction]
      split_ifs with hex
      · refine Or.inr ((congrArg Prod.fst hex.exists.choose_spec).trans ?_)
        show chargeFun (1 : ℝˣ) 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft y) = _
        clear hex
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp [MonoidAlgebra.mapDomain_zero]
        | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg]
        | single T c =>
          rw [MonoidAlgebra.mapDomain_single, chargeFun_single, MonoidAlgebra.lift_single]
          simp [chargeHom]
      · exact Or.inl rfl
  have hsum : ∀ y : MonoidAlgebra ℝ (TangleB NoBox false k k),
      MonoidAlgebra.lift ℝ ℝ _ (chargeHom 1 (shade false k) 0)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y) = chargeFun 1 k y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg]
    | single T c =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, chargeFun_single]
      simp [chargeHom]
  rcases hval (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (z * x)) with e | e
  · exact ⟨0, le_rfl, e⟩
  · refine ⟨_, ?_, e⟩
    rw [hsum, map_mul, show chargeFun (1 : ℝˣ) k z = chargeFun 1 k x from congrArg Prod.fst h]
    exact mul_self_nonneg _

end TwoChar

end StarModels

end PlanarAlgebraB
