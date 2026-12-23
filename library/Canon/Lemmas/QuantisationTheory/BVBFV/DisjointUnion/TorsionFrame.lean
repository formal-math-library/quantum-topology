/-
A standard frame on a sum of two spaces of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.GaussianProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.StandardConstant

/-!
# Standard frames add

For residual fields that are the sum of those of two pieces, differential and degrees included, the
pairing and the action are the sums.  Two standard frames of the pieces make one of the sum, with
the Gaussian factor the product.

## Main definitions

* `QuantisationTheory.BVBFV.SumSpace`: the hypothesis on the residual coordinates.

## Main results

* `QuantisationTheory.BVBFV.SumSpace.isStandardFrame`: the frame of the sum.
* `QuantisationTheory.BVBFV.SumSpace.fibreConstant_eq_mul`: the constants multiply.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P P₁ P₂ : PolarisedManifold n}

/-- The coordinates, degrees and differential of `W` are those of `W₁` and `W₂` side by side. -/
structure SumSpace (W : ResidualSpace P) (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂) where
  /-- The coordinates. -/
  res : W.Res ≃ W₁.Res ⊕ W₂.Res
  deg_inl : ∀ a, W.deg (res.symm (Sum.inl a)) = W₁.deg a
  deg_inr : ∀ b, W.deg (res.symm (Sum.inr b)) = W₂.deg b
  differential_inl : ∀ a a',
    W.differential (res.symm (Sum.inl a)) (res.symm (Sum.inl a')) = W₁.differential a a'
  differential_inr : ∀ b b',
    W.differential (res.symm (Sum.inr b)) (res.symm (Sum.inr b')) = W₂.differential b b'
  differential_inl_inr : ∀ a b,
    W.differential (res.symm (Sum.inl a)) (res.symm (Sum.inr b)) = 0
  differential_inr_inl : ∀ b a,
    W.differential (res.symm (Sum.inr b)) (res.symm (Sum.inl a)) = 0

/-- The Berezinian of a matrix that is block diagonal after a renaming, for whichever decisions of
equality. -/
theorem parityBerezinian_eq_mul {T α β : Type} [Fintype T] [Fintype α] [Fintype β]
    {i : DecidableEq T} {i₁ : DecidableEq α} {i₂ : DecidableEq β} (e : T ≃ α ⊕ β) {d : T → ℤ}
    {d₁ : α → ℤ} {d₂ : β → ℤ} {G : Matrix T T ℝ} (A : Matrix α α ℝ) (D : Matrix β β ℝ)
    (hd : ∀ z, d z = Sum.elim d₁ d₂ (e z))
    (hG : ∀ z z', G z z' = fromBlocks A 0 0 D (e z) (e z')) :
    @parityBerezinian T _ i d G =
      @parityBerezinian α _ i₁ d₁ A * @parityBerezinian β _ i₂ d₂ D := by
  obtain rfl : i = Classical.decEq T := Subsingleton.elim _ _
  obtain rfl : i₁ = Classical.decEq α := Subsingleton.elim _ _
  obtain rfl : i₂ = Classical.decEq β := Subsingleton.elim _ _
  rw [show d = Sum.elim d₁ d₂ ∘ e from funext hd,
    show G = (fromBlocks A 0 0 D).submatrix e e from Matrix.ext hG]
  refine (parityBerezinian_submatrix_equiv e (Sum.elim d₁ d₂) (fromBlocks A 0 0 D)).trans ?_
  convert parityBerezinian_fromBlocks (Sum.elim d₁ d₂) A D using 3 <;> rfl

namespace SumSpace

variable {W : ResidualSpace P} {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}
  (S : SumSpace W W₁ W₂) {ι : Type}

/-- The coordinates of the sum on all components. -/
def coordinates : (Bool × ι × W₁.Res) ⊕ (Bool × ι × W₂.Res) ≃ Bool × ι × W.Res where
  toFun := Sum.elim (fun y => (y.1, y.2.1, S.res.symm (Sum.inl y.2.2)))
    fun y => (y.1, y.2.1, S.res.symm (Sum.inr y.2.2))
  invFun y := Sum.elim (fun s => Sum.inl (y.1, y.2.1, s)) (fun s => Sum.inr (y.1, y.2.1, s))
    (S.res y.2.2)
  left_inv := by rintro (y | y) <;> simp
  right_inv := by
    rintro ⟨k, i, t⟩
    rcases h : S.res t with s | s <;> simp [h, ← S.res.eq_symm_apply.2 h]

/-- A vector of the first piece in the sum. -/
def extendLeft : (Bool × ι × W₁.Res → ℝ) →ₗ[ℝ] Bool × ι × W.Res → ℝ where
  toFun v y := Sum.elim v 0 (S.coordinates.symm y)
  map_add' v w := funext fun y => by rcases h : S.coordinates.symm y <;> simp [h]
  map_smul' a v := funext fun y => by rcases h : S.coordinates.symm y <;> simp [h]

/-- A vector of the second piece in the sum. -/
def extendRight : (Bool × ι × W₂.Res → ℝ) →ₗ[ℝ] Bool × ι × W.Res → ℝ where
  toFun v y := Sum.elim 0 v (S.coordinates.symm y)
  map_add' v w := funext fun y => by rcases h : S.coordinates.symm y <;> simp [h]
  map_smul' a v := funext fun y => by rcases h : S.coordinates.symm y <;> simp [h]

theorem extendLeft_apply (v : Bool × ι × W₁.Res → ℝ) (x) :
    S.extendLeft v (S.coordinates x) = Sum.elim v 0 x := by
  simp [extendLeft]

theorem extendRight_apply (v : Bool × ι × W₂.Res → ℝ) (x) :
    S.extendRight v (S.coordinates x) = Sum.elim (0 : Bool × ι × W₁.Res → ℝ) v x := by
  simp [extendRight]

theorem coordinateDegree_coordinates (x : (Bool × ι × W₁.Res) ⊕ (Bool × ι × W₂.Res)) :
    coordinateDegree W.deg (S.coordinates x) =
      Sum.elim (coordinateDegree W₁.deg) (coordinateDegree W₂.deg) x := by
  rcases x with ⟨k, i, a⟩ | ⟨k, i, b⟩ <;>
    simp [coordinates, coordinateDegree, S.deg_inl, S.deg_inr]

variable [Fintype ι]

theorem coordinatePairing_split (u w : Bool × ι × W.Res → ℝ) :
    coordinatePairing n W.deg u w =
      coordinatePairing n W₁.deg (fun y => u (S.coordinates (Sum.inl y)))
          (fun y => w (S.coordinates (Sum.inl y))) +
        coordinatePairing n W₂.deg (fun y => u (S.coordinates (Sum.inr y)))
          (fun y => w (S.coordinates (Sum.inr y))) := by
  simp only [coordinatePairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← S.res.symm.sum_comp, Fintype.sum_sum_type]
  simp [coordinates, S.deg_inl, S.deg_inr]

/-- The pairing of two vectors of one piece or of different ones. -/
theorem coordinatePairing_extend :
    (∀ v w, coordinatePairing n W.deg (S.extendLeft (ι := ι) v) (S.extendLeft w) =
        coordinatePairing n W₁.deg v w) ∧
      (∀ v w, coordinatePairing n W.deg (S.extendRight (ι := ι) v) (S.extendRight w) =
        coordinatePairing n W₂.deg v w) ∧
      (∀ v w, coordinatePairing n W.deg (S.extendLeft (ι := ι) v) (S.extendRight w) = 0) ∧
      ∀ v w, coordinatePairing n W.deg (S.extendRight (ι := ι) v) (S.extendLeft w) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro v w <;> rw [S.coordinatePairing_split] <;>
    simp [extendLeft_apply, extendRight_apply, coordinatePairing]

omit [Fintype ι] in
theorem actionCoefficient_coordinates (x y : (Bool × ι × W₁.Res) ⊕ (Bool × ι × W₂.Res)) :
    W.actionCoefficient (S.coordinates x) (S.coordinates y) =
      Sum.elim (fun a => Sum.elim (W₁.actionCoefficient a) 0 y)
        (fun b => Sum.elim 0 (W₂.actionCoefficient b) y) x := by
  rcases x with ⟨_ | _, i, a⟩ | ⟨_ | _, i, a⟩ <;> rcases y with ⟨_ | _, j, b⟩ | ⟨_ | _, j, b⟩ <;>
    simp [coordinates, ResidualSpace.actionCoefficient, S.deg_inl, S.deg_inr, S.differential_inl,
      S.differential_inr, S.differential_inl_inr, S.differential_inr_inl]

theorem actionValue_split (u w : Bool × ι × W.Res → ℝ) :
    actionValue W u w = actionValue W₁ (fun y => u (S.coordinates (Sum.inl y)))
          (fun y => w (S.coordinates (Sum.inl y))) +
        actionValue W₂ (fun y => u (S.coordinates (Sum.inr y)))
          (fun y => w (S.coordinates (Sum.inr y))) := by
  simp only [actionValue]
  rw [← S.coordinates.sum_comp, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ => ?_ <;>
    rw [← S.coordinates.sum_comp, Fintype.sum_sum_type] <;>
    simp [S.actionCoefficient_coordinates]

/-- The action on two vectors of one piece or of different ones. -/
theorem actionValue_extend :
    (∀ v w, actionValue W (S.extendLeft (ι := ι) v) (S.extendLeft w) = actionValue W₁ v w) ∧
      (∀ v w, actionValue W (S.extendRight (ι := ι) v) (S.extendRight w) = actionValue W₂ v w) ∧
      (∀ v w, actionValue W (S.extendLeft (ι := ι) v) (S.extendRight w) = 0) ∧
      ∀ v w, actionValue W (S.extendRight (ι := ι) v) (S.extendLeft w) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro v w <;> rw [S.actionValue_split] <;>
    simp [extendLeft_apply, extendRight_apply, actionValue]

variable {X X₁ X₂ : Type} [Fintype X] [Fintype X₁] [Fintype X₂] {m₁ m₂ m : ℕ}
  {d₁ : X₁ → ℤ} {de₁ : Fin m₁ → ℤ} {M₁ : X₁ → Bool × ι × W₁.Res → ℝ}
  {e₁ f₁ : Fin m₁ → Bool × ι × W₁.Res → ℝ} {fl₁ : X₁ → X₁} {sg₁ : X₁ → ℝ}
  {d₂ : X₂ → ℤ} {de₂ : Fin m₂ → ℤ} {M₂ : X₂ → Bool × ι × W₂.Res → ℝ}
  {e₂ f₂ : Fin m₂ → Bool × ι × W₂.Res → ℝ} {fl₂ : X₂ → X₂} {sg₂ : X₂ → ℝ}

/-- The rows of the sum of two families. -/
def rows {α α₁ α₂ : Type} (Ψ : α ≃ α₁ ⊕ α₂) (u₁ : α₁ → Bool × ι × W₁.Res → ℝ)
    (u₂ : α₂ → Bool × ι × W₂.Res → ℝ) (a : α) : Bool × ι × W.Res → ℝ :=
  Sum.elim (fun a => S.extendLeft (u₁ a)) (fun a => S.extendRight (u₂ a)) (Ψ a)

/-- **Two standard frames make one of the sum.** -/
theorem isStandardFrame (h₁ : IsStandardFrame W₁ d₁ de₁ M₁ e₁ f₁ fl₁ sg₁)
    (h₂ : IsStandardFrame W₂ d₂ de₂ M₂ e₂ f₂ fl₂ sg₂) (Ψ : X ≃ X₁ ⊕ X₂)
    (φ : Fin m ≃ Fin m₁ ⊕ Fin m₂) {d : X → ℤ} (hd : ∀ x, d x = Sum.elim d₁ d₂ (Ψ x)) :
    IsStandardFrame W d (fun r => Sum.elim de₁ de₂ (φ r)) (S.rows Ψ M₁ M₂) (S.rows φ e₁ e₂)
      (S.rows φ f₁ f₂) (fun x => Ψ.symm (Sum.map fl₁ fl₂ (Ψ x)))
      fun x => Sum.elim sg₁ sg₂ (Ψ x) := by
  obtain ⟨pLL, pRR, pLR, pRL⟩ := S.coordinatePairing_extend (ι := ι)
  obtain ⟨aLL, aRR, aLR, aRL⟩ := S.actionValue_extend (ι := ι)
  have hdeg : ∀ {α α₁ α₂ : Type} (Φ : α ≃ α₁ ⊕ α₂) {c₁ : α₁ → ℤ} {c₂ : α₂ → ℤ}
      {u₁ : α₁ → Bool × ι × W₁.Res → ℝ} {u₂ : α₂ → Bool × ι × W₂.Res → ℝ},
      (∀ a y, coordinateDegree W₁.deg y ≠ c₁ a → u₁ a y = 0) →
      (∀ a y, coordinateDegree W₂.deg y ≠ c₂ a → u₂ a y = 0) →
      ∀ a y, coordinateDegree W.deg y ≠ Sum.elim c₁ c₂ (Φ a) → S.rows Φ u₁ u₂ a y = 0 := by
    intro α α₁ α₂ Φ c₁ c₂ u₁ u₂ hu₁ hu₂ a y hy
    obtain ⟨y, rfl⟩ := S.coordinates.surjective y
    rw [coordinateDegree_coordinates] at hy
    rcases h : Φ a with b | b <;> rcases y with y | y <;>
      simp only [h, Sum.elim_inl, Sum.elim_inr] at hy <;>
      simp only [rows, h, Sum.elim_inl, Sum.elim_inr, extendLeft_apply, extendRight_apply,
        Pi.zero_apply]
    exacts [hu₁ b y hy, hu₂ b y hy]
  have hkill : ∀ {α α₁ α₂ : Type} (Φ : α ≃ α₁ ⊕ α₂) {u₁ : α₁ → Bool × ι × W₁.Res → ℝ}
      {u₂ : α₂ → Bool × ι × W₂.Res → ℝ},
      (∀ a v, actionValue W₁ (u₁ a) v = 0 ∧ actionValue W₁ v (u₁ a) = 0) →
      (∀ a v, actionValue W₂ (u₂ a) v = 0 ∧ actionValue W₂ v (u₂ a) = 0) →
      ∀ a v, actionValue W (S.rows Φ u₁ u₂ a) v = 0 ∧ actionValue W v (S.rows Φ u₁ u₂ a) = 0 := by
    intro α α₁ α₂ Φ u₁ u₂ hu₁ hu₂ a v
    simp only [rows]
    rw [S.actionValue_split, S.actionValue_split v]
    rcases h : Φ a with b | b <;>
      simp only [Sum.elim_inl, Sum.elim_inr, extendLeft_apply, extendRight_apply, Pi.zero_apply]
    · rw [(hu₁ b _).1, (hu₁ b _).2]; simp [actionValue]
    · rw [(hu₂ b _).1, (hu₂ b _).2]; simp [actionValue]
  refine
    { degree_image := fun x y hy => hdeg Ψ h₁.degree_image h₂.degree_image x y (hd x ▸ hy)
      degree_line := hdeg φ h₁.degree_line h₂.degree_line
      degree_conjugate := fun r y hy => ?_
      degree_flip := fun x => ?_
      flip_bijective := Ψ.symm.bijective.comp ((Function.Bijective.sumMap h₁.flip_bijective
        h₂.flip_bijective).comp Ψ.bijective)
      sign_ne_zero := fun x => ?_
      pairing_image := fun x y => ?_
      orth := fun r x => ?_
      dual := fun r s => ?_
      span_top := ?_
      kills_image := hkill Ψ h₁.kills_image h₂.kills_image
      kills_conjugate := hkill φ h₁.kills_conjugate h₂.kills_conjugate }
  · refine hdeg φ (c₁ := fun r => -1 - de₁ r) (c₂ := fun r => -1 - de₂ r) h₁.degree_conjugate
      h₂.degree_conjugate r y fun e => hy ?_
    rw [e]; rcases φ r <;> simp
  · rw [hd, hd, Equiv.apply_symm_apply]
    rcases Ψ x with a | b <;> simp [h₁.degree_flip, h₂.degree_flip]
  · rcases h : Ψ x with a | b <;> simp [h₁.sign_ne_zero, h₂.sign_ne_zero]
  · rcases hx : Ψ x with a | a <;> rcases hy : Ψ y with b | b <;>
      simp [rows, hx, hy, Equiv.eq_symm_apply, pLL, pRR, pLR, pRL, h₁.pairing_image,
        h₂.pairing_image]
  · rcases hr : φ r with a | a <;> rcases hx : Ψ x with b | b <;>
      simp [rows, hr, hx, pLL, pRR, pLR, pRL, h₁.orth, h₂.orth]
  · have hiff : r = s ↔ φ r = φ s := φ.apply_eq_iff_eq.symm
    rcases hr : φ r with a | a <;> rcases hs : φ s with b | b <;>
      simp [rows, hr, hs, hiff, pLL, pRR, pLR, pRL, h₁.dual, h₂.dual]
  · refine eq_top_iff.2 fun v _ => ?_
    set Z := Submodule.span ℝ (Set.range (S.rows Ψ M₁ M₂) ∪ Set.range (S.rows φ e₁ e₂) ∪
      Set.range (S.rows φ f₁ f₂))
    have hv : v = S.extendLeft (fun y => v (S.coordinates (Sum.inl y))) +
        S.extendRight (fun y => v (S.coordinates (Sum.inr y))) := funext fun y => by
      obtain ⟨y, rfl⟩ := S.coordinates.surjective y
      rcases y with y | y <;> simp [extendLeft_apply, extendRight_apply]
    rw [hv]
    refine add_mem ?_ ?_
    · refine (show (⊤ : Submodule ℝ _) ≤ Z.comap S.extendLeft from h₁.span_top ▸
        Submodule.span_le.2 ?_) Submodule.mem_top
      rintro _ ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      · exact Submodule.subset_span (Or.inl (Or.inl ⟨Ψ.symm (Sum.inl a), by simp [rows]⟩))
      · exact Submodule.subset_span (Or.inl (Or.inr ⟨φ.symm (Sum.inl a), by simp [rows]⟩))
      · exact Submodule.subset_span (Or.inr ⟨φ.symm (Sum.inl a), by simp [rows]⟩)
    · refine (show (⊤ : Submodule ℝ _) ≤ Z.comap S.extendRight from h₂.span_top ▸
        Submodule.span_le.2 ?_) Submodule.mem_top
      rintro _ ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      · exact Submodule.subset_span (Or.inl (Or.inl ⟨Ψ.symm (Sum.inr a), by simp [rows]⟩))
      · exact Submodule.subset_span (Or.inl (Or.inr ⟨φ.symm (Sum.inr a), by simp [rows]⟩))
      · exact Submodule.subset_span (Or.inr ⟨φ.symm (Sum.inr a), by simp [rows]⟩)

/-- The frame of the sum made of the two frames of the pieces. -/
def frameEquiv {α α₁ α₂ β β₁ β₂ : Type} (Ψ : α ≃ α₁ ⊕ α₂) (φ : β ≃ β₁ ⊕ β₂) :
    α ⊕ β ⊕ β ≃ (α₁ ⊕ β₁ ⊕ β₁) ⊕ (α₂ ⊕ β₂ ⊕ β₂) :=
  (Ψ.sumCongr ((φ.sumCongr φ).trans (Equiv.sumSumSumComm β₁ β₂ β₁ β₂))).trans
    (Equiv.sumSumSumComm α₁ α₂ (β₁ ⊕ β₁) (β₂ ⊕ β₂))

variable {ρ ρ₁ ρ₂ : Type} [Fintype ρ] [Fintype ρ₁] [Fintype ρ₂] {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ}
  {deg₂ : ρ₂ → ℕ} {M : Bool × ι × ρ → Bool × ι × W.Res → ℝ}
  {N₁ : Bool × ι × ρ₁ → Bool × ι × W₁.Res → ℝ} {N₂ : Bool × ι × ρ₂ → Bool × ι × W₂.Res → ℝ}
  {g₁ : Bool × ι × ρ₁ → Bool × ι × ρ₁} {g₂ : Bool × ι × ρ₂ → Bool × ι × ρ₂}
  {s₁ : Bool × ι × ρ₁ → ℝ} {s₂ : Bool × ι × ρ₂ → ℝ}
  {Ψ₀ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
  {Ψ₁ : List (compositeSpace n P₁.N ι ρ₁ P₁.aPart deg₁).Point → StateRing}
  {Ψ₂ : List (compositeSpace n P₂.N ι ρ₂ P₂.aPart deg₂).Point → StateRing}
  {κ κ₁ κ₂ : LaurentSeries ℂ}

/-- **Fibre constants multiply**: a fibre integral along the sum of the images of two standard
frames has as constant the product of those of fibre integrals along the two images. -/
theorem fibreConstant_eq_mul
    (h₁ : IsStandardFrame W₁ (coordinateDegree deg₁) de₁ N₁ e₁ f₁ g₁ s₁)
    (h₂ : IsStandardFrame W₂ (coordinateDegree deg₂) de₂ N₂ e₂ f₂ g₂ s₂)
    (Ψ : Bool × ι × ρ ≃ (Bool × ι × ρ₁) ⊕ (Bool × ι × ρ₂))
    (hd : ∀ x, coordinateDegree deg x =
      Sum.elim (coordinateDegree deg₁) (coordinateDegree deg₂) (Ψ x))
    (hM : M = S.rows Ψ N₁ N₂)
    (hF : ∃ L, IsFibreIntegral n P.aPart W.deg deg M L (exp W.residualAction) Ψ₀ κ)
    (hF₁ : ∃ L, IsFibreIntegral n P₁.aPart W₁.deg deg₁ N₁ L (exp W₁.residualAction) Ψ₁ κ₁)
    (hF₂ : ∃ L, IsFibreIntegral n P₂.aPart W₂.deg deg₂ N₂ L (exp W₂.residualAction) Ψ₂ κ₂) :
    κ = κ₁ * κ₂ := by
  subst hM
  let φ : Fin (m₁ + m₂) ≃ Fin m₁ ⊕ Fin m₂ := finSumFinEquiv.symm
  let de : Fin (m₁ + m₂) → ℤ := fun r => Sum.elim de₁ de₂ (φ r)
  have hS := S.isStandardFrame h₁ h₂ Ψ φ hd
  obtain ⟨σ₁, hpar₁, hE₁, hq₁⟩ := h₁.exists_frameIndex hF₁
  obtain ⟨σ₂, hpar₂, hE₂, hq₂⟩ := h₂.exists_frameIndex hF₂
  let σ₀ := (frameEquiv Ψ φ).trans ((σ₁.sumCongr σ₂).trans S.coordinates)
  have hfd : ∀ z, frameDegree deg de z =
      Sum.elim (frameDegree deg₁ de₁) (frameDegree deg₂ de₂) (frameEquiv Ψ φ z) := by
    rintro (x | r | r)
    · rw [frameDegree, Sum.elim_inl, hd]
      rcases h : Ψ x <;> simp [frameEquiv, frameDegree, h]
    · rcases h : φ r <;> simp [frameEquiv, frameDegree, de, h]
    · rcases h : φ r <;> simp [frameEquiv, frameDegree, de, h]
  have hpar : ∀ z, Even (coordinateDegree W.deg (σ₀ z)) ↔ Even (frameDegree deg de z) := fun z => by
    rw [hfd]
    show Even (coordinateDegree W.deg (S.coordinates _)) ↔ _
    rw [coordinateDegree_coordinates]
    rcases h : frameEquiv Ψ φ z with w | w
    · simpa [h] using hpar₁ w
    · simpa [h] using hpar₂ w
  rw [hS.fibreConstant_eq σ₀ hpar hF, h₁.fibreConstant_eq σ₁ hpar₁ hF₁,
    h₂.fibreConstant_eq σ₂ hpar₂ hF₂]
  have hB : frameBerezinian deg de σ₀ (S.rows Ψ N₁ N₂) (S.rows φ e₁ e₂) (S.rows φ f₁ f₂) =
      frameBerezinian deg₁ de₁ σ₁ N₁ e₁ f₁ * frameBerezinian deg₂ de₂ σ₂ N₂ e₂ f₂ := by
    rw [← parityBerezinian_eq_frameBerezinian (i := Classical.decEq _),
      ← parityBerezinian_eq_frameBerezinian (i := Classical.decEq _),
      ← parityBerezinian_eq_frameBerezinian (i := Classical.decEq _)]
    refine parityBerezinian_eq_mul (frameEquiv Ψ φ) _ _ hfd fun z z' => ?_
    simp only [Matrix.of_apply, σ₀, Equiv.trans_apply, Equiv.sumCongr_apply]
    rcases z with x | r | r
    · rcases h : Ψ x <;> rcases frameEquiv Ψ φ z' <;>
        simp [frameEquiv, rows, h, extendLeft_apply, extendRight_apply]
    · rcases h : φ r <;> rcases frameEquiv Ψ φ z' <;>
        simp [frameEquiv, rows, h, extendLeft_apply, extendRight_apply]
    · rcases h : φ r <;> rcases frameEquiv Ψ φ z' <;>
        simp [frameEquiv, rows, h, extendLeft_apply, extendRight_apply]
  rw [hB]
  obtain ⟨aLL, aRR, aLR, aRL⟩ := S.actionValue_extend (ι := ι)
  have hodd₁ : Even (Fintype.card {r // Odd (de₁ r)}) :=
    even_card_odd (fun r s => ⟨actionValue_symm W₁ _ _ (h₁.degree_line r) (h₁.degree_line s),
      actionValue_eq_zero W₁ _ _ (h₁.degree_line r) (h₁.degree_line s)⟩) hq₁
  have hodd₂ : Even (Fintype.card {r // Odd (de₂ r)}) :=
    even_card_odd (fun r s => ⟨actionValue_symm W₂ _ _ (h₂.degree_line r) (h₂.degree_line s),
      actionValue_eq_zero W₂ _ _ (h₂.degree_line r) (h₂.degree_line s)⟩) hq₂
  have he : ∀ x, φ (finSumFinEquiv x) = x := fun x => Equiv.symm_apply_apply _ x
  refine (gaussianFactor_fromBlocks finSumFinEquiv
    (q₁ := Matrix.of fun r s => actionValue W₁ (e₁ r) (e₁ s))
    (q₂ := Matrix.of fun r s => actionValue W₂ (e₂ r) (e₂ s)) ?_ ?_ ?_ ?_).trans ?_
  · ext (r | r) (s | s) <;> simp [rows, φ, aLL, aRR, aLR, aRL]
  · simpa [de, φ] using And.intro hE₁ hodd₁
  · simpa [de, φ] using And.intro hE₂ hodd₂
  · exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  · simp [φ]

end SumSpace

end QuantisationTheory.BVBFV
