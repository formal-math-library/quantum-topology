/-
The twist of the loops of sl_N by powers of a series along a grading.
-/
import Canon.Lemmas.ConformalBlock.GenusZero.GlobalCoordinate
import Canon.Lemmas.ConformalBlock.Integrable.SpecialLinear
import Canon.Lemmas.ConformalBlock.Propagation.Blocks
import Canon.Algebra.Vertex.SlAffine

/-!
# The twist of loops along a grading

Weights `d` of the indices grade `sl_N`.  Multiplying the part of degree `k` of a loop by `s ^ k`,
and correcting the central part by the residue of `ds / s`, is an endomorphism of the affine
algebra.  When the series at the points are the expansions of an invertible function, a block
stays a block for the twisted modules, by the residue theorem.

## Main definitions

* `LieAlgebra.SpecialLinear.gradedPart`: the part of a degree.
* `LieAlgebra.AffineLaurent.loopTwist`: the twist.
* `LieAlgebra.AffineLaurent.LevelModule.loopTwist`: the twisted module.

## Main results

* `CFT.mem_conformalBlocks_loopTwist`: blocks stay blocks.
* `CFT.InsertionData.exists_simpleZero_simplePole`: an invertible function.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

open AffineLaurent

variable {N : ℕ} (d : Fin N → ℤ)

/-- The part of degree `k` of a matrix for the weights `d` of the indices. -/
def gradedPart (k : ℤ) : sl (Fin N) ℂ →ₗ[ℂ] sl (Fin N) ℂ where
  toFun X := ⟨Matrix.of fun a b => if d a - d b = k then X.1 a b else 0, by
    have h : X.1.trace = 0 := X.2
    show (Matrix.of fun a b => if d a - d b = k then X.1 a b else 0).trace = 0
    by_cases hk : k = 0
    · refine (Finset.sum_congr rfl fun a _ => ?_).trans h
      simp [hk]
    · refine Finset.sum_eq_zero fun a _ => ?_
      simp [Ne.symm hk]⟩
  map_add' X Y := by
    ext a b
    by_cases h : d a - d b = k <;> simp [h]
  map_smul' r X := by
    ext a b
    by_cases h : d a - d b = k <;> simp [h]

/-- The entries of a part. -/
theorem gradedPart_apply (k : ℤ) (X : sl (Fin N) ℂ) (a b : Fin N) :
    (gradedPart d k X).1 a b = if d a - d b = k then X.1 a b else 0 := rfl

/-- The degrees which occur. -/
def degrees : Finset ℤ := (Finset.univ : Finset (Fin N × Fin N)).image fun p => d p.1 - d p.2

/-- A matrix is the sum of its parts. -/
theorem sum_gradedPart (X : sl (Fin N) ℂ) : ∑ k ∈ degrees d, gradedPart d k X = X := by
  ext a b
  simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, gradedPart_apply]
  rw [Finset.sum_ite_eq, if_pos]
  exact Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩

/-- A matrix is of degree `k` if its other entries vanish. -/
def IsOfDegree (k : ℤ) (X : sl (Fin N) ℂ) : Prop :=
  ∀ a b, d a - d b ≠ k → X.1 a b = 0

/-- A part is of its degree. -/
theorem isOfDegree_gradedPart (k : ℤ) (X : sl (Fin N) ℂ) : IsOfDegree d k (gradedPart d k X) :=
  fun a b h => by rw [gradedPart_apply, if_neg h]

variable {d} {k l : ℤ} {X Y : sl (Fin N) ℂ}

/-- A matrix of degree `k` is its part of degree `k`. -/
theorem IsOfDegree.gradedPart_eq (hX : IsOfDegree d k X) (j : ℤ) :
    gradedPart d j X = if j = k then X else 0 := by
  ext a b
  rw [gradedPart_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact hX a b (h1.trans_ne h2)
  · exact (hX a b fun h => h1 (h.trans h2.symm)).symm
  · rfl

/-- Degrees add under brackets. -/
theorem IsOfDegree.lie (hX : IsOfDegree d k X) (hY : IsOfDegree d l Y) :
    IsOfDegree d (k + l) ⁅X, Y⁆ := fun a b h => by
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_zero fun c _ => ?_, Finset.sum_eq_zero fun c _ => ?_, sub_zero]
  · by_cases h1 : d a - d c = l
    · rw [hX c b (by omega), mul_zero]
    · rw [hY a c h1, zero_mul]
  · by_cases h1 : d a - d c = k
    · rw [hY c b (by omega), mul_zero]
    · rw [hX a c h1, zero_mul]

/-- Parts pair to zero unless their degrees are opposite. -/
theorem IsOfDegree.form_eq_zero (hX : IsOfDegree d k X) (hY : IsOfDegree d l Y) (h : k + l ≠ 0) :
    CFT.slTraceForm N X Y = 0 := by
  show (X.1 * Y.1).trace = 0
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : d a - d c = k
  · rw [hY c a (by omega), mul_zero]
  · rw [hX a c h1, zero_mul]

/-- The pairing of the grading with a bracket. -/
theorem IsOfDegree.diagonalForm_lie (hX : IsOfDegree d k X) (Y : sl (Fin N) ℂ) :
    diagonalForm (fun a => (d a : ℂ)) ⁅X, Y⁆ = k * CFT.slTraceForm N X Y := by
  show ∑ a, (d a : ℂ) * (X.1 * Y.1 - Y.1 * X.1) a a = (k : ℂ) * (X.1 * Y.1).trace
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a c => (d a : ℂ) * (Y.1 a c * X.1 c a)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : d a - d c = k
  · rw [← h, Int.cast_sub]
    ring
  · rw [hX a c h]
    ring

/-- A matrix of degree other than zero has no pairing with the grading. -/
theorem IsOfDegree.diagonalForm_eq_zero (hX : IsOfDegree d k X) (hk : k ≠ 0) :
    diagonalForm (fun a => (d a : ℂ)) X = 0 :=
  show ∑ a, (d a : ℂ) * X.1 a a = 0 from
    Finset.sum_eq_zero fun a _ => by rw [hX a a (by omega), mul_zero]

end LieAlgebra.SpecialLinear

namespace LieAlgebra.AffineLaurent

open CFT.Propagation LieAlgebra.SpecialLinear LaurentSeries

variable {N : ℕ} (d : Fin N → ℤ)

/-- The residue of `f ds / s`. -/
def logResidue (s : LaurentSeries ℂ) : LaurentSeries ℂ →ₗ[ℂ] ℂ where
  toFun f := (f * (eulerDerivation ℂ s * s⁻¹)).coeff 0
  map_add' f h := by rw [add_mul, HahnSeries.coeff_add]
  map_smul' r f := by
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      RingHom.id_apply]

/-- The residue of `ds / s` written out. -/
theorem logResidue_apply (s f : LaurentSeries ℂ) :
    logResidue s f = (f * (eulerDerivation ℂ s * s⁻¹)).coeff 0 := rfl

/-- The residue is the pairing with `s`. -/
theorem logResidue_eq (s f : LaurentSeries ℂ) :
    logResidue s f = residuePairing ℂ s (f * s⁻¹) := by
  rw [VanishesBelow.residuePairing_apply, logResidue_apply, mul_left_comm]

/-- Twisting both series by opposite powers of `s`. -/
theorem residuePairing_mul_zpow {s : LaurentSeries ℂ} (hs : s ≠ 0) (f h : LaurentSeries ℂ) (k : ℤ) :
    residuePairing ℂ (f * s ^ k) (h * s ^ (-k)) =
      residuePairing ℂ f h + k * logResidue s (f * h) := by
  rw [VanishesBelow.residuePairing_apply, VanishesBelow.residuePairing_apply, logResidue_apply,
    Derivation.leibniz, Derivation.leibniz_zpow]
  simp only [smul_eq_mul]
  have h1 : s ^ k * s ^ (-k) = 1 := by rw [← zpow_add₀ hs, add_neg_cancel, zpow_zero]
  have h2 : s ^ (k - 1) * s ^ (-k) = s⁻¹ := by
    rw [← zpow_add₀ hs, show k - 1 + -k = -1 by ring, zpow_neg_one]
  rw [show (f * k • (s ^ (k - 1) * eulerDerivation ℂ s) + s ^ k * eulerDerivation ℂ f) *
      (h * s ^ (-k)) = eulerDerivation ℂ f * h * (s ^ k * s ^ (-k)) +
        k • (f * h * (eulerDerivation ℂ s * (s ^ (k - 1) * s ^ (-k)))) by
    simp only [zsmul_eq_mul]; ring, h1, h2, mul_one]
  rw [← Int.cast_smul_eq_zsmul ℂ, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul]

/-- Multiplication by a series on the right. -/
def mulSeries (u : LaurentSeries ℂ) : LaurentSeries ℂ →ₗ[ℂ] LaurentSeries ℂ where
  toFun f := f * u
  map_add' f h := add_mul f h u
  map_smul' r f := by
    rw [RingHom.id_apply, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]

/-- The twist on loops. -/
def loopTwistLoop (s : LaurentSeries ℂ) : LaurentSeries ℂ ⊗[ℂ] sl (Fin N) ℂ →ₗ[ℂ]
    AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
      (CFT.slTraceForm_isSymm N) :=
  (∑ k ∈ degrees d, loop _ _ ∘ₗ
      TensorProduct.map (mulSeries (s ^ k)) (gradedPart d k)) +
    (LinearMap.mul' ℂ ℂ ∘ₗ
      TensorProduct.map (logResidue s) (diagonalForm fun a => (d a : ℂ))).smulRight (center _ _)

/-- The twist of a loop of one degree. -/
theorem loopTwistLoop_tmul (s f : LaurentSeries ℂ) {k : ℤ} {X : sl (Fin N) ℂ}
    (hX : IsOfDegree d k X) :
    loopTwistLoop d s (f ⊗ₜ X) = loop _ _ ((f * s ^ k) ⊗ₜ X) +
      (logResidue s f * diagonalForm (fun a => (d a : ℂ)) X) •
        center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) := by
  simp only [loopTwistLoop, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, mulSeries, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smulRight_apply,
    LinearMap.mul'_apply, hX.gradedPart_eq]
  refine congrArg₂ (· + ·) ?_ rfl
  by_cases hk : k ∈ degrees d
  · rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg hj, TensorProduct.tmul_zero, map_zero])
      (fun h => absurd hk h), if_pos rfl]
  · have hX0 : X = 0 := by
      ext a b
      exact hX a b fun h => hk (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, h⟩)
    subst hX0
    simp

/-- The twist on all elements, as a linear map. -/
def loopTwistLinear (s : LaurentSeries ℂ) :
    AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) →ₗ[ℂ]
      AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) :=
  loopTwistLoop d s ∘ₗ loopCoord (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) +
    (centralCoord (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N)).smulRight
      (center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N))

/-- The twist on loops is that on all elements. -/
theorem loopTwistLinear_loop (s : LaurentSeries ℂ) (z : LaurentSeries ℂ ⊗[ℂ] sl (Fin N) ℂ) :
    loopTwistLinear d s (loop _ _ z) = loopTwistLoop d s z := by
  rw [loopTwistLinear, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    (coord_loop _ _ z).1, (coord_loop _ _ z).2, zero_smul, add_zero]

/-- The twist fixes the central element. -/
theorem loopTwistLinear_center (s : LaurentSeries ℂ) :
    loopTwistLinear d s (center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N)) =
      center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) := by
  rw [loopTwistLinear, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    (coord_center _ _).1, (coord_center _ _).2, map_zero, one_smul, zero_add]

/-- The twist respects the brackets of loops of one degree. -/
theorem loopTwistLinear_lie_loop {s : LaurentSeries ℂ} (hs : s ≠ 0) (f h : LaurentSeries ℂ)
    {k l : ℤ} {X Y : sl (Fin N) ℂ} (hX : IsOfDegree d k X) (hY : IsOfDegree d l Y) :
    loopTwistLinear d s ⁅loop (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) (f ⊗ₜ X),
      loop _ _ (h ⊗ₜ Y)⁆ =
      ⁅loopTwistLinear d s (loop _ _ (f ⊗ₜ X)), loopTwistLinear d s (loop _ _ (h ⊗ₜ Y))⁆ := by
  have hres : logResidue s (f * h) * diagonalForm (fun a => (d a : ℂ)) ⁅X, Y⁆ +
      residuePairing ℂ f h * CFT.slTraceForm N X Y =
        residuePairing ℂ (f * s ^ k) (h * s ^ l) * CFT.slTraceForm N X Y := by
    rw [hX.diagonalForm_lie Y]
    by_cases hkl : k + l = 0
    · obtain rfl : l = -k := by omega
      rw [residuePairing_mul_zpow hs]
      ring
    · rw [hX.form_eq_zero hY hkl]
      ring
  rw [loop_lie_loop f h X Y, map_add, map_smul, loopTwistLinear_loop, loopTwistLinear_loop,
    loopTwistLinear_loop, loopTwistLinear_center, loopTwistLoop_tmul d s _ (hX.lie hY),
    loopTwistLoop_tmul d s _ hX, loopTwistLoop_tmul d s _ hY]
  simp only [add_lie, lie_add, lie_smul, smul_lie, center_lie, lie_center_eq_zero, smul_zero,
    add_zero]
  rw [loop_lie_loop, add_assoc, ← add_smul, hres, zpow_add₀ hs, mul_mul_mul_comm]

/-- A linear map fixing the central element which respects the brackets of loops of one degree
respects all brackets. -/
theorem map_lie_of_map_lie_loop
    (T : AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) →ₗ[ℂ]
      AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N))
    (hc : T (center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N)) = center _ _)
    (hT : ∀ (f h : LaurentSeries ℂ) (k l : ℤ) (X Y : sl (Fin N) ℂ), IsOfDegree d k X →
      IsOfDegree d l Y →
      T ⁅loop (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) (f ⊗ₜ X),
          loop (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) (h ⊗ₜ Y)⁆ =
        ⁅T (loop (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) (f ⊗ₜ X)),
          T (loop (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) (h ⊗ₜ Y))⁆)
    (u v : AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
      (CFT.slTraceForm_isSymm N)) : T ⁅u, v⁆ = ⁅T u, T v⁆ := by
  let E (a : AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
      (CFT.slTraceForm_isSymm N)) : Submodule ℂ (AffineLaurent (CFT.slTraceForm N)
        (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N)) :=
    { carrier := {b | T ⁅a, b⁆ = ⁅T a, T b⁆}
      add_mem' := fun {b c} (hb : T _ = _) (hb' : T _ = _) =>
        show T _ = _ by rw [lie_add, map_add, map_add, hb, hb', lie_add]
      zero_mem' := show T _ = _ by rw [lie_zero, map_zero, lie_zero]
      smul_mem' := fun r b (hb : T _ = _) =>
        show T _ = _ by rw [lie_smul, map_smul, map_smul, hb, lie_smul] }
  have hswap : ∀ a b, b ∈ E a → a ∈ E b := fun a b (h : T _ = _) => show T _ = _ by
    rw [← lie_skew, map_neg, h, lie_skew]
  have hcen : ∀ a, center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) ∈ E a :=
    fun a => show T _ = _ by rw [hc, lie_center_eq_zero, lie_center_eq_zero, map_zero]
  have hgen : ∀ f k X, IsOfDegree d k X → ∀ b,
      b ∈ E (loop (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) (f ⊗ₜ X)) := fun f k X hX b => by
    suffices h : E (loop (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) (f ⊗ₜ X)) = ⊤
      from h.ge Submodule.mem_top
    refine eq_top_of_loop_mem (fun h y => ?_) (hcen _)
    rw [← sum_gradedPart d y, TensorProduct.tmul_sum, map_sum]
    exact Submodule.sum_mem _ fun l _ => hT f h k l X _ hX (isOfDegree_gradedPart d l y)
  suffices h : E v = ⊤ from hswap v u (h.ge Submodule.mem_top)
  refine eq_top_of_loop_mem (fun f x => ?_) (hcen v)
  rw [← sum_gradedPart d x, TensorProduct.tmul_sum, map_sum]
  exact Submodule.sum_mem _ fun k _ =>
    hswap _ _ (hgen f k _ (isOfDegree_gradedPart d k x) v)

/-- **The twist of the affine algebra** by `s` along the grading `d`. -/
def loopTwist {s : LaurentSeries ℂ} (hs : s ≠ 0) :
    AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) →ₗ⁅ℂ⁆
      AffineLaurent (CFT.slTraceForm N) (CFT.slTraceForm_lieInvariant N)
        (CFT.slTraceForm_isSymm N) where
  toLinearMap := loopTwistLinear d s
  map_lie' {u v} :=
    map_lie_of_map_lie_loop d (loopTwistLinear d s) (loopTwistLinear_center d s)
      (fun f h _ _ _ _ hX hY => loopTwistLinear_lie_loop d hs f h hX hY) u v

variable {d} {s : LaurentSeries ℂ} (hs : s ≠ 0)

/-- The twist of a loop. -/
theorem loopTwist_loop (f : LaurentSeries ℂ) {k : ℤ} {X : sl (Fin N) ℂ} (hX : IsOfDegree d k X) :
    loopTwist d hs (loop _ _ (f ⊗ₜ X)) = loop _ _ ((f * s ^ k) ⊗ₜ X) +
      (logResidue s f * diagonalForm (fun a => (d a : ℂ)) X) •
        center (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) :=
  (loopTwistLinear_loop d s _).trans (loopTwistLoop_tmul d s f hX)

variable (d) {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The twisted module.** -/
def LevelModule.loopTwist
    (ρ : LevelModule (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) ℓ M) :
    LevelModule (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) ℓ M :=
  ⟨ρ.toLieHom.comp (AffineLaurent.loopTwist d hs), by
    exact (congrArg ρ.toLieHom (loopTwistLinear_center d s)).trans ρ.map_center⟩

variable {d}

/-- A loop of one degree in the twisted module. -/
theorem op_loopTwist
    (ρ : LevelModule (CFT.slTraceForm_lieInvariant N) (CFT.slTraceForm_isSymm N) ℓ M)
    (f : LaurentSeries ℂ) {k : ℤ} {X : sl (Fin N) ℂ} (hX : IsOfDegree d k X) :
    op (ρ.loopTwist d hs) f X = op ρ (f * s ^ k) X +
      (logResidue s f * diagonalForm (fun a => (d a : ℂ)) X * ℓ) • (1 : Module.End ℂ M) := by
  show ρ.toLieHom (AffineLaurent.loopTwist d hs (loop _ _ (f ⊗ₜ X))) = _
  rw [loopTwist_loop hs f hX, map_add, map_smul, ρ.map_center, smul_smul]

end LieAlgebra.AffineLaurent

namespace CFT

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Propagation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CompactSpace X] [ConnectedSpace X] [DecidableEq ι] [Fintype ι] in
/-- Integral powers of an invertible function are functions. -/
theorem InsertionData.zpow_mem_expansions (P : InsertionData X ι) {s : ι → LaurentSeries ℂ}
    (hs : s ∈ P.expansions) (hs' : (fun i => (s i)⁻¹) ∈ P.expansions) (k : ℤ) :
    (fun i => s i ^ k) ∈ P.expansions := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · convert P.pow_mem_expansions hs m using 1
    funext i
    simp
  · convert P.pow_mem_expansions hs' m using 1
    funext i
    simp

/-- **Blocks stay blocks** for the modules twisted by an invertible function. -/
theorem mem_conformalBlocks_loopTwist [Nonempty ι] {N : ℕ} (d : Fin N → ℤ) {ℓ : ℂ}
    {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (P : InsertionData X ι)
    (ρ : ∀ i, LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) ℓ (H i))
    {s : ι → LaurentSeries ℂ} (hs : s ∈ P.expansions) (hs' : (fun i => (s i)⁻¹) ∈ P.expansions)
    (hs0 : ∀ i, s i ≠ 0) {φ : Module.Dual ℂ (⨂[ℂ] i, H i)} (hφ : φ ∈ conformalBlocks P ρ) :
    φ ∈ conformalBlocks P fun i => (ρ i).loopTwist d (hs0 i) := by
  rw [mem_conformalBlocks_iff] at hφ ⊢
  intro c hc x
  set σ := fun i => (ρ i).loopTwist d (hs0 i)
  suffices h : ∀ k y, IsOfDegree d k y → φ ∘ₗ tupleAction σ c y = 0 by
    rw [← sum_gradedPart d x, map_sum]
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun k _ =>
      LinearMap.congr_fun (h k _ (isOfDegree_gradedPart d k x)) w
  intro k y hy
  have hsum : ∑ i, logResidue (s i) (c i) = 0 := by
    simp only [logResidue_eq]
    exact P.sum_residuePairing_eq_zero hs (P.mul_mem_expansions hc hs')
  have hact : tupleAction σ c y = tupleAction ρ (c * fun i => s i ^ k) y +
      (∑ i, logResidue (s i) (c i) * diagonalForm (fun a => (d a : ℂ)) y * ℓ) •
        (1 : Module.End ℂ (⨂[ℂ] i, H i)) := by
    simp only [tupleAction_apply, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => PiTensorProduct.ext <| MultilinearMap.ext fun v => ?_
    simp only [LinearMap.compMultilinearMap_apply, loopMap_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, factorMap_tprod]
    show PiTensorProduct.tprod ℂ (Function.update v i (op (σ i) (c i) y (v i))) = _
    rw [op_loopTwist (hs0 i) (ρ i) (c i) hy, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
      Function.update_eq_self]
    rfl
  rw [hact, LinearMap.comp_add, LinearMap.comp_smul, ← Finset.sum_mul, ← Finset.sum_mul, hsum,
    zero_mul, zero_mul, zero_smul, add_zero]
  exact hφ _ (P.mul_mem_expansions hc (P.zpow_mem_expansions hs hs' k)) y

namespace InsertionData

/-- **An invertible function** with a simple zero at one point and a simple pole at another, and
neither at the rest. -/
theorem exists_simpleZero_simplePole (P : InsertionData X ι)
    (hX : RiemannSurface.holomorphicOneForms X = ⊥) {j k : ι} (h : k ≠ j) :
    ∃ s ∈ P.expansions, (fun i => (s i)⁻¹) ∈ P.expansions ∧ (∀ i, s i ≠ 0) ∧
      VanishesBelow (-1) (s j) ∧ (s j).coeff (-1) ≠ 0 ∧
      VanishesBelow 1 (s k) ∧ (s k).coeff 1 ≠ 0 ∧
      ∀ i, i ≠ j → i ≠ k → VanishesBelow 0 (s i) ∧ (s i).coeff 0 ≠ 0 := by
  obtain ⟨c, hc, hcj, hcj1, hck, hcne⟩ := P.exists_simplePole hX j k h
  obtain ⟨e, he, hek, hek1, hej, hene⟩ := P.exists_simplePole hX k j h.symm
  have hc0 : ∀ i, c i ≠ 0 := fun i hi => by
    have := P.eq_zero_of_apply_eq_zero hc hi
    simp [this] at hcj1
  have he0 : ∀ i, e i ≠ 0 := fun i hi => by
    have := P.eq_zero_of_apply_eq_zero he hi
    simp [this] at hek1
  have hreg : ∀ i, VanishesBelow 0 ((c * e) i) := fun i => by
    rcases eq_or_ne i j with rfl | hij
    · exact (hcj.mul hej).mono (by omega)
    rcases eq_or_ne i k with rfl | hik
    · exact (hck.mul hek).mono (by omega)
    exact ((hcne i hij).mul (hene i hik)).mono (by omega)
  set r := ((c * e) j).coeff 0
  have hone : ∀ i (m : ℤ), m < 0 → ((r • (1 : ι → LaurentSeries ℂ)) i).coeff m = 0 :=
    fun i m hm => by simp [HahnSeries.coeff_one, hm.ne]
  have hzero : c * e - r • 1 = 0 := by
    refine P.eq_zero_of_vanishesBelow hX
      (sub_mem (P.mul_mem_expansions hc he) (Submodule.smul_mem _ _ P.one_mem_expansions))
      (fun i m hm => ?_) (j := j) fun m hm => ?_
    · rw [Pi.sub_apply, HahnSeries.coeff_sub, hreg i m hm, hone i m hm, sub_zero]
    · rw [Pi.sub_apply, HahnSeries.coeff_sub]
      rcases (show m < 0 ∨ m = 0 by omega) with hm | rfl
      · rw [hreg j m hm, hone j m hm, sub_zero]
      · simp [r]
  have hmul : ∀ i, c i * e i = HahnSeries.C r := fun i =>
    (congrFun (sub_eq_zero.1 hzero) i).trans (by
      rw [Pi.smul_apply, Pi.one_apply, ← HahnSeries.C_mul_eq_smul, mul_one])
  have hr : r ≠ 0 := fun h0 => mul_ne_zero (hc0 j) (he0 j) (by simp [hmul, h0])
  have hinv : (fun i => (c i)⁻¹) = r⁻¹ • e := funext fun i => by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, mul_left_comm, hmul, ← map_mul,
      inv_mul_cancel₀ hr, map_one]
  refine ⟨c, hc, hinv ▸ Submodule.smul_mem _ _ he, hc0, hcj, by simp [hcj1], hck, fun h0 => ?_,
    fun i hij hik => ⟨hcne i hij, fun h0 => ?_⟩⟩
  · have h1 := hck.coeff_mul hek
    rw [hmul, h0, zero_mul] at h1
    simp [hr] at h1
  · have h1 := (hcne i hij).coeff_mul (hene i hik)
    rw [hmul, h0, zero_mul] at h1
    simp [hr] at h1

end InsertionData

end CFT

end
