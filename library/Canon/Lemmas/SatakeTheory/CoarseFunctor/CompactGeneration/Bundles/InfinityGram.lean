/-
The pairing of the sections of a self-dual bundle at infinity.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsBaseChange
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Gram
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.CechAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.Dualising
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The pairing of sections at infinity

The bundle of a self-paired comatrix has a pairing with values in the functions on the base.  For
a family of torsors on a two-chart curve and a functional on the second chart the sections get a
matrix of pairings over the parameters.  It is natural in the family, and the derivations of the
family act on it through their matrices on the sections.

* `HopfAlgebra.AffineTorsor.rowPairing`: the pairing of sections.
* `HopfAlgebra.AffineTorsor.exists_smul_eq_of_forall_dvd`: it is perfect.
* `SatakeTheory.CoarseFunctor.infinityGram`: the matrix of pairings over the parameters.
* `SatakeTheory.CoarseFunctor.IsMatrixOf`: the matrix of a derivation in a family of sections.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}
  (P : AffineTorsor k H B) (hσ : IsSelfPairing c σ)

/-- The pairing of two sections of a self-paired bundle, a function on the base. -/
def rowPairing (x y : P.rows c) : B :=
  (P.exists_algebraMap_eq_pairing hσ x y).choose

/-- The defining property of the pairing. -/
theorem algebraMap_rowPairing (x y : P.rows c) : algebraMap B P (P.rowPairing hσ x y) =
    ∑ l, (x : Fin n → P) l * (y : Fin n → P) (σ l) :=
  (P.exists_algebraMap_eq_pairing hσ x y).choose_spec

/-- The pairing is additive in the first section. -/
theorem rowPairing_add_left (x x' y : P.rows c) :
    P.rowPairing hσ (x + x') y = P.rowPairing hσ x y + P.rowPairing hσ x' y :=
  P.injective_algebraMap (by simp [algebraMap_rowPairing, add_mul, Finset.sum_add_distrib])

/-- The pairing is additive in the second section. -/
theorem rowPairing_add_right (x y y' : P.rows c) :
    P.rowPairing hσ x (y + y') = P.rowPairing hσ x y + P.rowPairing hσ x y' :=
  P.injective_algebraMap (by simp [algebraMap_rowPairing, mul_add, Finset.sum_add_distrib])

/-- The pairing is linear in the first section. -/
theorem rowPairing_smul_left (b : B) (x y : P.rows c) :
    P.rowPairing hσ (b • x) y = b * P.rowPairing hσ x y :=
  P.injective_algebraMap (by
    simp [algebraMap_rowPairing, Finset.mul_sum, Algebra.smul_def, mul_assoc])

/-- The pairing is linear in the second section. -/
theorem rowPairing_smul_right (b : B) (x y : P.rows c) :
    P.rowPairing hσ x (b • y) = b * P.rowPairing hσ x y :=
  P.injective_algebraMap (by
    simp [algebraMap_rowPairing, Finset.mul_sum, Algebra.smul_def, mul_left_comm])

/-- Maps of torsors preserve the pairing. -/
theorem Hom.rowPairing_mapRows {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom ψ P P') (x y : P.rows c) :
    P'.rowPairing hσ (f.mapRows x) (f.mapRows y) = ψ (P.rowPairing hσ x y) :=
  P'.injective_algebraMap (by
    rw [← f.map_algebraMap, algebraMap_rowPairing, algebraMap_rowPairing, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (map_mul f.toAlgHom _ _).symm)

/-- Equivariant derivations are derivations of the pairing. -/
theorem apply_rowPairing {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    {g : Hom ψ P P'} {d : B →ₗ[k] B'} {δ : P →ₗ[k] P'} (h : IsTorsorDerivation g d δ)
    (x y : P.rows c) : d (P.rowPairing hσ x y) =
      P'.rowPairing hσ (h.mapRows x) (g.mapRows y) + P'.rowPairing hσ (g.mapRows x) (h.mapRows y) :=
  P'.injective_algebraMap (by
    rw [← h.apply_algebraMap, algebraMap_rowPairing, map_sum, map_add, algebraMap_rowPairing,
      algebraMap_rowPairing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ (h.leibniz _ _).trans ?_
    rw [add_comm, mul_comm (g.toAlgHom _)]
    rfl)

/-- A section whose pairings with all sections are multiples of a regular function is a multiple
of it. -/
theorem exists_smul_eq_of_forall_dvd (hc : FDComod.IsComatrix (k := k) c) {b : B}
    (hb : b ∈ nonZeroDivisors B) {w : P.rows c} (h : ∀ y, b ∣ P.rowPairing hσ y w) :
    ∃ w' : P.rows c, b • w' = w := by
  have := P.isTorsor.faithfullyFlat
  have key (v : Fin n → P) : ∃ p : P, b • p = ∑ l, v l * (w : Fin n → P) (σ l) := by
    obtain ⟨z, rfl⟩ := (P.isTorsor.bijective_rowsMap hc).2 v
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by simp [hp, hq, add_mul, Finset.sum_add_distrib]⟩
    | tmul p y =>
      obtain ⟨d, hd⟩ := h y
      refine ⟨p * algebraMap B P d, ?_⟩
      have h₁ := P.algebraMap_rowPairing hσ y w
      rw [hd, map_mul] at h₁
      simp only [RightComodule.IsAlgebraCoaction.IsTorsor.rowsMap_tmul, Pi.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      rw [← h₁, Algebra.smul_def, mul_left_comm]
  choose u hu using fun l ↦ key (Pi.single l 1)
  have hu' (l : Fin n) : b • u (σ.symm l) = (w : Fin n → P) l := by
    simp [hu, Pi.single_apply]
  have : Module.Flat B (P.A ⊗[k] H) := Module.Flat.trans B P.A _
  refine ⟨⟨u ∘ σ.symm, LinearMap.mem_ker.2 (funext fun l ↦ ?_)⟩, Subtype.ext (funext hu')⟩
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors hb ?_
  have hw := congrFun (LinearMap.mem_ker.1 w.2) l
  rw [← show b • (u ∘ σ.symm) = (w : Fin n → P) from funext hu', map_smul] at hw
  simpa using hw

end HopfAlgebra.AffineTorsor

namespace SatakeTheory.CoarseFunctor

open HopfAlgebra (AffineTorsor IsSelfPairing)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'} (hσ : IsSelfPairing c σ)

section

attribute [local instance] AffineTorsor.rowsModule

variable {A : Type u} [CommRing A] [Algebra k A] (τ : A →ₗ[k] k)

/-- The pairing of sections over a chart followed by a functional, a form over the parameters. -/
def functionalPairing (P : AffineTorsor k H (R ⊗[k] A)) : P.rows c →ₗ[R] P.rows c →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ extendFunctional R τ (P.rowPairing hσ x y))
    (fun x x' y ↦ by rw [P.rowPairing_add_left, map_add])
    (fun r x y ↦ (congrArg _ ((P.rowPairing_smul_left hσ _ x y).trans
      (Algebra.smul_def r _).symm)).trans (map_smul _ r _))
    (fun x y y' ↦ by rw [P.rowPairing_add_right, map_add])
    fun r x y ↦ (congrArg _ ((P.rowPairing_smul_right hσ _ x y).trans
      (Algebra.smul_def r _).symm)).trans (map_smul _ r _)

/-- The values of the form. -/
theorem functionalPairing_apply (P : AffineTorsor k H (R ⊗[k] A)) (x y : P.rows c) :
    functionalPairing hσ τ P x y = extendFunctional R τ (P.rowPairing hσ x y) :=
  rfl

/-- The form is natural. -/
theorem functionalPairing_mapRows {P : AffineTorsor k H (R ⊗[k] A)}
    {P' : AffineTorsor k H (R' ⊗[k] A)}
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P') (x y : P.rows c) :
    functionalPairing hσ τ P' (g.mapRows x) (g.mapRows y) = f (functionalPairing hσ τ P x y) :=
  (congrArg (extendFunctional R' τ) (g.rowPairing_mapRows hσ x y)).trans
    (extendFunctional_rTensor τ f.toLinearMap _)

/-- Equivariant derivations constant along the chart are derivations of the form. -/
theorem apply_functionalPairing {P : AffineTorsor k H (R ⊗[k] A)}
    {P' : AffineTorsor k H (R' ⊗[k] A)}
    {g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P'} {d : R →ₗ[k] R'}
    {δ : P →ₗ[k] P'} (h : IsTorsorDerivation g (d.rTensor A) δ) (x y : P.rows c) :
    d (functionalPairing hσ τ P x y) = functionalPairing hσ τ P' (h.mapRows x) (g.mapRows y) +
      functionalPairing hσ τ P' (g.mapRows x) (h.mapRows y) := by
  rw [functionalPairing_apply, ← extendFunctional_rTensor, AffineTorsor.apply_rowPairing hσ h,
    map_add]
  rfl

/-- The form vanishes on the multiples of the element to which the functional belongs. -/
theorem functionalPairing_smul_right {s : A} {τ : A →ₗ[k] k} (hτ : IsDualising s τ)
    (P : AffineTorsor k H (R ⊗[k] A)) (x y : P.rows c) :
    functionalPairing hσ τ P x (((1 : R) ⊗ₜ[k] s) • y) = 0 := by
  rw [functionalPairing_apply, P.rowPairing_smul_right]
  exact hτ.extendFunctional_mul _

/-- The form vanishes on the multiples of the element to which the functional belongs. -/
theorem functionalPairing_smul_left {s : A} {τ : A →ₗ[k] k} (hτ : IsDualising s τ)
    (P : AffineTorsor k H (R ⊗[k] A)) (x y : P.rows c) :
    functionalPairing hσ τ P (((1 : R) ⊗ₜ[k] s) • x) y = 0 := by
  rw [functionalPairing_apply, P.rowPairing_smul_left]
  exact hτ.extendFunctional_mul _

omit hσ in
/-- A non-zero function on an integral chart is regular over the parameters. -/
theorem one_tmul_mem_nonZeroDivisors [IsDomain A] {s : A} (hs : s ≠ 0) :
    (1 : R) ⊗ₜ[k] s ∈ nonZeroDivisors (R ⊗[k] A) := by
  have h : Function.Injective ((LinearMap.mulLeft k s).lTensor R) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (mul_right_injective₀ hs)
  have h' (x : R ⊗[k] A) : (LinearMap.mulLeft k s).lTensor R x = (1 : R) ⊗ₜ[k] s * x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
    | tmul r a => simp
  exact mem_nonZeroDivisors_iff_right.2 fun x hx ↦ h (by rw [h', mul_comm, hx, map_zero])

/-- The kernel of the form consists of the multiples of the element to which the functional
belongs. -/
theorem exists_smul_eq_of_functionalPairing_eq_zero (hc : FDComod.IsComatrix (k := k) c)
    [IsDomain A] {s : A} (hs : s ≠ 0) {τ : A →ₗ[k] k} (hτ : IsDualising s τ)
    {P : AffineTorsor k H (R ⊗[k] A)} {w : P.rows c}
    (hw : ∀ y, functionalPairing hσ τ P y w = 0) :
    ∃ w' : P.rows c, ((1 : R) ⊗ₜ[k] s) • w' = w := by
  refine P.exists_smul_eq_of_forall_dvd hσ hc (one_tmul_mem_nonZeroDivisors hs) fun y ↦
    hτ.dvd_of_forall fun b ↦ ?_
  rw [mul_comm, ← P.rowPairing_smul_left hσ]
  exact hw _

end

variable {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {a : ℕ} (τ : C.A₁ →ₗ[k] k)

/-- The matrix over the parameters of the pairings of sections at infinity. -/
def infinityGram (v : Fin a → T.P₀.rows c × T.P₁.rows c) : Matrix (Fin a) (Fin a) R :=
  Matrix.of fun i j ↦ functionalPairing hσ τ T.P₁ (v i).2 (v j).2

/-- The matrix of pairings at infinity is natural. -/
theorem infinityGram_mapPair (h : TwoChartTorsor.Hom f T T')
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    infinityGram hσ τ (h.mapPair ∘ v) = (infinityGram hσ τ v).map f :=
  Matrix.ext fun i j ↦ functionalPairing_mapRows hσ τ h.hom₁ (v i).2 (v j).2

/-- The matrix of a derivation of a family of torsors in a family of sections. -/
def IsMatrixOf (v : Fin a → T.P₀.rows c × T.P₁.rows c) (x : Atiyah T)
    (N : Matrix (Fin a) (Fin a) R) : Prop :=
  ∀ i, x.mapPair (v i) = ∑ j, T.baseSMul c (N i j) (v j)

attribute [local instance] AffineTorsor.rowsModule in
/-- Derivations act on the matrix of pairings at infinity through their matrices. -/
theorem base_infinityGram {v : Fin a → T.P₀.rows c × T.P₁.rows c} {x : Atiyah T}
    {N : Matrix (Fin a) (Fin a) R} (hN : IsMatrixOf v x N) (i j : Fin a) :
    x.base (infinityGram hσ τ v i j) =
      (N * infinityGram hσ τ v + infinityGram hσ τ v * N.transpose) i j := by
  have h (i : Fin a) : x.isDerivation₁.mapRows (v i).2 = ∑ j, N i j • (v j).2 :=
    (congrArg Prod.snd (hN i)).trans (Prod.snd_sum)
  refine (apply_functionalPairing hσ τ x.isDerivation₁ (v i).2 (v j).2).trans ?_
  rw [h, h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, infinityGram, Matrix.of_apply,
    mul_comm _ (N j _)]
  rfl

end SatakeTheory.CoarseFunctor
