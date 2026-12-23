import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.LaurentSeries

/-!
# Bands of Laurent vectors

The vectors of Laurent series of order at least `m` modulo those of order at least `m + L` are
given by finitely many coefficients.  An additive map of Laurent vectors that is linear over a map
of the coefficients and raises orders by `e` acts on these quotients by a matrix; the matrix of a
composite is the product.

## Main definitions and results

* `SatakeTheory.OneLabel.orderGE`: the vectors of order at least `m`.
* `SatakeTheory.OneLabel.band`: the coefficients.
* `SatakeTheory.OneLabel.IsFiltered`: the maps.
* `SatakeTheory.OneLabel.IsFiltered.band_apply`: they act by matrices.
-/

noncomputable section

universe u

open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {n n' n'' L : ℕ}

/-- The vectors of Laurent series of order at least `m`. -/
def orderGE (R : Type u) [CommRing R] (n : ℕ) (m : ℤ) : Submodule R (Fin n → R⸨X⸩) where
  carrier := {v | ∀ a, ∀ i < m, (v a).coeff i = 0}
  add_mem' hv hw a i hi := by simp [hv a i hi, hw a i hi]
  zero_mem' _ _ _ := rfl
  smul_mem' r v hv a i hi := by simp [hv a i hi]

theorem orderGE_anti {m m' : ℤ} (h : m ≤ m') : orderGE R n m' ≤ orderGE R n m :=
  fun _ hv a i hi => hv a i (hi.trans_le h)

variable (L) in
/-- The coefficients of degrees `m ≤ i < m + L`. -/
def band (m : ℤ) : (Fin n → R⸨X⸩) →ₗ[R] (ULift.{u} (Fin n × Fin L) → R) where
  toFun v p := (v p.down.1).coeff (p.down.2 + m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem band_apply (m : ℤ) (v : Fin n → R⸨X⸩) (p : ULift.{u} (Fin n × Fin L)) :
    band L m v p = (v p.down.1).coeff (p.down.2 + m) :=
  rfl

theorem band_eq_zero {m m' : ℤ} (h : m + L ≤ m') {v : Fin n → R⸨X⸩} (hv : v ∈ orderGE R n m') :
    band L m v = 0 :=
  funext fun p => hv _ _ (by have := p.down.2.2; omega)

variable (R) in
/-- The vector with one entry, a power of the variable. -/
def bandVec (m : ℤ) (p : ULift.{u} (Fin n × Fin L)) : Fin n → R⸨X⸩ :=
  Pi.single p.down.1 (HahnSeries.single (p.down.2 + m) 1)

theorem bandVec_mem (m : ℤ) (p : ULift.{u} (Fin n × Fin L)) : bandVec R m p ∈ orderGE R n m := by
  intro a i hi
  rw [bandVec, Pi.single_apply]
  split
  · exact HahnSeries.coeff_single_of_ne (by omega)
  · rfl

theorem band_bandVec (m : ℤ) (p : ULift.{u} (Fin n × Fin L)) :
    band L m (bandVec R m p) = Pi.single p 1 := by
  funext q
  rw [band_apply, bandVec, Pi.single_apply, Pi.single_apply]
  by_cases h : q = p
  · rw [h, if_pos rfl, if_pos rfl, HahnSeries.coeff_single_same]
  · rw [if_neg h]
    by_cases e : q.down.1 = p.down.1
    · rw [if_pos e]
      exact HahnSeries.coeff_single_of_ne fun e' =>
        h (ULift.ext _ _ (Prod.ext e (Fin.ext (by omega))))
    · rw [if_neg e]
      rfl

/-- A vector of order at least `m` differs from its part in the band by a vector of order at least
`m + L`. -/
theorem sub_sum_mem {m : ℤ} {v : Fin n → R⸨X⸩} (hv : v ∈ orderGE R n m) :
    v - ∑ p, band L m v p • bandVec R m p ∈ orderGE R n (m + L) := by
  set w := v - ∑ p, band L m v p • bandVec R m p with hw
  have h : w ∈ orderGE R n m :=
    sub_mem hv (sum_mem fun p _ => Submodule.smul_mem _ _ (bandVec_mem m p))
  have h' : band L m w = 0 := by
    rw [hw, map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, band_bandVec]
    exact pi_eq_sum_univ' _
  intro a i hi
  by_cases hm : i < m
  · exact h a i hm
  · have e := congr_fun h' ⟨a, ⟨(i - m).toNat, by omega⟩⟩
    rwa [band_apply, show (((i - m).toNat : ℕ) : ℤ) + m = i by omega] at e

/-- An additive map of Laurent vectors that is linear over a map of the coefficients and raises
orders by `e`. -/
structure IsFiltered (f : R →+* S) (e : ℤ) (φ : (Fin n → R⸨X⸩) → (Fin n' → S⸨X⸩)) : Prop where
  map_add (v w : Fin n → R⸨X⸩) : φ (v + w) = φ v + φ w
  map_smul (r : R) (v : Fin n → R⸨X⸩) : φ (r • v) = f r • φ v
  map_mem {m : ℤ} {v : Fin n → R⸨X⸩} (h : v ∈ orderGE R n m) : φ v ∈ orderGE S n' (m + e)

/-- The matrix of a map on bands. -/
def bandMatrix (L : ℕ) (m m' : ℤ) (φ : (Fin n → R⸨X⸩) → (Fin n' → S⸨X⸩)) :
    Matrix (ULift.{u} (Fin n × Fin L)) (ULift.{u} (Fin n' × Fin L)) S :=
  Matrix.of fun p => band L m' (φ (bandVec R m p))

namespace IsFiltered

variable {f : R →+* S} {g : S →+* T} {e e' : ℤ} {φ : (Fin n → R⸨X⸩) → (Fin n' → S⸨X⸩)}
  {ψ : (Fin n' → S⸨X⸩) → (Fin n'' → T⸨X⸩)}

theorem map_sum (hφ : IsFiltered f e φ) {ι : Type*} (s : Finset ι) (v : ι → Fin n → R⸨X⸩) :
    φ (∑ i ∈ s, v i) = ∑ i ∈ s, φ (v i) :=
  _root_.map_sum (AddMonoidHom.mk' φ hφ.map_add) v s

theorem comp (hψ : IsFiltered g e' ψ) (hφ : IsFiltered f e φ) :
    IsFiltered (g.comp f) (e + e') (ψ ∘ φ) where
  map_add v w := (congrArg ψ (hφ.map_add v w)).trans (hψ.map_add _ _)
  map_smul r v := (congrArg ψ (hφ.map_smul r v)).trans (hψ.map_smul _ _)
  map_mem h := by
    rw [← add_assoc]
    exact hψ.map_mem (hφ.map_mem h)

/-- **The map acts on bands by its matrix.** -/
theorem band_apply (hφ : IsFiltered f e φ) {m m' : ℤ} (hm : m' = m + e) {v : Fin n → R⸨X⸩}
    (hv : v ∈ orderGE R n m) :
    band L m' (φ v) = (f ∘ band L m v) ᵥ* bandMatrix L m m' φ := by
  have h := band_eq_zero (L := L) (m := m') (by omega) (hφ.map_mem (sub_sum_mem (L := L) hv))
  conv_lhs => rw [← sub_add_cancel v (∑ p, band L m v p • bandVec R m p)]
  rw [hφ.map_add, _root_.map_add, h, zero_add, hφ.map_sum, _root_.map_sum]
  simp only [hφ.map_smul, _root_.map_smul]
  funext q
  simp [Matrix.vecMul, dotProduct, bandMatrix]

/-- The matrix of a composite is the product. -/
theorem bandMatrix_comp (hψ : IsFiltered g e' ψ) (hφ : IsFiltered f e φ) {m m' m'' : ℤ}
    (hm : m' = m + e) (hm' : m'' = m' + e') :
    bandMatrix L m m'' (ψ ∘ φ) = (bandMatrix L m m' φ).map g * bandMatrix L m' m'' ψ :=
  Matrix.ext fun p q => congr_fun (hψ.band_apply hm'
    (hm ▸ hφ.map_mem (bandVec_mem (L := L) m p))) q

end IsFiltered

theorem bandMatrix_id (m : ℤ) : bandMatrix L m m (id : (Fin n → R⸨X⸩) → _) = 1 :=
  Matrix.ext fun p q => (congr_fun (band_bandVec m p) q).trans (by
    rw [Pi.single_apply, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl)

theorem coeff_mul_eq_zero {x y : R⸨X⸩} {m m' : ℤ} (hx : ∀ i < m, x.coeff i = 0)
    (hy : ∀ i < m', y.coeff i = 0) {i : ℤ} (hi : i < m + m') : (x * y).coeff i = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := (Finset.mem_antidiagonal.1 hp).2.2
  by_cases h' : p.1 < m
  · rw [hx _ h', zero_mul]
  · rw [hy _ (by omega), mul_zero]

theorem coeff_matrix_mul_eq_zero {G : Matrix (Fin n) (Fin n') R⸨X⸩}
    {G' : Matrix (Fin n') (Fin n'') R⸨X⸩} {m m' : ℤ} (hG : ∀ a b, ∀ i < m, (G a b).coeff i = 0)
    (hG' : ∀ a b, ∀ i < m', (G' a b).coeff i = 0) (a : Fin n) (b : Fin n'') {i : ℤ}
    (hi : i < m + m') : ((G * G') a b).coeff i = 0 := by
  rw [Matrix.mul_apply, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun c _ => coeff_mul_eq_zero (hG a c) (hG' c b) hi

/-- A matrix whose entries have order at least `e` raises orders by `e`. -/
theorem isFiltered_mulVec {G : Matrix (Fin n') (Fin n) R⸨X⸩} {e : ℤ}
    (h : ∀ a b, ∀ i < e, (G a b).coeff i = 0) : IsFiltered (RingHom.id R) e (G *ᵥ ·) where
  map_add := Matrix.mulVec_add G
  map_smul r v := funext fun a => by
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.smul_sum,
      ← HahnSeries.C_mul_eq_smul]
    exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
  map_mem {m v} hv a i hi := by
    rw [Matrix.mulVec, dotProduct, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun b _ => coeff_mul_eq_zero (h a b) (hv b) (by omega)

section Inverse

variable {N : ℕ} {G G' : Matrix (Fin n) (Fin n) R⸨X⸩}

/-- **The image of the power series in a band is a direct summand.** -/
theorem bandMatrix_mul_mul (hG : ∀ a b, ∀ i < -(N : ℤ), (G a b).coeff i = 0)
    (hG' : ∀ a b, ∀ i < -(N : ℤ), (G' a b).coeff i = 0) (h : G * G' = 1) (h' : G' * G = 1) :
    bandMatrix (2 * N) 0 (-N) (G *ᵥ ·) * bandMatrix (2 * N) (-N) 0 (G' *ᵥ ·) *
      bandMatrix (2 * N) 0 (-N) (G *ᵥ ·) = bandMatrix (2 * N) 0 (-N) (G *ᵥ ·) := by
  have hφ := isFiltered_mulVec hG
  have hψ := isFiltered_mulVec hG'
  refine Matrix.ext fun q p => ?_
  set v : Fin n → R⸨X⸩ := bandVec R (L := 2 * N) 0 q with hv
  set w : Fin n → R⸨X⸩ := ∑ p, band (2 * N) (-N) (G *ᵥ v) p • bandVec R (-N) p with hw
  have hm : G *ᵥ v ∈ orderGE R n (-N) := by
    have := hφ.map_mem (bandVec_mem (R := R) (L := 2 * N) 0 q)
    rwa [zero_add] at this
  have hr : G *ᵥ v - w ∈ orderGE R n N := by
    have := sub_sum_mem (L := 2 * N) hm
    rwa [show (-N : ℤ) + ((2 * N : ℕ) : ℤ) = N by push_cast; ring] at this
  have hu : G' *ᵥ w ∈ orderGE R n 0 := by
    have h0 := hψ.map_mem hr
    rw [add_neg_cancel] at h0
    have := sub_mem (bandVec_mem (R := R) (L := 2 * N) 0 q) h0
    rwa [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h', Matrix.one_mulVec, sub_sub_cancel] at this
  have e : (bandMatrix (2 * N) 0 (-N) (G *ᵥ ·) * bandMatrix (2 * N) (-N) 0 (G' *ᵥ ·)) q =
      band (2 * N) 0 (G' *ᵥ w) := by
    rw [hw, hψ.map_sum, map_sum]
    simp only [hψ.map_smul, map_smul]
    funext q'
    simp [Matrix.mul_apply, bandMatrix, hv]
  have e' := hφ.band_apply (L := 2 * N) (m' := -N) (zero_add _).symm hu
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at e'
  refine (congr_fun (congrArg (· ᵥ* bandMatrix (2 * N) 0 (-N) (G *ᵥ ·)) e) p).trans
    ((congr_fun e' p).symm.trans ?_)
  rw [hw, map_sum]
  simp [band_bandVec, Pi.single_apply, bandMatrix, hv]

end Inverse

end SatakeTheory.OneLabel
