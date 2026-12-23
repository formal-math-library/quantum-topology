/-
The models of the ends of the pieces and their automorphisms.
-/
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Models of ends

The group of a toral end is modelled on `ℤ²`, that of an annular end on the product of `ℤ` and the
infinite dihedral group, whose marked elements are the central generator and the reflections
`sr 0`, `sr 1`.  An automorphism of a model is one matrix: any invertible one at a toral end and,
up to an inner automorphism, a diagonal one of signs at an annular end, the second sign saying
whether the pair of reflections is kept or exchanged.

## Main definitions

* `LowDimensionalTopology.GraphSystems.torusMap`, `LowDimensionalTopology.GraphSystems.annulusMap`.

## Main results

* `LowDimensionalTopology.GraphSystems.existsUnique_torusMap`.
* `LowDimensionalTopology.GraphSystems.exists_annulusMap`, `LowDimensionalTopology.GraphSystems.annulusMap_unique`.

This file contains lemmas and auxiliary definitions only.
-/

open Matrix DihedralGroup

namespace LowDimensionalTopology.GraphSystems

/-- The model of a toral end. -/
abbrev TorusEnd : Type := Multiplicative (Fin 2 → ℤ)

/-- The model of an annular end. -/
abbrev AnnulusEnd : Type := Multiplicative ℤ × DihedralGroup 0

/-- The endomorphism of the toral model with the given matrix. -/
def torusMap (M : Matrix (Fin 2) (Fin 2) ℤ) : TorusEnd →* TorusEnd :=
  AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom

/-- The value of a toral map. -/
theorem torusMap_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (x : TorusEnd) :
    torusMap M x = Multiplicative.ofAdd (M *ᵥ x.toAdd) := rfl

/-- Toral maps compose as matrices multiply. -/
theorem torusMap_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    torusMap (M * N) = (torusMap M).comp (torusMap N) :=
  MonoidHom.ext fun x => by simp [torusMap_apply]

/-- The matrix one gives the identity. -/
theorem torusMap_one : torusMap 1 = MonoidHom.id TorusEnd :=
  MonoidHom.ext fun x => by simp [torusMap_apply]

/-- **An endomorphism of the toral model is one matrix.** -/
theorem existsUnique_torusMap (θ : TorusEnd →* TorusEnd) : ∃! M, θ = torusMap M := by
  let f : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) := AddMonoidHom.toMultiplicative.symm θ
  have hf : ∀ x : TorusEnd, θ x = Multiplicative.ofAdd (f x.toAdd) := fun _ => rfl
  have hM : ∀ v, LinearMap.toMatrix' f.toIntLinearMap *ᵥ v = f v := fun v => by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨LinearMap.toMatrix' f.toIntLinearMap,
    MonoidHom.ext fun x => by rw [torusMap_apply, hM, ← hf], fun M hθ => ?_⟩
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [hM]
  exact (congrArg Multiplicative.toAdd
    (DFunLike.congr_fun hθ (Multiplicative.ofAdd (Pi.single i 1)))).symm

/-- A toral map is bijective exactly when its determinant is a unit. -/
theorem bijective_torusMap_iff (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Function.Bijective (torusMap M) ↔ IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨N, hN, -⟩ := existsUnique_torusMap (MulEquiv.ofBijective _ h).symm.toMonoidHom
    refine ⟨⟨M, N, (existsUnique_torusMap (MonoidHom.id _)).unique ?_ torusMap_one.symm,
      (existsUnique_torusMap (MonoidHom.id _)).unique ?_ torusMap_one.symm⟩, rfl⟩
    all_goals rw [torusMap_mul, ← hN]; refine MonoidHom.ext fun x => ?_
    · exact ((MulEquiv.ofBijective _ h).apply_symm_apply x).symm
    · exact ((MulEquiv.ofBijective _ h).symm_apply_apply x).symm
  · obtain ⟨u, rfl⟩ := h
    exact Function.bijective_iff_has_inverse.2 ⟨torusMap ↑u⁻¹,
      fun x => by rw [← MonoidHom.comp_apply, ← torusMap_mul, u.inv_mul, torusMap_one]; rfl,
      fun x => by rw [← MonoidHom.comp_apply, ← torusMap_mul, u.mul_inv, torusMap_one]; rfl⟩

/-- The automorphism of the infinite dihedral group that keeps or exchanges the pair of
reflections. -/
def pairMap (d : ℤˣ) : DihedralGroup 0 →* DihedralGroup 0 where
  toFun
    | r i => r (if d = 1 then i else -i)
    | sr i => sr (if d = 1 then i else 1 - i)
  map_one' := congrArg r (by simp)
  map_mul' := by
    rintro (i | i) (j | j) <;> rcases Int.units_eq_one_or d with rfl | rfl <;> simp <;> ring

/-- The automorphism of the annular model with the given signs. -/
def annulusMap (s d : ℤˣ) : AnnulusEnd →* AnnulusEnd :=
  (zpowGroupHom (s : ℤ)).prodMap (pairMap d)

/-- The value of an annular map. -/
theorem annulusMap_apply (s d : ℤˣ) (x : AnnulusEnd) :
    annulusMap s d x = (x.1 ^ (s : ℤ), pairMap d x.2) := rfl

/-- Annular maps compose as signs multiply. -/
theorem annulusMap_mul (s d s' d' : ℤˣ) :
    annulusMap (s * s') (d * d') = (annulusMap s d).comp (annulusMap s' d') := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, annulusMap_apply, annulusMap_apply, annulusMap_apply]
  refine Prod.ext (by rw [Units.val_mul, ← _root_.zpow_mul, mul_comm]) ?_
  obtain ⟨-, y⟩ := x
  rcases Int.units_eq_one_or d with rfl | rfl <;> rcases Int.units_eq_one_or d' with rfl | rfl <;>
    rcases y with i | i <;> simp [pairMap]

/-- The signs one give the identity. -/
theorem annulusMap_one : annulusMap 1 1 = MonoidHom.id AnnulusEnd := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨t, i | i⟩ := x <;> simp [annulusMap_apply, pairMap]

/-- Annular maps are bijective. -/
theorem bijective_annulusMap (s d : ℤˣ) : Function.Bijective (annulusMap s d) :=
  Function.bijective_iff_has_inverse.2 ⟨annulusMap s d,
    fun x => by rw [← MonoidHom.comp_apply, ← annulusMap_mul, Int.units_mul_self,
      Int.units_mul_self, annulusMap_one]; rfl,
    fun x => by rw [← MonoidHom.comp_apply, ← annulusMap_mul, Int.units_mul_self,
      Int.units_mul_self, annulusMap_one]; rfl⟩

/-- A homomorphism of the annular model is known on the centre and the reflections. -/
theorem annulusEnd_hom_ext {G : Type*} [Group G] {f g : AnnulusEnd →* G}
    (hc : ∀ t, f (t, 1) = g (t, 1)) (hr : ∀ i, f (1, sr i) = g (1, sr i)) : f = g := by
  refine MonoidHom.ext fun ⟨t, y⟩ => ?_
  rw [show ((t, y) : AnnulusEnd) = (t, 1) * (1, y) by simp, map_mul, map_mul, hc]
  congr 1
  rcases y with i | i
  · rw [show ((1, r i) : AnnulusEnd) = (1, sr 0) * (1, sr i) by simp, map_mul, map_mul, hr, hr]
  · exact hr i

/-- **An automorphism of the annular model is, up to an inner one, two signs.** -/
theorem exists_annulusMap (θ : AnnulusEnd ≃* AnnulusEnd) :
    ∃ (s d : ℤˣ) (x : AnnulusEnd), ∀ y, θ y = x * annulusMap s d y * x⁻¹ := by
  have hcentre : ∀ y : AnnulusEnd, (∀ z, z * y = y * z) → y.2 = 1 := by
    rintro ⟨t, i | i⟩ hy
    · have h := (Prod.ext_iff.1 (hy (1, sr 0))).2
      simp only [Prod.mk_mul_mk, sr_mul_r, r_mul_sr, DihedralGroup.sr.injEq] at h
      show r i = 1
      rw [show (i : ℤ) = 0 by simp only [ZMod] at *; omega]
      rfl
    · have h := (Prod.ext_iff.1 (hy (1, r 1))).2
      simp only [Prod.mk_mul_mk, sr_mul_r, r_mul_sr, DihedralGroup.sr.injEq] at h
      exact absurd h (by simp only [ZMod] at *; omega)
  -- the centre
  let k : ℤ := (θ (Multiplicative.ofAdd 1, 1)).1.toAdd
  have hcen : ∀ φ : AnnulusEnd ≃* AnnulusEnd, ∀ t : Multiplicative ℤ,
      φ (t, 1) = ((φ (Multiplicative.ofAdd 1, 1)).1 ^ t.toAdd, 1) := fun φ t => by
    have h1 : φ (Multiplicative.ofAdd 1, 1) = ((φ (Multiplicative.ofAdd 1, 1)).1, 1) :=
      Prod.ext rfl (hcentre _ fun z => by
        obtain ⟨z, rfl⟩ := φ.surjective z
        rw [← map_mul, ← map_mul]
        congr 1
        exact Prod.ext (mul_comm _ _) (by simp))
    rw [show ((t, 1) : AnnulusEnd) = (Multiplicative.ofAdd 1, 1) ^ t.toAdd by
      ext <;> simp [← ofAdd_zsmul], map_zpow, h1]
    simp
  have hk : IsUnit k := by
    refine isUnit_of_dvd_one (Dvd.intro (θ.symm (Multiplicative.ofAdd 1, 1)).1.toAdd ?_)
    have h := θ.apply_symm_apply (Multiplicative.ofAdd 1, 1)
    rw [hcen θ.symm, hcen θ, Prod.ext_iff] at h
    have h' := congrArg Multiplicative.toAdd h.1
    rw [toAdd_zpow] at h'
    simpa [k, mul_comm] using h'
  -- the reflections
  have href : ∀ i, ∃ a, θ (1, sr i) = (1, sr a) := fun i => by
    have h1 : θ (1, sr i) * θ (1, sr i) = 1 := by
      rw [← map_mul]
      simp [← Prod.one_eq_mk]
    rcases hy : θ (1, sr i) with ⟨t, j | j⟩
    · rw [hy] at h1
      simp only [Prod.mk_mul_mk, r_mul_r, Prod.ext_iff, Prod.fst_one, Prod.snd_one] at h1
      rw [one_def, DihedralGroup.r.injEq] at h1
      have ht : t = 1 := by
        have := congrArg Multiplicative.toAdd h1.1
        simp only [toAdd_mul, toAdd_one] at this
        exact Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
      have hj : j = 0 := by
        have := h1.2
        simp only [ZMod] at *
        omega
      have := θ.injective (hy.trans (by rw [ht, hj, r_zero, ← Prod.one_eq_mk, map_one]) :
        θ (1, sr i) = θ 1)
      exact nomatch (congrArg Prod.snd this : (sr i : DihedralGroup 0) = r 0)
    · rw [hy] at h1
      have ht : t = 1 := by
        have := congrArg (fun p : AnnulusEnd => p.1.toAdd) h1
        simp only [Prod.mk_mul_mk, toAdd_mul, Prod.fst_one, toAdd_one] at this
        exact Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
      exact ⟨j, by rw [ht]⟩
  choose a ha using href
  set δ : ZMod 0 := a 1 - a 0 with hδ
  have hr1 : θ (1, r 1) = (1, r δ) := by
    rw [show ((1, r 1) : AnnulusEnd) = (1, sr 0) * (1, sr 1) by simp, map_mul, ha, ha]
    simp [hδ]
  have hrot : ∀ i : ZMod 0, θ (1, r i) = (1, r (δ * i)) := fun i => by
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
    rw [show ((1, r (Int.cast i)) : AnnulusEnd) = (1, r 1) ^ i by simp, map_zpow, hr1]
    simp
  have hrefl : ∀ i : ZMod 0, θ (1, sr i) = (1, sr (a 0 + δ * i)) := fun i => by
    rw [show ((1, sr i) : AnnulusEnd) = (1, sr 0) * (1, r i) by simp, map_mul, ha, hrot]
    simp
  have hunit : IsUnit δ := by
    obtain ⟨⟨t, y⟩, hy⟩ := θ.surjective (1, r 1)
    rw [show ((t, y) : AnnulusEnd) = (t, 1) * (1, y) by simp, map_mul, hcen] at hy
    rcases y with i | i
    · rw [hrot] at hy
      exact isUnit_of_dvd_one ⟨i, by simpa using (Prod.ext_iff.1 hy).2.symm⟩
    · rw [hrefl] at hy
      simp at hy
  obtain ⟨s, hs⟩ := hk
  obtain ⟨n, hn⟩ : ∃ n : ZMod 0, a 0 = 2 * n ∨ a 0 = 2 * n + 1 := Int.even_or_odd' (a 0)
  have hδ1 : δ = 1 ∨ δ = -1 := Int.isUnit_eq_one_or hunit
  -- conjugation by a rotation or a reflection
  obtain ⟨d, x, hx⟩ : ∃ (d : ℤˣ) (x : DihedralGroup 0),
      ∀ i : ZMod 0, x * pairMap d (sr i) * x⁻¹ = sr (a 0 + δ * i) := by
    rcases hn with hn | hn <;> rcases hδ1 with h | h
    · exact ⟨1, r (-n), fun i => by simp [pairMap, hn, h]; ring⟩
    · exact ⟨1, sr n, fun i => by simp [pairMap, hn, h]; ring⟩
    · exact ⟨-1, sr (n + 1), fun i => by simp [pairMap, hn, h]; ring⟩
    · exact ⟨-1, r (-n), fun i => by simp [pairMap, hn, h]; ring⟩
  refine ⟨s, d, (1, x), fun y => ?_⟩
  suffices h : θ.toMonoidHom = (MulAut.conj (1, x)).toMonoidHom.comp (annulusMap s d) from
    DFunLike.congr_fun h y
  refine annulusEnd_hom_ext (fun t => ?_) fun i => ?_
  · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MonoidHom.coe_comp,
      Function.comp_apply, MulAut.conj_apply, annulusMap_apply, hcen θ t, map_one]
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_mul, Prod.fst_inv, one_mul, inv_one, mul_one]
    refine Multiplicative.toAdd.injective ?_
    simp [hs, k, mul_comm]
  · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MonoidHom.coe_comp,
      Function.comp_apply, MulAut.conj_apply, annulusMap_apply, hrefl, Prod.mk_mul_mk,
      Prod.inv_mk, hx]
    simp

/-- **The signs of an automorphism are unique.** -/
theorem annulusMap_unique {s d s' d' : ℤˣ} {x : AnnulusEnd}
    (h : ∀ y, x * annulusMap s d y * x⁻¹ = annulusMap s' d' y) : s = s' ∧ d = d' := by
  have h1 := congrArg Prod.fst (h (Multiplicative.ofAdd 1, 1))
  have h2 := congrArg Prod.snd (h (1, sr 0))
  simp only [annulusMap_apply, Prod.fst_mul, Prod.fst_inv, mul_inv_cancel_comm] at h1
  refine ⟨Units.ext (by simpa using congrArg Multiplicative.toAdd h1), ?_⟩
  simp only [annulusMap_apply, Prod.snd_mul, Prod.snd_inv] at h2
  rcases Int.units_eq_one_or d with rfl | rfl <;> rcases Int.units_eq_one_or d' with rfl | rfl <;>
    first
      | rfl
      | (exfalso; rcases hx : x.2 with i | i <;> simp [hx, pairMap] at h2 <;>
          simp only [ZMod] at * <;> omega)

end LowDimensionalTopology.GraphSystems
