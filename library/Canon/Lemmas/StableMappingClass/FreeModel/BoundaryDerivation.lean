/-
A derivation of a free group that vanishes on the surface relator vanishes.
-/
import Canon.Lemmas.Links3.GroupTheory.RightFoxDerivative
import Canon.Lemmas.Surface.SurfaceRelator
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Derivations that vanish on the surface relator

The free derivatives of the relator of a surface with one boundary circle generate the
augmentation ideal freely as a right ideal (Poincaré duality). In the form used here: a map
`d : F → ℤ[F]` with `d (u * v) = d u + u * d v` that kills the relator is zero.

## Main results

* `eq_zero_of_sum_single_sub_one_mul`: the elements `x - 1` for a free basis are independent over
  the group ring acting from the right.
* `eq_zero_of_map_surfaceRelator`: the statement on derivations.
-/

namespace StableMappingClass.FreeModel

open Surface MonoidAlgebra

noncomputable section

variable {α : Type*}

/-- The elements `x - 1` for the generators `x` are independent over the group ring acting from
the right: the right Fox derivative with respect to a generator reads off its coefficient. -/
theorem eq_zero_of_sum_of_sub_one_mul [Fintype α] {c : α → MonoidAlgebra ℤ (FreeGroup α)}
    (h : ∑ x, (single (FreeGroup.of x) 1 - 1) * c x = 0) (i : α) : c i = 0 := by
  classical
  have hone : Published3.rightFoxDerivative i (1 : MonoidAlgebra ℤ (FreeGroup α)) = 0 := by
    have h1 := Published3.rightFoxDerivative_of_mul i (1 : FreeGroup α) 1
    rwa [mul_one, map_one, mul_one, left_eq_add] at h1
  have key : ∀ x, Published3.rightFoxDerivative i ((single (FreeGroup.of x) 1 - 1) * c x) =
      if x = i then c x else 0 := fun x => by
    rw [← of_apply, Published3.rightFoxDerivative_mul, map_sub, hone, sub_zero,
      Published3.rightFoxDerivative_of_of, FreeGroup.sum_coeff_sub, FreeGroup.sum_coeff_of,
      FreeGroup.sum_coeff_one, sub_self, zero_smul, add_zero, ite_mul, one_mul, zero_mul]
  simpa [key] using congrArg (Published3.rightFoxDerivative i) h

/-- The elements `x - 1` for a free basis are independent over the group ring acting from the
right. -/
theorem eq_zero_of_sum_single_sub_one_mul [Fintype α] (e : α → FreeGroup α)
    (he : Function.Bijective (FreeGroup.lift e)) {c : α → MonoidAlgebra ℤ (FreeGroup α)}
    (h : ∑ x, (single (e x) 1 - 1) * c x = 0) (i : α) : c i = 0 := by
  let ψ := MulEquiv.ofBijective (FreeGroup.lift e) he
  let Φ := MonoidAlgebra.mapDomainRingEquiv ℤ ψ.symm
  have hΦ : ∀ x, Φ (single (e x) (1 : ℤ)) = single (FreeGroup.of x) 1 := fun x => by
    have : ψ.symm (e x) = FreeGroup.of x := by
      rw [MulEquiv.symm_apply_eq]
      simp [ψ]
    simp [Φ, this]
  have h' := congrArg Φ h
  simp only [map_sum, map_mul, map_sub, map_one, map_zero, hΦ] at h'
  exact Φ.injective ((eq_zero_of_sum_of_sub_one_mul h' i).trans (map_zero Φ).symm)

variable {g : ℕ}

/-- The product of the commutators of the first `k` handles. -/
def handlePrefix (g : ℕ) (k : Fin (g + 1)) : FreeGroup (Fin g ⊕ Fin g) :=
  Fin.partialProd (fun i : Fin g => FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
    (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹) k

/-- The conjugate `a b a⁻¹` inside one handle. -/
def handleLoop (k : Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.of (Sum.inl k) * FreeGroup.of (Sum.inr k) * (FreeGroup.of (Sum.inl k))⁻¹

/-- A basis adapted to the free derivatives of the relator. -/
def dualBasis : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) :=
  Sum.elim
    (fun k => handlePrefix g k.castSucc * handleLoop k * FreeGroup.of (Sum.inl k) *
      (handleLoop k)⁻¹ * (handlePrefix g k.castSucc)⁻¹)
    (fun k => handlePrefix g k.castSucc * handleLoop k * (handlePrefix g k.castSucc)⁻¹)

/-- The adapted elements form a basis. -/
theorem bijective_lift_dualBasis : Function.Bijective (FreeGroup.lift (dualBasis (g := g))) := by
  have hs : Function.Surjective (FreeGroup.lift (dualBasis (g := g))) := by
    set H := (FreeGroup.lift (dualBasis (g := g))).range
    have hmem : ∀ x, dualBasis x ∈ H := fun x => ⟨FreeGroup.of x, by simp⟩
    have hgen : ∀ k : Fin g, handlePrefix g k.castSucc ∈ H →
        FreeGroup.of (Sum.inl k) ∈ H ∧ FreeGroup.of (Sum.inr k) ∈ H := by
      intro k hP
      have hu : handleLoop k ∈ H := by
        have := H.mul_mem (H.mul_mem (H.inv_mem hP) (hmem (Sum.inr k))) hP
        simpa [dualBasis, mul_assoc] using this
      have ha : FreeGroup.of (Sum.inl k) ∈ H := by
        have := H.mul_mem (H.mul_mem (H.inv_mem (H.mul_mem hP hu)) (hmem (Sum.inl k)))
          (H.mul_mem hP hu)
        simpa [dualBasis, mul_assoc] using this
      refine ⟨ha, ?_⟩
      have := H.mul_mem (H.mul_mem (H.inv_mem ha) hu) ha
      simpa [handleLoop, mul_assoc] using this
    have hP : ∀ k : Fin (g + 1), handlePrefix g k ∈ H := by
      intro k
      induction k using Fin.induction with
      | zero => simp [handlePrefix, H.one_mem]
      | succ k ih =>
        obtain ⟨ha, hb⟩ := hgen k ih
        rw [handlePrefix, Fin.partialProd_succ]
        exact H.mul_mem ih
          (H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb))
    refine MonoidHom.range_eq_top.1 (top_le_iff.1 ?_)
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨k | k, rfl⟩
    exacts [(hgen k (hP _)).1, (hgen k (hP _)).2]
  exact ⟨FreeGroup.injective_of_surjective_endomorphism hs, hs⟩

/-- A derivation is determined by its values on the factors of a product. -/
theorem deriv_prod_ofFn {G : Type*} [Group G] (d : G → MonoidAlgebra ℤ G)
    (hd : ∀ u v, d (u * v) = d u + single u 1 * d v) : ∀ {n : ℕ} (f : Fin n → G),
      d (List.ofFn f).prod = ∑ k, single (Fin.partialProd f k.castSucc) 1 * d (f k) := by
  intro n
  induction n with
  | zero =>
    intro f
    have := hd 1 1
    simp [← MonoidAlgebra.one_def] at this
    simpa using this
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, hd, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp [← mul_assoc, Fin.partialProd_succ', Fin.tail_def, ← MonoidAlgebra.one_def]

/-- A derivation of the free group of rank `2 g` that vanishes on the relator of the surface of
genus `g` vanishes. -/
theorem eq_zero_of_map_surfaceRelator
    (d : FreeGroup (Fin g ⊕ Fin g) → MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)))
    (hd : ∀ u v, d (u * v) = d u + single u 1 * d v) (hζ : d (surfaceRelator g) = 0)
    (w : FreeGroup (Fin g ⊕ Fin g)) : d w = 0 := by
  have h1 : d 1 = 0 := by
    have := hd 1 1
    simpa [← MonoidAlgebra.one_def] using this
  have hinv : ∀ u, d u⁻¹ = -(single u⁻¹ 1 * d u) := fun u => by
    have := hd u⁻¹ u
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  let c : Fin g ⊕ Fin g → MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) :=
    Sum.elim
      (fun k => single (handlePrefix g k.castSucc * handleLoop k * (FreeGroup.of (Sum.inr k))⁻¹) 1 *
        d (FreeGroup.of (Sum.inr k)))
      (fun k => -(single (handlePrefix g k.castSucc) 1 * d (FreeGroup.of (Sum.inl k))))
  have hsum : ∑ x, (single (dualBasis x) 1 - 1) * c x = 0 := by
    rw [← hζ, surfaceRelator, deriv_prod_ofFn d hd, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, Sum.elim_inl, Sum.elim_inr, dualBasis, hd, hinv, sub_mul,
      mul_add, mul_neg, ← mul_assoc, single_mul_single, mul_one, one_mul]
    simp only [handleLoop, handlePrefix, mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left,
      inv_mul_cancel, mul_inv_cancel, mul_one]
    abel
  have hc := eq_zero_of_sum_single_sub_one_mul dualBasis bijective_lift_dualBasis hsum
  have hcancel : ∀ (v : FreeGroup (Fin g ⊕ Fin g)) x, single v (1 : ℤ) * x = 0 → x = 0 := by
    intro v x hx
    have := congrArg (single v⁻¹ (1 : ℤ) * ·) hx
    simpa [← mul_assoc, ← MonoidAlgebra.one_def] using this
  induction w using FreeGroup.induction_on with
  | C1 => exact h1
  | of x =>
    rcases x with k | k
    · exact hcancel _ _ (neg_eq_zero.1 (hc (Sum.inr k)))
    · exact hcancel _ _ (hc (Sum.inl k))
  | inv_of x ih =>
    change d (FreeGroup.of x)⁻¹ = 0
    rw [hinv, ih, mul_zero, neg_zero]
  | mul u v hu hv => rw [hd, hu, hv, mul_zero, add_zero]

end

end StableMappingClass.FreeModel
