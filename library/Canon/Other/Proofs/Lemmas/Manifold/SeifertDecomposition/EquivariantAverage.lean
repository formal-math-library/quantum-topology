import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.RotationDiscs
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Equivariant functions for a periodic map of a surface

For a periodic diffeomorphism `f` of order `m` the functions `G` with `G (f x) = ω⁻¹ G x`, where
`ω = exp (2πi / m)`, are obtained by averaging. The average of a function carried by a rotation
disc is read in that disc.

## Main definitions

* `Canon.orderRoot`, `Canon.IsEquivariantFunction`, `Canon.equivariantAverage`.

## Main results

* `Canon.IsRotationDisc.equivariantAverage_extend`;
* `Canon.exists_isRotationDisc_of_free`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2}

/-- The values of a function of the plane of compact support, carried to a disc and extended by
zero, form a smooth function. -/
theorem IsPositiveDiscChart.contMDiff_extend {φ : ℂ → S.carrier} (hφ : IsPositiveDiscChart S φ)
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.extend φ g 0) := by
  intro x
  by_cases hx : x ∈ φ '' tsupport g
  · have hr := image_subset_range _ _ hx
    refine ((hg.contMDiff.contMDiffAt).comp x
      ((hφ.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hφ.injective).contMDiffOn_invFun
        |>.contMDiffAt (hφ.isOpen_range.mem_nhds hr))).congr_of_eventuallyEq ?_
    filter_upwards [hφ.isOpen_range.mem_nhds hr] with y ⟨z, hz⟩
    rw [← hz, hφ.injective.extend_apply]
    exact congrArg g (Function.leftInverse_invFun hφ.injective z).symm
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(hc.isCompact.image hφ.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hx]
      with y hy
    by_cases hyr : ∃ z, φ z = y
    · obtain ⟨z, rfl⟩ := hyr
      rw [hφ.injective.extend_apply]
      exact image_eq_zero_of_notMem_tsupport fun hz => hy (mem_image_of_mem φ hz)
    · rw [Function.extend_apply' _ _ _ hyr]; rfl

variable {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}

/-- The translate of a positive disc by a power of a positive diffeomorphism is one. -/
theorem IsPositiveDiscChart.perm_pow (hf : IsOrientationPreserving S.orientation S.orientation f)
    {φ : ℂ → S.carrier} (hφ : IsPositiveDiscChart S φ) (j : ℕ) :
    IsPositiveDiscChart S (⇑((f.toEquiv : Equiv.Perm S.carrier) ^ j) ∘ φ) := by
  induction j with
  | zero => simpa using hφ
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, comp_assoc]
    refine ⟨f.toHomeomorph.isOpenEmbedding.comp ih.isOpenEmbedding,
      fun z => (ih.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := S.carrier)
        (f.isLocalDiffeomorph _), ?_⟩
    exact hf.comp ih.isOrientationPreserving (f.mdifferentiable (by simp))
      ((ih.contMDiff.comp
        Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff
          ).mdifferentiable (by simp))

/-- The standard primitive root of unity of the order of `f`. -/
def orderRoot (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / orderOf (f.toEquiv : Equiv.Perm S.carrier))

theorem orderRoot_ne_zero : orderRoot f ≠ 0 := Complex.exp_ne_zero _

theorem orderRoot_pow_order : orderRoot f ^ orderOf (f.toEquiv : Equiv.Perm S.carrier) = 1 := by
  rcases Nat.eq_zero_or_pos (orderOf (f.toEquiv : Equiv.Perm S.carrier)) with h | h
  · rw [h, pow_zero]
  · exact (Complex.isPrimitiveRoot_exp _ h.ne').pow_eq_one

/-- A smooth function turned back by `ω` when the point is moved by `f`. -/
structure IsEquivariantFunction (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) (G : S.carrier → ℂ) :
    Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ G
  apply_eq : ∀ x, G (f x) = (orderRoot f)⁻¹ * G x

theorem IsEquivariantFunction.pow_apply {G : S.carrier → ℂ} (hG : IsEquivariantFunction f G)
    (j : ℕ) (x : S.carrier) :
    G (((f.toEquiv : Equiv.Perm S.carrier) ^ j) x) = (orderRoot f)⁻¹ ^ j * G x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', mul_assoc, ← ih]
    exact hG.apply_eq _

theorem IsEquivariantFunction.add_smul {G H : S.carrier → ℂ} (hG : IsEquivariantFunction f G)
    (hH : IsEquivariantFunction f H) (a : ℂ) :
    IsEquivariantFunction f fun x => G x + a * H x :=
  ⟨hG.contMDiff.add ((contDiff_const.mul contDiff_id).contMDiff.comp hH.contMDiff), fun x => by
    simp [hG.apply_eq, hH.apply_eq]; ring⟩

/-- The equivariant average of a function over the powers of `f`. -/
def equivariantAverage (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) (h : S.carrier → ℂ)
    (x : S.carrier) : ℂ :=
  ∑ j ∈ Finset.range (orderOf (f.toEquiv : Equiv.Perm S.carrier)),
    orderRoot f ^ j * h (((f.toEquiv : Equiv.Perm S.carrier) ^ j) x)

theorem isEquivariantFunction_equivariantAverage {h : S.carrier → ℂ}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ h) : IsEquivariantFunction f (equivariantAverage f h) := by
  refine ⟨ContMDiff.sum fun j _ => (contDiff_const.mul contDiff_id).contMDiff.comp
    (hh.comp (contMDiff_toEquiv_pow (f := f) j)), fun x => ?_⟩
  set F : Equiv.Perm S.carrier := f.toEquiv
  set m := orderOf F
  let u : ℕ → ℂ := fun j => orderRoot f ^ j * h ((F ^ j) x)
  have hu : u m = u 0 := by simp [u, m, F, pow_orderOf_eq_one, orderRoot_pow_order]
  have hshift : ∑ j ∈ Finset.range m, u (j + 1) = ∑ j ∈ Finset.range m, u j := by
    have := (Finset.sum_range_succ u m).symm.trans (Finset.sum_range_succ' u m)
    rw [hu] at this
    exact add_right_cancel this.symm
  show ∑ j ∈ Finset.range m, orderRoot f ^ j * h ((F ^ j) (F x)) = _
  rw [show equivariantAverage f h x = ∑ j ∈ Finset.range m, u j from rfl, ← hshift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [u, pow_succ' (orderRoot f), ← mul_assoc, inv_mul_cancel₀ orderRoot_ne_zero, one_mul]
  rw [pow_succ, Equiv.Perm.mul_apply]

/-- The average of a function carried by a set vanishes off the orbits through that set. -/
theorem equivariantAverage_eq_zero {h : S.carrier → ℂ} {x : S.carrier}
    (hx : ∀ j : ℕ, h (((f.toEquiv : Equiv.Perm S.carrier) ^ j) x) = 0) :
    equivariantAverage f h x = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [hx, mul_zero]

namespace IsRotationDisc

variable {φ : ℂ → S.carrier} {p k : ℕ} {r : ℤ}

/-- In its disc the average of a function which is already equivariant for the rotation is `p`
times the function. -/
theorem equivariantAverage_extend (h : IsRotationDisc f φ p k r) {g : ℂ → ℂ}
    (hg : ∀ z, orderRoot f ^ k * g (Complex.exp (2 * Real.pi * Complex.I * r / p) * z) = g z)
    (z : ℂ) : equivariantAverage f (Function.extend φ g 0) (φ z) = p * g z := by
  set ρ := Complex.exp (2 * Real.pi * Complex.I * r / p)
  have hl : ∀ (l : ℕ) (w : ℂ), orderRoot f ^ (k * l) * g (ρ ^ l * w) = g w := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      intro w
      rw [Nat.mul_succ, pow_add, pow_succ, mul_assoc, mul_assoc, mul_left_comm,
        ih (ρ * w), hg]
  rw [equivariantAverage, ← h.mul_eq]
  refine (Finset.sum_subset (s₁ := (Finset.range p).image fun l => k * l)
    (fun j hj => ?_) fun j hj hnj => ?_).symm.trans ?_
  · obtain ⟨l, hl', rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hl') h.k_pos)
  · rw [Function.extend_apply', Pi.zero_apply, mul_zero]
    rintro ⟨w, hw⟩
    obtain ⟨l, rfl⟩ := h.dvd_of_apply_eq (z := z) hw.symm
    exact hnj (Finset.mem_image.2
      ⟨l, Finset.mem_range.2 (Nat.lt_of_mul_lt_mul_left (Finset.mem_range.1 hj)), rfl⟩)
  · rw [Finset.sum_image fun a _ b _ e => Nat.eq_of_mul_eq_mul_left h.k_pos e]
    simp only [h.apply_mul_eq, h.isPositiveDiscChart.injective.extend_apply]
    rw [Finset.sum_congr rfl fun l _ => hl l z]
    simp

/-- A rotation disc shrunk along the rays is one. -/
theorem comp_discSqueeze (h : IsRotationDisc f φ p k r) {ε : ℝ} (hε : 0 < ε) :
    IsRotationDisc f (φ ∘ discSqueeze ε) p k r where
  isPositiveDiscChart := h.isPositiveDiscChart.comp_discSqueeze hε
  k_pos := h.k_pos
  p_pos := h.p_pos
  mul_eq := h.mul_eq
  isCoprime := h.isCoprime
  apply_eq z := by
    rw [comp_apply, comp_apply, h.apply_eq]
    refine congrArg φ ?_
    have hn : ‖Complex.exp (2 * Real.pi * Complex.I * r / p)‖ = 1 := by
      simp [Complex.norm_exp, Complex.div_natCast_re]
    simp only [discSqueeze, rescaleRadius, norm_mul, hn, one_mul, Complex.real_smul]
    ring
  disjoint j hj hjk := (h.disjoint j hj hjk).mono
    (image_mono (range_comp_subset_range _ _)) (range_comp_subset_range _ _)

end IsRotationDisc

/-- A free point of a periodic map is the centre of small rotation discs of order one. -/
theorem exists_isRotationDisc_of_free (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier))
    {x : S.carrier}
    (hx : ∀ j, 0 < j → j < orderOf (f.toEquiv : Equiv.Perm S.carrier) →
      ((f.toEquiv : Equiv.Perm S.carrier) ^ j) x ≠ x)
    {O : Set S.carrier} (hO : O ∈ 𝓝 x) :
    ∃ c, IsRotationDisc f c 1 (orderOf (f.toEquiv : Equiv.Perm S.carrier)) 0 ∧ c 0 = x ∧
      range c ⊆ O := by
  set F : Equiv.Perm S.carrier := f.toEquiv
  set m := orderOf F
  have hsep : ∀ j : Fin m, (j : ℕ) ≠ 0 →
      ∀ᶠ N in (𝓝 x).smallSets, Disjoint (⇑(F ^ (j : ℕ)) '' N) N := fun j hj => by
    obtain ⟨A, B, hA, hB, hxA, hxB, hd⟩ :=
      t2_separation (hx j (Nat.pos_of_ne_zero hj) j.2)
    refine eventually_smallSets.2 ⟨⇑(F ^ (j : ℕ)) ⁻¹' A ∩ B, inter_mem
      ((contMDiff_toEquiv_pow (f := f) j).continuous.continuousAt.preimage_mem_nhds
        (hA.mem_nhds hxA))
      (hB.mem_nhds hxB), fun N hN => ?_⟩
    refine hd.mono ?_ fun y hy => (hN hy).2
    exact image_subset_iff.2 fun y hy => (hN hy).1
  have hall : ∀ᶠ N in (𝓝 x).smallSets, ∀ j : Fin m, (j : ℕ) ≠ 0 →
      Disjoint (⇑(F ^ (j : ℕ)) '' N) N :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 (hsep j)
  obtain ⟨N, hN, hd⟩ := eventually_smallSets.1 hall
  obtain ⟨c, hc, hc0, hcr⟩ := exists_isPositiveDiscChart S x (inter_mem hN hO)
  exact ⟨c, ⟨hc, hm, one_pos, mul_one m, isCoprime_one_right, fun z => by
      simp [F, m, pow_orderOf_eq_one], fun j hj hjm =>
        hd (range c) (hcr.trans inter_subset_left) ⟨j, hjm⟩ hj.ne'⟩, hc0,
    hcr.trans inter_subset_right⟩

end Canon

end
