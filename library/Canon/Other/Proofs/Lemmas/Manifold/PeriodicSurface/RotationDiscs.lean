import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.Linearisation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Separation.Hausdorff

/-!
# Existence of rotation discs

For a periodic, orientation-preserving diffeomorphism `f` of a connected closed oriented surface,
a power of `f` which is the identity near one point is the identity. Hence the stabiliser of a
point acts near it as a primitive rotation, only finitely many points have a nontrivial
stabiliser, and the orbits of these have disjoint rotation discs.

## Main results

* `Canon.exists_isRotationDisc`: a small rotation disc at any point;
* `Canon.nonempty_rotationDiscs`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2} {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}

/-- The powers of a diffeomorphism, as functions. -/
theorem coe_toEquiv_pow (j : ℕ) : ⇑(f.toEquiv ^ j) = f^[j] := Equiv.Perm.coe_pow f.toEquiv j

theorem contMDiff_toEquiv_pow (j : ℕ) : ContMDiff (𝓡 2) (𝓡 2) ∞ ⇑(f.toEquiv ^ j) := by
  rw [coe_toEquiv_pow]
  exact f.contMDiff.iterate j

theorem isLocalDiffeomorph_toEquiv_pow (j : ℕ) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ⇑(f.toEquiv ^ j) := by
  induction j with
  | zero => exact (Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph
  | succ j ih =>
    intro x
    rw [pow_succ', Equiv.Perm.coe_mul]
    exact (ih x).comp (K := 𝓡 2) (P := S.carrier) (f.isLocalDiffeomorph _)

theorem isOrientationPreserving_toEquiv_pow
    (hf : IsOrientationPreserving S.orientation S.orientation f) (j : ℕ) :
    IsOrientationPreserving S.orientation S.orientation ⇑(f.toEquiv ^ j) := by
  rw [coe_toEquiv_pow]
  induction j with
  | zero => exact isOrientationPreserving_id _
  | succ j ih =>
    rw [iterate_succ']
    exact hf.comp ih (f.contMDiff.mdifferentiable (by simp))
      ((f.contMDiff.iterate j).mdifferentiable (by simp))

/-- A factor which fixes all numbers near one of them is one. -/
theorem eq_one_of_eventually_mul_eq {z ζ : ℂ} (h : ∀ᶠ w in 𝓝 z, ζ * w = w) : ζ = 1 := by
  by_contra hζ
  have h0 : ∀ᶠ w in 𝓝 z, w = (0 : ℂ) :=
    h.mono fun w hw => by_contra fun hw0 => hζ ((mul_eq_right₀ hw0).1 hw)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  have h1 : z = 0 := hball (Metric.mem_ball_self hε)
  have h2 : z + (ε / 2 : ℝ) = 0 := hball (by simpa [h1, abs_of_pos hε] using half_lt_self hε)
  simp [h1] at h2
  linarith

/-- A power of a periodic map which is the identity near a point is the identity. -/
theorem pow_eq_one_of_eventually [ConnectedSpace S.carrier]
    (hf : IsOrientationPreserving S.orientation S.orientation f) (hF : IsOfFinOrder f.toEquiv)
    {j : ℕ}
    {x : S.carrier} (hx : ∀ᶠ y in 𝓝 x, (f.toEquiv ^ j) y = y) : f.toEquiv ^ j = 1 := by
  set A := {x : S.carrier | ∀ᶠ y in 𝓝 x, (f.toEquiv ^ j) y = y}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  suffices hA' : IsClosed A by
    have hu := IsClopen.eq_univ ⟨hA', hA⟩ ⟨x, hx⟩
    exact Equiv.ext fun y => (show y ∈ A from hu ▸ mem_univ y).self_of_nhds
  refine closure_subset_iff_isClosed.1 fun y hy => ?_
  have hfix : (f.toEquiv ^ j) y = y :=
    closure_minimal (fun z hz => hz.self_of_nhds)
      (isClosed_eq (contMDiff_toEquiv_pow j).continuous continuous_id) hy
  have hper : (⇑(f.toEquiv ^ j))^[orderOf f.toEquiv] = id := by
    rw [← Equiv.Perm.coe_pow, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow,
      Equiv.Perm.coe_one]
  obtain ⟨φ, ζ, hφ, hφ0, -, -, hrot⟩ := exists_isPositiveDiscChart_rotation
    (contMDiff_toEquiv_pow j) (orderOf_pos_iff.2 hF) hper hfix
    (isOrientationPreserving_toEquiv_pow hf j y) (univ_mem' fun _ => trivial)
  have hopen := hφ.isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨z, rfl⟩, hzA⟩ :=
    mem_closure_iff.1 hy (range φ) hopen (hφ0 ▸ mem_range_self 0)
  have hζ : ζ = 1 := eq_one_of_eventually_mul_eq (z := z) <| by
    filter_upwards [hφ.isOpenEmbedding.continuous.continuousAt.eventually hzA] with w hw
    exact hφ.isOpenEmbedding.injective ((hrot w).symm.trans hw)
  refine mem_of_superset (hopen.mem_nhds (hφ0 ▸ mem_range_self 0)) ?_
  rintro - ⟨w, rfl⟩
  exact (hrot w).trans (by rw [hζ, one_mul])

/-- Around every point there are arbitrarily small rotation discs. -/
theorem exists_isRotationDisc [ConnectedSpace S.carrier]
    (hf : IsOrientationPreserving S.orientation S.orientation f) (hF : IsOfFinOrder f.toEquiv)
    (x : S.carrier) {O : Set S.carrier} (hO : O ∈ 𝓝 x) :
    ∃ (φ : ℂ → S.carrier) (p k : ℕ) (r : ℤ), IsRotationDisc f φ p k r ∧ φ 0 = x ∧
      range φ ⊆ O ∧ (f.toEquiv ^ k) x = x ∧ ∀ j, 0 < j → j < k → (f.toEquiv ^ j) x ≠ x := by
  have hm : 0 < orderOf f.toEquiv := orderOf_pos_iff.2 hF
  have hex : ∃ k, 0 < k ∧ (f.toEquiv ^ k) x = x := ⟨_, hm, by simp [pow_orderOf_eq_one]⟩
  classical
  set k := Nat.find hex with hk
  obtain ⟨hk0, hkx⟩ := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < k → (f.toEquiv ^ j) x ≠ x := fun j hj hjk h =>
    Nat.find_min hex hjk ⟨hj, h⟩
  have hmul : ∀ i, (f.toEquiv ^ (k * i)) x = x := fun i => by
    rw [pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hkx i
  have hdvd : k ∣ orderOf f.toEquiv := by
    refine Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos fun h => hmin _ h (Nat.mod_lt _ hk0) ?_)
    have h' : (f.toEquiv ^ (orderOf f.toEquiv % k + k * (orderOf f.toEquiv / k))) x = x := by
      rw [Nat.mod_add_div, pow_orderOf_eq_one]; rfl
    rwa [pow_add, Equiv.Perm.mul_apply, hmul] at h'
  obtain ⟨p, hp⟩ := hdvd
  have hp0 : 0 < p := Nat.pos_of_mul_pos_left (hp ▸ hm : 0 < k * p)
  -- a neighbourhood disjoint from its lower translates
  have hsep : ∀ j, ∃ V ∈ 𝓝 x, 0 < j → j < k → Disjoint (⇑(f.toEquiv ^ j) '' V) V := by
    intro j
    by_cases hj : 0 < j ∧ j < k
    · obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation (hmin j hj.1 hj.2)
      refine ⟨V ∩ ⇑(f.toEquiv ^ j) ⁻¹' U, inter_mem (hV.mem_nhds hxV)
        ((contMDiff_toEquiv_pow j).continuous.continuousAt.preimage_mem_nhds
          (hU.mem_nhds hxU)), fun _ _ => ?_⟩
      exact hUV.mono (image_subset_iff.2 inter_subset_right) inter_subset_left
    · exact ⟨univ, univ_mem, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hj⟩
  choose V hV hVd using hsep
  have hper : (⇑(f.toEquiv ^ k))^[p] = id := by
    rw [← Equiv.Perm.coe_pow, ← pow_mul, ← hp, pow_orderOf_eq_one, Equiv.Perm.coe_one]
  obtain ⟨φ, ζ, hφ, hφ0, hφO, hζp, hrot⟩ := exists_isPositiveDiscChart_rotation
    (contMDiff_toEquiv_pow k) hp0 hper hkx (isOrientationPreserving_toEquiv_pow hf k x)
    (inter_mem hO ((biInter_finset_mem (Finset.range k)).2 fun j _ => hV j))
  have hpow : ∀ (i : ℕ) z, (f.toEquiv ^ (k * i)) (φ z) = φ (ζ ^ i * z) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro z
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hrot, ih, pow_succ, mul_assoc]
  have hprim : IsPrimitiveRoot ζ p := by
    refine IsPrimitiveRoot.iff hp0 |>.2 ⟨hζp, fun i hi hip hζi => ?_⟩
    have h1 : f.toEquiv ^ (k * i) = 1 := pow_eq_one_of_eventually hf hF
      (mem_of_superset (hφ.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self 0))
        (fun y hy => by obtain ⟨w, rfl⟩ := hy; simp [hpow, hζi]))
    have := Nat.le_of_dvd (Nat.mul_pos hk0 hi) (orderOf_dvd_of_pow_eq_one h1)
    rw [hp] at this
    exact absurd (Nat.le_of_mul_le_mul_left this hk0) (by omega)
  obtain ⟨i, -, hi, hiζ⟩ := (Complex.isPrimitiveRoot_iff ζ p hp0.ne').1 hprim
  refine ⟨φ, p, k, (i : ℤ), ⟨hφ, hk0, hp0, hp.symm, Nat.isCoprime_iff_coprime.2 hi,
    fun z => ?_, fun j hj hjk => ?_⟩, hφ0, hφO.trans inter_subset_left, hkx, hmin⟩
  · rw [hrot, ← hiζ, Int.cast_natCast, mul_div_assoc]
  · have hsub : range φ ⊆ V j := fun y hy =>
      mem_iInter₂.1 (hφO hy).2 j (Finset.mem_range.2 hjk)
    exact (hVd j hj hjk).mono (image_mono hsub) hsub

namespace IsRotationDisc

variable {φ : ℂ → S.carrier} {p k : ℕ} {r : ℤ} (h : IsRotationDisc f φ p k r)
include h

/-- The angle of the rotation gives a primitive root of unity. -/
theorem isPrimitiveRoot :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I * r / p)) p := by
  have h₁ := (Complex.isPrimitiveRoot_exp p h.p_pos.ne').zpow_of_gcd_eq_one r
    (Int.isCoprime_iff_gcd_eq_one.1 h.isCoprime)
  rwa [← Complex.exp_int_mul, ← mul_div_assoc, mul_comm] at h₁

/-- The multiples of the period act as the powers of the rotation. -/
theorem apply_mul_eq (i : ℕ) (z : ℂ) :
    (f.toEquiv ^ (k * i)) (φ z) = φ (Complex.exp (2 * Real.pi * Complex.I * r / p) ^ i * z) := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h.apply_eq, ih]
    congr 1
    ring

/-- A translate of a disc meeting the disc is one by a multiple of the period. -/
theorem dvd_of_apply_eq {j : ℕ} {z w : ℂ} (he : (f.toEquiv ^ j) (φ z) = φ w) : k ∣ j := by
  refine Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos fun hpos => ?_)
  rw [← Nat.mod_add_div j k, pow_add, Equiv.Perm.mul_apply, h.apply_mul_eq] at he
  exact (h.disjoint _ hpos (Nat.mod_lt _ h.k_pos)).ne_of_mem
    (mem_image_of_mem _ (mem_range_self _)) (mem_range_self w) he

/-- Only the centre of a rotation disc has a nontrivial stabiliser. -/
theorem eq_zero_of_apply_eq {j : ℕ} {z : ℂ} (hj : ¬orderOf f.toEquiv ∣ j)
    (he : (f.toEquiv ^ j) (φ z) = φ z) : z = 0 := by
  obtain ⟨i, rfl⟩ := h.dvd_of_apply_eq he
  rw [h.apply_mul_eq] at he
  refine by_contra fun hz => ?_
  have hi := (mul_eq_right₀ hz).1 (h.isPositiveDiscChart.isOpenEmbedding.injective he)
  exact hj (h.mul_eq ▸ mul_dvd_mul_left k ((h.isPrimitiveRoot.pow_eq_one_iff_dvd i).1 hi))

end IsRotationDisc

variable (f) in
/-- A periodic orientation-preserving diffeomorphism of a connected surface has rotation discs
about all points with a nontrivial stabiliser. -/
theorem nonempty_rotationDiscs [ConnectedSpace S.carrier]
    (hf : IsOrientationPreserving S.orientation S.orientation f) {m : ℕ} (hm : 1 ≤ m)
    (hfm : f.toEquiv ^ m = 1) : Nonempty (RotationDiscs f) := by
  classical
  have hF : IsOfFinOrder f.toEquiv := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hfm⟩
  have hm₀ : 0 < orderOf f.toEquiv := orderOf_pos_iff.2 hF
  set Sp := {x : S.carrier | ∃ j, 0 < j ∧ j < orderOf f.toEquiv ∧ (f.toEquiv ^ j) x = x}
  choose φ₁ p₁ k₁ r₁ hd₁ hc₁ _ _ _ using
    fun x : S.carrier => exists_isRotationDisc hf hF x (univ_mem : (univ : Set S.carrier) ∈ 𝓝 x)
  have hfin : Sp.Finite := by
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => range (φ₁ x)) fun x _ =>
      (hd₁ x).isPositiveDiscChart.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, hc₁ x⟩
    refine t.finite_toSet.subset ?_
    rintro y ⟨j, hj, hjm, hy⟩
    obtain ⟨x, hx, z, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    rw [(hd₁ x).eq_zero_of_apply_eq (fun h => absurd (Nat.le_of_dvd hj h) hjm.not_ge) hy, hc₁ x]
    exact hx
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  let orbitSetoid := Equiv.Perm.SameCycle.setoid f.toEquiv
  have hrel : ∀ {x y}, Equiv.Perm.SameCycle f.toEquiv x y → ∃ l : ℕ, (f.toEquiv ^ l) x = y :=
      fun ⟨i, hi⟩ => by
    obtain ⟨l, hl⟩ := hF.mem_powers_iff_mem_zpowers.2 ⟨i, rfl⟩
    exact ⟨l, by rw [show f.toEquiv ^ l = f.toEquiv ^ i from hl]; exact hi⟩
  have hinv : ∀ {x y}, Equiv.Perm.SameCycle f.toEquiv x y → x ∈ Sp → y ∈ Sp := by
    rintro x y hxy ⟨j, hj, hjm, hx⟩
    obtain ⟨l, rfl⟩ := hrel hxy
    exact ⟨j, hj, hjm, by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
      Equiv.Perm.mul_apply, hx]⟩
  let T : Finset (Quotient orbitSetoid) := hfin.toFinset.image (Quotient.mk orbitSetoid)
  have hout : ∀ b ∈ T, (b.out : S.carrier) ∈ Sp := fun b hb => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact hinv (Quotient.exact (Quotient.out_eq (Quotient.mk orbitSetoid x))).symm
      (hfin.mem_toFinset.1 hx)
  let e := T.equivFin.symm
  let c : Fin T.card → S.carrier := fun i => ((e i).1).out
  have hc : ∀ i, c i ∈ Sp := fun i => hout _ (e i).2
  have hO : ∀ i, (⋂ j ∈ Finset.range (orderOf f.toEquiv),
      ⇑(f.toEquiv ^ j) ⁻¹' U ((f.toEquiv ^ j) (c i))) ∈ 𝓝 (c i) :=
    fun i => (biInter_finset_mem _).2 fun j _ =>
      (contMDiff_toEquiv_pow j).continuous.continuousAt.preimage_mem_nhds
        ((hU _).2.mem_nhds (hU _).1)
  choose φ p k r hd hc0 hsub hkx hmin using fun i => exists_isRotationDisc hf hF (c i) (hO i)
  refine ⟨{ count := T.card, disc := φ, p := p, k := k, r := r, isRotationDisc := hd,
            two_le := fun i => ?_, disjoint := fun i l hil j => ?_, exists_eq := ?_ }⟩
  · obtain ⟨j, hj, hjm, hx⟩ := hc i
    have hkj : k i ≤ j := not_lt.1 fun h => hmin i j hj h hx
    have hmul := (hd i).mul_eq
    rcases Nat.lt_or_ge (p i) 2 with hp | hp
    · have := (hd i).p_pos
      interval_cases p i
      omega
    · exact hp
  · rw [← pow_mod_orderOf]
    have hne : (f.toEquiv ^ (j % orderOf f.toEquiv)) (c i) ≠ c l := fun he =>
        hil <| e.injective <| Subtype.ext <| by
      rw [← Quotient.out_eq (e i).1, ← Quotient.out_eq (e l).1]
      exact Quotient.sound ⟨((j % orderOf f.toEquiv : ℕ) : ℤ), by rw [zpow_natCast]; exact he⟩
    have hci : (f.toEquiv ^ (j % orderOf f.toEquiv)) (c i) ∈ Sp :=
      hinv ⟨((j % orderOf f.toEquiv : ℕ) : ℤ), by rw [zpow_natCast]⟩ (hc i)
    refine (hUd hci (hc l) hne).mono ?_ ?_
    · rintro - ⟨-, ⟨z, rfl⟩, rfl⟩
      exact mem_iInter₂.1 (hsub i ⟨z, rfl⟩) _ (Finset.mem_range.2 (Nat.mod_lt _ hm₀))
    · intro y hy
      simpa using mem_iInter₂.1 (hsub l hy) 0 (Finset.mem_range.2 hm₀)
  · intro x j hj hjm hx
    have hb : Quotient.mk orbitSetoid x ∈ T :=
      Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨j, hj, hjm, hx⟩)
    refine ⟨T.equivFin ⟨_, hb⟩, ?_⟩
    obtain ⟨l, hl⟩ := hrel (Quotient.exact (Quotient.out_eq (Quotient.mk orbitSetoid x)))
    exact ⟨l, by rw [hc0]; simpa [c, e] using hl⟩

end Canon

end
