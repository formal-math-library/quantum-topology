import Canon.Lemmas.Checks.FormalExpansion
import Canon.RingTheory.MonoidAlgebra.TExpansion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The two expansions of a fraction of a group ring

The library expands fractions of the integral group ring `ℤ[H]` (`GroupRing.tExpansion`, the
value of a ring homomorphism to Hahn series) and fractions of the rational group algebra `ℚ[H]`
(`MonoidAlgebra.tExpansion`, the series which a product of elements `g - 1` multiplies to the
numerator).  The expandable fractions correspond, and so do their expansions.

## Main results

* `SharedLemmasB.TExpansions.fractionMap_injective`: the homomorphism from the fractions of `ℤ[H]`
  to those of `ℚ[H]` is injective.
* `SharedLemmasB.TExpansions.map_fractionMap`: it takes the ring of expandable fractions onto the
  other one.
* `SharedLemmasB.TExpansions.tExpansion_fractionMap`: the expansions agree.
-/

noncomputable section

namespace SharedLemmasB.TExpansions

variable {H : Type*} [CommGroup H]

variable (H) in
/-- The inclusion of the integral group ring in the rational group algebra. -/
abbrev toRational : MonoidAlgebra ℤ H →+* MonoidAlgebra ℚ H :=
  MonoidAlgebra.mapRingHom H (Int.castRingHom ℚ)

/-- The coefficients of an element of the integral group ring in the rational group algebra. -/
theorem coeff_toRational (x : MonoidAlgebra ℤ H) (g : H) :
    (toRational H x).coeff g = (x.coeff g : ℚ) :=
  MonoidAlgebra.coeff_mapRingHom _ _ _

/-- The coefficients of an integral multiple. -/
theorem coeff_intCast_mul (n : ℤ) (p : MonoidAlgebra ℚ H) (g : H) :
    ((n : MonoidAlgebra ℚ H) * p).coeff g = n * p.coeff g := by
  rw [← map_intCast (algebraMap ℚ (MonoidAlgebra ℚ H)), ← Algebra.smul_def,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The inclusion of the integral group ring in the rational group algebra is injective. -/
theorem toRational_injective : Function.Injective (toRational H) := by
  intro x y h
  ext g
  have := congrArg (fun z : MonoidAlgebra ℚ H => z.coeff g) h
  simpa [coeff_toRational] using this

/-- The inclusion of the integral group ring in the rational group algebra keeps the elements
`g - 1`. -/
theorem toRational_of_sub_one (g : H) :
    toRational H (MonoidAlgebra.of ℤ H g - 1) = MonoidAlgebra.single g 1 - 1 := by
  simp [MonoidAlgebra.of_apply]

/-- Non-zero integers can be cancelled in the rational group algebra. -/
theorem eq_of_intCast_mul_eq {n : ℤ} (hn : n ≠ 0) {p q : MonoidAlgebra ℚ H}
    (h : (n : MonoidAlgebra ℚ H) * p = n * q) : p = q := by
  have h1 : IsUnit (n : MonoidAlgebra ℚ H) := by
    rw [← map_intCast (algebraMap ℚ (MonoidAlgebra ℚ H))]
    exact (IsUnit.mk0 (n : ℚ) (Int.cast_ne_zero.2 hn)).map _
  exact h1.mul_left_cancel h

/-- An element of the rational group algebra has a non-zero integral multiple in the integral
group ring. -/
theorem exists_toRational_eq (p : MonoidAlgebra ℚ H) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ y : MonoidAlgebra ℤ H, toRational H y = n * p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, hm, x, hx⟩ := hp
    obtain ⟨n, hn, y, hy⟩ := hq
    refine ⟨m * n, mul_ne_zero hm hn, n * x + m * y, ?_⟩
    rw [map_add, map_mul, map_mul, hx, hy, map_intCast, map_intCast]
    push_cast
    ring
  | single g r =>
    refine ⟨r.den, by exact_mod_cast r.den_nz, MonoidAlgebra.single g r.num, ?_⟩
    rw [MonoidAlgebra.mapRingHom_single, ← map_intCast (algebraMap ℚ (MonoidAlgebra ℚ H)),
      ← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul]
    exact congrArg _ (by simp [Rat.den_mul_eq_num])

/-- A non-zero-divisor of the integral group ring stays one in the rational group algebra. -/
theorem toRational_mem_nonZeroDivisors {s : MonoidAlgebra ℤ H}
    (hs : s ∈ nonZeroDivisors (MonoidAlgebra ℤ H)) :
    toRational H s ∈ nonZeroDivisors (MonoidAlgebra ℚ H) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro p hp
  obtain ⟨n, hn, y, hy⟩ := exists_toRational_eq p
  have h1 : toRational H (y * s) = 0 := by rw [map_mul, hy, mul_assoc, hp, mul_zero]
  have h2 : y * s = 0 := toRational_injective (h1.trans (map_zero _).symm)
  have h3 := (mem_nonZeroDivisors_iff_right.1 hs) y h2
  rw [h3, map_zero] at hy
  exact eq_of_intCast_mul_eq hn (by rw [← hy, mul_zero])

variable (H) in
/-- The homomorphism from the fractions of the integral group ring to the fractions of the
rational group algebra. -/
def fractionMap : FractionRing (MonoidAlgebra ℤ H) →+* FractionRing (MonoidAlgebra ℚ H) :=
  IsLocalization.map (M := nonZeroDivisors (MonoidAlgebra ℤ H))
    (T := nonZeroDivisors (MonoidAlgebra ℚ H)) _ (toRational H) fun _ hs =>
      toRational_mem_nonZeroDivisors hs

/-- The homomorphism of fraction rings extends the inclusion of group rings. -/
@[simp]
theorem fractionMap_algebraMap (x : MonoidAlgebra ℤ H) :
    fractionMap H (algebraMap (MonoidAlgebra ℤ H) _ x) = algebraMap _ _ (toRational H x) :=
  IsLocalization.map_eq _ _

/-- The homomorphism of fraction rings is injective. -/
theorem fractionMap_injective : Function.Injective (fractionMap H) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MonoidAlgebra ℤ H)) q
  have h1 := congrArg (fractionMap H) (IsLocalization.mk'_spec' (M := nonZeroDivisors _)
    (FractionRing (MonoidAlgebra ℤ H)) x s)
  rw [map_mul, hq, mul_zero, fractionMap_algebraMap] at h1
  have h2 : toRational H x = 0 :=
    IsFractionRing.injective (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H))
      (h1.symm.trans (map_zero _).symm)
  rw [toRational_injective (h2.trans (map_zero _).symm), IsLocalization.mk'_zero]

variable (H) in
/-- The products of elements `g - 1`, for `g` of infinite order, in the rational group algebra. -/
abbrev rationalDenominators : Submonoid (MonoidAlgebra ℚ H) :=
  Submonoid.closure {x | ∃ g : H, ¬ IsOfFinOrder g ∧ x = MonoidAlgebra.single g 1 - 1}

/-- The product of the elements `g - 1` comes from the integral group ring. -/
theorem exists_mem_expansionDenominators {d : MonoidAlgebra ℚ H}
    (hd : d ∈ rationalDenominators H) :
    ∃ s ∈ GroupRing.expansionDenominators H, toRational H s = d := by
  induction hd using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨_, Submonoid.subset_closure (Or.inr ⟨g, hg, rfl⟩), toRational_of_sub_one g⟩
  | one => exact ⟨1, one_mem _, map_one _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hy
    exact ⟨s * s', mul_mem hs hs', map_mul _ _ _⟩

/-- The denominators over the integers are integral multiples of products of elements `g - 1`. -/
theorem exists_intCast_mul_eq {s : MonoidAlgebra ℤ H}
    (hs : s ∈ GroupRing.expansionDenominators H) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ d ∈ rationalDenominators H, toRational H s = n * d := by
  induction hs using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨n, hn, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨n, hn, 1, one_mem _, by simp⟩
    · exact ⟨1, one_ne_zero, _, Submonoid.subset_closure ⟨g, hg, rfl⟩,
        by rw [toRational_of_sub_one, Int.cast_one, one_mul]⟩
  | one => exact ⟨1, one_ne_zero, 1, one_mem _, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, d, hd, hx⟩ := hx
    obtain ⟨n, hn, d', hd', hy⟩ := hy
    refine ⟨m * n, mul_ne_zero hm hn, d * d', mul_mem hd hd', ?_⟩
    rw [map_mul, hx, hy]
    push_cast
    ring

/-- The product of an element of the integral group ring and a formal series, computed in the
rational group algebra up to an integral factor. -/
theorem groupRingMul_eq {s : MonoidAlgebra ℤ H} {n : ℤ} {d : MonoidAlgebra ℚ H}
    (h : toRational H s = n * d) (c : H → ℚ) (x : H) :
    Checks.groupRingMul s c x = n * ∑ y ∈ d.coeff.support, d.coeff y * c (y⁻¹ * x) := by
  have h1 : (toRational H s).coeff.sum (fun g r => r * c (g⁻¹ * x)) =
      Checks.groupRingMul s c x :=
    Finsupp.sum_mapRange_index (hf := map_zero _) fun g => zero_mul _
  have h2 : (n : MonoidAlgebra ℚ H) * d = (n : ℚ) • d := by
    rw [Algebra.smul_def, map_intCast]
  rw [← h1, h, h2, MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index fun g => zero_mul _,
    Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- An inverse in the fractions of the integral group ring is sent to an inverse. -/
theorem fractionMap_mul_eq_one {q : FractionRing (MonoidAlgebra ℤ H)} {s : MonoidAlgebra ℤ H}
    (h : q * algebraMap _ _ s = 1) : fractionMap H q * algebraMap _ _ (toRational H s) = 1 := by
  rw [← fractionMap_algebraMap, ← map_mul, h, map_one]

/-- Expandable fractions of the integral group ring are expandable in the rational group
algebra. -/
theorem fractionMap_mem {q : FractionRing (MonoidAlgebra ℤ H)}
    (hq : q ∈ GroupRing.expansionSubalgebra H) : fractionMap H q ∈ MonoidAlgebra.subringQ H := by
  induction hq using Algebra.adjoin_induction with
  | mem q hq =>
    rcases hq with ⟨n, hn, hq⟩ | ⟨g, hg, hq⟩
    · refine Subring.subset_closure (Or.inl ⟨algebraMap ℚ _ (n : ℚ)⁻¹, ?_⟩)
      have h1 := congrArg (fractionMap H) hq
      rw [map_mul, map_intCast, map_one] at h1
      refine (left_inv_eq_right_inv h1 ?_).symm
      rw [← map_intCast (algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H))),
        ← map_mul, ← map_intCast (algebraMap ℚ (MonoidAlgebra ℚ H)), ← map_mul,
        mul_inv_cancel₀ (Int.cast_ne_zero.2 hn), map_one, map_one]
    · refine Subring.subset_closure (Or.inr ⟨g, hg, ?_⟩)
      rw [← toRational_of_sub_one]
      exact fractionMap_mul_eq_one hq
  | algebraMap r =>
    rw [fractionMap_algebraMap]
    exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | mul p q _ _ hp hq => rw [map_mul]; exact mul_mem hp hq

/-- The ring of expandable fractions of the integral group ring is taken onto the ring of
expandable fractions of the rational group algebra. -/
theorem map_fractionMap : (GroupRing.expansionSubalgebra H).toSubring.map (fractionMap H) =
    MonoidAlgebra.subringQ H := by
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨q, hq, rfl⟩
    exact fractionMap_mem hq
  · rintro p (⟨p, rfl⟩ | ⟨g, hg, hp⟩)
    · obtain ⟨n, hn, y, hy⟩ := exists_toRational_eq p
      obtain ⟨u, hu, hus⟩ := GroupRing.exists_mem_expansionSubalgebra_mul_eq_one (H := H)
        (s := n) (Submonoid.subset_closure (Or.inl ⟨n, hn, rfl⟩))
      refine ⟨u * algebraMap _ _ y, mul_mem hu (Subalgebra.algebraMap_mem _ y), ?_⟩
      have h1 := fractionMap_mul_eq_one hus
      rw [map_intCast] at h1
      rw [map_mul, fractionMap_algebraMap, hy, map_mul, ← mul_assoc, h1, one_mul]
    · obtain ⟨u, hu, hus⟩ := GroupRing.exists_mem_expansionSubalgebra_mul_eq_one
        (Submonoid.subset_closure (Or.inr ⟨g, hg, rfl⟩))
      refine ⟨u, hu, ?_⟩
      have h1 := fractionMap_mul_eq_one hus
      rw [toRational_of_sub_one] at h1
      exact (left_inv_eq_right_inv h1 ((mul_comm _ _).trans hp))

/-- The torsion subgroup of a finitely generated commutative group is finite. -/
theorem finite_torsion [Group.FG H] : Finite (CommGroup.torsion H) := by
  have h1 : Module.Finite ℤ (Additive H) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have h2 : Finite (Submodule.torsion ℤ (Additive H)) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion (R := ℤ) (M := Additive H))
  refine Finite.of_injective (β := Submodule.torsion ℤ (Additive H))
    (fun x => ⟨Additive.ofMul x.1, ?_⟩) fun x y h => Subtype.ext (congrArg
      (fun c : Submodule.torsion ℤ (Additive H) => c.1.toMul) h)
  rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
  exact isOfFinAddOrder_ofMul_iff.2 x.2

/-- The two notions of `t`-negative element agree. -/
theorem isTNegative_iff {t g : H} : MonoidAlgebra.IsTNegative t g ↔ GroupRing.IsTNegative t g := by
  simp only [MonoidAlgebra.IsTNegative, GroupRing.IsTNegative, div_eq_mul_inv, zpow_neg]

/-- **The expansions agree.**  The expansion of a fraction of the rational group algebra is the
expansion of the fraction of the integral group ring it comes from. -/
theorem tExpansion_fractionMap [Group.FG H] (t : H) (ht : MonoidAlgebra.IsGeneratorModTorsion t)
    (a : GroupRing.expansionSubalgebra H) (a' : MonoidAlgebra.subringQ H)
    (ha : fractionMap H a = a') :
    MonoidAlgebra.tExpansion t ht a' = GroupRing.tExpansion t a := by
  have := finite_torsion (H := H)
  have hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K) := fun g => by
    obtain ⟨K, hK⟩ := ht.2 g
    exact ⟨K, by rwa [div_eq_mul_inv, ← zpow_neg]⟩
  -- the expansion over the integers has the properties which characterise the other one
  have hex : ∃ f : H → ℚ, MonoidAlgebra.IsEssentiallyTPositive t (Function.support f) ∧
      ∃ d ∈ rationalDenominators H, ∃ p : MonoidAlgebra ℚ H,
        (∀ x, p.coeff x = ∑ y ∈ d.coeff.support, d.coeff y * f (y⁻¹ * x)) ∧
        algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) p =
          algebraMap (MonoidAlgebra ℚ H) (FractionRing (MonoidAlgebra ℚ H)) d * a' := by
    obtain ⟨s, hs, y, hy⟩ := Checks.exists_fraction a
    obtain ⟨n, hn, d, hd, hsd⟩ := exists_intCast_mul_eq hs
    have hmul := Checks.groupRingMul_tExpansion ht.1 hgen hy
    have hy' : algebraMap _ _ (toRational H s) * (a' : FractionRing (MonoidAlgebra ℚ H)) =
        algebraMap _ _ (toRational H y) := by
      have h1 : algebraMap (MonoidAlgebra ℤ H) (FractionRing (MonoidAlgebra ℤ H)) s * a =
          algebraMap _ _ y := congrArg Subtype.val hy
      have h2 := congrArg (fractionMap H) h1
      rwa [map_mul, fractionMap_algebraMap, fractionMap_algebraMap, ha] at h2
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.2 hn
    refine ⟨GroupRing.tExpansion t a, ?_, d, hd, algebraMap ℚ _ (n : ℚ)⁻¹ * toRational H y,
      fun x => ?_, ?_⟩
    · refine (GroupRing.finite_tExpansion_ne_zero_isTNegative ht.1 a).subset ?_
      rintro g ⟨hg, hneg⟩
      exact ⟨hg, isTNegative_iff.1 hneg⟩
    · have h1 := (groupRingMul_eq hsd _ x).symm.trans (hmul x)
      rw [← Algebra.smul_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_toRational, ← h1,
        smul_eq_mul, inv_mul_cancel_left₀ hn']
    · rw [map_mul, ← hy', hsd, map_mul, ← map_intCast (algebraMap ℚ (MonoidAlgebra ℚ H)),
        mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hn', map_one, map_one,
        one_mul]
  obtain ⟨hf, d, hd, p, hp, hpd⟩ := Classical.epsilon_spec hex
  obtain ⟨s, hs, rfl⟩ := exists_mem_expansionDenominators hd
  obtain ⟨n, hn, y, hy⟩ := exists_toRational_eq p
  have hns : toRational H (n * s) = n * toRational H s := by rw [map_mul, map_intCast]
  refine Checks.tExpansion_unique ht.1 hgen (x := n * s) (y := y)
    (mul_mem (Submonoid.subset_closure (Or.inl ⟨n, hn, rfl⟩)) hs) ?_ ?_ fun g => ?_
  · refine Subtype.ext (fractionMap_injective ?_)
    change fractionMap H (algebraMap _ _ (n * s) * a) = fractionMap H (algebraMap _ _ y)
    rw [map_mul, fractionMap_algebraMap, fractionMap_algebraMap, hns, hy, map_mul, map_mul, hpd,
      ha, mul_assoc]
  · refine hf.subset ?_
    rintro g ⟨hg, hneg⟩
    exact ⟨hg, isTNegative_iff.2 hneg⟩
  · rw [groupRingMul_eq hns]
    refine (congrArg _ (hp g).symm).trans ?_
    rw [← coeff_intCast_mul, ← hy, coeff_toRational]

end SharedLemmasB.TExpansions
