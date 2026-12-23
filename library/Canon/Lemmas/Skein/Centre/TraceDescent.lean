/-
The centre of an algebra with leading terms in a quantum torus, by descent on the leading term.
-/
import Canon.Lemmas.Unicity.RankCompareGe

/-!
# The centre by descent on leading terms

Let `K` be an algebra over a domain `R` with a basis `b`, and `T` a linear map from `K` to a
quantum torus which carries every product to the product of the images, in the same or in the
opposite order, and under which the vectors of the basis have pairwise different leading terms
`e (k i)` for a degree function `ℓ` on the lattice, with finitely many `k i` of degree at most
any given bound.  This is the situation of the quantum trace on the skein algebra of a
triangulated punctured surface.

The top exponents of the image of a central element commute with every `k i`.  So if `W` is a
submodule of central elements in which every `k i` commuting with all the `k i'` is the leading
exponent of the image of some element, then `W` is the centre: the leading term of a central
element is removed by an element of `W`, and the degree decreases.

## Main results

* `Skein.QuantumTorus.zpow_eq_one_of_isTopExponent_of_mem_center`: the top exponents of the image
  of a central element commute with every leading exponent.
* `Skein.QuantumTorus.mem_of_mem_center_of_hasLeading`,
  `Skein.QuantumTorus.center_eq_of_hasLeading`: the centre by descent.
-/

open Module

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {ℓ : Λ →+ ℤ} {K : Type*} [Ring K] [Algebra R K] {ι : Type*} {T : K →ₗ[R] QuantumTorus R q ω}
  {b : Basis ι R K} {k : ι → Λ}

/-- **Top exponents of central elements.**  Let `T` be a linear map from an algebra `K` over a
domain to a quantum torus which carries every product to the product of the images, in the same
or in the opposite order, and `x` an element of `K` whose image has the leading term `e a'`.
Every top exponent `a` of the image of a central element of `K` commutes with `a'`:
`q ^ (ω a a' - ω a' a) = 1`. -/
theorem zpow_eq_one_of_isTopExponent_of_mem_center [IsDomain R]
    (hT : ∀ x y, T (x * y) = T x * T y ∨ T (x * y) = T y * T x) {z : K}
    (hz : z ∈ Subalgebra.center R K) {a : Λ} (ha : IsTopExponent ℓ (T z) a) {x : K} {a' : Λ}
    (hx : HasLeading ℓ (T x) a') : q ^ (ω a a' - ω a' a) = 1 := by
  have hT' := Unicity.forall_map_mul_or_forall_map_mul_swap T.toAddMonoidHom hT
  have hzx : x * z = z * x := Subalgebra.mem_center_iff.mp hz x
  have hcomm : T z * T x = T x * T z := by
    rcases hT' with h | h
    · exact ((h z x).symm.trans (congrArg T hzx.symm)).trans (h x z)
    · exact ((h x z).symm.trans (congrArg T hzx)).trans (h z x)
  have h1 := ha.repr_mul_hasLeading hx
  have h2 := ha.repr_hasLeading_mul hx
  rw [hcomm, add_comm a a', h2] at h1
  have h3 : (basis q ω).repr (T x) a' * (basis q ω).repr (T z) a ≠ 0 :=
    mul_ne_zero hx.isUnit_repr.ne_zero ha.1
  rw [mul_comm ((basis q ω).repr (T z) a)] at h1
  have h4 : q ^ ω a' a = q ^ ω a a' := Units.ext (mul_left_cancel₀ h3 h1)
  rw [zpow_sub, h4, mul_inv_cancel]

/-- The descent, for the central elements in the span of a finite set of vectors of the basis
which contains, with a vector, every vector of smaller degree. -/
private theorem mem_of_mem_center_of_mem_span [IsDomain R]
    (hT : ∀ x y, T (x * y) = T x * T y ∨ T (x * y) = T y * T x)
    (hk : Function.Injective k) (hb : ∀ i, HasLeading ℓ (T (b i)) (k i))
    (W : Submodule R K) (hW : ∀ z ∈ W, z ∈ Subalgebra.center R K)
    (hreal : ∀ i, (∀ i', q ^ (ω (k i) (k i') - ω (k i') (k i)) = 1) →
      ∃ z ∈ W, HasLeading ℓ (T z) (k i)) (n : ℕ) :
    ∀ U : Finset ι, U.card ≤ n → (∀ i ∈ U, ∀ j, ℓ (k j) < ℓ (k i) → j ∈ U) →
      ∀ z ∈ Subalgebra.center R K, z ∈ Submodule.span R (b '' (U : Set ι)) → z ∈ W := by
  classical
  induction n with
  | zero =>
    intro U hU _ z _ hzU
    rw [Nat.le_zero, Finset.card_eq_zero] at hU
    rw [hU, Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hzU
    rw [hzU]
    exact W.zero_mem
  | succ n ih =>
    intro U hU hdown z hz hzU
    rcases U.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hzU
      rw [hzU]
      exact W.zero_mem
    obtain ⟨i₀, hi₀, hmax⟩ := U.exists_max_image (fun i => ℓ (k i)) hne
    -- the smaller set
    have hcard : (U.erase i₀).card ≤ n := by
      rw [Finset.card_erase_of_mem hi₀]
      omega
    have hdown' : ∀ i ∈ U.erase i₀, ∀ j, ℓ (k j) < ℓ (k i) → j ∈ U.erase i₀ := by
      intro i hi j hj
      have hiU := Finset.mem_of_mem_erase hi
      refine Finset.mem_erase.mpr ⟨fun hji => ?_, hdown i hiU j hj⟩
      have := hmax i hiU
      rw [hji] at hj
      omega
    -- what has smaller degree than `k i₀` lies in the span of the smaller set
    have hlow : ∀ x : K, T x ∈ degreeLE q ω ℓ (ℓ (k i₀) - 1) →
        x ∈ Submodule.span R (b '' ((U.erase i₀ : Finset ι) : Set ι)) := by
      intro x hx
      refine Submodule.span_mono (Set.image_mono fun j hj => ?_)
        (mem_span_basis_of_map_mem_degreeLE hk hb hx)
      have hj' : ℓ (k j) ≤ ℓ (k i₀) - 1 := hj
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hji => ?_, hdown i₀ hi₀ j (by omega)⟩)
      rw [hji] at hj'
      omega
    -- the vectors of the smaller set
    have hsupp : ∀ x : K, x ∈ Submodule.span R (b '' (U : Set ι)) → b.repr x i₀ = 0 →
        x ∈ Submodule.span R (b '' ((U.erase i₀ : Finset ι) : Set ι)) := by
      intro x hx h0
      rw [Basis.mem_span_image] at hx ⊢
      intro j hj
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hji => ?_, hx hj⟩)
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hji] at hj
      exact hj h0
    by_cases hc : b.repr z i₀ = 0
    · exact ih (U.erase i₀) hcard hdown' z hz (hsupp z hzU hc)
    -- the image of `z` has degree at most that of `k i₀`
    have hTU : ∀ x : K, x ∈ Submodule.span R (b '' (U : Set ι)) →
        T x ∈ degreeLE q ω ℓ (ℓ (k i₀)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        exact degreeLE_mono (hmax i hi) (hb i).mem_degreeLE
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    -- the coefficient of the image of `z` at `k i₀`
    have hrest : z - b.repr z i₀ • b i₀ ∈
        Submodule.span R (b '' ((U.erase i₀ : Finset ι) : Set ι)) := by
      refine hsupp _ (Submodule.sub_mem _ hzU
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₀, hi₀, rfl⟩))) ?_
      rw [map_sub, map_smul, Basis.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_self]
    have hzero : ∀ x : K, x ∈ Submodule.span R (b '' ((U.erase i₀ : Finset ι) : Set ι)) →
        (basis q ω).repr (T x) (k i₀) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        have hi' := Finset.mem_erase.mp (Finset.mem_coe.mp hi)
        exact (hb i).repr_eq_zero (hmax i hi'.2) fun h => hi'.1 (hk h).symm
      | zero => rw [map_zero, map_zero, Finsupp.zero_apply]
      | add x y _ _ hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, map_smul, Finsupp.smul_apply, hx, smul_zero]
    have hrest0 := hzero _ hrest
    have hcoeff : (basis q ω).repr (T z) (k i₀) =
        b.repr z i₀ * (basis q ω).repr (T (b i₀)) (k i₀) := by
      have h1 : z = (z - b.repr z i₀ • b i₀) + b.repr z i₀ • b i₀ := by abel
      rw [h1, map_add, map_add, Finsupp.add_apply, hrest0, zero_add, map_smul, map_smul,
        Finsupp.smul_apply, smul_eq_mul, ← h1]
    have htop : IsTopExponent ℓ (T z) (k i₀) := by
      refine ⟨?_, fun c hcz => ?_⟩
      · rw [hcoeff]
        exact mul_ne_zero hc (hb i₀).isUnit_repr.ne_zero
      · by_contra hlt
        exact hcz (repr_eq_zero_of_mem_degreeLE (hTU z hzU) (by omega))
    -- an element of `W` with the same leading exponent
    obtain ⟨z₀, hz₀W, hz₀⟩ := hreal i₀ fun i' =>
      zpow_eq_one_of_isTopExponent_of_mem_center hT hz htop (hb i')
    obtain ⟨u₀, hu₀⟩ := (hb i₀).isUnit_repr
    obtain ⟨u, hu⟩ := hz₀.isUnit_repr
    -- `z₀` is a unit multiple of `b i₀` up to the span of the smaller set
    have hz₀rest : z₀ - ((u * u₀⁻¹ : Rˣ) : R) • b i₀ ∈
        Submodule.span R (b '' ((U.erase i₀ : Finset ι) : Set ι)) := by
      refine hlow _ ?_
      obtain ⟨c, -, hc⟩ := hz₀
      obtain ⟨c', -, hc'⟩ := hb i₀
      have hcu : c = u := by
        have h0 := repr_eq_zero_of_mem_degreeLE hc (a := k i₀) (by omega)
        rw [map_sub, map_smul, repr_e, Finsupp.sub_apply, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at h0
        rw [← h0, hu]
      have hcu' : c' = u₀ := by
        have h0 := repr_eq_zero_of_mem_degreeLE hc' (a := k i₀) (by omega)
        rw [map_sub, map_smul, repr_e, Finsupp.sub_apply, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at h0
        rw [← h0, hu₀]
      have h1 : T (z₀ - ((u * u₀⁻¹ : Rˣ) : R) • b i₀) =
          (T z₀ - c • e q ω (k i₀)) - ((u * u₀⁻¹ : Rˣ) : R) • (T (b i₀) - c' • e q ω (k i₀)) := by
        rw [map_sub, map_smul, smul_sub, smul_smul, hcu, hcu', Units.val_mul, mul_assoc,
          Units.inv_mul, mul_one]
        abel
      rw [h1]
      exact Submodule.sub_mem _ hc (Submodule.smul_mem _ _ hc')
    -- the descent step
    set lam : R := b.repr z i₀ * ((u₀ * u⁻¹ : Rˣ) : R) with hlam
    have hstep : z - lam • z₀ ∈ Submodule.span R (b '' ((U.erase i₀ : Finset ι) : Set ι)) := by
      have h1 : z - lam • z₀ = (z - b.repr z i₀ • b i₀) -
          lam • (z₀ - ((u * u₀⁻¹ : Rˣ) : R) • b i₀) := by
        rw [smul_sub, smul_smul, hlam, mul_assoc, ← Units.val_mul, mul_assoc u₀,
          inv_mul_cancel_left, mul_inv_cancel, Units.val_one, mul_one]
        abel
      rw [h1]
      exact Submodule.sub_mem _ hrest (Submodule.smul_mem _ _ hz₀rest)
    have hcen : z - lam • z₀ ∈ Subalgebra.center R K :=
      Subalgebra.sub_mem _ hz (Subalgebra.smul_mem _ (hW z₀ hz₀W) _)
    have h2 := ih (U.erase i₀) hcard hdown' _ hcen hstep
    have h3 : z = (z - lam • z₀) + lam • z₀ := by abel
    rw [h3]
    exact W.add_mem h2 (W.smul_mem _ hz₀W)

/-- **The centre by descent on leading terms.**  Let `K` be an algebra over a domain with a basis
`b` and a linear map `T` to a quantum torus which carries every product to the product of the
images, in the same or in the opposite order, and under which the vectors of the basis have
pairwise different leading terms `e (k i)`, finitely many of them of degree at most any given
bound.  Let `W` be a submodule of central elements such that every `k i` which commutes with all
the `k i'` is the leading exponent of the image of an element of `W`.  Then every central element
lies in `W`. -/
theorem mem_of_mem_center_of_hasLeading [IsDomain R]
    (hT : ∀ x y, T (x * y) = T x * T y ∨ T (x * y) = T y * T x)
    (hk : Function.Injective k) (hb : ∀ i, HasLeading ℓ (T (b i)) (k i))
    (hfin : ∀ m : ℤ, {i | ℓ (k i) ≤ m}.Finite)
    (W : Submodule R K) (hW : ∀ z ∈ W, z ∈ Subalgebra.center R K)
    (hreal : ∀ i, (∀ i', q ^ (ω (k i) (k i') - ω (k i') (k i)) = 1) →
      ∃ z ∈ W, HasLeading ℓ (T z) (k i))
    {z : K} (hz : z ∈ Subalgebra.center R K) : z ∈ W := by
  classical
  obtain ⟨m, hm⟩ := ((b.repr z).support.image fun i => ℓ (k i)).bddAbove
  refine mem_of_mem_center_of_mem_span hT hk hb W hW hreal _ (hfin m).toFinset le_rfl
    (fun i hi j hj => ?_) z hz ?_
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
    omega
  · rw [Basis.mem_span_image]
    intro i hi
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    exact hm (Finset.mem_image_of_mem _ hi)

/-- **The centre by descent on leading terms**, as an equality of subalgebras: in the situation
of `Skein.QuantumTorus.mem_of_mem_center_of_hasLeading`, a subalgebra of the centre in which
every `k i` commuting with all the `k i'` is the leading exponent of the image of an element is
the centre. -/
theorem center_eq_of_hasLeading [IsDomain R]
    (hT : ∀ x y, T (x * y) = T x * T y ∨ T (x * y) = T y * T x)
    (hk : Function.Injective k) (hb : ∀ i, HasLeading ℓ (T (b i)) (k i))
    (hfin : ∀ m : ℤ, {i | ℓ (k i) ≤ m}.Finite)
    (Z : Subalgebra R K) (hZ : Z ≤ Subalgebra.center R K)
    (hreal : ∀ i, (∀ i', q ^ (ω (k i) (k i') - ω (k i') (k i)) = 1) →
      ∃ z ∈ Z, HasLeading ℓ (T z) (k i)) :
    Subalgebra.center R K = Z :=
  le_antisymm (fun _ hz => mem_of_mem_center_of_hasLeading hT hk hb hfin
    (Subalgebra.toSubmodule Z) (fun _ hz' => hZ hz') hreal hz) hZ

end QuantumTorus

end Skein
