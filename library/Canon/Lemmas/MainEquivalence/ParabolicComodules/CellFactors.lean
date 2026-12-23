import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellMatrix

/-!
# Integral factors of points of the open cell

Let `A` be a subring of `K`, `s` a unit of `K`, `ν` a cocharacter of a maximal torus, and let cell
matrices be given for generators `μ` of the weights.  Suppose that the powers `-ν μ` of `s` make the
matrices of a point `g` over `K` integral with unimodular first rows, and that a combination of the
entries of one of these rows is a unit.  Then `g` is the product of a point of the Borel subgroup
over `A`, the value of `ν` at `s`, and a point over `A`.

## Main results

* `MainEquivalence.IsCellMatrix.pointHom_mul_torusPoint_mul`: the first row of such a product.
* `MainEquivalence.exists_mul_cocharacterPoint_mul`: the factors.
-/

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Rows

variable {d : ℕ} {C : Fin (d + 1) → Fin (d + 1) → H} (hC : FDComod.IsComatrix (k := k) C)
  {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K}

include hC

/-- The entries of the matrix of a product. -/
theorem pointHom_mul_comatrix (g h : Points k H K) (p q : Fin (d + 1)) :
    pointHom (g * h) (C p q) = ∑ r, pointHom g (C p r) * pointHom h (C r q) := by
  refine (congrFun₂ (map_comatrix_convMul hC g.val h.val) p q).trans ?_
  rw [Matrix.mul_apply]
  rfl

/-- A closed subgroup on which the first row is a character. -/
theorem pointHom_mul_zero {I : Ideal H} (hI : ∀ q ≠ 0, C 0 q ∈ I) {b : Points k H K}
    (hb : ∀ a ∈ I, pointHom b a = 0) (g : Points k H K) (q : Fin (d + 1)) :
    pointHom (b * g) (C 0 q) = pointHom b (C 0 0) * pointHom g (C 0 q) := by
  rw [pointHom_mul_comatrix hC, Finset.sum_eq_single 0 (fun r _ hr => by
    rw [hb _ (hI r hr), zero_mul]) (by simp)]

/-- The first row of the matrix of an integral point is unimodular. -/
theorem span_row_eq_top {a : A} (ha : IsUnit a) (h : Points k H A) :
    Ideal.span {r | ∃ q, j r = j a * j (pointHom h (C 0 q))} = ⊤ := by
  have h₁ : ∑ q, pointHom h⁻¹ (C q 0) * (a * pointHom h (C 0 q)) = a := by
    have h₂ := pointHom_mul_comatrix hC h h⁻¹ 0 0
    rw [mul_inv_cancel, pointHom_one, hC.2, if_pos rfl, map_one] at h₂
    conv_rhs => rw [← mul_one a, h₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  refine Ideal.eq_top_of_isUnit_mem _ ?_ (h₁.symm ▸ ha)
  exact sum_mem fun q _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q, map_mul j _ _⟩)

/-- A factor that makes the first row of the matrix of an integral point integral and unimodular is
a unit. -/
theorem exists_isUnit_of_span_row_eq_top (hj : Function.Injective j) {h : Points k H A} {t : K}
    (h₁ : ∀ q, ∃ r, j r = t * j (pointHom h (C 0 q)))
    (h₂ : Ideal.span {r | ∃ q, j r = t * j (pointHom h (C 0 q))} = ⊤) :
    ∃ a, IsUnit a ∧ j a = t := by
  choose r hr using h₁
  have ha : j (∑ q, r q * pointHom h⁻¹ (C q 0)) = t := by
    have h₃ := pointHom_mul_comatrix hC h h⁻¹ 0 0
    rw [mul_inv_cancel, pointHom_one, hC.2, if_pos rfl, map_one] at h₃
    rw [map_sum, ← mul_one t, ← map_one j, h₃, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [map_mul, map_mul, hr, mul_assoc]
  refine ⟨_, Ideal.span_singleton_eq_top.1 (eq_top_iff.2 (h₂.ge.trans (Ideal.span_le.2 ?_))), ha⟩
  rintro x ⟨q, hx⟩
  refine Ideal.mem_span_singleton.2 ⟨pointHom h (C 0 q), hj ?_⟩
  rw [hx, map_mul, ha]

end Rows

section Torus

variable {X A K : Type u} [AddCommGroup X] [CommRing A] [Algebra k A] [CommRing K] [Algebra k K]
  {j : A →ₐ[k] K}

/-- A point of the torus is integral if its values at generators of the characters are units. -/
theorem exists_pointsMap_eq_torusPoint (hj : Function.Injective j)
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {I : Ideal H} (hI : ∀ a ∈ I, φ a = 0)
    {t : Multiplicative X →* K} {S : Set X}
    (hS : Submodule.span ℤ S = ⊤) (h : ∀ x ∈ S, ∃ a, IsUnit a ∧ j a = t (.ofAdd x)) :
    ∃ y : Points k H A, (∀ a ∈ I, pointHom y a = 0) ∧
      pointsMap k H j y = torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t := by
  let D : AddSubgroup X :=
    { carrier := {x | ∃ a, IsUnit a ∧ j a = t (.ofAdd x)}
      add_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨a * b, ha.mul hb, by
        rw [map_mul, hx, hy, ofAdd_add, map_mul]⟩
      zero_mem' := ⟨1, isUnit_one, by rw [map_one, ofAdd_zero, map_one]⟩
      neg_mem' := fun {x} ⟨a, ha, hx⟩ => by
        obtain ⟨a, rfl⟩ := ha
        refine ⟨_, a⁻¹.isUnit, (a.isUnit.map j).mul_left_cancel ?_⟩
        rw [← map_mul, a.mul_inv, map_one, hx, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
          map_one] }
  have hD : D.toIntSubmodule = ⊤ := eq_top_iff.2 (hS ▸ Submodule.span_le.2 h)
  have hu (a) (ha : a ∈ I) : pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) a = 0 :=
    (congrArg (AddMonoidAlgebra.lift k K X t) (hI a ha)).trans (map_zero _)
  have hr (f : AddMonoidAlgebra k X) : AddMonoidAlgebra.lift k K X t f ∈ j.range := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact (map_zero (AddMonoidAlgebra.lift k K X t)).symm ▸ zero_mem _
    | add f g hf hg => exact (map_add (AddMonoidAlgebra.lift k K X t) f g).symm ▸ add_mem hf hg
    | single x c =>
      obtain ⟨a, -, ha⟩ : x ∈ D := hD.ge (Submodule.mem_top (x := x))
      rw [AddMonoidAlgebra.lift_single, ← ha]
      exact Subalgebra.smul_mem _ (AlgHom.mem_range_self j a) c
  exact exists_pointsMap_eq_of_adjoin (I := I) (S := Set.univ)
    (eq_top_iff.2 fun a _ => Algebra.subset_adjoin trivial) hj hu fun a _ => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hr (φ a)

end Torus

section Family

variable {X A K : Type u} [AddCommGroup X] [CommRing A] [Algebra k A] [CommRing K] [Algebra k K]
  {j : A →ₐ[k] K} {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- A point that is zero on the ideal of the torus is a point of the torus. -/
theorem exists_torusPoint_eq_of_ker (hφ : Function.Surjective φ) {g : Points k H K}
    (hg : ∀ a, φ a = 0 → pointHom g a = 0) :
    ∃ t, torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t = g := by
  let ψ : AddMonoidAlgebra k X →ₐ[k] K :=
    AlgHom.liftOfSurjective (φ : H →ₐ[k] AddMonoidAlgebra k X) hφ (pointHom g) hg
  refine ⟨(ψ : AddMonoidAlgebra k X →* K).comp (AddMonoidAlgebra.of k X), Units.ext
    (WithConv.ext (Eq.trans ?_ (AlgHom.liftOfSurjective_comp
      (φ : H →ₐ[k] AddMonoidAlgebra k X) hφ (pointHom g) hg)))⟩
  exact congrArg (AlgHom.comp · (φ : H →ₐ[k] AddMonoidAlgebra k X))
    (AddMonoidAlgebra.lift_unique' ψ).symm

section Matrix

variable {l : X →+ ℤ} {μ : X} {d : ℕ} {C : Fin (d + 1) → Fin (d + 1) → H}
  (hC : IsCellMatrix φ l μ C) {u : Points k H A}
  (hu : ∀ a ∈ attractorIdeal (innerAction φ) (-l), pointHom u a = 0)

include hC hu

/-- The character of the Borel subgroup on the first row. -/
theorem IsCellMatrix.isUnit_pointHom : IsUnit (pointHom u (C 0 0)) := by
  refine .of_mul_eq_one (pointHom u⁻¹ (C 0 0)) ?_
  rw [← pointHom_mul_zero hC.isComatrix (fun q => hC.mem_attractorIdeal) hu, mul_inv_cancel,
    pointHom_one, hC.isComatrix.2, if_pos rfl, map_one]

/-- The first row of the matrix of a point of the open cell. -/
theorem IsCellMatrix.pointHom_mul_torusPoint_mul (t : Multiplicative X →* K) (h : Points k H A)
    (q : Fin (d + 1)) :
    pointHom (pointsMap k H j u * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t *
      pointsMap k H j h) (C 0 q) =
        j (pointHom u (C 0 0)) * t (.ofAdd μ) * j (pointHom h (C 0 q)) := by
  have ht : pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) (C 0 0) = t (.ofAdd μ) := by
    refine (congrArg (AddMonoidAlgebra.lift k K X t) hC.apply_zero).trans ?_
    rw [AddMonoidAlgebra.lift_single, one_smul]
  rw [mul_assoc, pointHom_mul_zero hC.isComatrix (fun q => hC.mem_attractorIdeal)
    fun a ha => (congrArg j (hu a ha)).trans (map_zero j),
    pointHom_mul_zero hC.isComatrix (fun q => hC.mem_attractorIdeal) fun a ha =>
      (congrArg (AddMonoidAlgebra.lift k K X t) (apply_eq_zero_of_mem_fixedIdeal φ (-l)
        (attractorIdeal_le_fixedIdeal (innerAction φ) (-l) ha))).trans (map_zero _), ht,
    ← mul_assoc]
  rfl

end Matrix

variable {l ν : X →+ ℤ} {m : ℕ} {μ : Fin m → X} {d n : Fin m → ℕ}
  {C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H} (hC : ∀ i, IsCellMatrix φ l (μ i) (C i))
  (hμ : Submodule.span ℤ (Set.range μ) = ⊤) (hn : ∀ i, ν (μ i) = -n i)

include hC hμ hn

/-- **Points of the open cell** with integral and unimodular rows. -/
theorem exists_mul_cocharacterPoint_mul (hφ : Function.Surjective φ)
    (hker : RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X) ≤ fixedIdeal (innerAction φ) l)
    (hj : Function.Injective j) {g : Points k H K} {s : Kˣ}
    (h₁ : ∀ i p q, ∃ a, j a = s ^ n i * pointHom g (C i p q))
    (h₂ : ∀ i, Ideal.span {r | ∃ q, j r = s ^ n i * pointHom g (C i 0 q)} = ⊤) {i : Fin m}
    {γ : H →ₐ[k] k}
    (hγ : ∃ a, IsUnit a ∧ j a = ∑ q, γ (C i q 0) • (s ^ n i * pointHom g (C i 0 q))) :
    ∃ y h : Points k H A, (∀ a ∈ attractorIdeal (innerAction φ) (-l), pointHom y a = 0) ∧
      pointsMap k H j y * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
        (cocharacterPoint ν.toIntLinearMap s) * pointsMap k H j h = g := by
  let c : Points k H A := Points.ofAlgHom k H ((Algebra.ofId k A).comp γ)
  have hc (a : H) : pointHom (pointsMap k H j c) a = algebraMap k K (γ a) := j.commutes (γ a)
  have hgc (p q) : ∃ a, (s : K) ^ n i * pointHom (g * pointsMap k H j c) (C i p q) = j a := by
    choose a ha using h₁ i p
    refine ⟨∑ r, γ (C i r q) • a r, ?_⟩
    rw [pointHom_mul_comatrix (hC i).isComatrix, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hc, map_smul, ha, Algebra.smul_def]
    ring
  have hgc₀ : ∃ a, IsUnit a ∧ (s : K) ^ n i * pointHom (g * pointsMap k H j c) (C i 0 0) = j a := by
    obtain ⟨a, ha, h⟩ := hγ
    refine ⟨a, ha, ?_⟩
    rw [pointHom_mul_comatrix (hC i).isComatrix, Finset.mul_sum, h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hc, Algebra.smul_def]
    ring
  obtain ⟨u, t, h, hu, ht, hg⟩ := (hC i).exists_mul_mul_eq hj hgc hgc₀
  obtain ⟨t, rfl⟩ := exists_torusPoint_eq_of_ker hφ (g := t) fun a ha => ht a (hker ha)
  have hg' : pointsMap k H j u * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t *
      pointsMap k H j (h * c⁻¹) = g := by
    rw [map_mul, map_inv, ← mul_assoc, hg, mul_inv_cancel_right]
  have hI (a) (ha : a ∈ attractorIdeal (innerAction φ) (-l)) : φ a = 0 :=
    apply_eq_zero_of_mem_fixedIdeal φ (-l) (attractorIdeal_le_fixedIdeal (innerAction φ) (-l) ha)
  -- the values of the torus factor are units up to powers of `s`
  have hval (i) : ∃ a, IsUnit a ∧
      j a = (t * cocharacterPoint (-ν).toIntLinearMap s) (.ofAdd (μ i)) := by
    have hrow (q) : s ^ n i * pointHom g (C i 0 q) = s ^ n i * (j (pointHom u (C i 0 0)) *
        t (.ofAdd (μ i))) * j (pointHom (h * c⁻¹) (C i 0 q)) := by
      rw [← hg', (hC i).pointHom_mul_torusPoint_mul hu, mul_assoc (s ^ n i : K)]
    obtain ⟨a, ha, haj⟩ := exists_isUnit_of_span_row_eq_top (hC i).isComatrix hj (h := h * c⁻¹)
      (fun q => by simpa only [hrow] using h₁ i 0 q) (by simpa only [hrow] using h₂ i)
    obtain ⟨b, hb⟩ := ((hC i).isUnit_pointHom hu).exists_right_inv
    refine ⟨a * b, ha.mul (.of_mul_eq_one_right _ hb), ?_⟩
    have hs : cocharacterPoint (-ν).toIntLinearMap s (.ofAdd (μ i)) = (s : K) ^ n i := by
      rw [cocharacterPoint_apply, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.neg_apply, hn,
        neg_neg, zpow_natCast, Units.val_pow_eq_pow_val]
    have hb' := congrArg j hb
    rw [map_mul, map_one] at hb'
    rw [map_mul, haj, MonoidHom.mul_apply, hs]
    linear_combination (s ^ n i * t (.ofAdd (μ i))) * hb'
  obtain ⟨y, hy, hyj⟩ := exists_pointsMap_eq_torusPoint hj hI hμ (Set.forall_mem_range.2 hval)
  refine ⟨u * y, h * c⁻¹, ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := exists_subgroupPoints_eq _ hu
    obtain ⟨y, rfl⟩ := exists_subgroupPoints_eq _ hy
    rw [← map_mul]
    exact fun _ => subgroupPoints_vanish _ _
  · have ht' : t * cocharacterPoint (-ν).toIntLinearMap s * cocharacterPoint ν.toIntLinearMap s =
        t := MonoidHom.ext fun x => by
      change t x * ((s ^ (-ν x.toAdd) : Kˣ) : K) * ((s ^ ν x.toAdd : Kˣ) : K) = t x
      rw [mul_assoc, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, mul_one]
    rw [map_mul, hyj, mul_assoc (pointsMap k H j u), ← torusPoint_mul, ht', hg']

end Family

end MainEquivalence
